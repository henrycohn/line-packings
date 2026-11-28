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
private theorem box17503_7_gram992_run : box17503_7_gram991_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram991_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram991_left

private def box17503_7_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram991_left 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram992_left : Option (Grid 11) := box17503_7_gram992_leftRows.map Grid.ofRows
private theorem box17503_7_gram992_left_eq : splitChild? row17503Orientation.signs box17503_7_gram991_left 0 0 1 10 (134299832650932) false = box17503_7_gram992_left := by decide +kernel

private def box17503_7_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram991_left 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram992_right : Option (Grid 11) := box17503_7_gram992_rightRows.map Grid.ofRows
private theorem box17503_7_gram992_right_eq : splitChild? row17503Orientation.signs box17503_7_gram991_left 0 0 1 10 (134299832650932) true = box17503_7_gram992_right := by decide +kernel

private theorem box17503_7_gram993_run : box17503_7_gram992_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram992_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram992_left

private def box17503_7_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram992_left 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram993_left : Option (Grid 11) := box17503_7_gram993_leftRows.map Grid.ofRows
private theorem box17503_7_gram993_left_eq : splitChild? row17503Orientation.signs box17503_7_gram992_left 0 0 8 10 (-83614375205029) false = box17503_7_gram993_left := by decide +kernel

private def box17503_7_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram992_left 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram993_right : Option (Grid 11) := box17503_7_gram993_rightRows.map Grid.ofRows
private theorem box17503_7_gram993_right_eq : splitChild? row17503Orientation.signs box17503_7_gram992_left 0 0 8 10 (-83614375205029) true = box17503_7_gram993_right := by decide +kernel

private def box17503_7_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram993_left.bind (run row17503Orientation.signs 6 0x90319381a25175a891a851a8))).map Grid.toRows)
private def box17503_7_gram994_run0 : Option (Grid 11) := box17503_7_gram994_run0Rows.map Grid.ofRows
private theorem box17503_7_gram994_run0_eq : (box17503_7_gram993_left.bind (run row17503Orientation.signs 6 0x90319381a25175a891a851a8)) = box17503_7_gram994_run0 := by decide +kernel

private theorem box17503_7_gram994_run : box17503_7_gram993_left.bind (run row17503Orientation.signs 6 0x90319381a25175a891a851a8) = box17503_7_gram994_run0 :=
  box17503_7_gram994_run0_eq

private def box17503_7_gram994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram994_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram994_left : Option (Grid 11) := box17503_7_gram994_leftRows.map Grid.ofRows
private theorem box17503_7_gram994_left_eq : splitChild? row17503Orientation.signs box17503_7_gram994_run0 0 0 1 8 (160817496562848) false = box17503_7_gram994_left := by decide +kernel

private def box17503_7_gram994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram994_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram994_right : Option (Grid 11) := box17503_7_gram994_rightRows.map Grid.ofRows
private theorem box17503_7_gram994_right_eq : splitChild? row17503Orientation.signs box17503_7_gram994_run0 0 0 1 8 (160817496562848) true = box17503_7_gram994_right := by decide +kernel

private def box17503_7_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram994_left.bind (run row17503Orientation.signs 8 0x90a29081a9419180a28591a491a2905292a182a021a091a8a985a2859084a943954354a193814381408182a053a850a8918484a1a981a381a0818031))).map Grid.toRows)
private def box17503_7_gram995_run0 : Option (Grid 11) := box17503_7_gram995_run0Rows.map Grid.ofRows
private theorem box17503_7_gram995_run0_eq : (box17503_7_gram994_left.bind (run row17503Orientation.signs 8 0x90a29081a9419180a28591a491a2905292a182a021a091a8a985a2859084a943954354a193814381408182a053a850a8918484a1a981a381a0818031)) = box17503_7_gram995_run0 := by decide +kernel

private def box17503_7_gram995_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram995_run0.bind (run row17503Orientation.signs 8 0x90a29081a9419180a28591a491a2905292a182a021a091a8a985a2859084a943954354a193814381408182a0))).map Grid.toRows)
private def box17503_7_gram995_run8 : Option (Grid 11) := box17503_7_gram995_run8Rows.map Grid.ofRows
private theorem box17503_7_gram995_run8_eq : (box17503_7_gram995_run0.bind (run row17503Orientation.signs 8 0x90a29081a9419180a28591a491a2905292a182a021a091a8a985a2859084a943954354a193814381408182a0)) = box17503_7_gram995_run8 := by decide +kernel

private def box17503_7_gram995_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram995_run8.bind (run row17503Orientation.signs 8 0x90a29081a9419180a28591a491a2905292a182a021a091a8a985a285))).map Grid.toRows)
private def box17503_7_gram995_run16 : Option (Grid 11) := box17503_7_gram995_run16Rows.map Grid.ofRows
private theorem box17503_7_gram995_run16_eq : (box17503_7_gram995_run8.bind (run row17503Orientation.signs 8 0x90a29081a9419180a28591a491a2905292a182a021a091a8a985a285)) = box17503_7_gram995_run16 := by decide +kernel

private def box17503_7_gram995_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram995_run16.bind (run row17503Orientation.signs 6 0x90a29081a9419180a28591a4))).map Grid.toRows)
private def box17503_7_gram995_run24 : Option (Grid 11) := box17503_7_gram995_run24Rows.map Grid.ofRows
private theorem box17503_7_gram995_run24_eq : (box17503_7_gram995_run16.bind (run row17503Orientation.signs 6 0x90a29081a9419180a28591a4)) = box17503_7_gram995_run24 := by decide +kernel

private theorem box17503_7_gram995_run : box17503_7_gram994_left.bind (run row17503Orientation.signs 30 0x90a29081a9419180a28591a491a2905292a182a021a091a8a985a2859084a943954354a193814381408182a053a850a8918484a1a981a381a0818031) = box17503_7_gram995_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x90a29081a9419180a28591a491a2905292a182a021a091a8a985a2859084a943954354a193814381408182a053a850a8918484a1a981a381a0818031 box17503_7_gram995_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x90a29081a9419180a28591a491a2905292a182a021a091a8a985a2859084a943954354a193814381408182a0 box17503_7_gram995_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x90a29081a9419180a28591a491a2905292a182a021a091a8a985a285 box17503_7_gram995_run16_eq (box17503_7_gram995_run24_eq)))

def box17503_7_gram995 : Tree 11 := .close 30 0x90a29081a9419180a28591a491a2905292a182a021a091a8a985a2859084a943954354a193814381408182a053a850a8918484a1a981a381a0818031
private theorem box17503_7_gram995_checked : box17503_7_gram995.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram994_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram995_run (by decide +kernel)

private def box17503_7_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram994_right.bind (run row17503Orientation.signs 8 0x907390a2a09270929762973292a193819081a271a2517251a94191802130321032a921a951987296905292a19381a941918095a89276a943905297a192a193819081725121a095a8a28591a4a94382a091a8a985a285954375a154a19381438182a053a891a851a850a8908484a140a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram996_run0 : Option (Grid 11) := box17503_7_gram996_run0Rows.map Grid.ofRows
private theorem box17503_7_gram996_run0_eq : (box17503_7_gram994_right.bind (run row17503Orientation.signs 8 0x907390a2a09270929762973292a193819081a271a2517251a94191802130321032a921a951987296905292a19381a941918095a89276a943905297a192a193819081725121a095a8a28591a4a94382a091a8a985a285954375a154a19381438182a053a891a851a850a8908484a140a1a381a0818031)) = box17503_7_gram996_run0 := by decide +kernel

private def box17503_7_gram996_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram996_run0.bind (run row17503Orientation.signs 8 0x907390a2a09270929762973292a193819081a271a2517251a94191802130321032a921a951987296905292a19381a941918095a89276a943905297a192a193819081725121a095a8a28591a4a94382a091a8a985a285954375a154a19381438182a053a891a8))).map Grid.toRows)
private def box17503_7_gram996_run8 : Option (Grid 11) := box17503_7_gram996_run8Rows.map Grid.ofRows
private theorem box17503_7_gram996_run8_eq : (box17503_7_gram996_run0.bind (run row17503Orientation.signs 8 0x907390a2a09270929762973292a193819081a271a2517251a94191802130321032a921a951987296905292a19381a941918095a89276a943905297a192a193819081725121a095a8a28591a4a94382a091a8a985a285954375a154a19381438182a053a891a8)) = box17503_7_gram996_run8 := by decide +kernel

private def box17503_7_gram996_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram996_run8.bind (run row17503Orientation.signs 8 0x907390a2a09270929762973292a193819081a271a2517251a94191802130321032a921a951987296905292a19381a941918095a89276a943905297a192a193819081725121a095a8a28591a4a94382a091a8a985a285))).map Grid.toRows)
private def box17503_7_gram996_run16 : Option (Grid 11) := box17503_7_gram996_run16Rows.map Grid.ofRows
private theorem box17503_7_gram996_run16_eq : (box17503_7_gram996_run8.bind (run row17503Orientation.signs 8 0x907390a2a09270929762973292a193819081a271a2517251a94191802130321032a921a951987296905292a19381a941918095a89276a943905297a192a193819081725121a095a8a28591a4a94382a091a8a985a285)) = box17503_7_gram996_run16 := by decide +kernel

private def box17503_7_gram996_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram996_run16.bind (run row17503Orientation.signs 8 0x907390a2a09270929762973292a193819081a271a2517251a94191802130321032a921a951987296905292a19381a941918095a89276a943905297a192a193819081725121a0))).map Grid.toRows)
private def box17503_7_gram996_run24 : Option (Grid 11) := box17503_7_gram996_run24Rows.map Grid.ofRows
private theorem box17503_7_gram996_run24_eq : (box17503_7_gram996_run16.bind (run row17503Orientation.signs 8 0x907390a2a09270929762973292a193819081a271a2517251a94191802130321032a921a951987296905292a19381a941918095a89276a943905297a192a193819081725121a0)) = box17503_7_gram996_run24 := by decide +kernel

private def box17503_7_gram996_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram996_run24.bind (run row17503Orientation.signs 8 0x907390a2a09270929762973292a193819081a271a2517251a94191802130321032a921a951987296905292a19381a941918095a89276))).map Grid.toRows)
private def box17503_7_gram996_run32 : Option (Grid 11) := box17503_7_gram996_run32Rows.map Grid.ofRows
private theorem box17503_7_gram996_run32_eq : (box17503_7_gram996_run24.bind (run row17503Orientation.signs 8 0x907390a2a09270929762973292a193819081a271a2517251a94191802130321032a921a951987296905292a19381a941918095a89276)) = box17503_7_gram996_run32 := by decide +kernel

private def box17503_7_gram996_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram996_run32.bind (run row17503Orientation.signs 8 0x907390a2a09270929762973292a193819081a271a2517251a94191802130321032a921a95198))).map Grid.toRows)
private def box17503_7_gram996_run40 : Option (Grid 11) := box17503_7_gram996_run40Rows.map Grid.ofRows
private theorem box17503_7_gram996_run40_eq : (box17503_7_gram996_run32.bind (run row17503Orientation.signs 8 0x907390a2a09270929762973292a193819081a271a2517251a94191802130321032a921a95198)) = box17503_7_gram996_run40 := by decide +kernel

private def box17503_7_gram996_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram996_run40.bind (run row17503Orientation.signs 8 0x907390a2a09270929762973292a193819081a271a251))).map Grid.toRows)
private def box17503_7_gram996_run48 : Option (Grid 11) := box17503_7_gram996_run48Rows.map Grid.ofRows
private theorem box17503_7_gram996_run48_eq : (box17503_7_gram996_run40.bind (run row17503Orientation.signs 8 0x907390a2a09270929762973292a193819081a271a251)) = box17503_7_gram996_run48 := by decide +kernel

private def box17503_7_gram996_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram996_run48.bind (run row17503Orientation.signs 3 0x907390a2a092))).map Grid.toRows)
private def box17503_7_gram996_run56 : Option (Grid 11) := box17503_7_gram996_run56Rows.map Grid.ofRows
private theorem box17503_7_gram996_run56_eq : (box17503_7_gram996_run48.bind (run row17503Orientation.signs 3 0x907390a2a092)) = box17503_7_gram996_run56 := by decide +kernel

private theorem box17503_7_gram996_run : box17503_7_gram994_right.bind (run row17503Orientation.signs 59 0x907390a2a09270929762973292a193819081a271a2517251a94191802130321032a921a951987296905292a19381a941918095a89276a943905297a192a193819081725121a095a8a28591a4a94382a091a8a985a285954375a154a19381438182a053a891a851a850a8908484a140a1a381a0818031) = box17503_7_gram996_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x907390a2a09270929762973292a193819081a271a2517251a94191802130321032a921a951987296905292a19381a941918095a89276a943905297a192a193819081725121a095a8a28591a4a94382a091a8a985a285954375a154a19381438182a053a891a851a850a8908484a140a1a381a0818031 box17503_7_gram996_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x907390a2a09270929762973292a193819081a271a2517251a94191802130321032a921a951987296905292a19381a941918095a89276a943905297a192a193819081725121a095a8a28591a4a94382a091a8a985a285954375a154a19381438182a053a891a8 box17503_7_gram996_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x907390a2a09270929762973292a193819081a271a2517251a94191802130321032a921a951987296905292a19381a941918095a89276a943905297a192a193819081725121a095a8a28591a4a94382a091a8a985a285 box17503_7_gram996_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x907390a2a09270929762973292a193819081a271a2517251a94191802130321032a921a951987296905292a19381a941918095a89276a943905297a192a193819081725121a0 box17503_7_gram996_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x907390a2a09270929762973292a193819081a271a2517251a94191802130321032a921a951987296905292a19381a941918095a89276 box17503_7_gram996_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x907390a2a09270929762973292a193819081a271a2517251a94191802130321032a921a95198 box17503_7_gram996_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x907390a2a09270929762973292a193819081a271a251 box17503_7_gram996_run48_eq (box17503_7_gram996_run56_eq)))))))

def box17503_7_gram996 : Tree 11 := .close 59 0x907390a2a09270929762973292a193819081a271a2517251a94191802130321032a921a951987296905292a19381a941918095a89276a943905297a192a193819081725121a095a8a28591a4a94382a091a8a985a285954375a154a19381438182a053a891a851a850a8908484a140a1a381a0818031
private theorem box17503_7_gram996_checked : box17503_7_gram996.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram994_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram996_run (by decide +kernel)

def box17503_7_gram994 : Tree 11 := .split 6 0x90319381a25175a891a851a8 1 8 (160817496562848) box17503_7_gram995 box17503_7_gram996
private theorem box17503_7_gram994_checked : box17503_7_gram994.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram993_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram994_run box17503_7_gram994_left_eq box17503_7_gram994_right_eq box17503_7_gram995_checked box17503_7_gram996_checked

private def box17503_7_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram993_right.bind (run row17503Orientation.signs 3 0xa25191a851a8))).map Grid.toRows)
private def box17503_7_gram997_run0 : Option (Grid 11) := box17503_7_gram997_run0Rows.map Grid.ofRows
private theorem box17503_7_gram997_run0_eq : (box17503_7_gram993_right.bind (run row17503Orientation.signs 3 0xa25191a851a8)) = box17503_7_gram997_run0 := by decide +kernel

private theorem box17503_7_gram997_run : box17503_7_gram993_right.bind (run row17503Orientation.signs 3 0xa25191a851a8) = box17503_7_gram997_run0 :=
  box17503_7_gram997_run0_eq

private def box17503_7_gram997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram997_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram997_left : Option (Grid 11) := box17503_7_gram997_leftRows.map Grid.ofRows
private theorem box17503_7_gram997_left_eq : splitChild? row17503Orientation.signs box17503_7_gram997_run0 0 0 1 8 (160817496562848) false = box17503_7_gram997_left := by decide +kernel

private def box17503_7_gram997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram997_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram997_right : Option (Grid 11) := box17503_7_gram997_rightRows.map Grid.ofRows
private theorem box17503_7_gram997_right_eq : splitChild? row17503Orientation.signs box17503_7_gram997_run0 0 0 1 8 (160817496562848) true = box17503_7_gram997_right := by decide +kernel

private def box17503_7_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram997_left.bind (run row17503Orientation.signs 8 0xa84084104098905292a121a0a285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram998_run0 : Option (Grid 11) := box17503_7_gram998_run0Rows.map Grid.ofRows
private theorem box17503_7_gram998_run0_eq : (box17503_7_gram997_left.bind (run row17503Orientation.signs 8 0xa84084104098905292a121a0a285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031)) = box17503_7_gram998_run0 := by decide +kernel

private def box17503_7_gram998_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram998_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292a121a0a285a943954354a1a981938143814081))).map Grid.toRows)
private def box17503_7_gram998_run8 : Option (Grid 11) := box17503_7_gram998_run8Rows.map Grid.ofRows
private theorem box17503_7_gram998_run8_eq : (box17503_7_gram998_run0.bind (run row17503Orientation.signs 8 0xa84084104098905292a121a0a285a943954354a1a981938143814081)) = box17503_7_gram998_run8 := by decide +kernel

private def box17503_7_gram998_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram998_run8.bind (run row17503Orientation.signs 6 0xa84084104098905292a121a0))).map Grid.toRows)
private def box17503_7_gram998_run16 : Option (Grid 11) := box17503_7_gram998_run16Rows.map Grid.ofRows
private theorem box17503_7_gram998_run16_eq : (box17503_7_gram998_run8.bind (run row17503Orientation.signs 6 0xa84084104098905292a121a0)) = box17503_7_gram998_run16 := by decide +kernel

private theorem box17503_7_gram998_run : box17503_7_gram997_left.bind (run row17503Orientation.signs 22 0xa84084104098905292a121a0a285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031) = box17503_7_gram998_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa84084104098905292a121a0a285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031 box17503_7_gram998_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa84084104098905292a121a0a285a943954354a1a981938143814081 box17503_7_gram998_run8_eq (box17503_7_gram998_run16_eq))

def box17503_7_gram998 : Tree 11 := .close 22 0xa84084104098905292a121a0a285a943954354a1a98193814381408182a053a850a8918484a1a381a0818031
private theorem box17503_7_gram998_checked : box17503_7_gram998.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram997_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram998_run (by decide +kernel)

private def box17503_7_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram997_right.bind (run row17503Orientation.signs 8 0x5420421021a940989276905297a192a1725121a0a28591a4a94382a093a8a985a285a943954375a154a1938143814081a94182a053a891a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram999_run0 : Option (Grid 11) := box17503_7_gram999_run0Rows.map Grid.ofRows
private theorem box17503_7_gram999_run0_eq : (box17503_7_gram997_right.bind (run row17503Orientation.signs 8 0x5420421021a940989276905297a192a1725121a0a28591a4a94382a093a8a985a285a943954375a154a1938143814081a94182a053a891a851a850a884a1a381a0818031)) = box17503_7_gram999_run0 := by decide +kernel

private def box17503_7_gram999_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram999_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276905297a192a1725121a0a28591a4a94382a093a8a985a285a943954375a154a1938143814081a94182a0))).map Grid.toRows)
private def box17503_7_gram999_run8 : Option (Grid 11) := box17503_7_gram999_run8Rows.map Grid.ofRows
private theorem box17503_7_gram999_run8_eq : (box17503_7_gram999_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276905297a192a1725121a0a28591a4a94382a093a8a985a285a943954375a154a1938143814081a94182a0)) = box17503_7_gram999_run8 := by decide +kernel

private def box17503_7_gram999_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram999_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276905297a192a1725121a0a28591a4a94382a093a8a985a285a943))).map Grid.toRows)
private def box17503_7_gram999_run16 : Option (Grid 11) := box17503_7_gram999_run16Rows.map Grid.ofRows
private theorem box17503_7_gram999_run16_eq : (box17503_7_gram999_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276905297a192a1725121a0a28591a4a94382a093a8a985a285a943)) = box17503_7_gram999_run16 := by decide +kernel

private def box17503_7_gram999_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram999_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276905297a192a1725121a0))).map Grid.toRows)
private def box17503_7_gram999_run24 : Option (Grid 11) := box17503_7_gram999_run24Rows.map Grid.ofRows
private theorem box17503_7_gram999_run24_eq : (box17503_7_gram999_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276905297a192a1725121a0)) = box17503_7_gram999_run24 := by decide +kernel

private def box17503_7_gram999_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram999_run24.bind (run row17503Orientation.signs 2 0x54204210))).map Grid.toRows)
private def box17503_7_gram999_run32 : Option (Grid 11) := box17503_7_gram999_run32Rows.map Grid.ofRows
private theorem box17503_7_gram999_run32_eq : (box17503_7_gram999_run24.bind (run row17503Orientation.signs 2 0x54204210)) = box17503_7_gram999_run32 := by decide +kernel

private theorem box17503_7_gram999_run : box17503_7_gram997_right.bind (run row17503Orientation.signs 34 0x5420421021a940989276905297a192a1725121a0a28591a4a94382a093a8a985a285a943954375a154a1938143814081a94182a053a891a851a850a884a1a381a0818031) = box17503_7_gram999_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x5420421021a940989276905297a192a1725121a0a28591a4a94382a093a8a985a285a943954375a154a1938143814081a94182a053a891a851a850a884a1a381a0818031 box17503_7_gram999_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x5420421021a940989276905297a192a1725121a0a28591a4a94382a093a8a985a285a943954375a154a1938143814081a94182a0 box17503_7_gram999_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x5420421021a940989276905297a192a1725121a0a28591a4a94382a093a8a985a285a943 box17503_7_gram999_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x5420421021a940989276905297a192a1725121a0 box17503_7_gram999_run24_eq (box17503_7_gram999_run32_eq))))

def box17503_7_gram999 : Tree 11 := .close 34 0x5420421021a940989276905297a192a1725121a0a28591a4a94382a093a8a985a285a943954375a154a1938143814081a94182a053a891a851a850a884a1a381a0818031
private theorem box17503_7_gram999_checked : box17503_7_gram999.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram997_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram999_run (by decide +kernel)

def box17503_7_gram997 : Tree 11 := .split 3 0xa25191a851a8 1 8 (160817496562848) box17503_7_gram998 box17503_7_gram999
private theorem box17503_7_gram997_checked : box17503_7_gram997.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram993_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram997_run box17503_7_gram997_left_eq box17503_7_gram997_right_eq box17503_7_gram998_checked box17503_7_gram999_checked

def box17503_7_gram993 : Tree 11 := .split 0 0x0 8 10 (-83614375205029) box17503_7_gram994 box17503_7_gram997
private theorem box17503_7_gram993_checked : box17503_7_gram993.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram992_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram993_run box17503_7_gram993_left_eq box17503_7_gram993_right_eq box17503_7_gram994_checked box17503_7_gram997_checked

private def box17503_7_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram992_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_7_gram1000_run0 : Option (Grid 11) := box17503_7_gram1000_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1000_run0_eq : (box17503_7_gram992_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_7_gram1000_run0 := by decide +kernel

private theorem box17503_7_gram1000_run : box17503_7_gram992_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_7_gram1000_run0 :=
  box17503_7_gram1000_run0_eq

private def box17503_7_gram1000_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1000_run0 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram1000_left : Option (Grid 11) := box17503_7_gram1000_leftRows.map Grid.ofRows
private theorem box17503_7_gram1000_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1000_run0 0 0 8 10 (-83614375205029) false = box17503_7_gram1000_left := by decide +kernel

private def box17503_7_gram1000_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1000_run0 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram1000_right : Option (Grid 11) := box17503_7_gram1000_rightRows.map Grid.ofRows
private theorem box17503_7_gram1000_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1000_run0 0 0 8 10 (-83614375205029) true = box17503_7_gram1000_right := by decide +kernel

private def box17503_7_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1000_left.bind (run row17503Orientation.signs 8 0x903154a19381a94153a891a851a884a1a381))).map Grid.toRows)
private def box17503_7_gram1001_run0 : Option (Grid 11) := box17503_7_gram1001_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1001_run0_eq : (box17503_7_gram1000_left.bind (run row17503Orientation.signs 8 0x903154a19381a94153a891a851a884a1a381)) = box17503_7_gram1001_run0 := by decide +kernel

private def box17503_7_gram1001_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1001_run0.bind (run row17503Orientation.signs 1 0x9031))).map Grid.toRows)
private def box17503_7_gram1001_run8 : Option (Grid 11) := box17503_7_gram1001_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1001_run8_eq : (box17503_7_gram1001_run0.bind (run row17503Orientation.signs 1 0x9031)) = box17503_7_gram1001_run8 := by decide +kernel

private theorem box17503_7_gram1001_run : box17503_7_gram1000_left.bind (run row17503Orientation.signs 9 0x903154a19381a94153a891a851a884a1a381) = box17503_7_gram1001_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x903154a19381a94153a891a851a884a1a381 box17503_7_gram1001_run0_eq (box17503_7_gram1001_run8_eq)

private def box17503_7_gram1001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1001_run8 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1001_left : Option (Grid 11) := box17503_7_gram1001_leftRows.map Grid.ofRows
private theorem box17503_7_gram1001_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1001_run8 0 0 1 8 (160817496562848) false = box17503_7_gram1001_left := by decide +kernel

private def box17503_7_gram1001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1001_run8 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1001_right : Option (Grid 11) := box17503_7_gram1001_rightRows.map Grid.ofRows
private theorem box17503_7_gram1001_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1001_run8 0 0 1 8 (160817496562848) true = box17503_7_gram1001_right := by decide +kernel

private def box17503_7_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1001_left.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293905292a19381a94191802130321021a932a88295a28591a4a943905292a1908182a095a893a891a8a985a94395434381a251215053a851a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram1002_run0 : Option (Grid 11) := box17503_7_gram1002_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1002_run0_eq : (box17503_7_gram1001_left.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293905292a19381a94191802130321021a932a88295a28591a4a943905292a1908182a095a893a891a8a985a94395434381a251215053a851a850a884a1a3819381a0818031)) = box17503_7_gram1002_run0 := by decide +kernel

private def box17503_7_gram1002_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1002_run0.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293905292a19381a94191802130321021a932a88295a28591a4a943905292a1908182a095a893a891a8a985a94395434381a2512150))).map Grid.toRows)
private def box17503_7_gram1002_run8 : Option (Grid 11) := box17503_7_gram1002_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1002_run8_eq : (box17503_7_gram1002_run0.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293905292a19381a94191802130321021a932a88295a28591a4a943905292a1908182a095a893a891a8a985a94395434381a2512150)) = box17503_7_gram1002_run8 := by decide +kernel

private def box17503_7_gram1002_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1002_run8.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293905292a19381a94191802130321021a932a88295a28591a4a943905292a1908182a095a8))).map Grid.toRows)
private def box17503_7_gram1002_run16 : Option (Grid 11) := box17503_7_gram1002_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1002_run16_eq : (box17503_7_gram1002_run8.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293905292a19381a94191802130321021a932a88295a28591a4a943905292a1908182a095a8)) = box17503_7_gram1002_run16 := by decide +kernel

private def box17503_7_gram1002_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1002_run16.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293905292a19381a94191802130321021a932a88295))).map Grid.toRows)
private def box17503_7_gram1002_run24 : Option (Grid 11) := box17503_7_gram1002_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1002_run24_eq : (box17503_7_gram1002_run16.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293905292a19381a94191802130321021a932a88295)) = box17503_7_gram1002_run24 := by decide +kernel

private def box17503_7_gram1002_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1002_run24.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293905292a1))).map Grid.toRows)
private def box17503_7_gram1002_run32 : Option (Grid 11) := box17503_7_gram1002_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1002_run32_eq : (box17503_7_gram1002_run24.bind (run row17503Orientation.signs 8 0x20a8a09882a5a28582a3a293905292a1)) = box17503_7_gram1002_run32 := by decide +kernel

private theorem box17503_7_gram1002_run : box17503_7_gram1001_left.bind (run row17503Orientation.signs 40 0x20a8a09882a5a28582a3a293905292a19381a94191802130321021a932a88295a28591a4a943905292a1908182a095a893a891a8a985a94395434381a251215053a851a850a884a1a3819381a0818031) = box17503_7_gram1002_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x20a8a09882a5a28582a3a293905292a19381a94191802130321021a932a88295a28591a4a943905292a1908182a095a893a891a8a985a94395434381a251215053a851a850a884a1a3819381a0818031 box17503_7_gram1002_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x20a8a09882a5a28582a3a293905292a19381a94191802130321021a932a88295a28591a4a943905292a1908182a095a893a891a8a985a94395434381a2512150 box17503_7_gram1002_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x20a8a09882a5a28582a3a293905292a19381a94191802130321021a932a88295a28591a4a943905292a1908182a095a8 box17503_7_gram1002_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x20a8a09882a5a28582a3a293905292a19381a94191802130321021a932a88295 box17503_7_gram1002_run24_eq (box17503_7_gram1002_run32_eq))))

def box17503_7_gram1002 : Tree 11 := .close 40 0x20a8a09882a5a28582a3a293905292a19381a94191802130321021a932a88295a28591a4a943905292a1908182a095a893a891a8a985a94395434381a251215053a851a850a884a1a3819381a0818031
private theorem box17503_7_gram1002_checked : box17503_7_gram1002.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1001_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1002_run (by decide +kernel)

private def box17503_7_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1001_right.bind (run row17503Orientation.signs 8 0x321032a921a9a2939381a251a9419180213032103295905292a195a893819081a251a9412150519891a495a891a8a985a94195a853a891a851a850a8a943954350a1a3814381a08184318031))).map Grid.toRows)
private def box17503_7_gram1003_run0 : Option (Grid 11) := box17503_7_gram1003_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1003_run0_eq : (box17503_7_gram1001_right.bind (run row17503Orientation.signs 8 0x321032a921a9a2939381a251a9419180213032103295905292a195a893819081a251a9412150519891a495a891a8a985a94195a853a891a851a850a8a943954350a1a3814381a08184318031)) = box17503_7_gram1003_run0 := by decide +kernel

private def box17503_7_gram1003_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1003_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a2939381a251a9419180213032103295905292a195a893819081a251a9412150519891a495a891a8a985a94195a853a891a851a850a8))).map Grid.toRows)
private def box17503_7_gram1003_run8 : Option (Grid 11) := box17503_7_gram1003_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1003_run8_eq : (box17503_7_gram1003_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a2939381a251a9419180213032103295905292a195a893819081a251a9412150519891a495a891a8a985a94195a853a891a851a850a8)) = box17503_7_gram1003_run8 := by decide +kernel

private def box17503_7_gram1003_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1003_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a2939381a251a9419180213032103295905292a195a893819081a251a9412150519891a495a8))).map Grid.toRows)
private def box17503_7_gram1003_run16 : Option (Grid 11) := box17503_7_gram1003_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1003_run16_eq : (box17503_7_gram1003_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a2939381a251a9419180213032103295905292a195a893819081a251a9412150519891a495a8)) = box17503_7_gram1003_run16 := by decide +kernel

private def box17503_7_gram1003_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1003_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a2939381a251a9419180213032103295905292a195a8))).map Grid.toRows)
private def box17503_7_gram1003_run24 : Option (Grid 11) := box17503_7_gram1003_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1003_run24_eq : (box17503_7_gram1003_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a2939381a251a9419180213032103295905292a195a8)) = box17503_7_gram1003_run24 := by decide +kernel

private def box17503_7_gram1003_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1003_run24.bind (run row17503Orientation.signs 6 0x321032a921a9a2939381a251))).map Grid.toRows)
private def box17503_7_gram1003_run32 : Option (Grid 11) := box17503_7_gram1003_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1003_run32_eq : (box17503_7_gram1003_run24.bind (run row17503Orientation.signs 6 0x321032a921a9a2939381a251)) = box17503_7_gram1003_run32 := by decide +kernel

private theorem box17503_7_gram1003_run : box17503_7_gram1001_right.bind (run row17503Orientation.signs 38 0x321032a921a9a2939381a251a9419180213032103295905292a195a893819081a251a9412150519891a495a891a8a985a94195a853a891a851a850a8a943954350a1a3814381a08184318031) = box17503_7_gram1003_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x321032a921a9a2939381a251a9419180213032103295905292a195a893819081a251a9412150519891a495a891a8a985a94195a853a891a851a850a8a943954350a1a3814381a08184318031 box17503_7_gram1003_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x321032a921a9a2939381a251a9419180213032103295905292a195a893819081a251a9412150519891a495a891a8a985a94195a853a891a851a850a8 box17503_7_gram1003_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a921a9a2939381a251a9419180213032103295905292a195a893819081a251a9412150519891a495a8 box17503_7_gram1003_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a9a2939381a251a9419180213032103295905292a195a8 box17503_7_gram1003_run24_eq (box17503_7_gram1003_run32_eq))))

def box17503_7_gram1003 : Tree 11 := .close 38 0x321032a921a9a2939381a251a9419180213032103295905292a195a893819081a251a9412150519891a495a891a8a985a94195a853a891a851a850a8a943954350a1a3814381a08184318031
private theorem box17503_7_gram1003_checked : box17503_7_gram1003.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1001_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1003_run (by decide +kernel)

def box17503_7_gram1001 : Tree 11 := .split 9 0x903154a19381a94153a891a851a884a1a381 1 8 (160817496562848) box17503_7_gram1002 box17503_7_gram1003
private theorem box17503_7_gram1001_checked : box17503_7_gram1001.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1000_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1001_run box17503_7_gram1001_left_eq box17503_7_gram1001_right_eq box17503_7_gram1002_checked box17503_7_gram1003_checked

private def box17503_7_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1000_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8))).map Grid.toRows)
private def box17503_7_gram1004_run0 : Option (Grid 11) := box17503_7_gram1004_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1004_run0_eq : (box17503_7_gram1000_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8)) = box17503_7_gram1004_run0 := by decide +kernel

private theorem box17503_7_gram1004_run : box17503_7_gram1000_right.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8) = box17503_7_gram1004_run0 :=
  box17503_7_gram1004_run0_eq

private def box17503_7_gram1004_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1004_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1004_left : Option (Grid 11) := box17503_7_gram1004_leftRows.map Grid.ofRows
private theorem box17503_7_gram1004_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1004_run0 0 0 1 8 (160817496562848) false = box17503_7_gram1004_left := by decide +kernel

private def box17503_7_gram1004_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1004_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1004_right : Option (Grid 11) := box17503_7_gram1004_rightRows.map Grid.ofRows
private theorem box17503_7_gram1004_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1004_run0 0 0 1 8 (160817496562848) true = box17503_7_gram1004_right := by decide +kernel

private def box17503_7_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1004_left.bind (run row17503Orientation.signs 8 0x9052953292a190a1a9212130321032a921a993a8a28591a4a94382a021a093a8a985a285a943954354a1438182a053a851a850a884a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram1005_run0 : Option (Grid 11) := box17503_7_gram1005_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1005_run0_eq : (box17503_7_gram1004_left.bind (run row17503Orientation.signs 8 0x9052953292a190a1a9212130321032a921a993a8a28591a4a94382a021a093a8a985a285a943954354a1438182a053a851a850a884a1a981a3819381a0818031)) = box17503_7_gram1005_run0 := by decide +kernel

private def box17503_7_gram1005_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1005_run0.bind (run row17503Orientation.signs 8 0x9052953292a190a1a9212130321032a921a993a8a28591a4a94382a021a093a8a985a285a943954354a1438182a053a8))).map Grid.toRows)
private def box17503_7_gram1005_run8 : Option (Grid 11) := box17503_7_gram1005_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1005_run8_eq : (box17503_7_gram1005_run0.bind (run row17503Orientation.signs 8 0x9052953292a190a1a9212130321032a921a993a8a28591a4a94382a021a093a8a985a285a943954354a1438182a053a8)) = box17503_7_gram1005_run8 := by decide +kernel

private def box17503_7_gram1005_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1005_run8.bind (run row17503Orientation.signs 8 0x9052953292a190a1a9212130321032a921a993a8a28591a4a94382a021a093a8))).map Grid.toRows)
private def box17503_7_gram1005_run16 : Option (Grid 11) := box17503_7_gram1005_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1005_run16_eq : (box17503_7_gram1005_run8.bind (run row17503Orientation.signs 8 0x9052953292a190a1a9212130321032a921a993a8a28591a4a94382a021a093a8)) = box17503_7_gram1005_run16 := by decide +kernel

private def box17503_7_gram1005_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1005_run16.bind (run row17503Orientation.signs 8 0x9052953292a190a1a9212130321032a9))).map Grid.toRows)
private def box17503_7_gram1005_run24 : Option (Grid 11) := box17503_7_gram1005_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1005_run24_eq : (box17503_7_gram1005_run16.bind (run row17503Orientation.signs 8 0x9052953292a190a1a9212130321032a9)) = box17503_7_gram1005_run24 := by decide +kernel

private theorem box17503_7_gram1005_run : box17503_7_gram1004_left.bind (run row17503Orientation.signs 32 0x9052953292a190a1a9212130321032a921a993a8a28591a4a94382a021a093a8a985a285a943954354a1438182a053a851a850a884a1a981a3819381a0818031) = box17503_7_gram1005_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x9052953292a190a1a9212130321032a921a993a8a28591a4a94382a021a093a8a985a285a943954354a1438182a053a851a850a884a1a981a3819381a0818031 box17503_7_gram1005_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x9052953292a190a1a9212130321032a921a993a8a28591a4a94382a021a093a8a985a285a943954354a1438182a053a8 box17503_7_gram1005_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x9052953292a190a1a9212130321032a921a993a8a28591a4a94382a021a093a8 box17503_7_gram1005_run16_eq (box17503_7_gram1005_run24_eq)))

def box17503_7_gram1005 : Tree 11 := .close 32 0x9052953292a190a1a9212130321032a921a993a8a28591a4a94382a021a093a8a985a285a943954354a1438182a053a851a850a884a1a981a3819381a0818031
private theorem box17503_7_gram1005_checked : box17503_7_gram1005.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1004_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1005_run (by decide +kernel)

private def box17503_7_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1004_right.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a182318490a2802130321064a932a921a995a893a850a8a098a285905292a143819081a941849091802130321032a88295905292a19081903121a095a8a28591a4a94382a093a891a8a985a943954354a193814381a251a941215053a891a851a850a884a140a1a381a08184318031))).map Grid.toRows)
private def box17503_7_gram1006_run0 : Option (Grid 11) := box17503_7_gram1006_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1006_run0_eq : (box17503_7_gram1004_right.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a182318490a2802130321064a932a921a995a893a850a8a098a285905292a143819081a941849091802130321032a88295905292a19081903121a095a8a28591a4a94382a093a891a8a985a943954354a193814381a251a941215053a891a851a850a884a140a1a381a08184318031)) = box17503_7_gram1006_run0 := by decide +kernel

private def box17503_7_gram1006_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1006_run0.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a182318490a2802130321064a932a921a995a893a850a8a098a285905292a143819081a941849091802130321032a88295905292a19081903121a095a8a28591a4a94382a093a891a8a985a943954354a193814381a251a941215053a891a8))).map Grid.toRows)
private def box17503_7_gram1006_run8 : Option (Grid 11) := box17503_7_gram1006_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1006_run8_eq : (box17503_7_gram1006_run0.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a182318490a2802130321064a932a921a995a893a850a8a098a285905292a143819081a941849091802130321032a88295905292a19081903121a095a8a28591a4a94382a093a891a8a985a943954354a193814381a251a941215053a891a8)) = box17503_7_gram1006_run8 := by decide +kernel

private def box17503_7_gram1006_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1006_run8.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a182318490a2802130321064a932a921a995a893a850a8a098a285905292a143819081a941849091802130321032a88295905292a19081903121a095a8a28591a4a94382a093a891a8a985a9439543))).map Grid.toRows)
private def box17503_7_gram1006_run16 : Option (Grid 11) := box17503_7_gram1006_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1006_run16_eq : (box17503_7_gram1006_run8.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a182318490a2802130321064a932a921a995a893a850a8a098a285905292a143819081a941849091802130321032a88295905292a19081903121a095a8a28591a4a94382a093a891a8a985a9439543)) = box17503_7_gram1006_run16 := by decide +kernel

private def box17503_7_gram1006_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1006_run16.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a182318490a2802130321064a932a921a995a893a850a8a098a285905292a143819081a941849091802130321032a88295905292a19081903121a095a8a285))).map Grid.toRows)
private def box17503_7_gram1006_run24 : Option (Grid 11) := box17503_7_gram1006_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1006_run24_eq : (box17503_7_gram1006_run16.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a182318490a2802130321064a932a921a995a893a850a8a098a285905292a143819081a941849091802130321032a88295905292a19081903121a095a8a285)) = box17503_7_gram1006_run24 := by decide +kernel

private def box17503_7_gram1006_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1006_run24.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a182318490a2802130321064a932a921a995a893a850a8a098a285905292a143819081a941849091802130321032a8))).map Grid.toRows)
private def box17503_7_gram1006_run32 : Option (Grid 11) := box17503_7_gram1006_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1006_run32_eq : (box17503_7_gram1006_run24.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a182318490a2802130321064a932a921a995a893a850a8a098a285905292a143819081a941849091802130321032a8)) = box17503_7_gram1006_run32 := by decide +kernel

private def box17503_7_gram1006_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1006_run32.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a182318490a2802130321064a932a921a995a893a850a8a098a285905292a1))).map Grid.toRows)
private def box17503_7_gram1006_run40 : Option (Grid 11) := box17503_7_gram1006_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1006_run40_eq : (box17503_7_gram1006_run32.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a182318490a2802130321064a932a921a995a893a850a8a098a285905292a1)) = box17503_7_gram1006_run40 := by decide +kernel

private def box17503_7_gram1006_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1006_run40.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a182318490a2802130321064a932a9))).map Grid.toRows)
private def box17503_7_gram1006_run48 : Option (Grid 11) := box17503_7_gram1006_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1006_run48_eq : (box17503_7_gram1006_run40.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a182318490a2802130321064a932a9)) = box17503_7_gram1006_run48 := by decide +kernel

private def box17503_7_gram1006_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1006_run48.bind (run row17503Orientation.signs 6 0x806440938692609290526052))).map Grid.toRows)
private def box17503_7_gram1006_run56 : Option (Grid 11) := box17503_7_gram1006_run56Rows.map Grid.ofRows
private theorem box17503_7_gram1006_run56_eq : (box17503_7_gram1006_run48.bind (run row17503Orientation.signs 6 0x806440938692609290526052)) = box17503_7_gram1006_run56 := by decide +kernel

private theorem box17503_7_gram1006_run : box17503_7_gram1004_right.bind (run row17503Orientation.signs 62 0x80644093869260929052605292a182318490a2802130321064a932a921a995a893a850a8a098a285905292a143819081a941849091802130321032a88295905292a19081903121a095a8a28591a4a94382a093a891a8a985a943954354a193814381a251a941215053a891a851a850a884a140a1a381a08184318031) = box17503_7_gram1006_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x80644093869260929052605292a182318490a2802130321064a932a921a995a893a850a8a098a285905292a143819081a941849091802130321032a88295905292a19081903121a095a8a28591a4a94382a093a891a8a985a943954354a193814381a251a941215053a891a851a850a884a140a1a381a08184318031 box17503_7_gram1006_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x80644093869260929052605292a182318490a2802130321064a932a921a995a893a850a8a098a285905292a143819081a941849091802130321032a88295905292a19081903121a095a8a28591a4a94382a093a891a8a985a943954354a193814381a251a941215053a891a8 box17503_7_gram1006_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x80644093869260929052605292a182318490a2802130321064a932a921a995a893a850a8a098a285905292a143819081a941849091802130321032a88295905292a19081903121a095a8a28591a4a94382a093a891a8a985a9439543 box17503_7_gram1006_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x80644093869260929052605292a182318490a2802130321064a932a921a995a893a850a8a098a285905292a143819081a941849091802130321032a88295905292a19081903121a095a8a285 box17503_7_gram1006_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x80644093869260929052605292a182318490a2802130321064a932a921a995a893a850a8a098a285905292a143819081a941849091802130321032a8 box17503_7_gram1006_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x80644093869260929052605292a182318490a2802130321064a932a921a995a893a850a8a098a285905292a1 box17503_7_gram1006_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x80644093869260929052605292a182318490a2802130321064a932a9 box17503_7_gram1006_run48_eq (box17503_7_gram1006_run56_eq)))))))

def box17503_7_gram1006 : Tree 11 := .close 62 0x80644093869260929052605292a182318490a2802130321064a932a921a995a893a850a8a098a285905292a143819081a941849091802130321032a88295905292a19081903121a095a8a28591a4a94382a093a891a8a985a943954354a193814381a251a941215053a891a851a850a884a140a1a381a08184318031
private theorem box17503_7_gram1006_checked : box17503_7_gram1006.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1004_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1006_run (by decide +kernel)

def box17503_7_gram1004 : Tree 11 := .split 5 0x90319381a25191a851a8 1 8 (160817496562848) box17503_7_gram1005 box17503_7_gram1006
private theorem box17503_7_gram1004_checked : box17503_7_gram1004.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1000_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1004_run box17503_7_gram1004_left_eq box17503_7_gram1004_right_eq box17503_7_gram1005_checked box17503_7_gram1006_checked

def box17503_7_gram1000 : Tree 11 := .split 2 0x91a451a4 8 10 (-83614375205029) box17503_7_gram1001 box17503_7_gram1004
private theorem box17503_7_gram1000_checked : box17503_7_gram1000.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram992_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1000_run box17503_7_gram1000_left_eq box17503_7_gram1000_right_eq box17503_7_gram1001_checked box17503_7_gram1004_checked

def box17503_7_gram992 : Tree 11 := .split 0 0x0 1 10 (134299832650932) box17503_7_gram993 box17503_7_gram1000
theorem box17503_7_gram992_checked : box17503_7_gram992.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram991_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram992_run box17503_7_gram992_left_eq box17503_7_gram992_right_eq box17503_7_gram993_checked box17503_7_gram1000_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

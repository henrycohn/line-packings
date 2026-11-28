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
private theorem box17503_7_gram1282_run : box17503_7_gram1264_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1264_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1264_right

private def box17503_7_gram1282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1264_right 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram1282_left : Option (Grid 11) := box17503_7_gram1282_leftRows.map Grid.ofRows
private theorem box17503_7_gram1282_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1264_right 0 0 1 8 (173097215861337) false = box17503_7_gram1282_left := by decide +kernel

private def box17503_7_gram1282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1264_right 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram1282_right : Option (Grid 11) := box17503_7_gram1282_rightRows.map Grid.ofRows
private theorem box17503_7_gram1282_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1264_right 0 0 1 8 (173097215861337) true = box17503_7_gram1282_right := by decide +kernel

private theorem box17503_7_gram1283_run : box17503_7_gram1282_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1282_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1282_left

private def box17503_7_gram1283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1282_left 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram1283_left : Option (Grid 11) := box17503_7_gram1283_leftRows.map Grid.ofRows
private theorem box17503_7_gram1283_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1282_left 0 0 1 10 (159642561373885) false = box17503_7_gram1283_left := by decide +kernel

private def box17503_7_gram1283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1282_left 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram1283_right : Option (Grid 11) := box17503_7_gram1283_rightRows.map Grid.ofRows
private theorem box17503_7_gram1283_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1282_left 0 0 1 10 (159642561373885) true = box17503_7_gram1283_right := by decide +kernel

private def box17503_7_gram1284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1283_left.bind (run row17503Orientation.signs 4 0x9031938191a451a4))).map Grid.toRows)
private def box17503_7_gram1284_run0 : Option (Grid 11) := box17503_7_gram1284_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1284_run0_eq : (box17503_7_gram1283_left.bind (run row17503Orientation.signs 4 0x9031938191a451a4)) = box17503_7_gram1284_run0 := by decide +kernel

private theorem box17503_7_gram1284_run : box17503_7_gram1283_left.bind (run row17503Orientation.signs 4 0x9031938191a451a4) = box17503_7_gram1284_run0 :=
  box17503_7_gram1284_run0_eq

private def box17503_7_gram1284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1284_run0 0 0 8 10 (-58271646482077) false).map Grid.toRows)
private def box17503_7_gram1284_left : Option (Grid 11) := box17503_7_gram1284_leftRows.map Grid.ofRows
private theorem box17503_7_gram1284_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1284_run0 0 0 8 10 (-58271646482077) false = box17503_7_gram1284_left := by decide +kernel

private def box17503_7_gram1284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1284_run0 0 0 8 10 (-58271646482077) true).map Grid.toRows)
private def box17503_7_gram1284_right : Option (Grid 11) := box17503_7_gram1284_rightRows.map Grid.ofRows
private theorem box17503_7_gram1284_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1284_run0 0 0 8 10 (-58271646482077) true = box17503_7_gram1284_right := by decide +kernel

private def box17503_7_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1284_left.bind (run row17503Orientation.signs 8 0x84a591a454a1a251a94191a851a891a484a1a981))).map Grid.toRows)
private def box17503_7_gram1285_run0 : Option (Grid 11) := box17503_7_gram1285_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1285_run0_eq : (box17503_7_gram1284_left.bind (run row17503Orientation.signs 8 0x84a591a454a1a251a94191a851a891a484a1a981)) = box17503_7_gram1285_run0 := by decide +kernel

private def box17503_7_gram1285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1285_run0.bind (run row17503Orientation.signs 2 0x84a591a4))).map Grid.toRows)
private def box17503_7_gram1285_run8 : Option (Grid 11) := box17503_7_gram1285_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1285_run8_eq : (box17503_7_gram1285_run0.bind (run row17503Orientation.signs 2 0x84a591a4)) = box17503_7_gram1285_run8 := by decide +kernel

private theorem box17503_7_gram1285_run : box17503_7_gram1284_left.bind (run row17503Orientation.signs 10 0x84a591a454a1a251a94191a851a891a484a1a981) = box17503_7_gram1285_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x84a591a454a1a251a94191a851a891a484a1a981 box17503_7_gram1285_run0_eq (box17503_7_gram1285_run8_eq)

private def box17503_7_gram1285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1285_run8 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1285_left : Option (Grid 11) := box17503_7_gram1285_leftRows.map Grid.ofRows
private theorem box17503_7_gram1285_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1285_run8 0 0 1 8 (160817496562848) false = box17503_7_gram1285_left := by decide +kernel

private def box17503_7_gram1285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1285_run8 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1285_right : Option (Grid 11) := box17503_7_gram1285_rightRows.map Grid.ofRows
private theorem box17503_7_gram1285_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1285_run8 0 0 1 8 (160817496562848) true = box17503_7_gram1285_right := by decide +kernel

private def box17503_7_gram1286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1285_left.bind (run row17503Orientation.signs 8 0x8421218082404230842082a932a993a8a298429840988295a2859285a9439052425182a095a893a8a2859285a943954354a14381408182a0215093a853a851a850a8a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1286_run0 : Option (Grid 11) := box17503_7_gram1286_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1286_run0_eq : (box17503_7_gram1285_left.bind (run row17503Orientation.signs 8 0x8421218082404230842082a932a993a8a298429840988295a2859285a9439052425182a095a893a8a2859285a943954354a14381408182a0215093a853a851a850a8a94384a1a38193814381a0818031)) = box17503_7_gram1286_run0 := by decide +kernel

private def box17503_7_gram1286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1286_run0.bind (run row17503Orientation.signs 8 0x8421218082404230842082a932a993a8a298429840988295a2859285a9439052425182a095a893a8a2859285a943954354a14381408182a0215093a853a851a8))).map Grid.toRows)
private def box17503_7_gram1286_run8 : Option (Grid 11) := box17503_7_gram1286_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1286_run8_eq : (box17503_7_gram1286_run0.bind (run row17503Orientation.signs 8 0x8421218082404230842082a932a993a8a298429840988295a2859285a9439052425182a095a893a8a2859285a943954354a14381408182a0215093a853a851a8)) = box17503_7_gram1286_run8 := by decide +kernel

private def box17503_7_gram1286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1286_run8.bind (run row17503Orientation.signs 8 0x8421218082404230842082a932a993a8a298429840988295a2859285a9439052425182a095a893a8a2859285a9439543))).map Grid.toRows)
private def box17503_7_gram1286_run16 : Option (Grid 11) := box17503_7_gram1286_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1286_run16_eq : (box17503_7_gram1286_run8.bind (run row17503Orientation.signs 8 0x8421218082404230842082a932a993a8a298429840988295a2859285a9439052425182a095a893a8a2859285a9439543)) = box17503_7_gram1286_run16 := by decide +kernel

private def box17503_7_gram1286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1286_run16.bind (run row17503Orientation.signs 8 0x8421218082404230842082a932a993a8a298429840988295a2859285a9439052))).map Grid.toRows)
private def box17503_7_gram1286_run24 : Option (Grid 11) := box17503_7_gram1286_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1286_run24_eq : (box17503_7_gram1286_run16.bind (run row17503Orientation.signs 8 0x8421218082404230842082a932a993a8a298429840988295a2859285a9439052)) = box17503_7_gram1286_run24 := by decide +kernel

private def box17503_7_gram1286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1286_run24.bind (run row17503Orientation.signs 8 0x8421218082404230842082a932a993a8))).map Grid.toRows)
private def box17503_7_gram1286_run32 : Option (Grid 11) := box17503_7_gram1286_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1286_run32_eq : (box17503_7_gram1286_run24.bind (run row17503Orientation.signs 8 0x8421218082404230842082a932a993a8)) = box17503_7_gram1286_run32 := by decide +kernel

private theorem box17503_7_gram1286_run : box17503_7_gram1285_left.bind (run row17503Orientation.signs 40 0x8421218082404230842082a932a993a8a298429840988295a2859285a9439052425182a095a893a8a2859285a943954354a14381408182a0215093a853a851a850a8a94384a1a38193814381a0818031) = box17503_7_gram1286_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x8421218082404230842082a932a993a8a298429840988295a2859285a9439052425182a095a893a8a2859285a943954354a14381408182a0215093a853a851a850a8a94384a1a38193814381a0818031 box17503_7_gram1286_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x8421218082404230842082a932a993a8a298429840988295a2859285a9439052425182a095a893a8a2859285a943954354a14381408182a0215093a853a851a8 box17503_7_gram1286_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x8421218082404230842082a932a993a8a298429840988295a2859285a9439052425182a095a893a8a2859285a9439543 box17503_7_gram1286_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x8421218082404230842082a932a993a8a298429840988295a2859285a9439052 box17503_7_gram1286_run24_eq (box17503_7_gram1286_run32_eq))))

def box17503_7_gram1286 : Tree 11 := .close 40 0x8421218082404230842082a932a993a8a298429840988295a2859285a9439052425182a095a893a8a2859285a943954354a14381408182a0215093a853a851a850a8a94384a1a38193814381a0818031
private theorem box17503_7_gram1286_checked : box17503_7_gram1286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1285_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1286_run (by decide +kernel)

private def box17503_7_gram1287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1285_right.bind (run row17503Orientation.signs 8 0xa932a291a921a290a2802130a310321082a932a993a890a8a09891a4905292a1a251a9419180213032a88295a2859052908195a88295928591a4a94382a0321095a893a8a985a943954393814381a2519031215093a853a891a851a850a891a484a150a1a981a381a0818031))).map Grid.toRows)
private def box17503_7_gram1287_run0 : Option (Grid 11) := box17503_7_gram1287_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1287_run0_eq : (box17503_7_gram1285_right.bind (run row17503Orientation.signs 8 0xa932a291a921a290a2802130a310321082a932a993a890a8a09891a4905292a1a251a9419180213032a88295a2859052908195a88295928591a4a94382a0321095a893a8a985a943954393814381a2519031215093a853a891a851a850a891a484a150a1a981a381a0818031)) = box17503_7_gram1287_run0 := by decide +kernel

private def box17503_7_gram1287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1287_run0.bind (run row17503Orientation.signs 8 0xa932a291a921a290a2802130a310321082a932a993a890a8a09891a4905292a1a251a9419180213032a88295a2859052908195a88295928591a4a94382a0321095a893a8a985a943954393814381a2519031215093a853a891a851a8))).map Grid.toRows)
private def box17503_7_gram1287_run8 : Option (Grid 11) := box17503_7_gram1287_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1287_run8_eq : (box17503_7_gram1287_run0.bind (run row17503Orientation.signs 8 0xa932a291a921a290a2802130a310321082a932a993a890a8a09891a4905292a1a251a9419180213032a88295a2859052908195a88295928591a4a94382a0321095a893a8a985a943954393814381a2519031215093a853a891a851a8)) = box17503_7_gram1287_run8 := by decide +kernel

private def box17503_7_gram1287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1287_run8.bind (run row17503Orientation.signs 8 0xa932a291a921a290a2802130a310321082a932a993a890a8a09891a4905292a1a251a9419180213032a88295a2859052908195a88295928591a4a94382a0321095a893a8a985a94395439381))).map Grid.toRows)
private def box17503_7_gram1287_run16 : Option (Grid 11) := box17503_7_gram1287_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1287_run16_eq : (box17503_7_gram1287_run8.bind (run row17503Orientation.signs 8 0xa932a291a921a290a2802130a310321082a932a993a890a8a09891a4905292a1a251a9419180213032a88295a2859052908195a88295928591a4a94382a0321095a893a8a985a94395439381)) = box17503_7_gram1287_run16 := by decide +kernel

private def box17503_7_gram1287_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1287_run16.bind (run row17503Orientation.signs 8 0xa932a291a921a290a2802130a310321082a932a993a890a8a09891a4905292a1a251a9419180213032a88295a2859052908195a88295928591a4a943))).map Grid.toRows)
private def box17503_7_gram1287_run24 : Option (Grid 11) := box17503_7_gram1287_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1287_run24_eq : (box17503_7_gram1287_run16.bind (run row17503Orientation.signs 8 0xa932a291a921a290a2802130a310321082a932a993a890a8a09891a4905292a1a251a9419180213032a88295a2859052908195a88295928591a4a943)) = box17503_7_gram1287_run24 := by decide +kernel

private def box17503_7_gram1287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1287_run24.bind (run row17503Orientation.signs 8 0xa932a291a921a290a2802130a310321082a932a993a890a8a09891a4905292a1a251a9419180213032a88295))).map Grid.toRows)
private def box17503_7_gram1287_run32 : Option (Grid 11) := box17503_7_gram1287_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1287_run32_eq : (box17503_7_gram1287_run24.bind (run row17503Orientation.signs 8 0xa932a291a921a290a2802130a310321082a932a993a890a8a09891a4905292a1a251a9419180213032a88295)) = box17503_7_gram1287_run32 := by decide +kernel

private def box17503_7_gram1287_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1287_run32.bind (run row17503Orientation.signs 8 0xa932a291a921a290a2802130a310321082a932a993a890a8a09891a4))).map Grid.toRows)
private def box17503_7_gram1287_run40 : Option (Grid 11) := box17503_7_gram1287_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1287_run40_eq : (box17503_7_gram1287_run32.bind (run row17503Orientation.signs 8 0xa932a291a921a290a2802130a310321082a932a993a890a8a09891a4)) = box17503_7_gram1287_run40 := by decide +kernel

private def box17503_7_gram1287_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1287_run40.bind (run row17503Orientation.signs 6 0xa932a291a921a290a2802130))).map Grid.toRows)
private def box17503_7_gram1287_run48 : Option (Grid 11) := box17503_7_gram1287_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1287_run48_eq : (box17503_7_gram1287_run40.bind (run row17503Orientation.signs 6 0xa932a291a921a290a2802130)) = box17503_7_gram1287_run48 := by decide +kernel

private theorem box17503_7_gram1287_run : box17503_7_gram1285_right.bind (run row17503Orientation.signs 54 0xa932a291a921a290a2802130a310321082a932a993a890a8a09891a4905292a1a251a9419180213032a88295a2859052908195a88295928591a4a94382a0321095a893a8a985a943954393814381a2519031215093a853a891a851a850a891a484a150a1a981a381a0818031) = box17503_7_gram1287_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0xa932a291a921a290a2802130a310321082a932a993a890a8a09891a4905292a1a251a9419180213032a88295a2859052908195a88295928591a4a94382a0321095a893a8a985a943954393814381a2519031215093a853a891a851a850a891a484a150a1a981a381a0818031 box17503_7_gram1287_run0_eq (run_from_eq row17503Orientation.signs 8 38 0xa932a291a921a290a2802130a310321082a932a993a890a8a09891a4905292a1a251a9419180213032a88295a2859052908195a88295928591a4a94382a0321095a893a8a985a943954393814381a2519031215093a853a891a851a8 box17503_7_gram1287_run8_eq (run_from_eq row17503Orientation.signs 8 30 0xa932a291a921a290a2802130a310321082a932a993a890a8a09891a4905292a1a251a9419180213032a88295a2859052908195a88295928591a4a94382a0321095a893a8a985a94395439381 box17503_7_gram1287_run16_eq (run_from_eq row17503Orientation.signs 8 22 0xa932a291a921a290a2802130a310321082a932a993a890a8a09891a4905292a1a251a9419180213032a88295a2859052908195a88295928591a4a943 box17503_7_gram1287_run24_eq (run_from_eq row17503Orientation.signs 8 14 0xa932a291a921a290a2802130a310321082a932a993a890a8a09891a4905292a1a251a9419180213032a88295 box17503_7_gram1287_run32_eq (run_from_eq row17503Orientation.signs 8 6 0xa932a291a921a290a2802130a310321082a932a993a890a8a09891a4 box17503_7_gram1287_run40_eq (box17503_7_gram1287_run48_eq))))))

def box17503_7_gram1287 : Tree 11 := .close 54 0xa932a291a921a290a2802130a310321082a932a993a890a8a09891a4905292a1a251a9419180213032a88295a2859052908195a88295928591a4a94382a0321095a893a8a985a943954393814381a2519031215093a853a891a851a850a891a484a150a1a981a381a0818031
private theorem box17503_7_gram1287_checked : box17503_7_gram1287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1285_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1287_run (by decide +kernel)

def box17503_7_gram1285 : Tree 11 := .split 10 0x84a591a454a1a251a94191a851a891a484a1a981 1 8 (160817496562848) box17503_7_gram1286 box17503_7_gram1287
private theorem box17503_7_gram1285_checked : box17503_7_gram1285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1284_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1285_run box17503_7_gram1285_left_eq box17503_7_gram1285_right_eq box17503_7_gram1286_checked box17503_7_gram1287_checked

private def box17503_7_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1284_right.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_7_gram1288_run0 : Option (Grid 11) := box17503_7_gram1288_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1288_run0_eq : (box17503_7_gram1284_right.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_7_gram1288_run0 := by decide +kernel

private theorem box17503_7_gram1288_run : box17503_7_gram1284_right.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_7_gram1288_run0 :=
  box17503_7_gram1288_run0_eq

private def box17503_7_gram1288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1288_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1288_left : Option (Grid 11) := box17503_7_gram1288_leftRows.map Grid.ofRows
private theorem box17503_7_gram1288_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1288_run0 0 0 1 8 (160817496562848) false = box17503_7_gram1288_left := by decide +kernel

private def box17503_7_gram1288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1288_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1288_right : Option (Grid 11) := box17503_7_gram1288_rightRows.map Grid.ofRows
private theorem box17503_7_gram1288_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1288_run0 0 0 1 8 (160817496562848) true = box17503_7_gram1288_right := by decide +kernel

private def box17503_7_gram1289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1288_left.bind (run row17503Orientation.signs 8 0x4392934242a1438184903240213032a993a890a84298a2859285a9439052425182a095a893a8a2859285a943954354a1a98193814381408182a053a851a850a89184918384a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram1289_run0 : Option (Grid 11) := box17503_7_gram1289_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1289_run0_eq : (box17503_7_gram1288_left.bind (run row17503Orientation.signs 8 0x4392934242a1438184903240213032a993a890a84298a2859285a9439052425182a095a893a8a2859285a943954354a1a98193814381408182a053a851a850a89184918384a1a381a0818031)) = box17503_7_gram1289_run0 := by decide +kernel

private def box17503_7_gram1289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1289_run0.bind (run row17503Orientation.signs 8 0x4392934242a1438184903240213032a993a890a84298a2859285a9439052425182a095a893a8a2859285a943954354a1a98193814381408182a053a8))).map Grid.toRows)
private def box17503_7_gram1289_run8 : Option (Grid 11) := box17503_7_gram1289_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1289_run8_eq : (box17503_7_gram1289_run0.bind (run row17503Orientation.signs 8 0x4392934242a1438184903240213032a993a890a84298a2859285a9439052425182a095a893a8a2859285a943954354a1a98193814381408182a053a8)) = box17503_7_gram1289_run8 := by decide +kernel

private def box17503_7_gram1289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1289_run8.bind (run row17503Orientation.signs 8 0x4392934242a1438184903240213032a993a890a84298a2859285a9439052425182a095a893a8a2859285a943))).map Grid.toRows)
private def box17503_7_gram1289_run16 : Option (Grid 11) := box17503_7_gram1289_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1289_run16_eq : (box17503_7_gram1289_run8.bind (run row17503Orientation.signs 8 0x4392934242a1438184903240213032a993a890a84298a2859285a9439052425182a095a893a8a2859285a943)) = box17503_7_gram1289_run16 := by decide +kernel

private def box17503_7_gram1289_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1289_run16.bind (run row17503Orientation.signs 8 0x4392934242a1438184903240213032a993a890a84298a2859285a943))).map Grid.toRows)
private def box17503_7_gram1289_run24 : Option (Grid 11) := box17503_7_gram1289_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1289_run24_eq : (box17503_7_gram1289_run16.bind (run row17503Orientation.signs 8 0x4392934242a1438184903240213032a993a890a84298a2859285a943)) = box17503_7_gram1289_run24 := by decide +kernel

private def box17503_7_gram1289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1289_run24.bind (run row17503Orientation.signs 6 0x4392934242a1438184903240))).map Grid.toRows)
private def box17503_7_gram1289_run32 : Option (Grid 11) := box17503_7_gram1289_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1289_run32_eq : (box17503_7_gram1289_run24.bind (run row17503Orientation.signs 6 0x4392934242a1438184903240)) = box17503_7_gram1289_run32 := by decide +kernel

private theorem box17503_7_gram1289_run : box17503_7_gram1288_left.bind (run row17503Orientation.signs 38 0x4392934242a1438184903240213032a993a890a84298a2859285a9439052425182a095a893a8a2859285a943954354a1a98193814381408182a053a851a850a89184918384a1a381a0818031) = box17503_7_gram1289_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x4392934242a1438184903240213032a993a890a84298a2859285a9439052425182a095a893a8a2859285a943954354a1a98193814381408182a053a851a850a89184918384a1a381a0818031 box17503_7_gram1289_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x4392934242a1438184903240213032a993a890a84298a2859285a9439052425182a095a893a8a2859285a943954354a1a98193814381408182a053a8 box17503_7_gram1289_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x4392934242a1438184903240213032a993a890a84298a2859285a9439052425182a095a893a8a2859285a943 box17503_7_gram1289_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x4392934242a1438184903240213032a993a890a84298a2859285a943 box17503_7_gram1289_run24_eq (box17503_7_gram1289_run32_eq))))

def box17503_7_gram1289 : Tree 11 := .close 38 0x4392934242a1438184903240213032a993a890a84298a2859285a9439052425182a095a893a8a2859285a943954354a1a98193814381408182a053a851a850a89184918384a1a381a0818031
private theorem box17503_7_gram1289_checked : box17503_7_gram1289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1288_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1289_run (by decide +kernel)

private def box17503_7_gram1290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1288_right.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a28592859052425182a0213032a995a893a8a2988295a2859285a94382a095a893a8a285a943954354a19381438182a053a891a850a891a484a150a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_7_gram1290_run0 : Option (Grid 11) := box17503_7_gram1290_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1290_run0_eq : (box17503_7_gram1288_right.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a28592859052425182a0213032a995a893a8a2988295a2859285a94382a095a893a8a285a943954354a19381438182a053a891a850a891a484a150a140a1a981a381a0818031)) = box17503_7_gram1290_run0 := by decide +kernel

private def box17503_7_gram1290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1290_run0.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a28592859052425182a0213032a995a893a8a2988295a2859285a94382a095a893a8a285a943954354a19381438182a053a891a850a8))).map Grid.toRows)
private def box17503_7_gram1290_run8 : Option (Grid 11) := box17503_7_gram1290_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1290_run8_eq : (box17503_7_gram1290_run0.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a28592859052425182a0213032a995a893a8a2988295a2859285a94382a095a893a8a285a943954354a19381438182a053a891a850a8)) = box17503_7_gram1290_run8 := by decide +kernel

private def box17503_7_gram1290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1290_run8.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a28592859052425182a0213032a995a893a8a2988295a2859285a94382a095a893a8a285a943))).map Grid.toRows)
private def box17503_7_gram1290_run16 : Option (Grid 11) := box17503_7_gram1290_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1290_run16_eq : (box17503_7_gram1290_run8.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a28592859052425182a0213032a995a893a8a2988295a2859285a94382a095a893a8a285a943)) = box17503_7_gram1290_run16 := by decide +kernel

private def box17503_7_gram1290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1290_run16.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a28592859052425182a0213032a995a893a8a2988295))).map Grid.toRows)
private def box17503_7_gram1290_run24 : Option (Grid 11) := box17503_7_gram1290_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1290_run24_eq : (box17503_7_gram1290_run16.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a28592859052425182a0213032a995a893a8a2988295)) = box17503_7_gram1290_run24 := by decide +kernel

private def box17503_7_gram1290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1290_run24.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a28592859052))).map Grid.toRows)
private def box17503_7_gram1290_run32 : Option (Grid 11) := box17503_7_gram1290_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1290_run32_eq : (box17503_7_gram1290_run24.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a28592859052)) = box17503_7_gram1290_run32 := by decide +kernel

private def box17503_7_gram1290_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1290_run32.bind (run row17503Orientation.signs 1 0x8420))).map Grid.toRows)
private def box17503_7_gram1290_run40 : Option (Grid 11) := box17503_7_gram1290_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1290_run40_eq : (box17503_7_gram1290_run32.bind (run row17503Orientation.signs 1 0x8420)) = box17503_7_gram1290_run40 := by decide +kernel

private theorem box17503_7_gram1290_run : box17503_7_gram1288_right.bind (run row17503Orientation.signs 41 0x8420841082a9429840988295a28592859052425182a0213032a995a893a8a2988295a2859285a94382a095a893a8a285a943954354a19381438182a053a891a850a891a484a150a140a1a981a381a0818031) = box17503_7_gram1290_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x8420841082a9429840988295a28592859052425182a0213032a995a893a8a2988295a2859285a94382a095a893a8a285a943954354a19381438182a053a891a850a891a484a150a140a1a981a381a0818031 box17503_7_gram1290_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x8420841082a9429840988295a28592859052425182a0213032a995a893a8a2988295a2859285a94382a095a893a8a285a943954354a19381438182a053a891a850a8 box17503_7_gram1290_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x8420841082a9429840988295a28592859052425182a0213032a995a893a8a2988295a2859285a94382a095a893a8a285a943 box17503_7_gram1290_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x8420841082a9429840988295a28592859052425182a0213032a995a893a8a2988295 box17503_7_gram1290_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x8420841082a9429840988295a28592859052 box17503_7_gram1290_run32_eq (box17503_7_gram1290_run40_eq)))))

def box17503_7_gram1290 : Tree 11 := .close 41 0x8420841082a9429840988295a28592859052425182a0213032a995a893a8a2988295a2859285a94382a095a893a8a285a943954354a19381438182a053a891a850a891a484a150a140a1a981a381a0818031
private theorem box17503_7_gram1290_checked : box17503_7_gram1290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1288_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1290_run (by decide +kernel)

def box17503_7_gram1288 : Tree 11 := .split 2 0xa25151a8 1 8 (160817496562848) box17503_7_gram1289 box17503_7_gram1290
private theorem box17503_7_gram1288_checked : box17503_7_gram1288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1284_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1288_run box17503_7_gram1288_left_eq box17503_7_gram1288_right_eq box17503_7_gram1289_checked box17503_7_gram1290_checked

def box17503_7_gram1284 : Tree 11 := .split 4 0x9031938191a451a4 8 10 (-58271646482077) box17503_7_gram1285 box17503_7_gram1288
private theorem box17503_7_gram1284_checked : box17503_7_gram1284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1283_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1284_run box17503_7_gram1284_left_eq box17503_7_gram1284_right_eq box17503_7_gram1285_checked box17503_7_gram1288_checked

private def box17503_7_gram1291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1283_right.bind (run row17503Orientation.signs 8 0x54a1938151a454a151a454a151a851a4a031))).map Grid.toRows)
private def box17503_7_gram1291_run0 : Option (Grid 11) := box17503_7_gram1291_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1291_run0_eq : (box17503_7_gram1283_right.bind (run row17503Orientation.signs 8 0x54a1938151a454a151a454a151a851a4a031)) = box17503_7_gram1291_run0 := by decide +kernel

private def box17503_7_gram1291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1291_run0.bind (run row17503Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box17503_7_gram1291_run8 : Option (Grid 11) := box17503_7_gram1291_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1291_run8_eq : (box17503_7_gram1291_run0.bind (run row17503Orientation.signs 1 0x54a1)) = box17503_7_gram1291_run8 := by decide +kernel

private theorem box17503_7_gram1291_run : box17503_7_gram1283_right.bind (run row17503Orientation.signs 9 0x54a1938151a454a151a454a151a851a4a031) = box17503_7_gram1291_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x54a1938151a454a151a454a151a851a4a031 box17503_7_gram1291_run0_eq (box17503_7_gram1291_run8_eq)

private def box17503_7_gram1291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1291_run8 0 0 8 10 (-58271646482077) false).map Grid.toRows)
private def box17503_7_gram1291_left : Option (Grid 11) := box17503_7_gram1291_leftRows.map Grid.ofRows
private theorem box17503_7_gram1291_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1291_run8 0 0 8 10 (-58271646482077) false = box17503_7_gram1291_left := by decide +kernel

private def box17503_7_gram1291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1291_run8 0 0 8 10 (-58271646482077) true).map Grid.toRows)
private def box17503_7_gram1291_right : Option (Grid 11) := box17503_7_gram1291_rightRows.map Grid.ofRows
private theorem box17503_7_gram1291_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1291_run8 0 0 8 10 (-58271646482077) true = box17503_7_gram1291_right := by decide +kernel

private def box17503_7_gram1292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1291_left.bind (run row17503Orientation.signs 8 0x93a884a551a4954354a14381a251a941903193a891a4a941503153a891a851a891a484a1a981a381))).map Grid.toRows)
private def box17503_7_gram1292_run0 : Option (Grid 11) := box17503_7_gram1292_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1292_run0_eq : (box17503_7_gram1291_left.bind (run row17503Orientation.signs 8 0x93a884a551a4954354a14381a251a941903193a891a4a941503153a891a851a891a484a1a981a381)) = box17503_7_gram1292_run0 := by decide +kernel

private def box17503_7_gram1292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1292_run0.bind (run row17503Orientation.signs 8 0x93a884a551a4954354a14381a251a941903193a891a4a941))).map Grid.toRows)
private def box17503_7_gram1292_run8 : Option (Grid 11) := box17503_7_gram1292_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1292_run8_eq : (box17503_7_gram1292_run0.bind (run row17503Orientation.signs 8 0x93a884a551a4954354a14381a251a941903193a891a4a941)) = box17503_7_gram1292_run8 := by decide +kernel

private def box17503_7_gram1292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1292_run8.bind (run row17503Orientation.signs 4 0x93a884a551a49543))).map Grid.toRows)
private def box17503_7_gram1292_run16 : Option (Grid 11) := box17503_7_gram1292_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1292_run16_eq : (box17503_7_gram1292_run8.bind (run row17503Orientation.signs 4 0x93a884a551a49543)) = box17503_7_gram1292_run16 := by decide +kernel

private theorem box17503_7_gram1292_run : box17503_7_gram1291_left.bind (run row17503Orientation.signs 20 0x93a884a551a4954354a14381a251a941903193a891a4a941503153a891a851a891a484a1a981a381) = box17503_7_gram1292_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x93a884a551a4954354a14381a251a941903193a891a4a941503153a891a851a891a484a1a981a381 box17503_7_gram1292_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x93a884a551a4954354a14381a251a941903193a891a4a941 box17503_7_gram1292_run8_eq (box17503_7_gram1292_run16_eq))

private def box17503_7_gram1292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1292_run16 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1292_left : Option (Grid 11) := box17503_7_gram1292_leftRows.map Grid.ofRows
private theorem box17503_7_gram1292_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1292_run16 0 0 1 8 (160817496562848) false = box17503_7_gram1292_left := by decide +kernel

private def box17503_7_gram1292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1292_run16 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1292_right : Option (Grid 11) := box17503_7_gram1292_rightRows.map Grid.ofRows
private theorem box17503_7_gram1292_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1292_run16 0 0 1 8 (160817496562848) true = box17503_7_gram1292_right := by decide +kernel

private def box17503_7_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1292_left.bind (run row17503Orientation.signs 8 0x90a2a0929052a93292a1a391a2919081a921a2809180213093a832a88295a28591a4a293a9439052908182a0321095a893a8a2859285a943438182a0215095a893a850a8a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_7_gram1293_run0 : Option (Grid 11) := box17503_7_gram1293_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1293_run0_eq : (box17503_7_gram1292_left.bind (run row17503Orientation.signs 8 0x90a2a0929052a93292a1a391a2919081a921a2809180213093a832a88295a28591a4a293a9439052908182a0321095a893a8a2859285a943438182a0215095a893a850a8a94384a1a3814381a0818031)) = box17503_7_gram1293_run0 := by decide +kernel

private def box17503_7_gram1293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1293_run0.bind (run row17503Orientation.signs 8 0x90a2a0929052a93292a1a391a2919081a921a2809180213093a832a88295a28591a4a293a9439052908182a0321095a893a8a2859285a943438182a0215095a8))).map Grid.toRows)
private def box17503_7_gram1293_run8 : Option (Grid 11) := box17503_7_gram1293_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1293_run8_eq : (box17503_7_gram1293_run0.bind (run row17503Orientation.signs 8 0x90a2a0929052a93292a1a391a2919081a921a2809180213093a832a88295a28591a4a293a9439052908182a0321095a893a8a2859285a943438182a0215095a8)) = box17503_7_gram1293_run8 := by decide +kernel

private def box17503_7_gram1293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1293_run8.bind (run row17503Orientation.signs 8 0x90a2a0929052a93292a1a391a2919081a921a2809180213093a832a88295a28591a4a293a9439052908182a0321095a8))).map Grid.toRows)
private def box17503_7_gram1293_run16 : Option (Grid 11) := box17503_7_gram1293_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1293_run16_eq : (box17503_7_gram1293_run8.bind (run row17503Orientation.signs 8 0x90a2a0929052a93292a1a391a2919081a921a2809180213093a832a88295a28591a4a293a9439052908182a0321095a8)) = box17503_7_gram1293_run16 := by decide +kernel

private def box17503_7_gram1293_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1293_run16.bind (run row17503Orientation.signs 8 0x90a2a0929052a93292a1a391a2919081a921a2809180213093a832a88295a285))).map Grid.toRows)
private def box17503_7_gram1293_run24 : Option (Grid 11) := box17503_7_gram1293_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1293_run24_eq : (box17503_7_gram1293_run16.bind (run row17503Orientation.signs 8 0x90a2a0929052a93292a1a391a2919081a921a2809180213093a832a88295a285)) = box17503_7_gram1293_run24 := by decide +kernel

private def box17503_7_gram1293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1293_run24.bind (run row17503Orientation.signs 8 0x90a2a0929052a93292a1a391a2919081))).map Grid.toRows)
private def box17503_7_gram1293_run32 : Option (Grid 11) := box17503_7_gram1293_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1293_run32_eq : (box17503_7_gram1293_run24.bind (run row17503Orientation.signs 8 0x90a2a0929052a93292a1a391a2919081)) = box17503_7_gram1293_run32 := by decide +kernel

private theorem box17503_7_gram1293_run : box17503_7_gram1292_left.bind (run row17503Orientation.signs 40 0x90a2a0929052a93292a1a391a2919081a921a2809180213093a832a88295a28591a4a293a9439052908182a0321095a893a8a2859285a943438182a0215095a893a850a8a94384a1a3814381a0818031) = box17503_7_gram1293_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x90a2a0929052a93292a1a391a2919081a921a2809180213093a832a88295a28591a4a293a9439052908182a0321095a893a8a2859285a943438182a0215095a893a850a8a94384a1a3814381a0818031 box17503_7_gram1293_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x90a2a0929052a93292a1a391a2919081a921a2809180213093a832a88295a28591a4a293a9439052908182a0321095a893a8a2859285a943438182a0215095a8 box17503_7_gram1293_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x90a2a0929052a93292a1a391a2919081a921a2809180213093a832a88295a28591a4a293a9439052908182a0321095a8 box17503_7_gram1293_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x90a2a0929052a93292a1a391a2919081a921a2809180213093a832a88295a285 box17503_7_gram1293_run24_eq (box17503_7_gram1293_run32_eq))))

def box17503_7_gram1293 : Tree 11 := .close 40 0x90a2a0929052a93292a1a391a2919081a921a2809180213093a832a88295a28591a4a293a9439052908182a0321095a893a8a2859285a943438182a0215095a893a850a8a94384a1a3814381a0818031
private theorem box17503_7_gram1293_checked : box17503_7_gram1293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1292_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1293_run (by decide +kernel)

private def box17503_7_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1292_right.bind (run row17503Orientation.signs 8 0xa2919231a921a28091802130321032a8829591a482a3a2939052a251a94191802130321095a893a8329591a451a492a3a943905254a192a143819081a251215095a893a853a891a851a850a891a484a3a94384a1a3814381a08184318031))).map Grid.toRows)
private def box17503_7_gram1294_run0 : Option (Grid 11) := box17503_7_gram1294_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1294_run0_eq : (box17503_7_gram1292_right.bind (run row17503Orientation.signs 8 0xa2919231a921a28091802130321032a8829591a482a3a2939052a251a94191802130321095a893a8329591a451a492a3a943905254a192a143819081a251215095a893a853a891a851a850a891a484a3a94384a1a3814381a08184318031)) = box17503_7_gram1294_run0 := by decide +kernel

private def box17503_7_gram1294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1294_run0.bind (run row17503Orientation.signs 8 0xa2919231a921a28091802130321032a8829591a482a3a2939052a251a94191802130321095a893a8329591a451a492a3a943905254a192a143819081a251215095a893a853a891a851a850a891a4))).map Grid.toRows)
private def box17503_7_gram1294_run8 : Option (Grid 11) := box17503_7_gram1294_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1294_run8_eq : (box17503_7_gram1294_run0.bind (run row17503Orientation.signs 8 0xa2919231a921a28091802130321032a8829591a482a3a2939052a251a94191802130321095a893a8329591a451a492a3a943905254a192a143819081a251215095a893a853a891a851a850a891a4)) = box17503_7_gram1294_run8 := by decide +kernel

private def box17503_7_gram1294_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1294_run8.bind (run row17503Orientation.signs 8 0xa2919231a921a28091802130321032a8829591a482a3a2939052a251a94191802130321095a893a8329591a451a492a3a943905254a192a143819081a251))).map Grid.toRows)
private def box17503_7_gram1294_run16 : Option (Grid 11) := box17503_7_gram1294_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1294_run16_eq : (box17503_7_gram1294_run8.bind (run row17503Orientation.signs 8 0xa2919231a921a28091802130321032a8829591a482a3a2939052a251a94191802130321095a893a8329591a451a492a3a943905254a192a143819081a251)) = box17503_7_gram1294_run16 := by decide +kernel

private def box17503_7_gram1294_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1294_run16.bind (run row17503Orientation.signs 8 0xa2919231a921a28091802130321032a8829591a482a3a2939052a251a94191802130321095a893a8329591a451a4))).map Grid.toRows)
private def box17503_7_gram1294_run24 : Option (Grid 11) := box17503_7_gram1294_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1294_run24_eq : (box17503_7_gram1294_run16.bind (run row17503Orientation.signs 8 0xa2919231a921a28091802130321032a8829591a482a3a2939052a251a94191802130321095a893a8329591a451a4)) = box17503_7_gram1294_run24 := by decide +kernel

private def box17503_7_gram1294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1294_run24.bind (run row17503Orientation.signs 8 0xa2919231a921a28091802130321032a8829591a482a3a2939052a251a941))).map Grid.toRows)
private def box17503_7_gram1294_run32 : Option (Grid 11) := box17503_7_gram1294_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1294_run32_eq : (box17503_7_gram1294_run24.bind (run row17503Orientation.signs 8 0xa2919231a921a28091802130321032a8829591a482a3a2939052a251a941)) = box17503_7_gram1294_run32 := by decide +kernel

private def box17503_7_gram1294_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1294_run32.bind (run row17503Orientation.signs 7 0xa2919231a921a280918021303210))).map Grid.toRows)
private def box17503_7_gram1294_run40 : Option (Grid 11) := box17503_7_gram1294_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1294_run40_eq : (box17503_7_gram1294_run32.bind (run row17503Orientation.signs 7 0xa2919231a921a280918021303210)) = box17503_7_gram1294_run40 := by decide +kernel

private theorem box17503_7_gram1294_run : box17503_7_gram1292_right.bind (run row17503Orientation.signs 47 0xa2919231a921a28091802130321032a8829591a482a3a2939052a251a94191802130321095a893a8329591a451a492a3a943905254a192a143819081a251215095a893a853a891a851a850a891a484a3a94384a1a3814381a08184318031) = box17503_7_gram1294_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa2919231a921a28091802130321032a8829591a482a3a2939052a251a94191802130321095a893a8329591a451a492a3a943905254a192a143819081a251215095a893a853a891a851a850a891a484a3a94384a1a3814381a08184318031 box17503_7_gram1294_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa2919231a921a28091802130321032a8829591a482a3a2939052a251a94191802130321095a893a8329591a451a492a3a943905254a192a143819081a251215095a893a853a891a851a850a891a4 box17503_7_gram1294_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa2919231a921a28091802130321032a8829591a482a3a2939052a251a94191802130321095a893a8329591a451a492a3a943905254a192a143819081a251 box17503_7_gram1294_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa2919231a921a28091802130321032a8829591a482a3a2939052a251a94191802130321095a893a8329591a451a4 box17503_7_gram1294_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa2919231a921a28091802130321032a8829591a482a3a2939052a251a941 box17503_7_gram1294_run32_eq (box17503_7_gram1294_run40_eq)))))

def box17503_7_gram1294 : Tree 11 := .close 47 0xa2919231a921a28091802130321032a8829591a482a3a2939052a251a94191802130321095a893a8329591a451a492a3a943905254a192a143819081a251215095a893a853a891a851a850a891a484a3a94384a1a3814381a08184318031
private theorem box17503_7_gram1294_checked : box17503_7_gram1294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1292_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1294_run (by decide +kernel)

def box17503_7_gram1292 : Tree 11 := .split 20 0x93a884a551a4954354a14381a251a941903193a891a4a941503153a891a851a891a484a1a981a381 1 8 (160817496562848) box17503_7_gram1293 box17503_7_gram1294
private theorem box17503_7_gram1292_checked : box17503_7_gram1292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1291_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1292_run box17503_7_gram1292_left_eq box17503_7_gram1292_right_eq box17503_7_gram1293_checked box17503_7_gram1294_checked

private def box17503_7_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1291_right.bind (run row17503Orientation.signs 8 0x91a4a251a941903191a451a484a154a191a851a884a5))).map Grid.toRows)
private def box17503_7_gram1295_run0 : Option (Grid 11) := box17503_7_gram1295_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1295_run0_eq : (box17503_7_gram1291_right.bind (run row17503Orientation.signs 8 0x91a4a251a941903191a451a484a154a191a851a884a5)) = box17503_7_gram1295_run0 := by decide +kernel

private def box17503_7_gram1295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1295_run0.bind (run row17503Orientation.signs 3 0x91a4a251a941))).map Grid.toRows)
private def box17503_7_gram1295_run8 : Option (Grid 11) := box17503_7_gram1295_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1295_run8_eq : (box17503_7_gram1295_run0.bind (run row17503Orientation.signs 3 0x91a4a251a941)) = box17503_7_gram1295_run8 := by decide +kernel

private theorem box17503_7_gram1295_run : box17503_7_gram1291_right.bind (run row17503Orientation.signs 11 0x91a4a251a941903191a451a484a154a191a851a884a5) = box17503_7_gram1295_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x91a4a251a941903191a451a484a154a191a851a884a5 box17503_7_gram1295_run0_eq (box17503_7_gram1295_run8_eq)

private def box17503_7_gram1295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1295_run8 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1295_left : Option (Grid 11) := box17503_7_gram1295_leftRows.map Grid.ofRows
private theorem box17503_7_gram1295_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1295_run8 0 0 1 8 (160817496562848) false = box17503_7_gram1295_left := by decide +kernel

private def box17503_7_gram1295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1295_run8 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1295_right : Option (Grid 11) := box17503_7_gram1295_rightRows.map Grid.ofRows
private theorem box17503_7_gram1295_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1295_run8 0 0 1 8 (160817496562848) true = box17503_7_gram1295_right := by decide +kernel

private def box17503_7_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1295_left.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a2859285a9439052425182a095a893a8a2859285a943954354a14381408182a0215093a853a851a850a8a94384a150a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1296_run0 : Option (Grid 11) := box17503_7_gram1296_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1296_run0_eq : (box17503_7_gram1295_left.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a2859285a9439052425182a095a893a8a2859285a943954354a14381408182a0215093a853a851a850a8a94384a150a1a38193814381a0818031)) = box17503_7_gram1296_run0 := by decide +kernel

private def box17503_7_gram1296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1296_run0.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a2859285a9439052425182a095a893a8a2859285a943954354a14381408182a0215093a853a851a850a8))).map Grid.toRows)
private def box17503_7_gram1296_run8 : Option (Grid 11) := box17503_7_gram1296_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1296_run8_eq : (box17503_7_gram1296_run0.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a2859285a9439052425182a095a893a8a2859285a943954354a14381408182a0215093a853a851a850a8)) = box17503_7_gram1296_run8 := by decide +kernel

private def box17503_7_gram1296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1296_run8.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a2859285a9439052425182a095a893a8a2859285a943954354a1))).map Grid.toRows)
private def box17503_7_gram1296_run16 : Option (Grid 11) := box17503_7_gram1296_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1296_run16_eq : (box17503_7_gram1296_run8.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a2859285a9439052425182a095a893a8a2859285a943954354a1)) = box17503_7_gram1296_run16 := by decide +kernel

private def box17503_7_gram1296_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1296_run16.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a2859285a94390524251))).map Grid.toRows)
private def box17503_7_gram1296_run24 : Option (Grid 11) := box17503_7_gram1296_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1296_run24_eq : (box17503_7_gram1296_run16.bind (run row17503Orientation.signs 8 0x8420841082a9429840988295a2859285a94390524251)) = box17503_7_gram1296_run24 := by decide +kernel

private def box17503_7_gram1296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1296_run24.bind (run row17503Orientation.signs 3 0x8420841082a9))).map Grid.toRows)
private def box17503_7_gram1296_run32 : Option (Grid 11) := box17503_7_gram1296_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1296_run32_eq : (box17503_7_gram1296_run24.bind (run row17503Orientation.signs 3 0x8420841082a9)) = box17503_7_gram1296_run32 := by decide +kernel

private theorem box17503_7_gram1296_run : box17503_7_gram1295_left.bind (run row17503Orientation.signs 35 0x8420841082a9429840988295a2859285a9439052425182a095a893a8a2859285a943954354a14381408182a0215093a853a851a850a8a94384a150a1a38193814381a0818031) = box17503_7_gram1296_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x8420841082a9429840988295a2859285a9439052425182a095a893a8a2859285a943954354a14381408182a0215093a853a851a850a8a94384a150a1a38193814381a0818031 box17503_7_gram1296_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x8420841082a9429840988295a2859285a9439052425182a095a893a8a2859285a943954354a14381408182a0215093a853a851a850a8 box17503_7_gram1296_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x8420841082a9429840988295a2859285a9439052425182a095a893a8a2859285a943954354a1 box17503_7_gram1296_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x8420841082a9429840988295a2859285a94390524251 box17503_7_gram1296_run24_eq (box17503_7_gram1296_run32_eq))))

def box17503_7_gram1296 : Tree 11 := .close 35 0x8420841082a9429840988295a2859285a9439052425182a095a893a8a2859285a943954354a14381408182a0215093a853a851a850a8a94384a150a1a38193814381a0818031
private theorem box17503_7_gram1296_checked : box17503_7_gram1296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1295_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1296_run (by decide +kernel)

private def box17503_7_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1295_right.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381a25184904280918042309130213093a832a8429682a5829592a3a293a9439052a251425190312150321064a995a893a891a451a492a3a943954354a14381a251215093a853a851a850a8a94384a150a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1297_run0 : Option (Grid 11) := box17503_7_gram1297_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1297_run0_eq : (box17503_7_gram1295_right.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381a25184904280918042309130213093a832a8429682a5829592a3a293a9439052a251425190312150321064a995a893a891a451a492a3a943954354a14381a251215093a853a851a850a8a94384a150a140a1a38193814381a0818031)) = box17503_7_gram1297_run0 := by decide +kernel

private def box17503_7_gram1297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1297_run0.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381a25184904280918042309130213093a832a8429682a5829592a3a293a9439052a251425190312150321064a995a893a891a451a492a3a943954354a14381a251215093a853a851a850a8a943))).map Grid.toRows)
private def box17503_7_gram1297_run8 : Option (Grid 11) := box17503_7_gram1297_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1297_run8_eq : (box17503_7_gram1297_run0.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381a25184904280918042309130213093a832a8429682a5829592a3a293a9439052a251425190312150321064a995a893a891a451a492a3a943954354a14381a251215093a853a851a850a8a943)) = box17503_7_gram1297_run8 := by decide +kernel

private def box17503_7_gram1297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1297_run8.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381a25184904280918042309130213093a832a8429682a5829592a3a293a9439052a251425190312150321064a995a893a891a451a492a3a943954354a1))).map Grid.toRows)
private def box17503_7_gram1297_run16 : Option (Grid 11) := box17503_7_gram1297_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1297_run16_eq : (box17503_7_gram1297_run8.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381a25184904280918042309130213093a832a8429682a5829592a3a293a9439052a251425190312150321064a995a893a891a451a492a3a943954354a1)) = box17503_7_gram1297_run16 := by decide +kernel

private def box17503_7_gram1297_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1297_run16.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381a25184904280918042309130213093a832a8429682a5829592a3a293a9439052a251425190312150321064a9))).map Grid.toRows)
private def box17503_7_gram1297_run24 : Option (Grid 11) := box17503_7_gram1297_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1297_run24_eq : (box17503_7_gram1297_run16.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381a25184904280918042309130213093a832a8429682a5829592a3a293a9439052a251425190312150321064a9)) = box17503_7_gram1297_run24 := by decide +kernel

private def box17503_7_gram1297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1297_run24.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381a25184904280918042309130213093a832a8429682a5829592a3a293))).map Grid.toRows)
private def box17503_7_gram1297_run32 : Option (Grid 11) := box17503_7_gram1297_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1297_run32_eq : (box17503_7_gram1297_run24.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381a25184904280918042309130213093a832a8429682a5829592a3a293)) = box17503_7_gram1297_run32 := by decide +kernel

private def box17503_7_gram1297_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1297_run32.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381a25184904280918042309130))).map Grid.toRows)
private def box17503_7_gram1297_run40 : Option (Grid 11) := box17503_7_gram1297_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1297_run40_eq : (box17503_7_gram1297_run32.bind (run row17503Orientation.signs 8 0x21a4a2934293a94392a14381a25184904280918042309130)) = box17503_7_gram1297_run40 := by decide +kernel

private def box17503_7_gram1297_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1297_run40.bind (run row17503Orientation.signs 4 0x21a4a2934293a943))).map Grid.toRows)
private def box17503_7_gram1297_run48 : Option (Grid 11) := box17503_7_gram1297_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1297_run48_eq : (box17503_7_gram1297_run40.bind (run row17503Orientation.signs 4 0x21a4a2934293a943)) = box17503_7_gram1297_run48 := by decide +kernel

private theorem box17503_7_gram1297_run : box17503_7_gram1295_right.bind (run row17503Orientation.signs 52 0x21a4a2934293a94392a14381a25184904280918042309130213093a832a8429682a5829592a3a293a9439052a251425190312150321064a995a893a891a451a492a3a943954354a14381a251215093a853a851a850a8a94384a150a140a1a38193814381a0818031) = box17503_7_gram1297_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x21a4a2934293a94392a14381a25184904280918042309130213093a832a8429682a5829592a3a293a9439052a251425190312150321064a995a893a891a451a492a3a943954354a14381a251215093a853a851a850a8a94384a150a140a1a38193814381a0818031 box17503_7_gram1297_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x21a4a2934293a94392a14381a25184904280918042309130213093a832a8429682a5829592a3a293a9439052a251425190312150321064a995a893a891a451a492a3a943954354a14381a251215093a853a851a850a8a943 box17503_7_gram1297_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x21a4a2934293a94392a14381a25184904280918042309130213093a832a8429682a5829592a3a293a9439052a251425190312150321064a995a893a891a451a492a3a943954354a1 box17503_7_gram1297_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x21a4a2934293a94392a14381a25184904280918042309130213093a832a8429682a5829592a3a293a9439052a251425190312150321064a9 box17503_7_gram1297_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x21a4a2934293a94392a14381a25184904280918042309130213093a832a8429682a5829592a3a293 box17503_7_gram1297_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x21a4a2934293a94392a14381a25184904280918042309130 box17503_7_gram1297_run40_eq (box17503_7_gram1297_run48_eq))))))

def box17503_7_gram1297 : Tree 11 := .close 52 0x21a4a2934293a94392a14381a25184904280918042309130213093a832a8429682a5829592a3a293a9439052a251425190312150321064a995a893a891a451a492a3a943954354a14381a251215093a853a851a850a8a94384a150a140a1a38193814381a0818031
private theorem box17503_7_gram1297_checked : box17503_7_gram1297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1295_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1297_run (by decide +kernel)

def box17503_7_gram1295 : Tree 11 := .split 11 0x91a4a251a941903191a451a484a154a191a851a884a5 1 8 (160817496562848) box17503_7_gram1296 box17503_7_gram1297
private theorem box17503_7_gram1295_checked : box17503_7_gram1295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1291_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1295_run box17503_7_gram1295_left_eq box17503_7_gram1295_right_eq box17503_7_gram1296_checked box17503_7_gram1297_checked

def box17503_7_gram1291 : Tree 11 := .split 9 0x54a1938151a454a151a454a151a851a4a031 8 10 (-58271646482077) box17503_7_gram1292 box17503_7_gram1295
private theorem box17503_7_gram1291_checked : box17503_7_gram1291.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1283_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1291_run box17503_7_gram1291_left_eq box17503_7_gram1291_right_eq box17503_7_gram1292_checked box17503_7_gram1295_checked

def box17503_7_gram1283 : Tree 11 := .split 0 0x0 1 10 (159642561373885) box17503_7_gram1284 box17503_7_gram1291
private theorem box17503_7_gram1283_checked : box17503_7_gram1283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1282_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1283_run box17503_7_gram1283_left_eq box17503_7_gram1283_right_eq box17503_7_gram1284_checked box17503_7_gram1291_checked

private def box17503_7_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1282_right.bind (run row17503Orientation.signs 6 0x51a4938191a851a884318031))).map Grid.toRows)
private def box17503_7_gram1298_run0 : Option (Grid 11) := box17503_7_gram1298_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1298_run0_eq : (box17503_7_gram1282_right.bind (run row17503Orientation.signs 6 0x51a4938191a851a884318031)) = box17503_7_gram1298_run0 := by decide +kernel

private theorem box17503_7_gram1298_run : box17503_7_gram1282_right.bind (run row17503Orientation.signs 6 0x51a4938191a851a884318031) = box17503_7_gram1298_run0 :=
  box17503_7_gram1298_run0_eq

private def box17503_7_gram1298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1298_run0 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram1298_left : Option (Grid 11) := box17503_7_gram1298_leftRows.map Grid.ofRows
private theorem box17503_7_gram1298_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1298_run0 0 0 1 10 (159642561373885) false = box17503_7_gram1298_left := by decide +kernel

private def box17503_7_gram1298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1298_run0 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram1298_right : Option (Grid 11) := box17503_7_gram1298_rightRows.map Grid.ofRows
private theorem box17503_7_gram1298_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1298_run0 0 0 1 10 (159642561373885) true = box17503_7_gram1298_right := by decide +kernel

private def box17503_7_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1298_left.bind (run row17503Orientation.signs 8 0x91a451a454a14381a94151a891a451a484a154a1a371a941))).map Grid.toRows)
private def box17503_7_gram1299_run0 : Option (Grid 11) := box17503_7_gram1299_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1299_run0_eq : (box17503_7_gram1298_left.bind (run row17503Orientation.signs 8 0x91a451a454a14381a94151a891a451a484a154a1a371a941)) = box17503_7_gram1299_run0 := by decide +kernel

private def box17503_7_gram1299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1299_run0.bind (run row17503Orientation.signs 4 0x91a451a454a14381))).map Grid.toRows)
private def box17503_7_gram1299_run8 : Option (Grid 11) := box17503_7_gram1299_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1299_run8_eq : (box17503_7_gram1299_run0.bind (run row17503Orientation.signs 4 0x91a451a454a14381)) = box17503_7_gram1299_run8 := by decide +kernel

private theorem box17503_7_gram1299_run : box17503_7_gram1298_left.bind (run row17503Orientation.signs 12 0x91a451a454a14381a94151a891a451a484a154a1a371a941) = box17503_7_gram1299_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91a451a454a14381a94151a891a451a484a154a1a371a941 box17503_7_gram1299_run0_eq (box17503_7_gram1299_run8_eq)

private def box17503_7_gram1299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1299_run8 0 0 8 10 (-58271646482077) false).map Grid.toRows)
private def box17503_7_gram1299_left : Option (Grid 11) := box17503_7_gram1299_leftRows.map Grid.ofRows
private theorem box17503_7_gram1299_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1299_run8 0 0 8 10 (-58271646482077) false = box17503_7_gram1299_left := by decide +kernel

private def box17503_7_gram1299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1299_run8 0 0 8 10 (-58271646482077) true).map Grid.toRows)
private def box17503_7_gram1299_right : Option (Grid 11) := box17503_7_gram1299_rightRows.map Grid.ofRows
private theorem box17503_7_gram1299_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1299_run8 0 0 8 10 (-58271646482077) true = box17503_7_gram1299_right := by decide +kernel

private def box17503_7_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1299_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a251215050988295905292a1a251215095a85098a28591a451a4905254a192a88295a285a941903195a893a892a882a58295928591a4a251a941215095a891a882a5a98591a451a4954354a1a251a9412150a31093a853a891a851a850a850a1a381a081))).map Grid.toRows)
private def box17503_7_gram1300_run0 : Option (Grid 11) := box17503_7_gram1300_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1300_run0_eq : (box17503_7_gram1299_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a251215050988295905292a1a251215095a85098a28591a451a4905254a192a88295a285a941903195a893a892a882a58295928591a4a251a941215095a891a882a5a98591a451a4954354a1a251a9412150a31093a853a891a851a850a850a1a381a081)) = box17503_7_gram1300_run0 := by decide +kernel

private def box17503_7_gram1300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1300_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a251215050988295905292a1a251215095a85098a28591a451a4905254a192a88295a285a941903195a893a892a882a58295928591a4a251a941215095a891a882a5a98591a451a4954354a1a251a9412150a310))).map Grid.toRows)
private def box17503_7_gram1300_run8 : Option (Grid 11) := box17503_7_gram1300_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1300_run8_eq : (box17503_7_gram1300_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a251215050988295905292a1a251215095a85098a28591a451a4905254a192a88295a285a941903195a893a892a882a58295928591a4a251a941215095a891a882a5a98591a451a4954354a1a251a9412150a310)) = box17503_7_gram1300_run8 := by decide +kernel

private def box17503_7_gram1300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1300_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a251215050988295905292a1a251215095a85098a28591a451a4905254a192a88295a285a941903195a893a892a882a58295928591a4a251a941215095a891a882a5a985))).map Grid.toRows)
private def box17503_7_gram1300_run16 : Option (Grid 11) := box17503_7_gram1300_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1300_run16_eq : (box17503_7_gram1300_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a251215050988295905292a1a251215095a85098a28591a451a4905254a192a88295a285a941903195a893a892a882a58295928591a4a251a941215095a891a882a5a985)) = box17503_7_gram1300_run16 := by decide +kernel

private def box17503_7_gram1300_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1300_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a251215050988295905292a1a251215095a85098a28591a451a4905254a192a88295a285a941903195a893a892a882a582959285))).map Grid.toRows)
private def box17503_7_gram1300_run24 : Option (Grid 11) := box17503_7_gram1300_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1300_run24_eq : (box17503_7_gram1300_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a251215050988295905292a1a251215095a85098a28591a451a4905254a192a88295a285a941903195a893a892a882a582959285)) = box17503_7_gram1300_run24 := by decide +kernel

private def box17503_7_gram1300_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1300_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a251215050988295905292a1a251215095a85098a28591a451a4905254a192a88295a285))).map Grid.toRows)
private def box17503_7_gram1300_run32 : Option (Grid 11) := box17503_7_gram1300_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1300_run32_eq : (box17503_7_gram1300_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a251215050988295905292a1a251215095a85098a28591a451a4905254a192a88295a285)) = box17503_7_gram1300_run32 := by decide +kernel

private def box17503_7_gram1300_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1300_run32.bind (run row17503Orientation.signs 8 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a251215050988295905292a1a251215095a85098))).map Grid.toRows)
private def box17503_7_gram1300_run40 : Option (Grid 11) := box17503_7_gram1300_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1300_run40_eq : (box17503_7_gram1300_run32.bind (run row17503Orientation.signs 8 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a251215050988295905292a1a251215095a85098)) = box17503_7_gram1300_run40 := by decide +kernel

private def box17503_7_gram1300_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1300_run40.bind (run row17503Orientation.signs 8 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a2512150))).map Grid.toRows)
private def box17503_7_gram1300_run48 : Option (Grid 11) := box17503_7_gram1300_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1300_run48_eq : (box17503_7_gram1300_run40.bind (run row17503Orientation.signs 8 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a2512150)) = box17503_7_gram1300_run48 := by decide +kernel

private def box17503_7_gram1300_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1300_run48.bind (run row17503Orientation.signs 8 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5))).map Grid.toRows)
private def box17503_7_gram1300_run56 : Option (Grid 11) := box17503_7_gram1300_run56Rows.map Grid.ofRows
private theorem box17503_7_gram1300_run56_eq : (box17503_7_gram1300_run48.bind (run row17503Orientation.signs 8 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5)) = box17503_7_gram1300_run56 := by decide +kernel

private def box17503_7_gram1300_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1300_run56.bind (run row17503Orientation.signs 8 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130))).map Grid.toRows)
private def box17503_7_gram1300_run64 : Option (Grid 11) := box17503_7_gram1300_run64Rows.map Grid.ofRows
private theorem box17503_7_gram1300_run64_eq : (box17503_7_gram1300_run56.bind (run row17503Orientation.signs 8 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130)) = box17503_7_gram1300_run64 := by decide +kernel

private def box17503_7_gram1300_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1300_run64.bind (run row17503Orientation.signs 8 0x312032a921a993a8a251a941a3219130))).map Grid.toRows)
private def box17503_7_gram1300_run72 : Option (Grid 11) := box17503_7_gram1300_run72Rows.map Grid.ofRows
private theorem box17503_7_gram1300_run72_eq : (box17503_7_gram1300_run64.bind (run row17503Orientation.signs 8 0x312032a921a993a8a251a941a3219130)) = box17503_7_gram1300_run72 := by decide +kernel

private theorem box17503_7_gram1300_run : box17503_7_gram1299_left.bind (run row17503Orientation.signs 80 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a251215050988295905292a1a251215095a85098a28591a451a4905254a192a88295a285a941903195a893a892a882a58295928591a4a251a941215095a891a882a5a98591a451a4954354a1a251a9412150a31093a853a891a851a850a850a1a381a081) = box17503_7_gram1300_run72 :=
  run_from_eq row17503Orientation.signs 8 72 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a251215050988295905292a1a251215095a85098a28591a451a4905254a192a88295a285a941903195a893a892a882a58295928591a4a251a941215095a891a882a5a98591a451a4954354a1a251a9412150a31093a853a891a851a850a850a1a381a081 box17503_7_gram1300_run0_eq (run_from_eq row17503Orientation.signs 8 64 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a251215050988295905292a1a251215095a85098a28591a451a4905254a192a88295a285a941903195a893a892a882a58295928591a4a251a941215095a891a882a5a98591a451a4954354a1a251a9412150a310 box17503_7_gram1300_run8_eq (run_from_eq row17503Orientation.signs 8 56 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a251215050988295905292a1a251215095a85098a28591a451a4905254a192a88295a285a941903195a893a892a882a58295928591a4a251a941215095a891a882a5a985 box17503_7_gram1300_run16_eq (run_from_eq row17503Orientation.signs 8 48 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a251215050988295905292a1a251215095a85098a28591a451a4905254a192a88295a285a941903195a893a892a882a582959285 box17503_7_gram1300_run24_eq (run_from_eq row17503Orientation.signs 8 40 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a251215050988295905292a1a251215095a85098a28591a451a4905254a192a88295a285 box17503_7_gram1300_run32_eq (run_from_eq row17503Orientation.signs 8 32 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a251215050988295905292a1a251215095a85098 box17503_7_gram1300_run40_eq (run_from_eq row17503Orientation.signs 8 24 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a2512150 box17503_7_gram1300_run48_eq (run_from_eq row17503Orientation.signs 8 16 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5 box17503_7_gram1300_run56_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130 box17503_7_gram1300_run64_eq (box17503_7_gram1300_run72_eq)))))))))

def box17503_7_gram1300 : Tree 11 := .close 80 0x312032a921a993a8a251a941a32191302130321032a882a5905292a1a2512130321032a882a5a2512130321032a882a5a2512130321032a882a5a285a251215050988295905292a1a251215095a85098a28591a451a4905254a192a88295a285a941903195a893a892a882a58295928591a4a251a941215095a891a882a5a98591a451a4954354a1a251a9412150a31093a853a891a851a850a850a1a381a081
private theorem box17503_7_gram1300_checked : box17503_7_gram1300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1299_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1300_run (by decide +kernel)

private def box17503_7_gram1301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1299_right.bind (run row17503Orientation.signs 8 0x93a884a551a4954354a1a94193a853a891a851a8))).map Grid.toRows)
private def box17503_7_gram1301_run0 : Option (Grid 11) := box17503_7_gram1301_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1301_run0_eq : (box17503_7_gram1299_right.bind (run row17503Orientation.signs 8 0x93a884a551a4954354a1a94193a853a891a851a8)) = box17503_7_gram1301_run0 := by decide +kernel

private def box17503_7_gram1301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1301_run0.bind (run row17503Orientation.signs 2 0x93a884a5))).map Grid.toRows)
private def box17503_7_gram1301_run8 : Option (Grid 11) := box17503_7_gram1301_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1301_run8_eq : (box17503_7_gram1301_run0.bind (run row17503Orientation.signs 2 0x93a884a5)) = box17503_7_gram1301_run8 := by decide +kernel

private theorem box17503_7_gram1301_run : box17503_7_gram1299_right.bind (run row17503Orientation.signs 10 0x93a884a551a4954354a1a94193a853a891a851a8) = box17503_7_gram1301_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a884a551a4954354a1a94193a853a891a851a8 box17503_7_gram1301_run0_eq (box17503_7_gram1301_run8_eq)

private def box17503_7_gram1301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1301_run8 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram1301_left : Option (Grid 11) := box17503_7_gram1301_leftRows.map Grid.ofRows
private theorem box17503_7_gram1301_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1301_run8 0 0 1 8 (185376935159826) false = box17503_7_gram1301_left := by decide +kernel

private def box17503_7_gram1301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1301_run8 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram1301_right : Option (Grid 11) := box17503_7_gram1301_rightRows.map Grid.ofRows
private theorem box17503_7_gram1301_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1301_run8 0 0 1 8 (185376935159826) true = box17503_7_gram1301_right := by decide +kernel

private def box17503_7_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1301_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a251a941918091302130321032a88295a28591a49052a25190312130321095a892a832a882959285a94395a893a882a5a9434381a251215093a851a850a8a94384a150a1a3814381a0818031))).map Grid.toRows)
private def box17503_7_gram1302_run0 : Option (Grid 11) := box17503_7_gram1302_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1302_run0_eq : (box17503_7_gram1301_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a251a941918091302130321032a88295a28591a49052a25190312130321095a892a832a882959285a94395a893a882a5a9434381a251215093a851a850a8a94384a150a1a3814381a0818031)) = box17503_7_gram1302_run0 := by decide +kernel

private def box17503_7_gram1302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1302_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a251a941918091302130321032a88295a28591a49052a25190312130321095a892a832a882959285a94395a893a882a5a9434381a251215093a851a8))).map Grid.toRows)
private def box17503_7_gram1302_run8 : Option (Grid 11) := box17503_7_gram1302_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1302_run8_eq : (box17503_7_gram1302_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a251a941918091302130321032a88295a28591a49052a25190312130321095a892a832a882959285a94395a893a882a5a9434381a251215093a851a8)) = box17503_7_gram1302_run8 := by decide +kernel

private def box17503_7_gram1302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1302_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a251a941918091302130321032a88295a28591a49052a25190312130321095a892a832a882959285a94395a8))).map Grid.toRows)
private def box17503_7_gram1302_run16 : Option (Grid 11) := box17503_7_gram1302_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1302_run16_eq : (box17503_7_gram1302_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a251a941918091302130321032a88295a28591a49052a25190312130321095a892a832a882959285a94395a8)) = box17503_7_gram1302_run16 := by decide +kernel

private def box17503_7_gram1302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1302_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a251a941918091302130321032a88295a28591a49052a25190312130))).map Grid.toRows)
private def box17503_7_gram1302_run24 : Option (Grid 11) := box17503_7_gram1302_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1302_run24_eq : (box17503_7_gram1302_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a251a941918091302130321032a88295a28591a49052a25190312130)) = box17503_7_gram1302_run24 := by decide +kernel

private def box17503_7_gram1302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1302_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a251a9419180913021303210))).map Grid.toRows)
private def box17503_7_gram1302_run32 : Option (Grid 11) := box17503_7_gram1302_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1302_run32_eq : (box17503_7_gram1302_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a5a251a9419180913021303210)) = box17503_7_gram1302_run32 := by decide +kernel

private def box17503_7_gram1302_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1302_run32.bind (run row17503Orientation.signs 4 0x321032a921a993a8))).map Grid.toRows)
private def box17503_7_gram1302_run40 : Option (Grid 11) := box17503_7_gram1302_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1302_run40_eq : (box17503_7_gram1302_run32.bind (run row17503Orientation.signs 4 0x321032a921a993a8)) = box17503_7_gram1302_run40 := by decide +kernel

private theorem box17503_7_gram1302_run : box17503_7_gram1301_left.bind (run row17503Orientation.signs 44 0x321032a921a993a8a29882a5a251a941918091302130321032a88295a28591a49052a25190312130321095a892a832a882959285a94395a893a882a5a9434381a251215093a851a850a8a94384a150a1a3814381a0818031) = box17503_7_gram1302_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x321032a921a993a8a29882a5a251a941918091302130321032a88295a28591a49052a25190312130321095a892a832a882959285a94395a893a882a5a9434381a251215093a851a850a8a94384a150a1a3814381a0818031 box17503_7_gram1302_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x321032a921a993a8a29882a5a251a941918091302130321032a88295a28591a49052a25190312130321095a892a832a882959285a94395a893a882a5a9434381a251215093a851a8 box17503_7_gram1302_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x321032a921a993a8a29882a5a251a941918091302130321032a88295a28591a49052a25190312130321095a892a832a882959285a94395a8 box17503_7_gram1302_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a921a993a8a29882a5a251a941918091302130321032a88295a28591a49052a25190312130 box17503_7_gram1302_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a993a8a29882a5a251a9419180913021303210 box17503_7_gram1302_run32_eq (box17503_7_gram1302_run40_eq)))))

def box17503_7_gram1302 : Tree 11 := .close 44 0x321032a921a993a8a29882a5a251a941918091302130321032a88295a28591a49052a25190312130321095a892a832a882959285a94395a893a882a5a9434381a251215093a851a850a8a94384a150a1a3814381a0818031
private theorem box17503_7_gram1302_checked : box17503_7_gram1302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1301_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1302_run (by decide +kernel)

private def box17503_7_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1301_right.bind (run row17503Orientation.signs 8 0x9320321021a93294a293a943905292a14351a2514251903150212130321095a893a832a882a5829591a492a3a94354a14351a251215095a893a853a891a851a850a8a94350a1a3814381a08184318031))).map Grid.toRows)
private def box17503_7_gram1303_run0 : Option (Grid 11) := box17503_7_gram1303_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1303_run0_eq : (box17503_7_gram1301_right.bind (run row17503Orientation.signs 8 0x9320321021a93294a293a943905292a14351a2514251903150212130321095a893a832a882a5829591a492a3a94354a14351a251215095a893a853a891a851a850a8a94350a1a3814381a08184318031)) = box17503_7_gram1303_run0 := by decide +kernel

private def box17503_7_gram1303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1303_run0.bind (run row17503Orientation.signs 8 0x9320321021a93294a293a943905292a14351a2514251903150212130321095a893a832a882a5829591a492a3a94354a14351a251215095a893a853a891a851a8))).map Grid.toRows)
private def box17503_7_gram1303_run8 : Option (Grid 11) := box17503_7_gram1303_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1303_run8_eq : (box17503_7_gram1303_run0.bind (run row17503Orientation.signs 8 0x9320321021a93294a293a943905292a14351a2514251903150212130321095a893a832a882a5829591a492a3a94354a14351a251215095a893a853a891a851a8)) = box17503_7_gram1303_run8 := by decide +kernel

private def box17503_7_gram1303_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1303_run8.bind (run row17503Orientation.signs 8 0x9320321021a93294a293a943905292a14351a2514251903150212130321095a893a832a882a5829591a492a3a94354a1))).map Grid.toRows)
private def box17503_7_gram1303_run16 : Option (Grid 11) := box17503_7_gram1303_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1303_run16_eq : (box17503_7_gram1303_run8.bind (run row17503Orientation.signs 8 0x9320321021a93294a293a943905292a14351a2514251903150212130321095a893a832a882a5829591a492a3a94354a1)) = box17503_7_gram1303_run16 := by decide +kernel

private def box17503_7_gram1303_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1303_run16.bind (run row17503Orientation.signs 8 0x9320321021a93294a293a943905292a14351a2514251903150212130321095a8))).map Grid.toRows)
private def box17503_7_gram1303_run24 : Option (Grid 11) := box17503_7_gram1303_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1303_run24_eq : (box17503_7_gram1303_run16.bind (run row17503Orientation.signs 8 0x9320321021a93294a293a943905292a14351a2514251903150212130321095a8)) = box17503_7_gram1303_run24 := by decide +kernel

private def box17503_7_gram1303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1303_run24.bind (run row17503Orientation.signs 8 0x9320321021a93294a293a943905292a1))).map Grid.toRows)
private def box17503_7_gram1303_run32 : Option (Grid 11) := box17503_7_gram1303_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1303_run32_eq : (box17503_7_gram1303_run24.bind (run row17503Orientation.signs 8 0x9320321021a93294a293a943905292a1)) = box17503_7_gram1303_run32 := by decide +kernel

private theorem box17503_7_gram1303_run : box17503_7_gram1301_right.bind (run row17503Orientation.signs 40 0x9320321021a93294a293a943905292a14351a2514251903150212130321095a893a832a882a5829591a492a3a94354a14351a251215095a893a853a891a851a850a8a94350a1a3814381a08184318031) = box17503_7_gram1303_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x9320321021a93294a293a943905292a14351a2514251903150212130321095a893a832a882a5829591a492a3a94354a14351a251215095a893a853a891a851a850a8a94350a1a3814381a08184318031 box17503_7_gram1303_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x9320321021a93294a293a943905292a14351a2514251903150212130321095a893a832a882a5829591a492a3a94354a14351a251215095a893a853a891a851a8 box17503_7_gram1303_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x9320321021a93294a293a943905292a14351a2514251903150212130321095a893a832a882a5829591a492a3a94354a1 box17503_7_gram1303_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x9320321021a93294a293a943905292a14351a2514251903150212130321095a8 box17503_7_gram1303_run24_eq (box17503_7_gram1303_run32_eq))))

def box17503_7_gram1303 : Tree 11 := .close 40 0x9320321021a93294a293a943905292a14351a2514251903150212130321095a893a832a882a5829591a492a3a94354a14351a251215095a893a853a891a851a850a8a94350a1a3814381a08184318031
private theorem box17503_7_gram1303_checked : box17503_7_gram1303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1301_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1303_run (by decide +kernel)

def box17503_7_gram1301 : Tree 11 := .split 10 0x93a884a551a4954354a1a94193a853a891a851a8 1 8 (185376935159826) box17503_7_gram1302 box17503_7_gram1303
private theorem box17503_7_gram1301_checked : box17503_7_gram1301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1299_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1301_run box17503_7_gram1301_left_eq box17503_7_gram1301_right_eq box17503_7_gram1302_checked box17503_7_gram1303_checked

def box17503_7_gram1299 : Tree 11 := .split 12 0x91a451a454a14381a94151a891a451a484a154a1a371a941 8 10 (-58271646482077) box17503_7_gram1300 box17503_7_gram1301
private theorem box17503_7_gram1299_checked : box17503_7_gram1299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1298_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1299_run box17503_7_gram1299_left_eq box17503_7_gram1299_right_eq box17503_7_gram1300_checked box17503_7_gram1301_checked

private def box17503_7_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1298_right.bind (run row17503Orientation.signs 8 0x64a9a94191a451a454a1a94191a451a4a94191a4954354a143815081a941a31093a853a891a851a891a451a484a154a1a081a371a941a031))).map Grid.toRows)
private def box17503_7_gram1304_run0 : Option (Grid 11) := box17503_7_gram1304_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1304_run0_eq : (box17503_7_gram1298_right.bind (run row17503Orientation.signs 8 0x64a9a94191a451a454a1a94191a451a4a94191a4954354a143815081a941a31093a853a891a851a891a451a484a154a1a081a371a941a031)) = box17503_7_gram1304_run0 := by decide +kernel

private def box17503_7_gram1304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1304_run0.bind (run row17503Orientation.signs 8 0x64a9a94191a451a454a1a94191a451a4a94191a4954354a143815081a941a31093a853a891a851a8))).map Grid.toRows)
private def box17503_7_gram1304_run8 : Option (Grid 11) := box17503_7_gram1304_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1304_run8_eq : (box17503_7_gram1304_run0.bind (run row17503Orientation.signs 8 0x64a9a94191a451a454a1a94191a451a4a94191a4954354a143815081a941a31093a853a891a851a8)) = box17503_7_gram1304_run8 := by decide +kernel

private def box17503_7_gram1304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1304_run8.bind (run row17503Orientation.signs 8 0x64a9a94191a451a454a1a94191a451a4a94191a4954354a1))).map Grid.toRows)
private def box17503_7_gram1304_run16 : Option (Grid 11) := box17503_7_gram1304_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1304_run16_eq : (box17503_7_gram1304_run8.bind (run row17503Orientation.signs 8 0x64a9a94191a451a454a1a94191a451a4a94191a4954354a1)) = box17503_7_gram1304_run16 := by decide +kernel

private def box17503_7_gram1304_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1304_run16.bind (run row17503Orientation.signs 4 0x64a9a94191a451a4))).map Grid.toRows)
private def box17503_7_gram1304_run24 : Option (Grid 11) := box17503_7_gram1304_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1304_run24_eq : (box17503_7_gram1304_run16.bind (run row17503Orientation.signs 4 0x64a9a94191a451a4)) = box17503_7_gram1304_run24 := by decide +kernel

private theorem box17503_7_gram1304_run : box17503_7_gram1298_right.bind (run row17503Orientation.signs 28 0x64a9a94191a451a454a1a94191a451a4a94191a4954354a143815081a941a31093a853a891a851a891a451a484a154a1a081a371a941a031) = box17503_7_gram1304_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x64a9a94191a451a454a1a94191a451a4a94191a4954354a143815081a941a31093a853a891a851a891a451a484a154a1a081a371a941a031 box17503_7_gram1304_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x64a9a94191a451a454a1a94191a451a4a94191a4954354a143815081a941a31093a853a891a851a8 box17503_7_gram1304_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x64a9a94191a451a454a1a94191a451a4a94191a4954354a1 box17503_7_gram1304_run16_eq (box17503_7_gram1304_run24_eq)))

private def box17503_7_gram1304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1304_run24 0 0 8 10 (-58271646482077) false).map Grid.toRows)
private def box17503_7_gram1304_left : Option (Grid 11) := box17503_7_gram1304_leftRows.map Grid.ofRows
private theorem box17503_7_gram1304_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1304_run24 0 0 8 10 (-58271646482077) false = box17503_7_gram1304_left := by decide +kernel

private def box17503_7_gram1304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1304_run24 0 0 8 10 (-58271646482077) true).map Grid.toRows)
private def box17503_7_gram1304_right : Option (Grid 11) := box17503_7_gram1304_rightRows.map Grid.ofRows
private theorem box17503_7_gram1304_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1304_run24 0 0 8 10 (-58271646482077) true = box17503_7_gram1304_right := by decide +kernel

private def box17503_7_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1304_left.bind (run row17503Orientation.signs 8 0xa291a2512130321032a993a891a4a293a251a9412150a31093a891a851a850a8a081))).map Grid.toRows)
private def box17503_7_gram1305_run0 : Option (Grid 11) := box17503_7_gram1305_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1305_run0_eq : (box17503_7_gram1304_left.bind (run row17503Orientation.signs 8 0xa291a2512130321032a993a891a4a293a251a9412150a31093a891a851a850a8a081)) = box17503_7_gram1305_run0 := by decide +kernel

private def box17503_7_gram1305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1305_run0.bind (run row17503Orientation.signs 8 0xa291a2512130321032a993a891a4a293a251))).map Grid.toRows)
private def box17503_7_gram1305_run8 : Option (Grid 11) := box17503_7_gram1305_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1305_run8_eq : (box17503_7_gram1305_run0.bind (run row17503Orientation.signs 8 0xa291a2512130321032a993a891a4a293a251)) = box17503_7_gram1305_run8 := by decide +kernel

private def box17503_7_gram1305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1305_run8.bind (run row17503Orientation.signs 1 0xa291))).map Grid.toRows)
private def box17503_7_gram1305_run16 : Option (Grid 11) := box17503_7_gram1305_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1305_run16_eq : (box17503_7_gram1305_run8.bind (run row17503Orientation.signs 1 0xa291)) = box17503_7_gram1305_run16 := by decide +kernel

private theorem box17503_7_gram1305_run : box17503_7_gram1304_left.bind (run row17503Orientation.signs 17 0xa291a2512130321032a993a891a4a293a251a9412150a31093a891a851a850a8a081) = box17503_7_gram1305_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa291a2512130321032a993a891a4a293a251a9412150a31093a891a851a850a8a081 box17503_7_gram1305_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa291a2512130321032a993a891a4a293a251 box17503_7_gram1305_run8_eq (box17503_7_gram1305_run16_eq))

def box17503_7_gram1305 : Tree 11 := .close 17 0xa291a2512130321032a993a891a4a293a251a9412150a31093a891a851a850a8a081
private theorem box17503_7_gram1305_checked : box17503_7_gram1305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1304_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1305_run (by decide +kernel)

private def box17503_7_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1304_right.bind (run row17503Orientation.signs 8 0x932132902130932032103294905292a14351a251425190312130321093a832a8429682a5829591a451a492a3a29354a1a251a941215095a893a853a891a851a850a8))).map Grid.toRows)
private def box17503_7_gram1306_run0 : Option (Grid 11) := box17503_7_gram1306_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1306_run0_eq : (box17503_7_gram1304_right.bind (run row17503Orientation.signs 8 0x932132902130932032103294905292a14351a251425190312130321093a832a8429682a5829591a451a492a3a29354a1a251a941215095a893a853a891a851a850a8)) = box17503_7_gram1306_run0 := by decide +kernel

private def box17503_7_gram1306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1306_run0.bind (run row17503Orientation.signs 8 0x932132902130932032103294905292a14351a251425190312130321093a832a8429682a5829591a451a492a3a29354a1a251))).map Grid.toRows)
private def box17503_7_gram1306_run8 : Option (Grid 11) := box17503_7_gram1306_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1306_run8_eq : (box17503_7_gram1306_run0.bind (run row17503Orientation.signs 8 0x932132902130932032103294905292a14351a251425190312130321093a832a8429682a5829591a451a492a3a29354a1a251)) = box17503_7_gram1306_run8 := by decide +kernel

private def box17503_7_gram1306_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1306_run8.bind (run row17503Orientation.signs 8 0x932132902130932032103294905292a14351a251425190312130321093a832a84296))).map Grid.toRows)
private def box17503_7_gram1306_run16 : Option (Grid 11) := box17503_7_gram1306_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1306_run16_eq : (box17503_7_gram1306_run8.bind (run row17503Orientation.signs 8 0x932132902130932032103294905292a14351a251425190312130321093a832a84296)) = box17503_7_gram1306_run16 := by decide +kernel

private def box17503_7_gram1306_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1306_run16.bind (run row17503Orientation.signs 8 0x932132902130932032103294905292a14351))).map Grid.toRows)
private def box17503_7_gram1306_run24 : Option (Grid 11) := box17503_7_gram1306_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1306_run24_eq : (box17503_7_gram1306_run16.bind (run row17503Orientation.signs 8 0x932132902130932032103294905292a14351)) = box17503_7_gram1306_run24 := by decide +kernel

private def box17503_7_gram1306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1306_run24.bind (run row17503Orientation.signs 1 0x9321))).map Grid.toRows)
private def box17503_7_gram1306_run32 : Option (Grid 11) := box17503_7_gram1306_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1306_run32_eq : (box17503_7_gram1306_run24.bind (run row17503Orientation.signs 1 0x9321)) = box17503_7_gram1306_run32 := by decide +kernel

private theorem box17503_7_gram1306_run : box17503_7_gram1304_right.bind (run row17503Orientation.signs 33 0x932132902130932032103294905292a14351a251425190312130321093a832a8429682a5829591a451a492a3a29354a1a251a941215095a893a853a891a851a850a8) = box17503_7_gram1306_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x932132902130932032103294905292a14351a251425190312130321093a832a8429682a5829591a451a492a3a29354a1a251a941215095a893a853a891a851a850a8 box17503_7_gram1306_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x932132902130932032103294905292a14351a251425190312130321093a832a8429682a5829591a451a492a3a29354a1a251 box17503_7_gram1306_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x932132902130932032103294905292a14351a251425190312130321093a832a84296 box17503_7_gram1306_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x932132902130932032103294905292a14351 box17503_7_gram1306_run24_eq (box17503_7_gram1306_run32_eq))))

def box17503_7_gram1306 : Tree 11 := .close 33 0x932132902130932032103294905292a14351a251425190312130321093a832a8429682a5829591a451a492a3a29354a1a251a941215095a893a853a891a851a850a8
private theorem box17503_7_gram1306_checked : box17503_7_gram1306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1304_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1306_run (by decide +kernel)

def box17503_7_gram1304 : Tree 11 := .split 28 0x64a9a94191a451a454a1a94191a451a4a94191a4954354a143815081a941a31093a853a891a851a891a451a484a154a1a081a371a941a031 8 10 (-58271646482077) box17503_7_gram1305 box17503_7_gram1306
private theorem box17503_7_gram1304_checked : box17503_7_gram1304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1298_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1304_run box17503_7_gram1304_left_eq box17503_7_gram1304_right_eq box17503_7_gram1305_checked box17503_7_gram1306_checked

def box17503_7_gram1298 : Tree 11 := .split 6 0x51a4938191a851a884318031 1 10 (159642561373885) box17503_7_gram1299 box17503_7_gram1304
private theorem box17503_7_gram1298_checked : box17503_7_gram1298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1282_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1298_run box17503_7_gram1298_left_eq box17503_7_gram1298_right_eq box17503_7_gram1299_checked box17503_7_gram1304_checked

def box17503_7_gram1282 : Tree 11 := .split 0 0x0 1 8 (173097215861337) box17503_7_gram1283 box17503_7_gram1298
theorem box17503_7_gram1282_checked : box17503_7_gram1282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1264_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1282_run box17503_7_gram1282_left_eq box17503_7_gram1282_right_eq box17503_7_gram1283_checked box17503_7_gram1298_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_1_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram894_right.bind (run row17503Orientation.signs 2 0xa371a041))).map Grid.toRows)
private def box17503_1_gram940_run0 : Option (Grid 11) := box17503_1_gram940_run0Rows.map Grid.ofRows
private theorem box17503_1_gram940_run0_eq : (box17503_1_gram894_right.bind (run row17503Orientation.signs 2 0xa371a041)) = box17503_1_gram940_run0 := by decide +kernel

private theorem box17503_1_gram940_run : box17503_1_gram894_right.bind (run row17503Orientation.signs 2 0xa371a041) = box17503_1_gram940_run0 :=
  box17503_1_gram940_run0_eq

private def box17503_1_gram940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram940_run0 0 0 8 10 (-13651265089218) false).map Grid.toRows)
private def box17503_1_gram940_left : Option (Grid 11) := box17503_1_gram940_leftRows.map Grid.ofRows
private theorem box17503_1_gram940_left_eq : splitChild? row17503Orientation.signs box17503_1_gram940_run0 0 0 8 10 (-13651265089218) false = box17503_1_gram940_left := by decide +kernel

private def box17503_1_gram940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram940_run0 0 0 8 10 (-13651265089218) true).map Grid.toRows)
private def box17503_1_gram940_right : Option (Grid 11) := box17503_1_gram940_rightRows.map Grid.ofRows
private theorem box17503_1_gram940_right_eq : splitChild? row17503Orientation.signs box17503_1_gram940_run0 0 0 8 10 (-13651265089218) true = box17503_1_gram940_right := by decide +kernel

private theorem box17503_1_gram941_run : box17503_1_gram940_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram940_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram940_left

private def box17503_1_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram940_left 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram941_left : Option (Grid 11) := box17503_1_gram941_leftRows.map Grid.ofRows
private theorem box17503_1_gram941_left_eq : splitChild? row17503Orientation.signs box17503_1_gram940_left 0 0 1 8 (170019590148610) false = box17503_1_gram941_left := by decide +kernel

private def box17503_1_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram940_left 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram941_right : Option (Grid 11) := box17503_1_gram941_rightRows.map Grid.ofRows
private theorem box17503_1_gram941_right_eq : splitChild? row17503Orientation.signs box17503_1_gram940_left 0 0 1 8 (170019590148610) true = box17503_1_gram941_right := by decide +kernel

private def box17503_1_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram941_left.bind (run row17503Orientation.signs 8 0x51a4918391a454a19381a94191a451a4918354a19381a94191a451a4918351a88031))).map Grid.toRows)
private def box17503_1_gram942_run0 : Option (Grid 11) := box17503_1_gram942_run0Rows.map Grid.ofRows
private theorem box17503_1_gram942_run0_eq : (box17503_1_gram941_left.bind (run row17503Orientation.signs 8 0x51a4918391a454a19381a94191a451a4918354a19381a94191a451a4918351a88031)) = box17503_1_gram942_run0 := by decide +kernel

private def box17503_1_gram942_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram942_run0.bind (run row17503Orientation.signs 8 0x51a4918391a454a19381a94191a451a49183))).map Grid.toRows)
private def box17503_1_gram942_run8 : Option (Grid 11) := box17503_1_gram942_run8Rows.map Grid.ofRows
private theorem box17503_1_gram942_run8_eq : (box17503_1_gram942_run0.bind (run row17503Orientation.signs 8 0x51a4918391a454a19381a94191a451a49183)) = box17503_1_gram942_run8 := by decide +kernel

private def box17503_1_gram942_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram942_run8.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_1_gram942_run16 : Option (Grid 11) := box17503_1_gram942_run16Rows.map Grid.ofRows
private theorem box17503_1_gram942_run16_eq : (box17503_1_gram942_run8.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_1_gram942_run16 := by decide +kernel

private theorem box17503_1_gram942_run : box17503_1_gram941_left.bind (run row17503Orientation.signs 17 0x51a4918391a454a19381a94191a451a4918354a19381a94191a451a4918351a88031) = box17503_1_gram942_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x51a4918391a454a19381a94191a451a4918354a19381a94191a451a4918351a88031 box17503_1_gram942_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x51a4918391a454a19381a94191a451a49183 box17503_1_gram942_run8_eq (box17503_1_gram942_run16_eq))

private def box17503_1_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram942_run16 0 0 1 10 (182118449849976) false).map Grid.toRows)
private def box17503_1_gram942_left : Option (Grid 11) := box17503_1_gram942_leftRows.map Grid.ofRows
private theorem box17503_1_gram942_left_eq : splitChild? row17503Orientation.signs box17503_1_gram942_run16 0 0 1 10 (182118449849976) false = box17503_1_gram942_left := by decide +kernel

private def box17503_1_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram942_run16 0 0 1 10 (182118449849976) true).map Grid.toRows)
private def box17503_1_gram942_right : Option (Grid 11) := box17503_1_gram942_rightRows.map Grid.ofRows
private theorem box17503_1_gram942_right_eq : splitChild? row17503Orientation.signs box17503_1_gram942_run16 0 0 1 10 (182118449849976) true = box17503_1_gram942_right := by decide +kernel

private def box17503_1_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram942_left.bind (run row17503Orientation.signs 8 0xa943903193a8a94191a451a49183a94193a891a491834381a94193a884a591a454a1a371a941))).map Grid.toRows)
private def box17503_1_gram943_run0 : Option (Grid 11) := box17503_1_gram943_run0Rows.map Grid.ofRows
private theorem box17503_1_gram943_run0_eq : (box17503_1_gram942_left.bind (run row17503Orientation.signs 8 0xa943903193a8a94191a451a49183a94193a891a491834381a94193a884a591a454a1a371a941)) = box17503_1_gram943_run0 := by decide +kernel

private def box17503_1_gram943_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram943_run0.bind (run row17503Orientation.signs 8 0xa943903193a8a94191a451a49183a94193a891a49183))).map Grid.toRows)
private def box17503_1_gram943_run8 : Option (Grid 11) := box17503_1_gram943_run8Rows.map Grid.ofRows
private theorem box17503_1_gram943_run8_eq : (box17503_1_gram943_run0.bind (run row17503Orientation.signs 8 0xa943903193a8a94191a451a49183a94193a891a49183)) = box17503_1_gram943_run8 := by decide +kernel

private def box17503_1_gram943_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram943_run8.bind (run row17503Orientation.signs 3 0xa943903193a8))).map Grid.toRows)
private def box17503_1_gram943_run16 : Option (Grid 11) := box17503_1_gram943_run16Rows.map Grid.ofRows
private theorem box17503_1_gram943_run16_eq : (box17503_1_gram943_run8.bind (run row17503Orientation.signs 3 0xa943903193a8)) = box17503_1_gram943_run16 := by decide +kernel

private theorem box17503_1_gram943_run : box17503_1_gram942_left.bind (run row17503Orientation.signs 19 0xa943903193a8a94191a451a49183a94193a891a491834381a94193a884a591a454a1a371a941) = box17503_1_gram943_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa943903193a8a94191a451a49183a94193a891a491834381a94193a884a591a454a1a371a941 box17503_1_gram943_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa943903193a8a94191a451a49183a94193a891a49183 box17503_1_gram943_run8_eq (box17503_1_gram943_run16_eq))

private def box17503_1_gram943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram943_run16 0 0 8 10 (-26610279301584) false).map Grid.toRows)
private def box17503_1_gram943_left : Option (Grid 11) := box17503_1_gram943_leftRows.map Grid.ofRows
private theorem box17503_1_gram943_left_eq : splitChild? row17503Orientation.signs box17503_1_gram943_run16 0 0 8 10 (-26610279301584) false = box17503_1_gram943_left := by decide +kernel

private def box17503_1_gram943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram943_run16 0 0 8 10 (-26610279301584) true).map Grid.toRows)
private def box17503_1_gram943_right : Option (Grid 11) := box17503_1_gram943_rightRows.map Grid.ofRows
private theorem box17503_1_gram943_right_eq : splitChild? row17503Orientation.signs box17503_1_gram943_run16 0 0 8 10 (-26610279301584) true = box17503_1_gram943_right := by decide +kernel

private def box17503_1_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram943_left.bind (run row17503Orientation.signs 7 0x54a151a454a1a25193a853a851a8))).map Grid.toRows)
private def box17503_1_gram944_run0 : Option (Grid 11) := box17503_1_gram944_run0Rows.map Grid.ofRows
private theorem box17503_1_gram944_run0_eq : (box17503_1_gram943_left.bind (run row17503Orientation.signs 7 0x54a151a454a1a25193a853a851a8)) = box17503_1_gram944_run0 := by decide +kernel

private theorem box17503_1_gram944_run : box17503_1_gram943_left.bind (run row17503Orientation.signs 7 0x54a151a454a1a25193a853a851a8) = box17503_1_gram944_run0 :=
  box17503_1_gram944_run0_eq

private def box17503_1_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram944_run0 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram944_left : Option (Grid 11) := box17503_1_gram944_leftRows.map Grid.ofRows
private theorem box17503_1_gram944_left_eq : splitChild? row17503Orientation.signs box17503_1_gram944_run0 0 0 1 8 (157490653191744) false = box17503_1_gram944_left := by decide +kernel

private def box17503_1_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram944_run0 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram944_right : Option (Grid 11) := box17503_1_gram944_rightRows.map Grid.ofRows
private theorem box17503_1_gram944_right_eq : splitChild? row17503Orientation.signs box17503_1_gram944_run0 0 0 1 8 (157490653191744) true = box17503_1_gram944_right := by decide +kernel

private def box17503_1_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram944_left.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a482a0215095a893a851a850a8a985a9439543504340a1a3814381a0818031))).map Grid.toRows)
private def box17503_1_gram945_run0 : Option (Grid 11) := box17503_1_gram945_run0Rows.map Grid.ofRows
private theorem box17503_1_gram945_run0_eq : (box17503_1_gram944_left.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a482a0215095a893a851a850a8a985a9439543504340a1a3814381a0818031)) = box17503_1_gram945_run0 := by decide +kernel

private def box17503_1_gram945_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram945_run0.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a482a0215095a893a851a850a8a985))).map Grid.toRows)
private def box17503_1_gram945_run8 : Option (Grid 11) := box17503_1_gram945_run8Rows.map Grid.ofRows
private theorem box17503_1_gram945_run8_eq : (box17503_1_gram945_run0.bind (run row17503Orientation.signs 8 0x321032a921988295a285928591a482a0215095a893a851a850a8a985)) = box17503_1_gram945_run8 := by decide +kernel

private def box17503_1_gram945_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram945_run8.bind (run row17503Orientation.signs 6 0x321032a921988295a2859285))).map Grid.toRows)
private def box17503_1_gram945_run16 : Option (Grid 11) := box17503_1_gram945_run16Rows.map Grid.ofRows
private theorem box17503_1_gram945_run16_eq : (box17503_1_gram945_run8.bind (run row17503Orientation.signs 6 0x321032a921988295a2859285)) = box17503_1_gram945_run16 := by decide +kernel

private theorem box17503_1_gram945_run : box17503_1_gram944_left.bind (run row17503Orientation.signs 22 0x321032a921988295a285928591a482a0215095a893a851a850a8a985a9439543504340a1a3814381a0818031) = box17503_1_gram945_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a921988295a285928591a482a0215095a893a851a850a8a985a9439543504340a1a3814381a0818031 box17503_1_gram945_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921988295a285928591a482a0215095a893a851a850a8a985 box17503_1_gram945_run8_eq (box17503_1_gram945_run16_eq))

def box17503_1_gram945 : Tree 11 := .close 22 0x321032a921988295a285928591a482a0215095a893a851a850a8a985a9439543504340a1a3814381a0818031
private theorem box17503_1_gram945_checked : box17503_1_gram945.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram944_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram945_run (by decide +kernel)

private def box17503_1_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram944_right.bind (run row17503Orientation.signs 8 0x931091a49183905292a1a251215095a893a851a890a850a8a98591a49183a9439543a3814381a08150818031))).map Grid.toRows)
private def box17503_1_gram946_run0 : Option (Grid 11) := box17503_1_gram946_run0Rows.map Grid.ofRows
private theorem box17503_1_gram946_run0_eq : (box17503_1_gram944_right.bind (run row17503Orientation.signs 8 0x931091a49183905292a1a251215095a893a851a890a850a8a98591a49183a9439543a3814381a08150818031)) = box17503_1_gram946_run0 := by decide +kernel

private def box17503_1_gram946_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram946_run0.bind (run row17503Orientation.signs 8 0x931091a49183905292a1a251215095a893a851a890a850a8a98591a4))).map Grid.toRows)
private def box17503_1_gram946_run8 : Option (Grid 11) := box17503_1_gram946_run8Rows.map Grid.ofRows
private theorem box17503_1_gram946_run8_eq : (box17503_1_gram946_run0.bind (run row17503Orientation.signs 8 0x931091a49183905292a1a251215095a893a851a890a850a8a98591a4)) = box17503_1_gram946_run8 := by decide +kernel

private def box17503_1_gram946_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram946_run8.bind (run row17503Orientation.signs 6 0x931091a49183905292a1a251))).map Grid.toRows)
private def box17503_1_gram946_run16 : Option (Grid 11) := box17503_1_gram946_run16Rows.map Grid.ofRows
private theorem box17503_1_gram946_run16_eq : (box17503_1_gram946_run8.bind (run row17503Orientation.signs 6 0x931091a49183905292a1a251)) = box17503_1_gram946_run16 := by decide +kernel

private theorem box17503_1_gram946_run : box17503_1_gram944_right.bind (run row17503Orientation.signs 22 0x931091a49183905292a1a251215095a893a851a890a850a8a98591a49183a9439543a3814381a08150818031) = box17503_1_gram946_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x931091a49183905292a1a251215095a893a851a890a850a8a98591a49183a9439543a3814381a08150818031 box17503_1_gram946_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x931091a49183905292a1a251215095a893a851a890a850a8a98591a4 box17503_1_gram946_run8_eq (box17503_1_gram946_run16_eq))

def box17503_1_gram946 : Tree 11 := .close 22 0x931091a49183905292a1a251215095a893a851a890a850a8a98591a49183a9439543a3814381a08150818031
private theorem box17503_1_gram946_checked : box17503_1_gram946.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram944_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram946_run (by decide +kernel)

def box17503_1_gram944 : Tree 11 := .split 7 0x54a151a454a1a25193a853a851a8 1 8 (157490653191744) box17503_1_gram945 box17503_1_gram946
private theorem box17503_1_gram944_checked : box17503_1_gram944.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram943_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram944_run box17503_1_gram944_left_eq box17503_1_gram944_right_eq box17503_1_gram945_checked box17503_1_gram946_checked

private def box17503_1_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram943_right.bind (run row17503Orientation.signs 8 0x54a150a1a28582a0a28582a0a28582a0a25193a851a8a081))).map Grid.toRows)
private def box17503_1_gram947_run0 : Option (Grid 11) := box17503_1_gram947_run0Rows.map Grid.ofRows
private theorem box17503_1_gram947_run0_eq : (box17503_1_gram943_right.bind (run row17503Orientation.signs 8 0x54a150a1a28582a0a28582a0a28582a0a25193a851a8a081)) = box17503_1_gram947_run0 := by decide +kernel

private def box17503_1_gram947_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram947_run0.bind (run row17503Orientation.signs 4 0x54a150a1a28582a0))).map Grid.toRows)
private def box17503_1_gram947_run8 : Option (Grid 11) := box17503_1_gram947_run8Rows.map Grid.ofRows
private theorem box17503_1_gram947_run8_eq : (box17503_1_gram947_run0.bind (run row17503Orientation.signs 4 0x54a150a1a28582a0)) = box17503_1_gram947_run8 := by decide +kernel

private theorem box17503_1_gram947_run : box17503_1_gram943_right.bind (run row17503Orientation.signs 12 0x54a150a1a28582a0a28582a0a28582a0a25193a851a8a081) = box17503_1_gram947_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x54a150a1a28582a0a28582a0a28582a0a25193a851a8a081 box17503_1_gram947_run0_eq (box17503_1_gram947_run8_eq)

private def box17503_1_gram947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram947_run8 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram947_left : Option (Grid 11) := box17503_1_gram947_leftRows.map Grid.ofRows
private theorem box17503_1_gram947_left_eq : splitChild? row17503Orientation.signs box17503_1_gram947_run8 0 0 1 8 (157490653191744) false = box17503_1_gram947_left := by decide +kernel

private def box17503_1_gram947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram947_run8 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram947_right : Option (Grid 11) := box17503_1_gram947_rightRows.map Grid.ofRows
private theorem box17503_1_gram947_right_eq : splitChild? row17503Orientation.signs box17503_1_gram947_run8 0 0 1 8 (157490653191744) true = box17503_1_gram947_right := by decide +kernel

private def box17503_1_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram947_left.bind (run row17503Orientation.signs 8 0x90529231213032a993a891a890a850a8a9439543a3814381a0818031))).map Grid.toRows)
private def box17503_1_gram948_run0 : Option (Grid 11) := box17503_1_gram948_run0Rows.map Grid.ofRows
private theorem box17503_1_gram948_run0_eq : (box17503_1_gram947_left.bind (run row17503Orientation.signs 8 0x90529231213032a993a891a890a850a8a9439543a3814381a0818031)) = box17503_1_gram948_run0 := by decide +kernel

private def box17503_1_gram948_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram948_run0.bind (run row17503Orientation.signs 6 0x90529231213032a993a891a8))).map Grid.toRows)
private def box17503_1_gram948_run8 : Option (Grid 11) := box17503_1_gram948_run8Rows.map Grid.ofRows
private theorem box17503_1_gram948_run8_eq : (box17503_1_gram948_run0.bind (run row17503Orientation.signs 6 0x90529231213032a993a891a8)) = box17503_1_gram948_run8 := by decide +kernel

private theorem box17503_1_gram948_run : box17503_1_gram947_left.bind (run row17503Orientation.signs 14 0x90529231213032a993a891a890a850a8a9439543a3814381a0818031) = box17503_1_gram948_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x90529231213032a993a891a890a850a8a9439543a3814381a0818031 box17503_1_gram948_run0_eq (box17503_1_gram948_run8_eq)

def box17503_1_gram948 : Tree 11 := .close 14 0x90529231213032a993a891a890a850a8a9439543a3814381a0818031
private theorem box17503_1_gram948_checked : box17503_1_gram948.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram947_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram948_run (by decide +kernel)

private def box17503_1_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram947_right.bind (run row17503Orientation.signs 8 0x90529231213032a993a891a890a850a8a9439543a3814381a08150818031))).map Grid.toRows)
private def box17503_1_gram949_run0 : Option (Grid 11) := box17503_1_gram949_run0Rows.map Grid.ofRows
private theorem box17503_1_gram949_run0_eq : (box17503_1_gram947_right.bind (run row17503Orientation.signs 8 0x90529231213032a993a891a890a850a8a9439543a3814381a08150818031)) = box17503_1_gram949_run0 := by decide +kernel

private def box17503_1_gram949_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram949_run0.bind (run row17503Orientation.signs 7 0x90529231213032a993a891a890a8))).map Grid.toRows)
private def box17503_1_gram949_run8 : Option (Grid 11) := box17503_1_gram949_run8Rows.map Grid.ofRows
private theorem box17503_1_gram949_run8_eq : (box17503_1_gram949_run0.bind (run row17503Orientation.signs 7 0x90529231213032a993a891a890a8)) = box17503_1_gram949_run8 := by decide +kernel

private theorem box17503_1_gram949_run : box17503_1_gram947_right.bind (run row17503Orientation.signs 15 0x90529231213032a993a891a890a850a8a9439543a3814381a08150818031) = box17503_1_gram949_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90529231213032a993a891a890a850a8a9439543a3814381a08150818031 box17503_1_gram949_run0_eq (box17503_1_gram949_run8_eq)

def box17503_1_gram949 : Tree 11 := .close 15 0x90529231213032a993a891a890a850a8a9439543a3814381a08150818031
private theorem box17503_1_gram949_checked : box17503_1_gram949.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram947_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram949_run (by decide +kernel)

def box17503_1_gram947 : Tree 11 := .split 12 0x54a150a1a28582a0a28582a0a28582a0a25193a851a8a081 1 8 (157490653191744) box17503_1_gram948 box17503_1_gram949
private theorem box17503_1_gram947_checked : box17503_1_gram947.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram943_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram947_run box17503_1_gram947_left_eq box17503_1_gram947_right_eq box17503_1_gram948_checked box17503_1_gram949_checked

def box17503_1_gram943 : Tree 11 := .split 19 0xa943903193a8a94191a451a49183a94193a891a491834381a94193a884a591a454a1a371a941 8 10 (-26610279301584) box17503_1_gram944 box17503_1_gram947
private theorem box17503_1_gram943_checked : box17503_1_gram943.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram942_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram943_run box17503_1_gram943_left_eq box17503_1_gram943_right_eq box17503_1_gram944_checked box17503_1_gram947_checked

private def box17503_1_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram942_right.bind (run row17503Orientation.signs 8 0x51a454a151a4a94354a1a34193a851a4a94354a1438193a851a884a551a454a140a1a941a341a041))).map Grid.toRows)
private def box17503_1_gram950_run0 : Option (Grid 11) := box17503_1_gram950_run0Rows.map Grid.ofRows
private theorem box17503_1_gram950_run0_eq : (box17503_1_gram942_right.bind (run row17503Orientation.signs 8 0x51a454a151a4a94354a1a34193a851a4a94354a1438193a851a884a551a454a140a1a941a341a041)) = box17503_1_gram950_run0 := by decide +kernel

private def box17503_1_gram950_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram950_run0.bind (run row17503Orientation.signs 8 0x51a454a151a4a94354a1a34193a851a4a94354a1438193a8))).map Grid.toRows)
private def box17503_1_gram950_run8 : Option (Grid 11) := box17503_1_gram950_run8Rows.map Grid.ofRows
private theorem box17503_1_gram950_run8_eq : (box17503_1_gram950_run0.bind (run row17503Orientation.signs 8 0x51a454a151a4a94354a1a34193a851a4a94354a1438193a8)) = box17503_1_gram950_run8 := by decide +kernel

private def box17503_1_gram950_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram950_run8.bind (run row17503Orientation.signs 4 0x51a454a151a4a943))).map Grid.toRows)
private def box17503_1_gram950_run16 : Option (Grid 11) := box17503_1_gram950_run16Rows.map Grid.ofRows
private theorem box17503_1_gram950_run16_eq : (box17503_1_gram950_run8.bind (run row17503Orientation.signs 4 0x51a454a151a4a943)) = box17503_1_gram950_run16 := by decide +kernel

private theorem box17503_1_gram950_run : box17503_1_gram942_right.bind (run row17503Orientation.signs 20 0x51a454a151a4a94354a1a34193a851a4a94354a1438193a851a884a551a454a140a1a941a341a041) = box17503_1_gram950_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x51a454a151a4a94354a1a34193a851a4a94354a1438193a851a884a551a454a140a1a941a341a041 box17503_1_gram950_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x51a454a151a4a94354a1a34193a851a4a94354a1438193a8 box17503_1_gram950_run8_eq (box17503_1_gram950_run16_eq))

private def box17503_1_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram950_run16 0 0 8 10 (-26610279301584) false).map Grid.toRows)
private def box17503_1_gram950_left : Option (Grid 11) := box17503_1_gram950_leftRows.map Grid.ofRows
private theorem box17503_1_gram950_left_eq : splitChild? row17503Orientation.signs box17503_1_gram950_run16 0 0 8 10 (-26610279301584) false = box17503_1_gram950_left := by decide +kernel

private def box17503_1_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram950_run16 0 0 8 10 (-26610279301584) true).map Grid.toRows)
private def box17503_1_gram950_right : Option (Grid 11) := box17503_1_gram950_rightRows.map Grid.ofRows
private theorem box17503_1_gram950_right_eq : splitChild? row17503Orientation.signs box17503_1_gram950_run16 0 0 8 10 (-26610279301584) true = box17503_1_gram950_right := by decide +kernel

private def box17503_1_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram950_left.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a391a251a941913093a89052a391a941913050a8509890529231903191a451a495a8a9859543504354a193a853a891a851a8))).map Grid.toRows)
private def box17503_1_gram951_run0 : Option (Grid 11) := box17503_1_gram951_run0Rows.map Grid.ofRows
private theorem box17503_1_gram951_run0_eq : (box17503_1_gram950_left.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a391a251a941913093a89052a391a941913050a8509890529231903191a451a495a8a9859543504354a193a853a891a851a8)) = box17503_1_gram951_run0 := by decide +kernel

private def box17503_1_gram951_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram951_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a391a251a941913093a89052a391a941913050a8509890529231903191a451a495a8))).map Grid.toRows)
private def box17503_1_gram951_run8 : Option (Grid 11) := box17503_1_gram951_run8Rows.map Grid.ofRows
private theorem box17503_1_gram951_run8_eq : (box17503_1_gram951_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a391a251a941913093a89052a391a941913050a8509890529231903191a451a495a8)) = box17503_1_gram951_run8 := by decide +kernel

private def box17503_1_gram951_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram951_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a391a251a941913093a89052a391a9419130))).map Grid.toRows)
private def box17503_1_gram951_run16 : Option (Grid 11) := box17503_1_gram951_run16Rows.map Grid.ofRows
private theorem box17503_1_gram951_run16_eq : (box17503_1_gram951_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a391a251a941913093a89052a391a9419130)) = box17503_1_gram951_run16 := by decide +kernel

private def box17503_1_gram951_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram951_run16.bind (run row17503Orientation.signs 6 0x321032a882a521a5a293a391))).map Grid.toRows)
private def box17503_1_gram951_run24 : Option (Grid 11) := box17503_1_gram951_run24Rows.map Grid.ofRows
private theorem box17503_1_gram951_run24_eq : (box17503_1_gram951_run16.bind (run row17503Orientation.signs 6 0x321032a882a521a5a293a391)) = box17503_1_gram951_run24 := by decide +kernel

private theorem box17503_1_gram951_run : box17503_1_gram950_left.bind (run row17503Orientation.signs 30 0x321032a882a521a5a293a391a251a941913093a89052a391a941913050a8509890529231903191a451a495a8a9859543504354a193a853a891a851a8) = box17503_1_gram951_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x321032a882a521a5a293a391a251a941913093a89052a391a941913050a8509890529231903191a451a495a8a9859543504354a193a853a891a851a8 box17503_1_gram951_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a882a521a5a293a391a251a941913093a89052a391a941913050a8509890529231903191a451a495a8 box17503_1_gram951_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a882a521a5a293a391a251a941913093a89052a391a9419130 box17503_1_gram951_run16_eq (box17503_1_gram951_run24_eq)))

def box17503_1_gram951 : Tree 11 := .close 30 0x321032a882a521a5a293a391a251a941913093a89052a391a941913050a8509890529231903191a451a495a8a9859543504354a193a853a891a851a8
private theorem box17503_1_gram951_checked : box17503_1_gram951.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram950_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram951_run (by decide +kernel)

private def box17503_1_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram950_right.bind (run row17503Orientation.signs 6 0xa25151a454a193a851a884a1))).map Grid.toRows)
private def box17503_1_gram952_run0 : Option (Grid 11) := box17503_1_gram952_run0Rows.map Grid.ofRows
private theorem box17503_1_gram952_run0_eq : (box17503_1_gram950_right.bind (run row17503Orientation.signs 6 0xa25151a454a193a851a884a1)) = box17503_1_gram952_run0 := by decide +kernel

private theorem box17503_1_gram952_run : box17503_1_gram950_right.bind (run row17503Orientation.signs 6 0xa25151a454a193a851a884a1) = box17503_1_gram952_run0 :=
  box17503_1_gram952_run0_eq

private def box17503_1_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram952_run0 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram952_left : Option (Grid 11) := box17503_1_gram952_leftRows.map Grid.ofRows
private theorem box17503_1_gram952_left_eq : splitChild? row17503Orientation.signs box17503_1_gram952_run0 0 0 1 8 (157490653191744) false = box17503_1_gram952_left := by decide +kernel

private def box17503_1_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram952_run0 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram952_right : Option (Grid 11) := box17503_1_gram952_rightRows.map Grid.ofRows
private theorem box17503_1_gram952_right_eq : splitChild? row17503Orientation.signs box17503_1_gram952_run0 0 0 1 8 (157490653191744) true = box17503_1_gram952_right := by decide +kernel

private def box17503_1_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram952_left.bind (run row17503Orientation.signs 8 0xa052a28050a882a5a293a943a3814381a08150818031))).map Grid.toRows)
private def box17503_1_gram953_run0 : Option (Grid 11) := box17503_1_gram953_run0Rows.map Grid.ofRows
private theorem box17503_1_gram953_run0_eq : (box17503_1_gram952_left.bind (run row17503Orientation.signs 8 0xa052a28050a882a5a293a943a3814381a08150818031)) = box17503_1_gram953_run0 := by decide +kernel

private def box17503_1_gram953_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram953_run0.bind (run row17503Orientation.signs 3 0xa052a28050a8))).map Grid.toRows)
private def box17503_1_gram953_run8 : Option (Grid 11) := box17503_1_gram953_run8Rows.map Grid.ofRows
private theorem box17503_1_gram953_run8_eq : (box17503_1_gram953_run0.bind (run row17503Orientation.signs 3 0xa052a28050a8)) = box17503_1_gram953_run8 := by decide +kernel

private theorem box17503_1_gram953_run : box17503_1_gram952_left.bind (run row17503Orientation.signs 11 0xa052a28050a882a5a293a943a3814381a08150818031) = box17503_1_gram953_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa052a28050a882a5a293a943a3814381a08150818031 box17503_1_gram953_run0_eq (box17503_1_gram953_run8_eq)

def box17503_1_gram953 : Tree 11 := .close 11 0xa052a28050a882a5a293a943a3814381a08150818031
private theorem box17503_1_gram953_checked : box17503_1_gram953.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram952_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram953_run (by decide +kernel)

private def box17503_1_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram952_right.bind (run row17503Orientation.signs 8 0x1032329132812130321032a882a521a591a4a293a943a3814381))).map Grid.toRows)
private def box17503_1_gram954_run0 : Option (Grid 11) := box17503_1_gram954_run0Rows.map Grid.ofRows
private theorem box17503_1_gram954_run0_eq : (box17503_1_gram952_right.bind (run row17503Orientation.signs 8 0x1032329132812130321032a882a521a591a4a293a943a3814381)) = box17503_1_gram954_run0 := by decide +kernel

private def box17503_1_gram954_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram954_run0.bind (run row17503Orientation.signs 5 0x10323291328121303210))).map Grid.toRows)
private def box17503_1_gram954_run8 : Option (Grid 11) := box17503_1_gram954_run8Rows.map Grid.ofRows
private theorem box17503_1_gram954_run8_eq : (box17503_1_gram954_run0.bind (run row17503Orientation.signs 5 0x10323291328121303210)) = box17503_1_gram954_run8 := by decide +kernel

private theorem box17503_1_gram954_run : box17503_1_gram952_right.bind (run row17503Orientation.signs 13 0x1032329132812130321032a882a521a591a4a293a943a3814381) = box17503_1_gram954_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x1032329132812130321032a882a521a591a4a293a943a3814381 box17503_1_gram954_run0_eq (box17503_1_gram954_run8_eq)

def box17503_1_gram954 : Tree 11 := .close 13 0x1032329132812130321032a882a521a591a4a293a943a3814381
private theorem box17503_1_gram954_checked : box17503_1_gram954.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram952_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram954_run (by decide +kernel)

def box17503_1_gram952 : Tree 11 := .split 6 0xa25151a454a193a851a884a1 1 8 (157490653191744) box17503_1_gram953 box17503_1_gram954
private theorem box17503_1_gram952_checked : box17503_1_gram952.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram950_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram952_run box17503_1_gram952_left_eq box17503_1_gram952_right_eq box17503_1_gram953_checked box17503_1_gram954_checked

def box17503_1_gram950 : Tree 11 := .split 20 0x51a454a151a4a94354a1a34193a851a4a94354a1438193a851a884a551a454a140a1a941a341a041 8 10 (-26610279301584) box17503_1_gram951 box17503_1_gram952
private theorem box17503_1_gram950_checked : box17503_1_gram950.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram942_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram950_run box17503_1_gram950_left_eq box17503_1_gram950_right_eq box17503_1_gram951_checked box17503_1_gram952_checked

def box17503_1_gram942 : Tree 11 := .split 17 0x51a4918391a454a19381a94191a451a4918354a19381a94191a451a4918351a88031 1 10 (182118449849976) box17503_1_gram943 box17503_1_gram950
private theorem box17503_1_gram942_checked : box17503_1_gram942.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram941_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram942_run box17503_1_gram942_left_eq box17503_1_gram942_right_eq box17503_1_gram943_checked box17503_1_gram950_checked

private def box17503_1_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram941_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a4938191a851a8a0818031))).map Grid.toRows)
private def box17503_1_gram955_run0 : Option (Grid 11) := box17503_1_gram955_run0Rows.map Grid.ofRows
private theorem box17503_1_gram955_run0_eq : (box17503_1_gram941_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a4938191a851a8a0818031)) = box17503_1_gram955_run0 := by decide +kernel

private def box17503_1_gram955_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram955_run0.bind (run row17503Orientation.signs 2 0x51a454a1))).map Grid.toRows)
private def box17503_1_gram955_run8 : Option (Grid 11) := box17503_1_gram955_run8Rows.map Grid.ofRows
private theorem box17503_1_gram955_run8_eq : (box17503_1_gram955_run0.bind (run row17503Orientation.signs 2 0x51a454a1)) = box17503_1_gram955_run8 := by decide +kernel

private theorem box17503_1_gram955_run : box17503_1_gram941_right.bind (run row17503Orientation.signs 10 0x51a454a151a454a151a4938191a851a8a0818031) = box17503_1_gram955_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x51a454a151a454a151a4938191a851a8a0818031 box17503_1_gram955_run0_eq (box17503_1_gram955_run8_eq)

private def box17503_1_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram955_run8 0 0 1 10 (182118449849976) false).map Grid.toRows)
private def box17503_1_gram955_left : Option (Grid 11) := box17503_1_gram955_leftRows.map Grid.ofRows
private theorem box17503_1_gram955_left_eq : splitChild? row17503Orientation.signs box17503_1_gram955_run8 0 0 1 10 (182118449849976) false = box17503_1_gram955_left := by decide +kernel

private def box17503_1_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram955_run8 0 0 1 10 (182118449849976) true).map Grid.toRows)
private def box17503_1_gram955_right : Option (Grid 11) := box17503_1_gram955_rightRows.map Grid.ofRows
private theorem box17503_1_gram955_right_eq : splitChild? row17503Orientation.signs box17503_1_gram955_run8 0 0 1 10 (182118449849976) true = box17503_1_gram955_right := by decide +kernel

private def box17503_1_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram955_left.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a451a49183954354a15081a941a34193a891a451a4918354a14381a94193a853a851a884a591a451a454a1a941))).map Grid.toRows)
private def box17503_1_gram956_run0 : Option (Grid 11) := box17503_1_gram956_run0Rows.map Grid.ofRows
private theorem box17503_1_gram956_run0_eq : (box17503_1_gram955_left.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a451a49183954354a15081a941a34193a891a451a4918354a14381a94193a853a851a884a591a451a454a1a941)) = box17503_1_gram956_run0 := by decide +kernel

private def box17503_1_gram956_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram956_run0.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a451a49183954354a15081a941a34193a891a451a4918354a14381a941))).map Grid.toRows)
private def box17503_1_gram956_run8 : Option (Grid 11) := box17503_1_gram956_run8Rows.map Grid.ofRows
private theorem box17503_1_gram956_run8_eq : (box17503_1_gram956_run0.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a451a49183954354a15081a941a34193a891a451a4918354a14381a941)) = box17503_1_gram956_run8 := by decide +kernel

private def box17503_1_gram956_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram956_run8.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a451a49183954354a15081a941))).map Grid.toRows)
private def box17503_1_gram956_run16 : Option (Grid 11) := box17503_1_gram956_run16Rows.map Grid.ofRows
private theorem box17503_1_gram956_run16_eq : (box17503_1_gram956_run8.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a451a49183954354a15081a941)) = box17503_1_gram956_run16 := by decide +kernel

private def box17503_1_gram956_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram956_run16.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a49183a941))).map Grid.toRows)
private def box17503_1_gram956_run24 : Option (Grid 11) := box17503_1_gram956_run24Rows.map Grid.ofRows
private theorem box17503_1_gram956_run24_eq : (box17503_1_gram956_run16.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a49183a94193a891a49183a941)) = box17503_1_gram956_run24 := by decide +kernel

private def box17503_1_gram956_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram956_run24.bind (run row17503Orientation.signs 4 0x93a891a49183a941))).map Grid.toRows)
private def box17503_1_gram956_run32 : Option (Grid 11) := box17503_1_gram956_run32Rows.map Grid.ofRows
private theorem box17503_1_gram956_run32_eq : (box17503_1_gram956_run24.bind (run row17503Orientation.signs 4 0x93a891a49183a941)) = box17503_1_gram956_run32 := by decide +kernel

private theorem box17503_1_gram956_run : box17503_1_gram955_left.bind (run row17503Orientation.signs 36 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a451a49183954354a15081a941a34193a891a451a4918354a14381a94193a853a851a884a591a451a454a1a941) = box17503_1_gram956_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a451a49183954354a15081a941a34193a891a451a4918354a14381a94193a853a851a884a591a451a454a1a941 box17503_1_gram956_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a451a49183954354a15081a941a34193a891a451a4918354a14381a941 box17503_1_gram956_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a451a49183954354a15081a941 box17503_1_gram956_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x93a891a49183a94193a891a49183a94193a891a49183a941 box17503_1_gram956_run24_eq (box17503_1_gram956_run32_eq))))

private def box17503_1_gram956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram956_run32 0 0 8 10 (-26610279301584) false).map Grid.toRows)
private def box17503_1_gram956_left : Option (Grid 11) := box17503_1_gram956_leftRows.map Grid.ofRows
private theorem box17503_1_gram956_left_eq : splitChild? row17503Orientation.signs box17503_1_gram956_run32 0 0 8 10 (-26610279301584) false = box17503_1_gram956_left := by decide +kernel

private def box17503_1_gram956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram956_run32 0 0 8 10 (-26610279301584) true).map Grid.toRows)
private def box17503_1_gram956_right : Option (Grid 11) := box17503_1_gram956_rightRows.map Grid.ofRows
private theorem box17503_1_gram956_right_eq : splitChild? row17503Orientation.signs box17503_1_gram956_run32 0 0 8 10 (-26610279301584) true = box17503_1_gram956_right := by decide +kernel

private def box17503_1_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram956_left.bind (run row17503Orientation.signs 8 0x9052925192319031213032a882a5829591a492a3a2512150a31095a851a850a8a985a081))).map Grid.toRows)
private def box17503_1_gram957_run0 : Option (Grid 11) := box17503_1_gram957_run0Rows.map Grid.ofRows
private theorem box17503_1_gram957_run0_eq : (box17503_1_gram956_left.bind (run row17503Orientation.signs 8 0x9052925192319031213032a882a5829591a492a3a2512150a31095a851a850a8a985a081)) = box17503_1_gram957_run0 := by decide +kernel

private def box17503_1_gram957_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram957_run0.bind (run row17503Orientation.signs 8 0x9052925192319031213032a882a5829591a492a3))).map Grid.toRows)
private def box17503_1_gram957_run8 : Option (Grid 11) := box17503_1_gram957_run8Rows.map Grid.ofRows
private theorem box17503_1_gram957_run8_eq : (box17503_1_gram957_run0.bind (run row17503Orientation.signs 8 0x9052925192319031213032a882a5829591a492a3)) = box17503_1_gram957_run8 := by decide +kernel

private def box17503_1_gram957_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram957_run8.bind (run row17503Orientation.signs 2 0x90529251))).map Grid.toRows)
private def box17503_1_gram957_run16 : Option (Grid 11) := box17503_1_gram957_run16Rows.map Grid.ofRows
private theorem box17503_1_gram957_run16_eq : (box17503_1_gram957_run8.bind (run row17503Orientation.signs 2 0x90529251)) = box17503_1_gram957_run16 := by decide +kernel

private theorem box17503_1_gram957_run : box17503_1_gram956_left.bind (run row17503Orientation.signs 18 0x9052925192319031213032a882a5829591a492a3a2512150a31095a851a850a8a985a081) = box17503_1_gram957_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9052925192319031213032a882a5829591a492a3a2512150a31095a851a850a8a985a081 box17503_1_gram957_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9052925192319031213032a882a5829591a492a3 box17503_1_gram957_run8_eq (box17503_1_gram957_run16_eq))

def box17503_1_gram957 : Tree 11 := .close 18 0x9052925192319031213032a882a5829591a492a3a2512150a31095a851a850a8a985a081
private theorem box17503_1_gram957_checked : box17503_1_gram957.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram956_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram957_run (by decide +kernel)

private def box17503_1_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram956_right.bind (run row17503Orientation.signs 8 0x20a8a298a09882a58094a2934093a943905240a1a391a251a9418490215091309520431093a892a8a0985098409884a582a5829591a4905254a15081a251a941903195a893a8928591a451a454a1a941954182a591a451a4918354a140a1a251a94193a851a891a49183a083a941))).map Grid.toRows)
private def box17503_1_gram958_run0 : Option (Grid 11) := box17503_1_gram958_run0Rows.map Grid.ofRows
private theorem box17503_1_gram958_run0_eq : (box17503_1_gram956_right.bind (run row17503Orientation.signs 8 0x20a8a298a09882a58094a2934093a943905240a1a391a251a9418490215091309520431093a892a8a0985098409884a582a5829591a4905254a15081a251a941903195a893a8928591a451a454a1a941954182a591a451a4918354a140a1a251a94193a851a891a49183a083a941)) = box17503_1_gram958_run0 := by decide +kernel

private def box17503_1_gram958_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram958_run0.bind (run row17503Orientation.signs 8 0x20a8a298a09882a58094a2934093a943905240a1a391a251a9418490215091309520431093a892a8a0985098409884a582a5829591a4905254a15081a251a941903195a893a8928591a451a454a1a941954182a591a451a4918354a140a1))).map Grid.toRows)
private def box17503_1_gram958_run8 : Option (Grid 11) := box17503_1_gram958_run8Rows.map Grid.ofRows
private theorem box17503_1_gram958_run8_eq : (box17503_1_gram958_run0.bind (run row17503Orientation.signs 8 0x20a8a298a09882a58094a2934093a943905240a1a391a251a9418490215091309520431093a892a8a0985098409884a582a5829591a4905254a15081a251a941903195a893a8928591a451a454a1a941954182a591a451a4918354a140a1)) = box17503_1_gram958_run8 := by decide +kernel

private def box17503_1_gram958_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram958_run8.bind (run row17503Orientation.signs 8 0x20a8a298a09882a58094a2934093a943905240a1a391a251a9418490215091309520431093a892a8a0985098409884a582a5829591a4905254a15081a251a941903195a893a8928591a451a454a1))).map Grid.toRows)
private def box17503_1_gram958_run16 : Option (Grid 11) := box17503_1_gram958_run16Rows.map Grid.ofRows
private theorem box17503_1_gram958_run16_eq : (box17503_1_gram958_run8.bind (run row17503Orientation.signs 8 0x20a8a298a09882a58094a2934093a943905240a1a391a251a9418490215091309520431093a892a8a0985098409884a582a5829591a4905254a15081a251a941903195a893a8928591a451a454a1)) = box17503_1_gram958_run16 := by decide +kernel

private def box17503_1_gram958_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram958_run16.bind (run row17503Orientation.signs 8 0x20a8a298a09882a58094a2934093a943905240a1a391a251a9418490215091309520431093a892a8a0985098409884a582a5829591a4905254a15081a251))).map Grid.toRows)
private def box17503_1_gram958_run24 : Option (Grid 11) := box17503_1_gram958_run24Rows.map Grid.ofRows
private theorem box17503_1_gram958_run24_eq : (box17503_1_gram958_run16.bind (run row17503Orientation.signs 8 0x20a8a298a09882a58094a2934093a943905240a1a391a251a9418490215091309520431093a892a8a0985098409884a582a5829591a4905254a15081a251)) = box17503_1_gram958_run24 := by decide +kernel

private def box17503_1_gram958_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram958_run24.bind (run row17503Orientation.signs 8 0x20a8a298a09882a58094a2934093a943905240a1a391a251a9418490215091309520431093a892a8a09850984098))).map Grid.toRows)
private def box17503_1_gram958_run32 : Option (Grid 11) := box17503_1_gram958_run32Rows.map Grid.ofRows
private theorem box17503_1_gram958_run32_eq : (box17503_1_gram958_run24.bind (run row17503Orientation.signs 8 0x20a8a298a09882a58094a2934093a943905240a1a391a251a9418490215091309520431093a892a8a09850984098)) = box17503_1_gram958_run32 := by decide +kernel

private def box17503_1_gram958_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram958_run32.bind (run row17503Orientation.signs 8 0x20a8a298a09882a58094a2934093a943905240a1a391a251a94184902150))).map Grid.toRows)
private def box17503_1_gram958_run40 : Option (Grid 11) := box17503_1_gram958_run40Rows.map Grid.ofRows
private theorem box17503_1_gram958_run40_eq : (box17503_1_gram958_run32.bind (run row17503Orientation.signs 8 0x20a8a298a09882a58094a2934093a943905240a1a391a251a94184902150)) = box17503_1_gram958_run40 := by decide +kernel

private def box17503_1_gram958_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram958_run40.bind (run row17503Orientation.signs 7 0x20a8a298a09882a58094a2934093))).map Grid.toRows)
private def box17503_1_gram958_run48 : Option (Grid 11) := box17503_1_gram958_run48Rows.map Grid.ofRows
private theorem box17503_1_gram958_run48_eq : (box17503_1_gram958_run40.bind (run row17503Orientation.signs 7 0x20a8a298a09882a58094a2934093)) = box17503_1_gram958_run48 := by decide +kernel

private theorem box17503_1_gram958_run : box17503_1_gram956_right.bind (run row17503Orientation.signs 55 0x20a8a298a09882a58094a2934093a943905240a1a391a251a9418490215091309520431093a892a8a0985098409884a582a5829591a4905254a15081a251a941903195a893a8928591a451a454a1a941954182a591a451a4918354a140a1a251a94193a851a891a49183a083a941) = box17503_1_gram958_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x20a8a298a09882a58094a2934093a943905240a1a391a251a9418490215091309520431093a892a8a0985098409884a582a5829591a4905254a15081a251a941903195a893a8928591a451a454a1a941954182a591a451a4918354a140a1a251a94193a851a891a49183a083a941 box17503_1_gram958_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x20a8a298a09882a58094a2934093a943905240a1a391a251a9418490215091309520431093a892a8a0985098409884a582a5829591a4905254a15081a251a941903195a893a8928591a451a454a1a941954182a591a451a4918354a140a1 box17503_1_gram958_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x20a8a298a09882a58094a2934093a943905240a1a391a251a9418490215091309520431093a892a8a0985098409884a582a5829591a4905254a15081a251a941903195a893a8928591a451a454a1 box17503_1_gram958_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x20a8a298a09882a58094a2934093a943905240a1a391a251a9418490215091309520431093a892a8a0985098409884a582a5829591a4905254a15081a251 box17503_1_gram958_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x20a8a298a09882a58094a2934093a943905240a1a391a251a9418490215091309520431093a892a8a09850984098 box17503_1_gram958_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x20a8a298a09882a58094a2934093a943905240a1a391a251a94184902150 box17503_1_gram958_run40_eq (box17503_1_gram958_run48_eq))))))

def box17503_1_gram958 : Tree 11 := .close 55 0x20a8a298a09882a58094a2934093a943905240a1a391a251a9418490215091309520431093a892a8a0985098409884a582a5829591a4905254a15081a251a941903195a893a8928591a451a454a1a941954182a591a451a4918354a140a1a251a94193a851a891a49183a083a941
private theorem box17503_1_gram958_checked : box17503_1_gram958.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram956_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram958_run (by decide +kernel)

def box17503_1_gram956 : Tree 11 := .split 36 0x93a891a49183a94193a891a49183a94193a891a49183a94193a891a451a49183954354a15081a941a34193a891a451a4918354a14381a94193a853a851a884a591a451a454a1a941 8 10 (-26610279301584) box17503_1_gram957 box17503_1_gram958
private theorem box17503_1_gram956_checked : box17503_1_gram956.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram955_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram956_run box17503_1_gram956_left_eq box17503_1_gram956_right_eq box17503_1_gram957_checked box17503_1_gram958_checked

private def box17503_1_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram955_right.bind (run row17503Orientation.signs 6 0x108551a454a151a851a454a1))).map Grid.toRows)
private def box17503_1_gram959_run0 : Option (Grid 11) := box17503_1_gram959_run0Rows.map Grid.ofRows
private theorem box17503_1_gram959_run0_eq : (box17503_1_gram955_right.bind (run row17503Orientation.signs 6 0x108551a454a151a851a454a1)) = box17503_1_gram959_run0 := by decide +kernel

private theorem box17503_1_gram959_run : box17503_1_gram955_right.bind (run row17503Orientation.signs 6 0x108551a454a151a851a454a1) = box17503_1_gram959_run0 :=
  box17503_1_gram959_run0_eq

def box17503_1_gram959 : Tree 11 := .close 6 0x108551a454a151a851a454a1
private theorem box17503_1_gram959_checked : box17503_1_gram959.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram955_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram959_run (by decide +kernel)

def box17503_1_gram955 : Tree 11 := .split 10 0x51a454a151a454a151a4938191a851a8a0818031 1 10 (182118449849976) box17503_1_gram956 box17503_1_gram959
private theorem box17503_1_gram955_checked : box17503_1_gram955.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram941_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram955_run box17503_1_gram955_left_eq box17503_1_gram955_right_eq box17503_1_gram956_checked box17503_1_gram959_checked

def box17503_1_gram941 : Tree 11 := .split 0 0x0 1 8 (170019590148610) box17503_1_gram942 box17503_1_gram955
private theorem box17503_1_gram941_checked : box17503_1_gram941.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram940_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram941_run box17503_1_gram941_left_eq box17503_1_gram941_right_eq box17503_1_gram942_checked box17503_1_gram955_checked

private def box17503_1_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram940_right.bind (run row17503Orientation.signs 8 0x84a554a151a454a151a453a851a891a4a083))).map Grid.toRows)
private def box17503_1_gram960_run0 : Option (Grid 11) := box17503_1_gram960_run0Rows.map Grid.ofRows
private theorem box17503_1_gram960_run0_eq : (box17503_1_gram940_right.bind (run row17503Orientation.signs 8 0x84a554a151a454a151a453a851a891a4a083)) = box17503_1_gram960_run0 := by decide +kernel

private def box17503_1_gram960_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram960_run0.bind (run row17503Orientation.signs 1 0x84a5))).map Grid.toRows)
private def box17503_1_gram960_run8 : Option (Grid 11) := box17503_1_gram960_run8Rows.map Grid.ofRows
private theorem box17503_1_gram960_run8_eq : (box17503_1_gram960_run0.bind (run row17503Orientation.signs 1 0x84a5)) = box17503_1_gram960_run8 := by decide +kernel

private theorem box17503_1_gram960_run : box17503_1_gram940_right.bind (run row17503Orientation.signs 9 0x84a554a151a454a151a453a851a891a4a083) = box17503_1_gram960_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x84a554a151a454a151a453a851a891a4a083 box17503_1_gram960_run0_eq (box17503_1_gram960_run8_eq)

private def box17503_1_gram960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram960_run8 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram960_left : Option (Grid 11) := box17503_1_gram960_leftRows.map Grid.ofRows
private theorem box17503_1_gram960_left_eq : splitChild? row17503Orientation.signs box17503_1_gram960_run8 0 0 1 8 (170019590148610) false = box17503_1_gram960_left := by decide +kernel

private def box17503_1_gram960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram960_run8 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram960_right : Option (Grid 11) := box17503_1_gram960_rightRows.map Grid.ofRows
private theorem box17503_1_gram960_right_eq : splitChild? row17503Orientation.signs box17503_1_gram960_run8 0 0 1 8 (170019590148610) true = box17503_1_gram960_right := by decide +kernel

private def box17503_1_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram960_left.bind (run row17503Orientation.signs 8 0xa94191a4918393a8a94191a4a941903191839381918393814381a0818031))).map Grid.toRows)
private def box17503_1_gram961_run0 : Option (Grid 11) := box17503_1_gram961_run0Rows.map Grid.ofRows
private theorem box17503_1_gram961_run0_eq : (box17503_1_gram960_left.bind (run row17503Orientation.signs 8 0xa94191a4918393a8a94191a4a941903191839381918393814381a0818031)) = box17503_1_gram961_run0 := by decide +kernel

private def box17503_1_gram961_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram961_run0.bind (run row17503Orientation.signs 7 0xa94191a4918393a8a94191a4a941))).map Grid.toRows)
private def box17503_1_gram961_run8 : Option (Grid 11) := box17503_1_gram961_run8Rows.map Grid.ofRows
private theorem box17503_1_gram961_run8_eq : (box17503_1_gram961_run0.bind (run row17503Orientation.signs 7 0xa94191a4918393a8a94191a4a941)) = box17503_1_gram961_run8 := by decide +kernel

private theorem box17503_1_gram961_run : box17503_1_gram960_left.bind (run row17503Orientation.signs 15 0xa94191a4918393a8a94191a4a941903191839381918393814381a0818031) = box17503_1_gram961_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa94191a4918393a8a94191a4a941903191839381918393814381a0818031 box17503_1_gram961_run0_eq (box17503_1_gram961_run8_eq)

private def box17503_1_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram961_run8 0 0 1 10 (182118449849976) false).map Grid.toRows)
private def box17503_1_gram961_left : Option (Grid 11) := box17503_1_gram961_leftRows.map Grid.ofRows
private theorem box17503_1_gram961_left_eq : splitChild? row17503Orientation.signs box17503_1_gram961_run8 0 0 1 10 (182118449849976) false = box17503_1_gram961_left := by decide +kernel

private def box17503_1_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram961_run8 0 0 1 10 (182118449849976) true).map Grid.toRows)
private def box17503_1_gram961_right : Option (Grid 11) := box17503_1_gram961_rightRows.map Grid.ofRows
private theorem box17503_1_gram961_right_eq : splitChild? row17503Orientation.signs box17503_1_gram961_run8 0 0 1 10 (182118449849976) true = box17503_1_gram961_right := by decide +kernel

private def box17503_1_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram961_left.bind (run row17503Orientation.signs 8 0x82a0a943a251a31093a851a851a454a1a081))).map Grid.toRows)
private def box17503_1_gram962_run0 : Option (Grid 11) := box17503_1_gram962_run0Rows.map Grid.ofRows
private theorem box17503_1_gram962_run0_eq : (box17503_1_gram961_left.bind (run row17503Orientation.signs 8 0x82a0a943a251a31093a851a851a454a1a081)) = box17503_1_gram962_run0 := by decide +kernel

private def box17503_1_gram962_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram962_run0.bind (run row17503Orientation.signs 1 0x82a0))).map Grid.toRows)
private def box17503_1_gram962_run8 : Option (Grid 11) := box17503_1_gram962_run8Rows.map Grid.ofRows
private theorem box17503_1_gram962_run8_eq : (box17503_1_gram962_run0.bind (run row17503Orientation.signs 1 0x82a0)) = box17503_1_gram962_run8 := by decide +kernel

private theorem box17503_1_gram962_run : box17503_1_gram961_left.bind (run row17503Orientation.signs 9 0x82a0a943a251a31093a851a851a454a1a081) = box17503_1_gram962_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x82a0a943a251a31093a851a851a454a1a081 box17503_1_gram962_run0_eq (box17503_1_gram962_run8_eq)

private def box17503_1_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram962_run8 0 0 8 10 (-692250876852) false).map Grid.toRows)
private def box17503_1_gram962_left : Option (Grid 11) := box17503_1_gram962_leftRows.map Grid.ofRows
private theorem box17503_1_gram962_left_eq : splitChild? row17503Orientation.signs box17503_1_gram962_run8 0 0 8 10 (-692250876852) false = box17503_1_gram962_left := by decide +kernel

private def box17503_1_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram962_run8 0 0 8 10 (-692250876852) true).map Grid.toRows)
private def box17503_1_gram962_right : Option (Grid 11) := box17503_1_gram962_rightRows.map Grid.ofRows
private theorem box17503_1_gram962_right_eq : splitChild? row17503Orientation.signs box17503_1_gram962_run8 0 0 8 10 (-692250876852) true = box17503_1_gram962_right := by decide +kernel

private def box17503_1_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram962_left.bind (run row17503Orientation.signs 8 0x92a8425182a0a28551a454a182a0a285928551a4954354a182a093a853a851a8a285))).map Grid.toRows)
private def box17503_1_gram963_run0 : Option (Grid 11) := box17503_1_gram963_run0Rows.map Grid.ofRows
private theorem box17503_1_gram963_run0_eq : (box17503_1_gram962_left.bind (run row17503Orientation.signs 8 0x92a8425182a0a28551a454a182a0a285928551a4954354a182a093a853a851a8a285)) = box17503_1_gram963_run0 := by decide +kernel

private def box17503_1_gram963_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram963_run0.bind (run row17503Orientation.signs 8 0x92a8425182a0a28551a454a182a0a2859285))).map Grid.toRows)
private def box17503_1_gram963_run8 : Option (Grid 11) := box17503_1_gram963_run8Rows.map Grid.ofRows
private theorem box17503_1_gram963_run8_eq : (box17503_1_gram963_run0.bind (run row17503Orientation.signs 8 0x92a8425182a0a28551a454a182a0a2859285)) = box17503_1_gram963_run8 := by decide +kernel

private def box17503_1_gram963_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram963_run8.bind (run row17503Orientation.signs 1 0x92a8))).map Grid.toRows)
private def box17503_1_gram963_run16 : Option (Grid 11) := box17503_1_gram963_run16Rows.map Grid.ofRows
private theorem box17503_1_gram963_run16_eq : (box17503_1_gram963_run8.bind (run row17503Orientation.signs 1 0x92a8)) = box17503_1_gram963_run16 := by decide +kernel

private theorem box17503_1_gram963_run : box17503_1_gram962_left.bind (run row17503Orientation.signs 17 0x92a8425182a0a28551a454a182a0a285928551a4954354a182a093a853a851a8a285) = box17503_1_gram963_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x92a8425182a0a28551a454a182a0a285928551a4954354a182a093a853a851a8a285 box17503_1_gram963_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x92a8425182a0a28551a454a182a0a2859285 box17503_1_gram963_run8_eq (box17503_1_gram963_run16_eq))

private def box17503_1_gram963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram963_run16 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram963_left : Option (Grid 11) := box17503_1_gram963_leftRows.map Grid.ofRows
private theorem box17503_1_gram963_left_eq : splitChild? row17503Orientation.signs box17503_1_gram963_run16 0 0 1 8 (157490653191744) false = box17503_1_gram963_left := by decide +kernel

private def box17503_1_gram963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram963_run16 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram963_right : Option (Grid 11) := box17503_1_gram963_rightRows.map Grid.ofRows
private theorem box17503_1_gram963_right_eq : splitChild? row17503Orientation.signs box17503_1_gram963_run16 0 0 1 8 (157490653191744) true = box17503_1_gram963_right := by decide +kernel

private def box17503_1_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram963_left.bind (run row17503Orientation.signs 8 0x93213240213032a993a842989184a94384a140a1a3814381a081))).map Grid.toRows)
private def box17503_1_gram964_run0 : Option (Grid 11) := box17503_1_gram964_run0Rows.map Grid.ofRows
private theorem box17503_1_gram964_run0_eq : (box17503_1_gram963_left.bind (run row17503Orientation.signs 8 0x93213240213032a993a842989184a94384a140a1a3814381a081)) = box17503_1_gram964_run0 := by decide +kernel

private def box17503_1_gram964_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram964_run0.bind (run row17503Orientation.signs 5 0x93213240213032a993a8))).map Grid.toRows)
private def box17503_1_gram964_run8 : Option (Grid 11) := box17503_1_gram964_run8Rows.map Grid.ofRows
private theorem box17503_1_gram964_run8_eq : (box17503_1_gram964_run0.bind (run row17503Orientation.signs 5 0x93213240213032a993a8)) = box17503_1_gram964_run8 := by decide +kernel

private theorem box17503_1_gram964_run : box17503_1_gram963_left.bind (run row17503Orientation.signs 13 0x93213240213032a993a842989184a94384a140a1a3814381a081) = box17503_1_gram964_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93213240213032a993a842989184a94384a140a1a3814381a081 box17503_1_gram964_run0_eq (box17503_1_gram964_run8_eq)

def box17503_1_gram964 : Tree 11 := .close 13 0x93213240213032a993a842989184a94384a140a1a3814381a081
private theorem box17503_1_gram964_checked : box17503_1_gram964.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram963_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram964_run (by decide +kernel)

private def box17503_1_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram963_right.bind (run row17503Orientation.signs 7 0x84104098905284a140a150818031))).map Grid.toRows)
private def box17503_1_gram965_run0 : Option (Grid 11) := box17503_1_gram965_run0Rows.map Grid.ofRows
private theorem box17503_1_gram965_run0_eq : (box17503_1_gram963_right.bind (run row17503Orientation.signs 7 0x84104098905284a140a150818031)) = box17503_1_gram965_run0 := by decide +kernel

private theorem box17503_1_gram965_run : box17503_1_gram963_right.bind (run row17503Orientation.signs 7 0x84104098905284a140a150818031) = box17503_1_gram965_run0 :=
  box17503_1_gram965_run0_eq

def box17503_1_gram965 : Tree 11 := .close 7 0x84104098905284a140a150818031
private theorem box17503_1_gram965_checked : box17503_1_gram965.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram963_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram965_run (by decide +kernel)

def box17503_1_gram963 : Tree 11 := .split 17 0x92a8425182a0a28551a454a182a0a285928551a4954354a182a093a853a851a8a285 1 8 (157490653191744) box17503_1_gram964 box17503_1_gram965
private theorem box17503_1_gram963_checked : box17503_1_gram963.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram962_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram963_run box17503_1_gram963_left_eq box17503_1_gram963_right_eq box17503_1_gram964_checked box17503_1_gram965_checked

private def box17503_1_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram962_right.bind (run row17503Orientation.signs 8 0x92a8328582a0a25121303285954182a0a2512130328582a051a454a150a1a25121309285328551a454a1954182a051a4918354a1a25193a851a4a94354a1a38095a893a853a851a8918484a1a081))).map Grid.toRows)
private def box17503_1_gram966_run0 : Option (Grid 11) := box17503_1_gram966_run0Rows.map Grid.ofRows
private theorem box17503_1_gram966_run0_eq : (box17503_1_gram962_right.bind (run row17503Orientation.signs 8 0x92a8328582a0a25121303285954182a0a2512130328582a051a454a150a1a25121309285328551a454a1954182a051a4918354a1a25193a851a4a94354a1a38095a893a853a851a8918484a1a081)) = box17503_1_gram966_run0 := by decide +kernel

private def box17503_1_gram966_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram966_run0.bind (run row17503Orientation.signs 8 0x92a8328582a0a25121303285954182a0a2512130328582a051a454a150a1a25121309285328551a454a1954182a051a4918354a1a25193a851a4a94354a1))).map Grid.toRows)
private def box17503_1_gram966_run8 : Option (Grid 11) := box17503_1_gram966_run8Rows.map Grid.ofRows
private theorem box17503_1_gram966_run8_eq : (box17503_1_gram966_run0.bind (run row17503Orientation.signs 8 0x92a8328582a0a25121303285954182a0a2512130328582a051a454a150a1a25121309285328551a454a1954182a051a4918354a1a25193a851a4a94354a1)) = box17503_1_gram966_run8 := by decide +kernel

private def box17503_1_gram966_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram966_run8.bind (run row17503Orientation.signs 8 0x92a8328582a0a25121303285954182a0a2512130328582a051a454a150a1a25121309285328551a454a1954182a0))).map Grid.toRows)
private def box17503_1_gram966_run16 : Option (Grid 11) := box17503_1_gram966_run16Rows.map Grid.ofRows
private theorem box17503_1_gram966_run16_eq : (box17503_1_gram966_run8.bind (run row17503Orientation.signs 8 0x92a8328582a0a25121303285954182a0a2512130328582a051a454a150a1a25121309285328551a454a1954182a0)) = box17503_1_gram966_run16 := by decide +kernel

private def box17503_1_gram966_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram966_run16.bind (run row17503Orientation.signs 8 0x92a8328582a0a25121303285954182a0a2512130328582a051a454a150a1))).map Grid.toRows)
private def box17503_1_gram966_run24 : Option (Grid 11) := box17503_1_gram966_run24Rows.map Grid.ofRows
private theorem box17503_1_gram966_run24_eq : (box17503_1_gram966_run16.bind (run row17503Orientation.signs 8 0x92a8328582a0a25121303285954182a0a2512130328582a051a454a150a1)) = box17503_1_gram966_run24 := by decide +kernel

private def box17503_1_gram966_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram966_run24.bind (run row17503Orientation.signs 7 0x92a8328582a0a251213032859541))).map Grid.toRows)
private def box17503_1_gram966_run32 : Option (Grid 11) := box17503_1_gram966_run32Rows.map Grid.ofRows
private theorem box17503_1_gram966_run32_eq : (box17503_1_gram966_run24.bind (run row17503Orientation.signs 7 0x92a8328582a0a251213032859541)) = box17503_1_gram966_run32 := by decide +kernel

private theorem box17503_1_gram966_run : box17503_1_gram962_right.bind (run row17503Orientation.signs 39 0x92a8328582a0a25121303285954182a0a2512130328582a051a454a150a1a25121309285328551a454a1954182a051a4918354a1a25193a851a4a94354a1a38095a893a853a851a8918484a1a081) = box17503_1_gram966_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x92a8328582a0a25121303285954182a0a2512130328582a051a454a150a1a25121309285328551a454a1954182a051a4918354a1a25193a851a4a94354a1a38095a893a853a851a8918484a1a081 box17503_1_gram966_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x92a8328582a0a25121303285954182a0a2512130328582a051a454a150a1a25121309285328551a454a1954182a051a4918354a1a25193a851a4a94354a1 box17503_1_gram966_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x92a8328582a0a25121303285954182a0a2512130328582a051a454a150a1a25121309285328551a454a1954182a0 box17503_1_gram966_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x92a8328582a0a25121303285954182a0a2512130328582a051a454a150a1 box17503_1_gram966_run24_eq (box17503_1_gram966_run32_eq))))

private def box17503_1_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram966_run32 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram966_left : Option (Grid 11) := box17503_1_gram966_leftRows.map Grid.ofRows
private theorem box17503_1_gram966_left_eq : splitChild? row17503Orientation.signs box17503_1_gram966_run32 0 0 1 8 (157490653191744) false = box17503_1_gram966_left := by decide +kernel

private def box17503_1_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram966_run32 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram966_right : Option (Grid 11) := box17503_1_gram966_rightRows.map Grid.ofRows
private theorem box17503_1_gram966_right_eq : splitChild? row17503Orientation.signs box17503_1_gram966_run32 0 0 1 8 (157490653191744) true = box17503_1_gram966_right := by decide +kernel

private def box17503_1_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram966_left.bind (run row17503Orientation.signs 8 0xa932a3913291a251a94121a0a290918032402130321093a891a890a8429821a5a984a293a943905284a140a1a981a3814381a08142518031))).map Grid.toRows)
private def box17503_1_gram967_run0 : Option (Grid 11) := box17503_1_gram967_run0Rows.map Grid.ofRows
private theorem box17503_1_gram967_run0_eq : (box17503_1_gram966_left.bind (run row17503Orientation.signs 8 0xa932a3913291a251a94121a0a290918032402130321093a891a890a8429821a5a984a293a943905284a140a1a981a3814381a08142518031)) = box17503_1_gram967_run0 := by decide +kernel

private def box17503_1_gram967_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram967_run0.bind (run row17503Orientation.signs 8 0xa932a3913291a251a94121a0a290918032402130321093a891a890a8429821a5a984a293a9439052))).map Grid.toRows)
private def box17503_1_gram967_run8 : Option (Grid 11) := box17503_1_gram967_run8Rows.map Grid.ofRows
private theorem box17503_1_gram967_run8_eq : (box17503_1_gram967_run0.bind (run row17503Orientation.signs 8 0xa932a3913291a251a94121a0a290918032402130321093a891a890a8429821a5a984a293a9439052)) = box17503_1_gram967_run8 := by decide +kernel

private def box17503_1_gram967_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram967_run8.bind (run row17503Orientation.signs 8 0xa932a3913291a251a94121a0a290918032402130321093a8))).map Grid.toRows)
private def box17503_1_gram967_run16 : Option (Grid 11) := box17503_1_gram967_run16Rows.map Grid.ofRows
private theorem box17503_1_gram967_run16_eq : (box17503_1_gram967_run8.bind (run row17503Orientation.signs 8 0xa932a3913291a251a94121a0a290918032402130321093a8)) = box17503_1_gram967_run16 := by decide +kernel

private def box17503_1_gram967_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram967_run16.bind (run row17503Orientation.signs 4 0xa932a3913291a251))).map Grid.toRows)
private def box17503_1_gram967_run24 : Option (Grid 11) := box17503_1_gram967_run24Rows.map Grid.ofRows
private theorem box17503_1_gram967_run24_eq : (box17503_1_gram967_run16.bind (run row17503Orientation.signs 4 0xa932a3913291a251)) = box17503_1_gram967_run24 := by decide +kernel

private theorem box17503_1_gram967_run : box17503_1_gram966_left.bind (run row17503Orientation.signs 28 0xa932a3913291a251a94121a0a290918032402130321093a891a890a8429821a5a984a293a943905284a140a1a981a3814381a08142518031) = box17503_1_gram967_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa932a3913291a251a94121a0a290918032402130321093a891a890a8429821a5a984a293a943905284a140a1a981a3814381a08142518031 box17503_1_gram967_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa932a3913291a251a94121a0a290918032402130321093a891a890a8429821a5a984a293a9439052 box17503_1_gram967_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa932a3913291a251a94121a0a290918032402130321093a8 box17503_1_gram967_run16_eq (box17503_1_gram967_run24_eq)))

def box17503_1_gram967 : Tree 11 := .close 28 0xa932a3913291a251a94121a0a290918032402130321093a891a890a8429821a5a984a293a943905284a140a1a981a3814381a08142518031
private theorem box17503_1_gram967_checked : box17503_1_gram967.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram966_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram967_run (by decide +kernel)

private def box17503_1_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram966_right.bind (run row17503Orientation.signs 8 0x431043984098905284a140a1958150818031))).map Grid.toRows)
private def box17503_1_gram968_run0 : Option (Grid 11) := box17503_1_gram968_run0Rows.map Grid.ofRows
private theorem box17503_1_gram968_run0_eq : (box17503_1_gram966_right.bind (run row17503Orientation.signs 8 0x431043984098905284a140a1958150818031)) = box17503_1_gram968_run0 := by decide +kernel

private def box17503_1_gram968_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram968_run0.bind (run row17503Orientation.signs 1 0x4310))).map Grid.toRows)
private def box17503_1_gram968_run8 : Option (Grid 11) := box17503_1_gram968_run8Rows.map Grid.ofRows
private theorem box17503_1_gram968_run8_eq : (box17503_1_gram968_run0.bind (run row17503Orientation.signs 1 0x4310)) = box17503_1_gram968_run8 := by decide +kernel

private theorem box17503_1_gram968_run : box17503_1_gram966_right.bind (run row17503Orientation.signs 9 0x431043984098905284a140a1958150818031) = box17503_1_gram968_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x431043984098905284a140a1958150818031 box17503_1_gram968_run0_eq (box17503_1_gram968_run8_eq)

def box17503_1_gram968 : Tree 11 := .close 9 0x431043984098905284a140a1958150818031
private theorem box17503_1_gram968_checked : box17503_1_gram968.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram966_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram968_run (by decide +kernel)

def box17503_1_gram966 : Tree 11 := .split 39 0x92a8328582a0a25121303285954182a0a2512130328582a051a454a150a1a25121309285328551a454a1954182a051a4918354a1a25193a851a4a94354a1a38095a893a853a851a8918484a1a081 1 8 (157490653191744) box17503_1_gram967 box17503_1_gram968
private theorem box17503_1_gram966_checked : box17503_1_gram966.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram962_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram966_run box17503_1_gram966_left_eq box17503_1_gram966_right_eq box17503_1_gram967_checked box17503_1_gram968_checked

def box17503_1_gram962 : Tree 11 := .split 9 0x82a0a943a251a31093a851a851a454a1a081 8 10 (-692250876852) box17503_1_gram963 box17503_1_gram966
private theorem box17503_1_gram962_checked : box17503_1_gram962.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram961_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram962_run box17503_1_gram962_left_eq box17503_1_gram962_right_eq box17503_1_gram963_checked box17503_1_gram966_checked

private def box17503_1_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram961_right.bind (run row17503Orientation.signs 8 0x51a454a150a151a4a94354a1a31093a851a8a041))).map Grid.toRows)
private def box17503_1_gram969_run0 : Option (Grid 11) := box17503_1_gram969_run0Rows.map Grid.ofRows
private theorem box17503_1_gram969_run0_eq : (box17503_1_gram961_right.bind (run row17503Orientation.signs 8 0x51a454a150a151a4a94354a1a31093a851a8a041)) = box17503_1_gram969_run0 := by decide +kernel

private def box17503_1_gram969_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram969_run0.bind (run row17503Orientation.signs 2 0x51a454a1))).map Grid.toRows)
private def box17503_1_gram969_run8 : Option (Grid 11) := box17503_1_gram969_run8Rows.map Grid.ofRows
private theorem box17503_1_gram969_run8_eq : (box17503_1_gram969_run0.bind (run row17503Orientation.signs 2 0x51a454a1)) = box17503_1_gram969_run8 := by decide +kernel

private theorem box17503_1_gram969_run : box17503_1_gram961_right.bind (run row17503Orientation.signs 10 0x51a454a150a151a4a94354a1a31093a851a8a041) = box17503_1_gram969_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x51a454a150a151a4a94354a1a31093a851a8a041 box17503_1_gram969_run0_eq (box17503_1_gram969_run8_eq)

private def box17503_1_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram969_run8 0 0 8 10 (-692250876852) false).map Grid.toRows)
private def box17503_1_gram969_left : Option (Grid 11) := box17503_1_gram969_leftRows.map Grid.ofRows
private theorem box17503_1_gram969_left_eq : splitChild? row17503Orientation.signs box17503_1_gram969_run8 0 0 8 10 (-692250876852) false = box17503_1_gram969_left := by decide +kernel

private def box17503_1_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram969_run8 0 0 8 10 (-692250876852) true).map Grid.toRows)
private def box17503_1_gram969_right : Option (Grid 11) := box17503_1_gram969_rightRows.map Grid.ofRows
private theorem box17503_1_gram969_right_eq : splitChild? row17503Orientation.signs box17503_1_gram969_run8 0 0 8 10 (-692250876852) true = box17503_1_gram969_right := by decide +kernel

private def box17503_1_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram969_left.bind (run row17503Orientation.signs 8 0xa28551a454a182a0a28582a0a28582a0a28582a0a28582a0a28582a0a293a25193a851a8))).map Grid.toRows)
private def box17503_1_gram970_run0 : Option (Grid 11) := box17503_1_gram970_run0Rows.map Grid.ofRows
private theorem box17503_1_gram970_run0_eq : (box17503_1_gram969_left.bind (run row17503Orientation.signs 8 0xa28551a454a182a0a28582a0a28582a0a28582a0a28582a0a28582a0a293a25193a851a8)) = box17503_1_gram970_run0 := by decide +kernel

private def box17503_1_gram970_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram970_run0.bind (run row17503Orientation.signs 8 0xa28551a454a182a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_1_gram970_run8 : Option (Grid 11) := box17503_1_gram970_run8Rows.map Grid.ofRows
private theorem box17503_1_gram970_run8_eq : (box17503_1_gram970_run0.bind (run row17503Orientation.signs 8 0xa28551a454a182a0a28582a0a28582a0a28582a0)) = box17503_1_gram970_run8 := by decide +kernel

private def box17503_1_gram970_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram970_run8.bind (run row17503Orientation.signs 2 0xa28551a4))).map Grid.toRows)
private def box17503_1_gram970_run16 : Option (Grid 11) := box17503_1_gram970_run16Rows.map Grid.ofRows
private theorem box17503_1_gram970_run16_eq : (box17503_1_gram970_run8.bind (run row17503Orientation.signs 2 0xa28551a4)) = box17503_1_gram970_run16 := by decide +kernel

private theorem box17503_1_gram970_run : box17503_1_gram969_left.bind (run row17503Orientation.signs 18 0xa28551a454a182a0a28582a0a28582a0a28582a0a28582a0a28582a0a293a25193a851a8) = box17503_1_gram970_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa28551a454a182a0a28582a0a28582a0a28582a0a28582a0a28582a0a293a25193a851a8 box17503_1_gram970_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa28551a454a182a0a28582a0a28582a0a28582a0 box17503_1_gram970_run8_eq (box17503_1_gram970_run16_eq))

private def box17503_1_gram970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram970_run16 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram970_left : Option (Grid 11) := box17503_1_gram970_leftRows.map Grid.ofRows
private theorem box17503_1_gram970_left_eq : splitChild? row17503Orientation.signs box17503_1_gram970_run16 0 0 1 8 (157490653191744) false = box17503_1_gram970_left := by decide +kernel

private def box17503_1_gram970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram970_run16 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram970_right : Option (Grid 11) := box17503_1_gram970_rightRows.map Grid.ofRows
private theorem box17503_1_gram970_right_eq : splitChild? row17503Orientation.signs box17503_1_gram970_run16 0 0 1 8 (157490653191744) true = box17503_1_gram970_right := by decide +kernel

private def box17503_1_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram970_left.bind (run row17503Orientation.signs 8 0x312032a993a821a5a293a943a3814381))).map Grid.toRows)
private def box17503_1_gram971_run0 : Option (Grid 11) := box17503_1_gram971_run0Rows.map Grid.ofRows
private theorem box17503_1_gram971_run0_eq : (box17503_1_gram970_left.bind (run row17503Orientation.signs 8 0x312032a993a821a5a293a943a3814381)) = box17503_1_gram971_run0 := by decide +kernel

private theorem box17503_1_gram971_run : box17503_1_gram970_left.bind (run row17503Orientation.signs 8 0x312032a993a821a5a293a943a3814381) = box17503_1_gram971_run0 :=
  box17503_1_gram971_run0_eq

def box17503_1_gram971 : Tree 11 := .close 8 0x312032a993a821a5a293a943a3814381
private theorem box17503_1_gram971_checked : box17503_1_gram971.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram970_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram971_run (by decide +kernel)

private def box17503_1_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram970_right.bind (run row17503Orientation.signs 7 0x312032a921a5a293a943a3814381))).map Grid.toRows)
private def box17503_1_gram972_run0 : Option (Grid 11) := box17503_1_gram972_run0Rows.map Grid.ofRows
private theorem box17503_1_gram972_run0_eq : (box17503_1_gram970_right.bind (run row17503Orientation.signs 7 0x312032a921a5a293a943a3814381)) = box17503_1_gram972_run0 := by decide +kernel

private theorem box17503_1_gram972_run : box17503_1_gram970_right.bind (run row17503Orientation.signs 7 0x312032a921a5a293a943a3814381) = box17503_1_gram972_run0 :=
  box17503_1_gram972_run0_eq

def box17503_1_gram972 : Tree 11 := .close 7 0x312032a921a5a293a943a3814381
private theorem box17503_1_gram972_checked : box17503_1_gram972.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram970_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram972_run (by decide +kernel)

def box17503_1_gram970 : Tree 11 := .split 18 0xa28551a454a182a0a28582a0a28582a0a28582a0a28582a0a28582a0a293a25193a851a8 1 8 (157490653191744) box17503_1_gram971 box17503_1_gram972
private theorem box17503_1_gram970_checked : box17503_1_gram970.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram969_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram970_run box17503_1_gram970_left_eq box17503_1_gram970_right_eq box17503_1_gram971_checked box17503_1_gram972_checked

private def box17503_1_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram969_right.bind (run row17503Orientation.signs 8 0x93213290213032853294905250a14351425182a0214092a8928551a4a254954354a1425140515341503182a093a891a890a842a551a4a293a94354a1a251a31095a893a853a851a8a081))).map Grid.toRows)
private def box17503_1_gram973_run0 : Option (Grid 11) := box17503_1_gram973_run0Rows.map Grid.ofRows
private theorem box17503_1_gram973_run0_eq : (box17503_1_gram969_right.bind (run row17503Orientation.signs 8 0x93213290213032853294905250a14351425182a0214092a8928551a4a254954354a1425140515341503182a093a891a890a842a551a4a293a94354a1a251a31095a893a853a851a8a081)) = box17503_1_gram973_run0 := by decide +kernel

private def box17503_1_gram973_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram973_run0.bind (run row17503Orientation.signs 8 0x93213290213032853294905250a14351425182a0214092a8928551a4a254954354a1425140515341503182a093a891a890a842a551a4a293a943))).map Grid.toRows)
private def box17503_1_gram973_run8 : Option (Grid 11) := box17503_1_gram973_run8Rows.map Grid.ofRows
private theorem box17503_1_gram973_run8_eq : (box17503_1_gram973_run0.bind (run row17503Orientation.signs 8 0x93213290213032853294905250a14351425182a0214092a8928551a4a254954354a1425140515341503182a093a891a890a842a551a4a293a943)) = box17503_1_gram973_run8 := by decide +kernel

private def box17503_1_gram973_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram973_run8.bind (run row17503Orientation.signs 8 0x93213290213032853294905250a14351425182a0214092a8928551a4a254954354a14251405153415031))).map Grid.toRows)
private def box17503_1_gram973_run16 : Option (Grid 11) := box17503_1_gram973_run16Rows.map Grid.ofRows
private theorem box17503_1_gram973_run16_eq : (box17503_1_gram973_run8.bind (run row17503Orientation.signs 8 0x93213290213032853294905250a14351425182a0214092a8928551a4a254954354a14251405153415031)) = box17503_1_gram973_run16 := by decide +kernel

private def box17503_1_gram973_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram973_run16.bind (run row17503Orientation.signs 8 0x93213290213032853294905250a14351425182a0214092a89285))).map Grid.toRows)
private def box17503_1_gram973_run24 : Option (Grid 11) := box17503_1_gram973_run24Rows.map Grid.ofRows
private theorem box17503_1_gram973_run24_eq : (box17503_1_gram973_run16.bind (run row17503Orientation.signs 8 0x93213290213032853294905250a14351425182a0214092a89285)) = box17503_1_gram973_run24 := by decide +kernel

private def box17503_1_gram973_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram973_run24.bind (run row17503Orientation.signs 5 0x93213290213032853294))).map Grid.toRows)
private def box17503_1_gram973_run32 : Option (Grid 11) := box17503_1_gram973_run32Rows.map Grid.ofRows
private theorem box17503_1_gram973_run32_eq : (box17503_1_gram973_run24.bind (run row17503Orientation.signs 5 0x93213290213032853294)) = box17503_1_gram973_run32 := by decide +kernel

private theorem box17503_1_gram973_run : box17503_1_gram969_right.bind (run row17503Orientation.signs 37 0x93213290213032853294905250a14351425182a0214092a8928551a4a254954354a1425140515341503182a093a891a890a842a551a4a293a94354a1a251a31095a893a853a851a8a081) = box17503_1_gram973_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x93213290213032853294905250a14351425182a0214092a8928551a4a254954354a1425140515341503182a093a891a890a842a551a4a293a94354a1a251a31095a893a853a851a8a081 box17503_1_gram973_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x93213290213032853294905250a14351425182a0214092a8928551a4a254954354a1425140515341503182a093a891a890a842a551a4a293a943 box17503_1_gram973_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x93213290213032853294905250a14351425182a0214092a8928551a4a254954354a14251405153415031 box17503_1_gram973_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x93213290213032853294905250a14351425182a0214092a89285 box17503_1_gram973_run24_eq (box17503_1_gram973_run32_eq))))

def box17503_1_gram973 : Tree 11 := .close 37 0x93213290213032853294905250a14351425182a0214092a8928551a4a254954354a1425140515341503182a093a891a890a842a551a4a293a94354a1a251a31095a893a853a851a8a081
private theorem box17503_1_gram973_checked : box17503_1_gram973.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram969_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram973_run (by decide +kernel)

def box17503_1_gram969 : Tree 11 := .split 10 0x51a454a150a151a4a94354a1a31093a851a8a041 8 10 (-692250876852) box17503_1_gram970 box17503_1_gram973
private theorem box17503_1_gram969_checked : box17503_1_gram969.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram961_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram969_run box17503_1_gram969_left_eq box17503_1_gram969_right_eq box17503_1_gram970_checked box17503_1_gram973_checked

def box17503_1_gram961 : Tree 11 := .split 15 0xa94191a4918393a8a94191a4a941903191839381918393814381a0818031 1 10 (182118449849976) box17503_1_gram962 box17503_1_gram969
private theorem box17503_1_gram961_checked : box17503_1_gram961.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram960_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram961_run box17503_1_gram961_left_eq box17503_1_gram961_right_eq box17503_1_gram962_checked box17503_1_gram969_checked

private def box17503_1_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram960_right.bind (run row17503Orientation.signs 8 0x93a891a451a4918354a1a94193a891a451a454a1a94191a451a49183a34193a84381a94184a591a4918354a19381a94151a89183a0838031))).map Grid.toRows)
private def box17503_1_gram974_run0 : Option (Grid 11) := box17503_1_gram974_run0Rows.map Grid.ofRows
private theorem box17503_1_gram974_run0_eq : (box17503_1_gram960_right.bind (run row17503Orientation.signs 8 0x93a891a451a4918354a1a94193a891a451a454a1a94191a451a49183a34193a84381a94184a591a4918354a19381a94151a89183a0838031)) = box17503_1_gram974_run0 := by decide +kernel

private def box17503_1_gram974_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram974_run0.bind (run row17503Orientation.signs 8 0x93a891a451a4918354a1a94193a891a451a454a1a94191a451a49183a34193a84381a94184a591a4))).map Grid.toRows)
private def box17503_1_gram974_run8 : Option (Grid 11) := box17503_1_gram974_run8Rows.map Grid.ofRows
private theorem box17503_1_gram974_run8_eq : (box17503_1_gram974_run0.bind (run row17503Orientation.signs 8 0x93a891a451a4918354a1a94193a891a451a454a1a94191a451a49183a34193a84381a94184a591a4)) = box17503_1_gram974_run8 := by decide +kernel

private def box17503_1_gram974_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram974_run8.bind (run row17503Orientation.signs 8 0x93a891a451a4918354a1a94193a891a451a454a1a94191a4))).map Grid.toRows)
private def box17503_1_gram974_run16 : Option (Grid 11) := box17503_1_gram974_run16Rows.map Grid.ofRows
private theorem box17503_1_gram974_run16_eq : (box17503_1_gram974_run8.bind (run row17503Orientation.signs 8 0x93a891a451a4918354a1a94193a891a451a454a1a94191a4)) = box17503_1_gram974_run16 := by decide +kernel

private def box17503_1_gram974_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram974_run16.bind (run row17503Orientation.signs 4 0x93a891a451a49183))).map Grid.toRows)
private def box17503_1_gram974_run24 : Option (Grid 11) := box17503_1_gram974_run24Rows.map Grid.ofRows
private theorem box17503_1_gram974_run24_eq : (box17503_1_gram974_run16.bind (run row17503Orientation.signs 4 0x93a891a451a49183)) = box17503_1_gram974_run24 := by decide +kernel

private theorem box17503_1_gram974_run : box17503_1_gram960_right.bind (run row17503Orientation.signs 28 0x93a891a451a4918354a1a94193a891a451a454a1a94191a451a49183a34193a84381a94184a591a4918354a19381a94151a89183a0838031) = box17503_1_gram974_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x93a891a451a4918354a1a94193a891a451a454a1a94191a451a49183a34193a84381a94184a591a4918354a19381a94151a89183a0838031 box17503_1_gram974_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x93a891a451a4918354a1a94193a891a451a454a1a94191a451a49183a34193a84381a94184a591a4 box17503_1_gram974_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x93a891a451a4918354a1a94193a891a451a454a1a94191a4 box17503_1_gram974_run16_eq (box17503_1_gram974_run24_eq)))

private def box17503_1_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram974_run24 0 0 1 10 (182118449849976) false).map Grid.toRows)
private def box17503_1_gram974_left : Option (Grid 11) := box17503_1_gram974_leftRows.map Grid.ofRows
private theorem box17503_1_gram974_left_eq : splitChild? row17503Orientation.signs box17503_1_gram974_run24 0 0 1 10 (182118449849976) false = box17503_1_gram974_left := by decide +kernel

private def box17503_1_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram974_run24 0 0 1 10 (182118449849976) true).map Grid.toRows)
private def box17503_1_gram974_right : Option (Grid 11) := box17503_1_gram974_rightRows.map Grid.ofRows
private theorem box17503_1_gram974_right_eq : splitChild? row17503Orientation.signs box17503_1_gram974_run24 0 0 1 10 (182118449849976) true = box17503_1_gram974_right := by decide +kernel

private def box17503_1_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram974_left.bind (run row17503Orientation.signs 8 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a150814251a9419541503182a5928591a451a4918354a1a251a941954193a882a591a451a4918354a1a251a94193a851a891a451a4918354a1a9419031))).map Grid.toRows)
private def box17503_1_gram975_run0 : Option (Grid 11) := box17503_1_gram975_run0Rows.map Grid.ofRows
private theorem box17503_1_gram975_run0_eq : (box17503_1_gram974_left.bind (run row17503Orientation.signs 8 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a150814251a9419541503182a5928591a451a4918354a1a251a941954193a882a591a451a4918354a1a251a94193a851a891a451a4918354a1a9419031)) = box17503_1_gram975_run0 := by decide +kernel

private def box17503_1_gram975_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram975_run0.bind (run row17503Orientation.signs 8 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a150814251a9419541503182a5928591a451a4918354a1a251a941954193a882a591a451a4918354a1a251a941))).map Grid.toRows)
private def box17503_1_gram975_run8 : Option (Grid 11) := box17503_1_gram975_run8Rows.map Grid.ofRows
private theorem box17503_1_gram975_run8_eq : (box17503_1_gram975_run0.bind (run row17503Orientation.signs 8 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a150814251a9419541503182a5928591a451a4918354a1a251a941954193a882a591a451a4918354a1a251a941)) = box17503_1_gram975_run8 := by decide +kernel

private def box17503_1_gram975_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram975_run8.bind (run row17503Orientation.signs 8 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a150814251a9419541503182a5928591a451a4918354a1a251a9419541))).map Grid.toRows)
private def box17503_1_gram975_run16 : Option (Grid 11) := box17503_1_gram975_run16Rows.map Grid.ofRows
private theorem box17503_1_gram975_run16_eq : (box17503_1_gram975_run8.bind (run row17503Orientation.signs 8 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a150814251a9419541503182a5928591a451a4918354a1a251a9419541)) = box17503_1_gram975_run16 := by decide +kernel

private def box17503_1_gram975_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram975_run16.bind (run row17503Orientation.signs 8 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a150814251a9419541503182a5))).map Grid.toRows)
private def box17503_1_gram975_run24 : Option (Grid 11) := box17503_1_gram975_run24Rows.map Grid.ofRows
private theorem box17503_1_gram975_run24_eq : (box17503_1_gram975_run16.bind (run row17503Orientation.signs 8 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a150814251a9419541503182a5)) = box17503_1_gram975_run24 := by decide +kernel

private def box17503_1_gram975_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram975_run24.bind (run row17503Orientation.signs 8 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293))).map Grid.toRows)
private def box17503_1_gram975_run32 : Option (Grid 11) := box17503_1_gram975_run32Rows.map Grid.ofRows
private theorem box17503_1_gram975_run32_eq : (box17503_1_gram975_run24.bind (run row17503Orientation.signs 8 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293)) = box17503_1_gram975_run32 := by decide +kernel

private def box17503_1_gram975_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram975_run32.bind (run row17503Orientation.signs 8 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a9419541a041503182a021409130a31093a8))).map Grid.toRows)
private def box17503_1_gram975_run40 : Option (Grid 11) := box17503_1_gram975_run40Rows.map Grid.ofRows
private theorem box17503_1_gram975_run40_eq : (box17503_1_gram975_run32.bind (run row17503Orientation.signs 8 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a9419541a041503182a021409130a31093a8)) = box17503_1_gram975_run40 := by decide +kernel

private def box17503_1_gram975_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram975_run40.bind (run row17503Orientation.signs 8 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a941))).map Grid.toRows)
private def box17503_1_gram975_run48 : Option (Grid 11) := box17503_1_gram975_run48Rows.map Grid.ofRows
private theorem box17503_1_gram975_run48_eq : (box17503_1_gram975_run40.bind (run row17503Orientation.signs 8 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a941)) = box17503_1_gram975_run48 := by decide +kernel

private def box17503_1_gram975_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram975_run48.bind (run row17503Orientation.signs 8 0xa932a251a94121a032909130a31093a890a8))).map Grid.toRows)
private def box17503_1_gram975_run56 : Option (Grid 11) := box17503_1_gram975_run56Rows.map Grid.ofRows
private theorem box17503_1_gram975_run56_eq : (box17503_1_gram975_run48.bind (run row17503Orientation.signs 8 0xa932a251a94121a032909130a31093a890a8)) = box17503_1_gram975_run56 := by decide +kernel

private def box17503_1_gram975_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram975_run56.bind (run row17503Orientation.signs 1 0xa932))).map Grid.toRows)
private def box17503_1_gram975_run64 : Option (Grid 11) := box17503_1_gram975_run64Rows.map Grid.ofRows
private theorem box17503_1_gram975_run64_eq : (box17503_1_gram975_run56.bind (run row17503Orientation.signs 1 0xa932)) = box17503_1_gram975_run64 := by decide +kernel

private theorem box17503_1_gram975_run : box17503_1_gram974_left.bind (run row17503Orientation.signs 65 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a150814251a9419541503182a5928591a451a4918354a1a251a941954193a882a591a451a4918354a1a251a94193a851a891a451a4918354a1a9419031) = box17503_1_gram975_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a150814251a9419541503182a5928591a451a4918354a1a251a941954193a882a591a451a4918354a1a251a94193a851a891a451a4918354a1a9419031 box17503_1_gram975_run0_eq (run_from_eq row17503Orientation.signs 8 49 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a150814251a9419541503182a5928591a451a4918354a1a251a941954193a882a591a451a4918354a1a251a941 box17503_1_gram975_run8_eq (run_from_eq row17503Orientation.signs 8 41 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a150814251a9419541503182a5928591a451a4918354a1a251a9419541 box17503_1_gram975_run16_eq (run_from_eq row17503Orientation.signs 8 33 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a150814251a9419541503182a5 box17503_1_gram975_run24_eq (run_from_eq row17503Orientation.signs 8 25 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293 box17503_1_gram975_run32_eq (run_from_eq row17503Orientation.signs 8 17 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a9419541a041503182a021409130a31093a8 box17503_1_gram975_run40_eq (run_from_eq row17503Orientation.signs 8 9 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a941 box17503_1_gram975_run48_eq (run_from_eq row17503Orientation.signs 8 1 0xa932a251a94121a032909130a31093a890a8 box17503_1_gram975_run56_eq (box17503_1_gram975_run64_eq))))))))

def box17503_1_gram975 : Tree 11 := .close 65 0xa932a251a94121a032909130a31093a890a8a098928591a4a293905250a1a251a9419541a041503182a021409130a31093a890a8a098409884a5928591a451a4a293905254a150814251a9419541503182a5928591a451a4918354a1a251a941954193a882a591a451a4918354a1a251a94193a851a891a451a4918354a1a9419031
private theorem box17503_1_gram975_checked : box17503_1_gram975.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram974_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram975_run (by decide +kernel)

private def box17503_1_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram974_right.bind (run row17503Orientation.signs 4 0x108551a454a151a4))).map Grid.toRows)
private def box17503_1_gram976_run0 : Option (Grid 11) := box17503_1_gram976_run0Rows.map Grid.ofRows
private theorem box17503_1_gram976_run0_eq : (box17503_1_gram974_right.bind (run row17503Orientation.signs 4 0x108551a454a151a4)) = box17503_1_gram976_run0 := by decide +kernel

private theorem box17503_1_gram976_run : box17503_1_gram974_right.bind (run row17503Orientation.signs 4 0x108551a454a151a4) = box17503_1_gram976_run0 :=
  box17503_1_gram976_run0_eq

def box17503_1_gram976 : Tree 11 := .close 4 0x108551a454a151a4
private theorem box17503_1_gram976_checked : box17503_1_gram976.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram974_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram976_run (by decide +kernel)

def box17503_1_gram974 : Tree 11 := .split 28 0x93a891a451a4918354a1a94193a891a451a454a1a94191a451a49183a34193a84381a94184a591a4918354a19381a94151a89183a0838031 1 10 (182118449849976) box17503_1_gram975 box17503_1_gram976
private theorem box17503_1_gram974_checked : box17503_1_gram974.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram960_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram974_run box17503_1_gram974_left_eq box17503_1_gram974_right_eq box17503_1_gram975_checked box17503_1_gram976_checked

def box17503_1_gram960 : Tree 11 := .split 9 0x84a554a151a454a151a453a851a891a4a083 1 8 (170019590148610) box17503_1_gram961 box17503_1_gram974
private theorem box17503_1_gram960_checked : box17503_1_gram960.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram940_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram960_run box17503_1_gram960_left_eq box17503_1_gram960_right_eq box17503_1_gram961_checked box17503_1_gram974_checked

def box17503_1_gram940 : Tree 11 := .split 2 0xa371a041 8 10 (-13651265089218) box17503_1_gram941 box17503_1_gram960
theorem box17503_1_gram940_checked : box17503_1_gram940.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram894_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram940_run box17503_1_gram940_left_eq box17503_1_gram940_right_eq box17503_1_gram941_checked box17503_1_gram960_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_5_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1192_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_5_gram1252_run0 : Option (Grid 11) := box17503_5_gram1252_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1252_run0_eq : (box17503_5_gram1192_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_5_gram1252_run0 := by decide +kernel

private theorem box17503_5_gram1252_run : box17503_5_gram1192_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_5_gram1252_run0 :=
  box17503_5_gram1252_run0_eq

private def box17503_5_gram1252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1252_run0 0 0 8 10 (-18046266511060) false).map Grid.toRows)
private def box17503_5_gram1252_left : Option (Grid 11) := box17503_5_gram1252_leftRows.map Grid.ofRows
private theorem box17503_5_gram1252_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1252_run0 0 0 8 10 (-18046266511060) false = box17503_5_gram1252_left := by decide +kernel

private def box17503_5_gram1252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1252_run0 0 0 8 10 (-18046266511060) true).map Grid.toRows)
private def box17503_5_gram1252_right : Option (Grid 11) := box17503_5_gram1252_rightRows.map Grid.ofRows
private theorem box17503_5_gram1252_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1252_run0 0 0 8 10 (-18046266511060) true = box17503_5_gram1252_right := by decide +kernel

private theorem box17503_5_gram1253_run : box17503_5_gram1252_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram1252_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram1252_left

private def box17503_5_gram1253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1252_left 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram1253_left : Option (Grid 11) := box17503_5_gram1253_leftRows.map Grid.ofRows
private theorem box17503_5_gram1253_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1252_left 0 0 1 8 (172069478299726) false = box17503_5_gram1253_left := by decide +kernel

private def box17503_5_gram1253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1252_left 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram1253_right : Option (Grid 11) := box17503_5_gram1253_rightRows.map Grid.ofRows
private theorem box17503_5_gram1253_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1252_left 0 0 1 8 (172069478299726) true = box17503_5_gram1253_right := by decide +kernel

private def box17503_5_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1253_left.bind (run row17503Orientation.signs 8 0x91a451a454a151a454a151a451a88031))).map Grid.toRows)
private def box17503_5_gram1254_run0 : Option (Grid 11) := box17503_5_gram1254_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1254_run0_eq : (box17503_5_gram1253_left.bind (run row17503Orientation.signs 8 0x91a451a454a151a454a151a451a88031)) = box17503_5_gram1254_run0 := by decide +kernel

private theorem box17503_5_gram1254_run : box17503_5_gram1253_left.bind (run row17503Orientation.signs 8 0x91a451a454a151a454a151a451a88031) = box17503_5_gram1254_run0 :=
  box17503_5_gram1254_run0_eq

private def box17503_5_gram1254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1254_run0 0 0 1 10 (184029020196662) false).map Grid.toRows)
private def box17503_5_gram1254_left : Option (Grid 11) := box17503_5_gram1254_leftRows.map Grid.ofRows
private theorem box17503_5_gram1254_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1254_run0 0 0 1 10 (184029020196662) false = box17503_5_gram1254_left := by decide +kernel

private def box17503_5_gram1254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1254_run0 0 0 1 10 (184029020196662) true).map Grid.toRows)
private def box17503_5_gram1254_right : Option (Grid 11) := box17503_5_gram1254_rightRows.map Grid.ofRows
private theorem box17503_5_gram1254_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1254_run0 0 0 1 10 (184029020196662) true = box17503_5_gram1254_right := by decide +kernel

private def box17503_5_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1254_left.bind (run row17503Orientation.signs 5 0x938184a5918354a1a371))).map Grid.toRows)
private def box17503_5_gram1255_run0 : Option (Grid 11) := box17503_5_gram1255_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1255_run0_eq : (box17503_5_gram1254_left.bind (run row17503Orientation.signs 5 0x938184a5918354a1a371)) = box17503_5_gram1255_run0 := by decide +kernel

private theorem box17503_5_gram1255_run : box17503_5_gram1254_left.bind (run row17503Orientation.signs 5 0x938184a5918354a1a371) = box17503_5_gram1255_run0 :=
  box17503_5_gram1255_run0_eq

private def box17503_5_gram1255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1255_run0 0 0 8 10 (-30814170640722) false).map Grid.toRows)
private def box17503_5_gram1255_left : Option (Grid 11) := box17503_5_gram1255_leftRows.map Grid.ofRows
private theorem box17503_5_gram1255_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1255_run0 0 0 8 10 (-30814170640722) false = box17503_5_gram1255_left := by decide +kernel

private def box17503_5_gram1255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1255_run0 0 0 8 10 (-30814170640722) true).map Grid.toRows)
private def box17503_5_gram1255_right : Option (Grid 11) := box17503_5_gram1255_rightRows.map Grid.ofRows
private theorem box17503_5_gram1255_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1255_run0 0 0 8 10 (-30814170640722) true = box17503_5_gram1255_right := by decide +kernel

private def box17503_5_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1255_left.bind (run row17503Orientation.signs 8 0x51a454a1a25193a851a454a1a94191a451a4a94191a851a8))).map Grid.toRows)
private def box17503_5_gram1256_run0 : Option (Grid 11) := box17503_5_gram1256_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1256_run0_eq : (box17503_5_gram1255_left.bind (run row17503Orientation.signs 8 0x51a454a1a25193a851a454a1a94191a451a4a94191a851a8)) = box17503_5_gram1256_run0 := by decide +kernel

private def box17503_5_gram1256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1256_run0.bind (run row17503Orientation.signs 4 0x51a454a1a25193a8))).map Grid.toRows)
private def box17503_5_gram1256_run8 : Option (Grid 11) := box17503_5_gram1256_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1256_run8_eq : (box17503_5_gram1256_run0.bind (run row17503Orientation.signs 4 0x51a454a1a25193a8)) = box17503_5_gram1256_run8 := by decide +kernel

private theorem box17503_5_gram1256_run : box17503_5_gram1255_left.bind (run row17503Orientation.signs 12 0x51a454a1a25193a851a454a1a94191a451a4a94191a851a8) = box17503_5_gram1256_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x51a454a1a25193a851a454a1a94191a451a4a94191a851a8 box17503_5_gram1256_run0_eq (box17503_5_gram1256_run8_eq)

private def box17503_5_gram1256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1256_run8 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram1256_left : Option (Grid 11) := box17503_5_gram1256_leftRows.map Grid.ofRows
private theorem box17503_5_gram1256_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1256_run8 0 0 1 8 (159705755286427) false = box17503_5_gram1256_left := by decide +kernel

private def box17503_5_gram1256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1256_run8 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram1256_right : Option (Grid 11) := box17503_5_gram1256_rightRows.map Grid.ofRows
private theorem box17503_5_gram1256_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1256_run8 0 0 1 8 (159705755286427) true = box17503_5_gram1256_right := by decide +kernel

private def box17503_5_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1256_left.bind (run row17503Orientation.signs 8 0x321032a921a8a2988295a285928582a02130321032a995a893a8a285a293a9439543438182a0215093a853a850a8a94384a150a1a3814381a0818031))).map Grid.toRows)
private def box17503_5_gram1257_run0 : Option (Grid 11) := box17503_5_gram1257_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1257_run0_eq : (box17503_5_gram1256_left.bind (run row17503Orientation.signs 8 0x321032a921a8a2988295a285928582a02130321032a995a893a8a285a293a9439543438182a0215093a853a850a8a94384a150a1a3814381a0818031)) = box17503_5_gram1257_run0 := by decide +kernel

private def box17503_5_gram1257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1257_run0.bind (run row17503Orientation.signs 8 0x321032a921a8a2988295a285928582a02130321032a995a893a8a285a293a9439543438182a0215093a853a8))).map Grid.toRows)
private def box17503_5_gram1257_run8 : Option (Grid 11) := box17503_5_gram1257_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1257_run8_eq : (box17503_5_gram1257_run0.bind (run row17503Orientation.signs 8 0x321032a921a8a2988295a285928582a02130321032a995a893a8a285a293a9439543438182a0215093a853a8)) = box17503_5_gram1257_run8 := by decide +kernel

private def box17503_5_gram1257_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1257_run8.bind (run row17503Orientation.signs 8 0x321032a921a8a2988295a285928582a02130321032a995a893a8a285))).map Grid.toRows)
private def box17503_5_gram1257_run16 : Option (Grid 11) := box17503_5_gram1257_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1257_run16_eq : (box17503_5_gram1257_run8.bind (run row17503Orientation.signs 8 0x321032a921a8a2988295a285928582a02130321032a995a893a8a285)) = box17503_5_gram1257_run16 := by decide +kernel

private def box17503_5_gram1257_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1257_run16.bind (run row17503Orientation.signs 6 0x321032a921a8a2988295a285))).map Grid.toRows)
private def box17503_5_gram1257_run24 : Option (Grid 11) := box17503_5_gram1257_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1257_run24_eq : (box17503_5_gram1257_run16.bind (run row17503Orientation.signs 6 0x321032a921a8a2988295a285)) = box17503_5_gram1257_run24 := by decide +kernel

private theorem box17503_5_gram1257_run : box17503_5_gram1256_left.bind (run row17503Orientation.signs 30 0x321032a921a8a2988295a285928582a02130321032a995a893a8a285a293a9439543438182a0215093a853a850a8a94384a150a1a3814381a0818031) = box17503_5_gram1257_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x321032a921a8a2988295a285928582a02130321032a995a893a8a285a293a9439543438182a0215093a853a850a8a94384a150a1a3814381a0818031 box17503_5_gram1257_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a921a8a2988295a285928582a02130321032a995a893a8a285a293a9439543438182a0215093a853a8 box17503_5_gram1257_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a8a2988295a285928582a02130321032a995a893a8a285 box17503_5_gram1257_run16_eq (box17503_5_gram1257_run24_eq)))

def box17503_5_gram1257 : Tree 11 := .close 30 0x321032a921a8a2988295a285928582a02130321032a995a893a8a285a293a9439543438182a0215093a853a850a8a94384a150a1a3814381a0818031
private theorem box17503_5_gram1257_checked : box17503_5_gram1257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1256_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1257_run (by decide +kernel)

private def box17503_5_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1256_right.bind (run row17503Orientation.signs 8 0x321021a5329492a3a29342512130321032a993a842a5a293a94354a14381a251215093a851a850a8a083a94384a150a1a3814381a0818031))).map Grid.toRows)
private def box17503_5_gram1258_run0 : Option (Grid 11) := box17503_5_gram1258_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1258_run0_eq : (box17503_5_gram1256_right.bind (run row17503Orientation.signs 8 0x321021a5329492a3a29342512130321032a993a842a5a293a94354a14381a251215093a851a850a8a083a94384a150a1a3814381a0818031)) = box17503_5_gram1258_run0 := by decide +kernel

private def box17503_5_gram1258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1258_run0.bind (run row17503Orientation.signs 8 0x321021a5329492a3a29342512130321032a993a842a5a293a94354a14381a251215093a851a850a8))).map Grid.toRows)
private def box17503_5_gram1258_run8 : Option (Grid 11) := box17503_5_gram1258_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1258_run8_eq : (box17503_5_gram1258_run0.bind (run row17503Orientation.signs 8 0x321021a5329492a3a29342512130321032a993a842a5a293a94354a14381a251215093a851a850a8)) = box17503_5_gram1258_run8 := by decide +kernel

private def box17503_5_gram1258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1258_run8.bind (run row17503Orientation.signs 8 0x321021a5329492a3a29342512130321032a993a842a5a293))).map Grid.toRows)
private def box17503_5_gram1258_run16 : Option (Grid 11) := box17503_5_gram1258_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1258_run16_eq : (box17503_5_gram1258_run8.bind (run row17503Orientation.signs 8 0x321021a5329492a3a29342512130321032a993a842a5a293)) = box17503_5_gram1258_run16 := by decide +kernel

private def box17503_5_gram1258_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1258_run16.bind (run row17503Orientation.signs 4 0x321021a5329492a3))).map Grid.toRows)
private def box17503_5_gram1258_run24 : Option (Grid 11) := box17503_5_gram1258_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1258_run24_eq : (box17503_5_gram1258_run16.bind (run row17503Orientation.signs 4 0x321021a5329492a3)) = box17503_5_gram1258_run24 := by decide +kernel

private theorem box17503_5_gram1258_run : box17503_5_gram1256_right.bind (run row17503Orientation.signs 28 0x321021a5329492a3a29342512130321032a993a842a5a293a94354a14381a251215093a851a850a8a083a94384a150a1a3814381a0818031) = box17503_5_gram1258_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321021a5329492a3a29342512130321032a993a842a5a293a94354a14381a251215093a851a850a8a083a94384a150a1a3814381a0818031 box17503_5_gram1258_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321021a5329492a3a29342512130321032a993a842a5a293a94354a14381a251215093a851a850a8 box17503_5_gram1258_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a5329492a3a29342512130321032a993a842a5a293 box17503_5_gram1258_run16_eq (box17503_5_gram1258_run24_eq)))

def box17503_5_gram1258 : Tree 11 := .close 28 0x321021a5329492a3a29342512130321032a993a842a5a293a94354a14381a251215093a851a850a8a083a94384a150a1a3814381a0818031
private theorem box17503_5_gram1258_checked : box17503_5_gram1258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1256_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1258_run (by decide +kernel)

def box17503_5_gram1256 : Tree 11 := .split 12 0x51a454a1a25193a851a454a1a94191a451a4a94191a851a8 1 8 (159705755286427) box17503_5_gram1257 box17503_5_gram1258
private theorem box17503_5_gram1256_checked : box17503_5_gram1256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1255_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1256_run box17503_5_gram1256_left_eq box17503_5_gram1256_right_eq box17503_5_gram1257_checked box17503_5_gram1258_checked

private def box17503_5_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1255_right.bind (run row17503Orientation.signs 8 0x93a8a251a94191a451a454a1a94191a451a4918354a1a94151a8))).map Grid.toRows)
private def box17503_5_gram1259_run0 : Option (Grid 11) := box17503_5_gram1259_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1259_run0_eq : (box17503_5_gram1255_right.bind (run row17503Orientation.signs 8 0x93a8a251a94191a451a454a1a94191a451a4918354a1a94151a8)) = box17503_5_gram1259_run0 := by decide +kernel

private def box17503_5_gram1259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1259_run0.bind (run row17503Orientation.signs 5 0x93a8a251a94191a451a4))).map Grid.toRows)
private def box17503_5_gram1259_run8 : Option (Grid 11) := box17503_5_gram1259_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1259_run8_eq : (box17503_5_gram1259_run0.bind (run row17503Orientation.signs 5 0x93a8a251a94191a451a4)) = box17503_5_gram1259_run8 := by decide +kernel

private theorem box17503_5_gram1259_run : box17503_5_gram1255_right.bind (run row17503Orientation.signs 13 0x93a8a251a94191a451a454a1a94191a451a4918354a1a94151a8) = box17503_5_gram1259_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93a8a251a94191a451a454a1a94191a451a4918354a1a94151a8 box17503_5_gram1259_run0_eq (box17503_5_gram1259_run8_eq)

private def box17503_5_gram1259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1259_run8 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram1259_left : Option (Grid 11) := box17503_5_gram1259_leftRows.map Grid.ofRows
private theorem box17503_5_gram1259_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1259_run8 0 0 1 8 (159705755286427) false = box17503_5_gram1259_left := by decide +kernel

private def box17503_5_gram1259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1259_run8 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram1259_right : Option (Grid 11) := box17503_5_gram1259_rightRows.map Grid.ofRows
private theorem box17503_5_gram1259_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1259_run8 0 0 1 8 (159705755286427) true = box17503_5_gram1259_right := by decide +kernel

private def box17503_5_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1259_left.bind (run row17503Orientation.signs 8 0x80944093905293a892a8a2859285a94395434381408182a093a853a850a8a94384a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_5_gram1260_run0 : Option (Grid 11) := box17503_5_gram1260_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1260_run0_eq : (box17503_5_gram1259_left.bind (run row17503Orientation.signs 8 0x80944093905293a892a8a2859285a94395434381408182a093a853a850a8a94384a1a3814381a081508190318031)) = box17503_5_gram1260_run0 := by decide +kernel

private def box17503_5_gram1260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1260_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892a8a2859285a94395434381408182a093a853a850a8))).map Grid.toRows)
private def box17503_5_gram1260_run8 : Option (Grid 11) := box17503_5_gram1260_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1260_run8_eq : (box17503_5_gram1260_run0.bind (run row17503Orientation.signs 8 0x80944093905293a892a8a2859285a94395434381408182a093a853a850a8)) = box17503_5_gram1260_run8 := by decide +kernel

private def box17503_5_gram1260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1260_run8.bind (run row17503Orientation.signs 7 0x80944093905293a892a8a2859285))).map Grid.toRows)
private def box17503_5_gram1260_run16 : Option (Grid 11) := box17503_5_gram1260_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1260_run16_eq : (box17503_5_gram1260_run8.bind (run row17503Orientation.signs 7 0x80944093905293a892a8a2859285)) = box17503_5_gram1260_run16 := by decide +kernel

private theorem box17503_5_gram1260_run : box17503_5_gram1259_left.bind (run row17503Orientation.signs 23 0x80944093905293a892a8a2859285a94395434381408182a093a853a850a8a94384a1a3814381a081508190318031) = box17503_5_gram1260_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x80944093905293a892a8a2859285a94395434381408182a093a853a850a8a94384a1a3814381a081508190318031 box17503_5_gram1260_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x80944093905293a892a8a2859285a94395434381408182a093a853a850a8 box17503_5_gram1260_run8_eq (box17503_5_gram1260_run16_eq))

def box17503_5_gram1260 : Tree 11 := .close 23 0x80944093905293a892a8a2859285a94395434381408182a093a853a850a8a94384a1a3814381a081508190318031
private theorem box17503_5_gram1260_checked : box17503_5_gram1260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1259_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1260_run (by decide +kernel)

private def box17503_5_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1259_right.bind (run row17503Orientation.signs 8 0x841040989052503195a8928551a4a943954354a182a093a853a851a850a8a94384a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_5_gram1261_run0 : Option (Grid 11) := box17503_5_gram1261_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1261_run0_eq : (box17503_5_gram1259_right.bind (run row17503Orientation.signs 8 0x841040989052503195a8928551a4a943954354a182a093a853a851a850a8a94384a140a1a3814381a081508190318031)) = box17503_5_gram1261_run0 := by decide +kernel

private def box17503_5_gram1261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1261_run0.bind (run row17503Orientation.signs 8 0x841040989052503195a8928551a4a943954354a182a093a853a851a850a8a943))).map Grid.toRows)
private def box17503_5_gram1261_run8 : Option (Grid 11) := box17503_5_gram1261_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1261_run8_eq : (box17503_5_gram1261_run0.bind (run row17503Orientation.signs 8 0x841040989052503195a8928551a4a943954354a182a093a853a851a850a8a943)) = box17503_5_gram1261_run8 := by decide +kernel

private def box17503_5_gram1261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1261_run8.bind (run row17503Orientation.signs 8 0x841040989052503195a8928551a4a943))).map Grid.toRows)
private def box17503_5_gram1261_run16 : Option (Grid 11) := box17503_5_gram1261_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1261_run16_eq : (box17503_5_gram1261_run8.bind (run row17503Orientation.signs 8 0x841040989052503195a8928551a4a943)) = box17503_5_gram1261_run16 := by decide +kernel

private theorem box17503_5_gram1261_run : box17503_5_gram1259_right.bind (run row17503Orientation.signs 24 0x841040989052503195a8928551a4a943954354a182a093a853a851a850a8a94384a140a1a3814381a081508190318031) = box17503_5_gram1261_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x841040989052503195a8928551a4a943954354a182a093a853a851a850a8a94384a140a1a3814381a081508190318031 box17503_5_gram1261_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x841040989052503195a8928551a4a943954354a182a093a853a851a850a8a943 box17503_5_gram1261_run8_eq (box17503_5_gram1261_run16_eq))

def box17503_5_gram1261 : Tree 11 := .close 24 0x841040989052503195a8928551a4a943954354a182a093a853a851a850a8a94384a140a1a3814381a081508190318031
private theorem box17503_5_gram1261_checked : box17503_5_gram1261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1259_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1261_run (by decide +kernel)

def box17503_5_gram1259 : Tree 11 := .split 13 0x93a8a251a94191a451a454a1a94191a451a4918354a1a94151a8 1 8 (159705755286427) box17503_5_gram1260 box17503_5_gram1261
private theorem box17503_5_gram1259_checked : box17503_5_gram1259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1255_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1259_run box17503_5_gram1259_left_eq box17503_5_gram1259_right_eq box17503_5_gram1260_checked box17503_5_gram1261_checked

def box17503_5_gram1255 : Tree 11 := .split 5 0x938184a5918354a1a371 8 10 (-30814170640722) box17503_5_gram1256 box17503_5_gram1259
private theorem box17503_5_gram1255_checked : box17503_5_gram1255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1254_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1255_run box17503_5_gram1255_left_eq box17503_5_gram1255_right_eq box17503_5_gram1256_checked box17503_5_gram1259_checked

private def box17503_5_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1254_right.bind (run row17503Orientation.signs 8 0x51a4a94354a193a851a487a3a94354a1a37193a8a94184a591a451a4718354a14381a371a94191a851a884a551a487a387a154a19381a031a310))).map Grid.toRows)
private def box17503_5_gram1262_run0 : Option (Grid 11) := box17503_5_gram1262_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1262_run0_eq : (box17503_5_gram1254_right.bind (run row17503Orientation.signs 8 0x51a4a94354a193a851a487a3a94354a1a37193a8a94184a591a451a4718354a14381a371a94191a851a884a551a487a387a154a19381a031a310)) = box17503_5_gram1262_run0 := by decide +kernel

private def box17503_5_gram1262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1262_run0.bind (run row17503Orientation.signs 8 0x51a4a94354a193a851a487a3a94354a1a37193a8a94184a591a451a4718354a14381a371a94191a851a8))).map Grid.toRows)
private def box17503_5_gram1262_run8 : Option (Grid 11) := box17503_5_gram1262_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1262_run8_eq : (box17503_5_gram1262_run0.bind (run row17503Orientation.signs 8 0x51a4a94354a193a851a487a3a94354a1a37193a8a94184a591a451a4718354a14381a371a94191a851a8)) = box17503_5_gram1262_run8 := by decide +kernel

private def box17503_5_gram1262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1262_run8.bind (run row17503Orientation.signs 8 0x51a4a94354a193a851a487a3a94354a1a37193a8a94184a591a4))).map Grid.toRows)
private def box17503_5_gram1262_run16 : Option (Grid 11) := box17503_5_gram1262_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1262_run16_eq : (box17503_5_gram1262_run8.bind (run row17503Orientation.signs 8 0x51a4a94354a193a851a487a3a94354a1a37193a8a94184a591a4)) = box17503_5_gram1262_run16 := by decide +kernel

private def box17503_5_gram1262_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1262_run16.bind (run row17503Orientation.signs 5 0x51a4a94354a193a851a4))).map Grid.toRows)
private def box17503_5_gram1262_run24 : Option (Grid 11) := box17503_5_gram1262_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1262_run24_eq : (box17503_5_gram1262_run16.bind (run row17503Orientation.signs 5 0x51a4a94354a193a851a4)) = box17503_5_gram1262_run24 := by decide +kernel

private theorem box17503_5_gram1262_run : box17503_5_gram1254_right.bind (run row17503Orientation.signs 29 0x51a4a94354a193a851a487a3a94354a1a37193a8a94184a591a451a4718354a14381a371a94191a851a884a551a487a387a154a19381a031a310) = box17503_5_gram1262_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x51a4a94354a193a851a487a3a94354a1a37193a8a94184a591a451a4718354a14381a371a94191a851a884a551a487a387a154a19381a031a310 box17503_5_gram1262_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x51a4a94354a193a851a487a3a94354a1a37193a8a94184a591a451a4718354a14381a371a94191a851a8 box17503_5_gram1262_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x51a4a94354a193a851a487a3a94354a1a37193a8a94184a591a4 box17503_5_gram1262_run16_eq (box17503_5_gram1262_run24_eq)))

private def box17503_5_gram1262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1262_run24 0 0 8 10 (-30814170640722) false).map Grid.toRows)
private def box17503_5_gram1262_left : Option (Grid 11) := box17503_5_gram1262_leftRows.map Grid.ofRows
private theorem box17503_5_gram1262_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1262_run24 0 0 8 10 (-30814170640722) false = box17503_5_gram1262_left := by decide +kernel

private def box17503_5_gram1262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1262_run24 0 0 8 10 (-30814170640722) true).map Grid.toRows)
private def box17503_5_gram1262_right : Option (Grid 11) := box17503_5_gram1262_rightRows.map Grid.ofRows
private theorem box17503_5_gram1262_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1262_run24 0 0 8 10 (-30814170640722) true = box17503_5_gram1262_right := by decide +kernel

private def box17503_5_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1262_left.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321032a82198a09882a5a285928591a4a2939052a371a94182a0918021509130321050989285a29371839052a251903182a0215095a893a850a891a451a487a395a392a3a293a943504354a14381a371a25193a853a891a851a8718387a184a140a1a081))).map Grid.toRows)
private def box17503_5_gram1263_run0 : Option (Grid 11) := box17503_5_gram1263_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1263_run0_eq : (box17503_5_gram1262_left.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321032a82198a09882a5a285928591a4a2939052a371a94182a0918021509130321050989285a29371839052a251903182a0215095a893a850a891a451a487a395a392a3a293a943504354a14381a371a25193a853a891a851a8718387a184a140a1a081)) = box17503_5_gram1263_run0 := by decide +kernel

private def box17503_5_gram1263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1263_run0.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321032a82198a09882a5a285928591a4a2939052a371a94182a0918021509130321050989285a29371839052a251903182a0215095a893a850a891a451a487a395a392a3a293a943504354a14381a371a25193a8))).map Grid.toRows)
private def box17503_5_gram1263_run8 : Option (Grid 11) := box17503_5_gram1263_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1263_run8_eq : (box17503_5_gram1263_run0.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321032a82198a09882a5a285928591a4a2939052a371a94182a0918021509130321050989285a29371839052a251903182a0215095a893a850a891a451a487a395a392a3a293a943504354a14381a371a25193a8)) = box17503_5_gram1263_run8 := by decide +kernel

private def box17503_5_gram1263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1263_run8.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321032a82198a09882a5a285928591a4a2939052a371a94182a0918021509130321050989285a29371839052a251903182a0215095a893a850a891a451a487a395a392a3))).map Grid.toRows)
private def box17503_5_gram1263_run16 : Option (Grid 11) := box17503_5_gram1263_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1263_run16_eq : (box17503_5_gram1263_run8.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321032a82198a09882a5a285928591a4a2939052a371a94182a0918021509130321050989285a29371839052a251903182a0215095a893a850a891a451a487a395a392a3)) = box17503_5_gram1263_run16 := by decide +kernel

private def box17503_5_gram1263_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1263_run16.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321032a82198a09882a5a285928591a4a2939052a371a94182a0918021509130321050989285a29371839052a251903182a02150))).map Grid.toRows)
private def box17503_5_gram1263_run24 : Option (Grid 11) := box17503_5_gram1263_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1263_run24_eq : (box17503_5_gram1263_run16.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321032a82198a09882a5a285928591a4a2939052a371a94182a0918021509130321050989285a29371839052a251903182a02150)) = box17503_5_gram1263_run24 := by decide +kernel

private def box17503_5_gram1263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1263_run24.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321032a82198a09882a5a285928591a4a2939052a371a94182a091802150913032105098))).map Grid.toRows)
private def box17503_5_gram1263_run32 : Option (Grid 11) := box17503_5_gram1263_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1263_run32_eq : (box17503_5_gram1263_run24.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321032a82198a09882a5a285928591a4a2939052a371a94182a091802150913032105098)) = box17503_5_gram1263_run32 := by decide +kernel

private def box17503_5_gram1263_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1263_run32.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321032a82198a09882a5a285928591a4a2939052))).map Grid.toRows)
private def box17503_5_gram1263_run40 : Option (Grid 11) := box17503_5_gram1263_run40Rows.map Grid.ofRows
private theorem box17503_5_gram1263_run40_eq : (box17503_5_gram1263_run32.bind (run row17503Orientation.signs 8 0xa291a921a28091302130321032a82198a09882a5a285928591a4a2939052)) = box17503_5_gram1263_run40 := by decide +kernel

private def box17503_5_gram1263_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1263_run40.bind (run row17503Orientation.signs 7 0xa291a921a28091302130321032a8))).map Grid.toRows)
private def box17503_5_gram1263_run48 : Option (Grid 11) := box17503_5_gram1263_run48Rows.map Grid.ofRows
private theorem box17503_5_gram1263_run48_eq : (box17503_5_gram1263_run40.bind (run row17503Orientation.signs 7 0xa291a921a28091302130321032a8)) = box17503_5_gram1263_run48 := by decide +kernel

private theorem box17503_5_gram1263_run : box17503_5_gram1262_left.bind (run row17503Orientation.signs 55 0xa291a921a28091302130321032a82198a09882a5a285928591a4a2939052a371a94182a0918021509130321050989285a29371839052a251903182a0215095a893a850a891a451a487a395a392a3a293a943504354a14381a371a25193a853a891a851a8718387a184a140a1a081) = box17503_5_gram1263_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0xa291a921a28091302130321032a82198a09882a5a285928591a4a2939052a371a94182a0918021509130321050989285a29371839052a251903182a0215095a893a850a891a451a487a395a392a3a293a943504354a14381a371a25193a853a891a851a8718387a184a140a1a081 box17503_5_gram1263_run0_eq (run_from_eq row17503Orientation.signs 8 39 0xa291a921a28091302130321032a82198a09882a5a285928591a4a2939052a371a94182a0918021509130321050989285a29371839052a251903182a0215095a893a850a891a451a487a395a392a3a293a943504354a14381a371a25193a8 box17503_5_gram1263_run8_eq (run_from_eq row17503Orientation.signs 8 31 0xa291a921a28091302130321032a82198a09882a5a285928591a4a2939052a371a94182a0918021509130321050989285a29371839052a251903182a0215095a893a850a891a451a487a395a392a3 box17503_5_gram1263_run16_eq (run_from_eq row17503Orientation.signs 8 23 0xa291a921a28091302130321032a82198a09882a5a285928591a4a2939052a371a94182a0918021509130321050989285a29371839052a251903182a02150 box17503_5_gram1263_run24_eq (run_from_eq row17503Orientation.signs 8 15 0xa291a921a28091302130321032a82198a09882a5a285928591a4a2939052a371a94182a091802150913032105098 box17503_5_gram1263_run32_eq (run_from_eq row17503Orientation.signs 8 7 0xa291a921a28091302130321032a82198a09882a5a285928591a4a2939052 box17503_5_gram1263_run40_eq (box17503_5_gram1263_run48_eq))))))

def box17503_5_gram1263 : Tree 11 := .close 55 0xa291a921a28091302130321032a82198a09882a5a285928591a4a2939052a371a94182a0918021509130321050989285a29371839052a251903182a0215095a893a850a891a451a487a395a392a3a293a943504354a14381a371a25193a853a891a851a8718387a184a140a1a081
private theorem box17503_5_gram1263_checked : box17503_5_gram1263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1262_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1263_run (by decide +kernel)

private def box17503_5_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1262_right.bind (run row17503Orientation.signs 7 0x51a454a1a251903193a853a851a8))).map Grid.toRows)
private def box17503_5_gram1264_run0 : Option (Grid 11) := box17503_5_gram1264_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1264_run0_eq : (box17503_5_gram1262_right.bind (run row17503Orientation.signs 7 0x51a454a1a251903193a853a851a8)) = box17503_5_gram1264_run0 := by decide +kernel

private theorem box17503_5_gram1264_run : box17503_5_gram1262_right.bind (run row17503Orientation.signs 7 0x51a454a1a251903193a853a851a8) = box17503_5_gram1264_run0 :=
  box17503_5_gram1264_run0_eq

private def box17503_5_gram1264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1264_run0 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram1264_left : Option (Grid 11) := box17503_5_gram1264_leftRows.map Grid.ofRows
private theorem box17503_5_gram1264_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1264_run0 0 0 1 8 (159705755286427) false = box17503_5_gram1264_left := by decide +kernel

private def box17503_5_gram1264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1264_run0 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram1264_right : Option (Grid 11) := box17503_5_gram1264_rightRows.map Grid.ofRows
private theorem box17503_5_gram1264_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1264_run0 0 0 1 8 (159705755286427) true = box17503_5_gram1264_right := by decide +kernel

private def box17503_5_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1264_left.bind (run row17503Orientation.signs 8 0x84104098905240a195a850a895a392a3a94384a1a381438150818031))).map Grid.toRows)
private def box17503_5_gram1265_run0 : Option (Grid 11) := box17503_5_gram1265_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1265_run0_eq : (box17503_5_gram1264_left.bind (run row17503Orientation.signs 8 0x84104098905240a195a850a895a392a3a94384a1a381438150818031)) = box17503_5_gram1265_run0 := by decide +kernel

private def box17503_5_gram1265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1265_run0.bind (run row17503Orientation.signs 6 0x84104098905240a195a850a8))).map Grid.toRows)
private def box17503_5_gram1265_run8 : Option (Grid 11) := box17503_5_gram1265_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1265_run8_eq : (box17503_5_gram1265_run0.bind (run row17503Orientation.signs 6 0x84104098905240a195a850a8)) = box17503_5_gram1265_run8 := by decide +kernel

private theorem box17503_5_gram1265_run : box17503_5_gram1264_left.bind (run row17503Orientation.signs 14 0x84104098905240a195a850a895a392a3a94384a1a381438150818031) = box17503_5_gram1265_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x84104098905240a195a850a895a392a3a94384a1a381438150818031 box17503_5_gram1265_run0_eq (box17503_5_gram1265_run8_eq)

def box17503_5_gram1265 : Tree 11 := .close 14 0x84104098905240a195a850a895a392a3a94384a1a381438150818031
private theorem box17503_5_gram1265_checked : box17503_5_gram1265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1264_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1265_run (by decide +kernel)

private def box17503_5_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1264_right.bind (run row17503Orientation.signs 8 0x10939052503195a893a851a891a495a392a3a943a38143815081))).map Grid.toRows)
private def box17503_5_gram1266_run0 : Option (Grid 11) := box17503_5_gram1266_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1266_run0_eq : (box17503_5_gram1264_right.bind (run row17503Orientation.signs 8 0x10939052503195a893a851a891a495a392a3a943a38143815081)) = box17503_5_gram1266_run0 := by decide +kernel

private def box17503_5_gram1266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1266_run0.bind (run row17503Orientation.signs 5 0x10939052503195a893a8))).map Grid.toRows)
private def box17503_5_gram1266_run8 : Option (Grid 11) := box17503_5_gram1266_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1266_run8_eq : (box17503_5_gram1266_run0.bind (run row17503Orientation.signs 5 0x10939052503195a893a8)) = box17503_5_gram1266_run8 := by decide +kernel

private theorem box17503_5_gram1266_run : box17503_5_gram1264_right.bind (run row17503Orientation.signs 13 0x10939052503195a893a851a891a495a392a3a943a38143815081) = box17503_5_gram1266_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x10939052503195a893a851a891a495a392a3a943a38143815081 box17503_5_gram1266_run0_eq (box17503_5_gram1266_run8_eq)

def box17503_5_gram1266 : Tree 11 := .close 13 0x10939052503195a893a851a891a495a392a3a943a38143815081
private theorem box17503_5_gram1266_checked : box17503_5_gram1266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1264_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1266_run (by decide +kernel)

def box17503_5_gram1264 : Tree 11 := .split 7 0x51a454a1a251903193a853a851a8 1 8 (159705755286427) box17503_5_gram1265 box17503_5_gram1266
private theorem box17503_5_gram1264_checked : box17503_5_gram1264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1262_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1264_run box17503_5_gram1264_left_eq box17503_5_gram1264_right_eq box17503_5_gram1265_checked box17503_5_gram1266_checked

def box17503_5_gram1262 : Tree 11 := .split 29 0x51a4a94354a193a851a487a3a94354a1a37193a8a94184a591a451a4718354a14381a371a94191a851a884a551a487a387a154a19381a031a310 8 10 (-30814170640722) box17503_5_gram1263 box17503_5_gram1264
private theorem box17503_5_gram1262_checked : box17503_5_gram1262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1254_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1262_run box17503_5_gram1262_left_eq box17503_5_gram1262_right_eq box17503_5_gram1263_checked box17503_5_gram1264_checked

def box17503_5_gram1254 : Tree 11 := .split 8 0x91a451a454a151a454a151a451a88031 1 10 (184029020196662) box17503_5_gram1255 box17503_5_gram1262
private theorem box17503_5_gram1254_checked : box17503_5_gram1254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1253_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1254_run box17503_5_gram1254_left_eq box17503_5_gram1254_right_eq box17503_5_gram1255_checked box17503_5_gram1262_checked

private def box17503_5_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1253_right.bind (run row17503Orientation.signs 7 0x51a454a151a491a851a8a0818031))).map Grid.toRows)
private def box17503_5_gram1267_run0 : Option (Grid 11) := box17503_5_gram1267_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1267_run0_eq : (box17503_5_gram1253_right.bind (run row17503Orientation.signs 7 0x51a454a151a491a851a8a0818031)) = box17503_5_gram1267_run0 := by decide +kernel

private theorem box17503_5_gram1267_run : box17503_5_gram1253_right.bind (run row17503Orientation.signs 7 0x51a454a151a491a851a8a0818031) = box17503_5_gram1267_run0 :=
  box17503_5_gram1267_run0_eq

private def box17503_5_gram1267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1267_run0 0 0 1 10 (184029020196662) false).map Grid.toRows)
private def box17503_5_gram1267_left : Option (Grid 11) := box17503_5_gram1267_leftRows.map Grid.ofRows
private theorem box17503_5_gram1267_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1267_run0 0 0 1 10 (184029020196662) false = box17503_5_gram1267_left := by decide +kernel

private def box17503_5_gram1267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1267_run0 0 0 1 10 (184029020196662) true).map Grid.toRows)
private def box17503_5_gram1267_right : Option (Grid 11) := box17503_5_gram1267_rightRows.map Grid.ofRows
private theorem box17503_5_gram1267_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1267_run0 0 0 1 10 (184029020196662) true = box17503_5_gram1267_right := by decide +kernel

private def box17503_5_gram1268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1267_left.bind (run row17503Orientation.signs 8 0x321093a8a941215084a591a451a4954354a15081a94191a451a4918354a193a853a851a454a14381a941a31051a884a591a451a454a1a941a031))).map Grid.toRows)
private def box17503_5_gram1268_run0 : Option (Grid 11) := box17503_5_gram1268_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1268_run0_eq : (box17503_5_gram1267_left.bind (run row17503Orientation.signs 8 0x321093a8a941215084a591a451a4954354a15081a94191a451a4918354a193a853a851a454a14381a941a31051a884a591a451a454a1a941a031)) = box17503_5_gram1268_run0 := by decide +kernel

private def box17503_5_gram1268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1268_run0.bind (run row17503Orientation.signs 8 0x321093a8a941215084a591a451a4954354a15081a94191a451a4918354a193a853a851a454a14381a941))).map Grid.toRows)
private def box17503_5_gram1268_run8 : Option (Grid 11) := box17503_5_gram1268_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1268_run8_eq : (box17503_5_gram1268_run0.bind (run row17503Orientation.signs 8 0x321093a8a941215084a591a451a4954354a15081a94191a451a4918354a193a853a851a454a14381a941)) = box17503_5_gram1268_run8 := by decide +kernel

private def box17503_5_gram1268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1268_run8.bind (run row17503Orientation.signs 8 0x321093a8a941215084a591a451a4954354a15081a94191a451a4))).map Grid.toRows)
private def box17503_5_gram1268_run16 : Option (Grid 11) := box17503_5_gram1268_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1268_run16_eq : (box17503_5_gram1268_run8.bind (run row17503Orientation.signs 8 0x321093a8a941215084a591a451a4954354a15081a94191a451a4)) = box17503_5_gram1268_run16 := by decide +kernel

private def box17503_5_gram1268_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1268_run16.bind (run row17503Orientation.signs 5 0x321093a8a941215084a5))).map Grid.toRows)
private def box17503_5_gram1268_run24 : Option (Grid 11) := box17503_5_gram1268_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1268_run24_eq : (box17503_5_gram1268_run16.bind (run row17503Orientation.signs 5 0x321093a8a941215084a5)) = box17503_5_gram1268_run24 := by decide +kernel

private theorem box17503_5_gram1268_run : box17503_5_gram1267_left.bind (run row17503Orientation.signs 29 0x321093a8a941215084a591a451a4954354a15081a94191a451a4918354a193a853a851a454a14381a941a31051a884a591a451a454a1a941a031) = box17503_5_gram1268_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x321093a8a941215084a591a451a4954354a15081a94191a451a4918354a193a853a851a454a14381a941a31051a884a591a451a454a1a941a031 box17503_5_gram1268_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x321093a8a941215084a591a451a4954354a15081a94191a451a4918354a193a853a851a454a14381a941 box17503_5_gram1268_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x321093a8a941215084a591a451a4954354a15081a94191a451a4 box17503_5_gram1268_run16_eq (box17503_5_gram1268_run24_eq)))

private def box17503_5_gram1268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1268_run24 0 0 8 10 (-30814170640722) false).map Grid.toRows)
private def box17503_5_gram1268_left : Option (Grid 11) := box17503_5_gram1268_leftRows.map Grid.ofRows
private theorem box17503_5_gram1268_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1268_run24 0 0 8 10 (-30814170640722) false = box17503_5_gram1268_left := by decide +kernel

private def box17503_5_gram1268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1268_run24 0 0 8 10 (-30814170640722) true).map Grid.toRows)
private def box17503_5_gram1268_right : Option (Grid 11) := box17503_5_gram1268_rightRows.map Grid.ofRows
private theorem box17503_5_gram1268_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1268_run24 0 0 8 10 (-30814170640722) true = box17503_5_gram1268_right := by decide +kernel

private def box17503_5_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1268_left.bind (run row17503Orientation.signs 8 0xa921a28091302130321093a8a09821a5829591a451a4329492a3a293905254a14251a9419031321095a893a842a591a451a492a3a293a94354a14381a2512150a31093a891a851a850a884a1a081))).map Grid.toRows)
private def box17503_5_gram1269_run0 : Option (Grid 11) := box17503_5_gram1269_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1269_run0_eq : (box17503_5_gram1268_left.bind (run row17503Orientation.signs 8 0xa921a28091302130321093a8a09821a5829591a451a4329492a3a293905254a14251a9419031321095a893a842a591a451a492a3a293a94354a14381a2512150a31093a891a851a850a884a1a081)) = box17503_5_gram1269_run0 := by decide +kernel

private def box17503_5_gram1269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1269_run0.bind (run row17503Orientation.signs 8 0xa921a28091302130321093a8a09821a5829591a451a4329492a3a293905254a14251a9419031321095a893a842a591a451a492a3a293a94354a14381a251))).map Grid.toRows)
private def box17503_5_gram1269_run8 : Option (Grid 11) := box17503_5_gram1269_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1269_run8_eq : (box17503_5_gram1269_run0.bind (run row17503Orientation.signs 8 0xa921a28091302130321093a8a09821a5829591a451a4329492a3a293905254a14251a9419031321095a893a842a591a451a492a3a293a94354a14381a251)) = box17503_5_gram1269_run8 := by decide +kernel

private def box17503_5_gram1269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1269_run8.bind (run row17503Orientation.signs 8 0xa921a28091302130321093a8a09821a5829591a451a4329492a3a293905254a14251a9419031321095a893a842a5))).map Grid.toRows)
private def box17503_5_gram1269_run16 : Option (Grid 11) := box17503_5_gram1269_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1269_run16_eq : (box17503_5_gram1269_run8.bind (run row17503Orientation.signs 8 0xa921a28091302130321093a8a09821a5829591a451a4329492a3a293905254a14251a9419031321095a893a842a5)) = box17503_5_gram1269_run16 := by decide +kernel

private def box17503_5_gram1269_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1269_run16.bind (run row17503Orientation.signs 8 0xa921a28091302130321093a8a09821a5829591a451a4329492a3a2939052))).map Grid.toRows)
private def box17503_5_gram1269_run24 : Option (Grid 11) := box17503_5_gram1269_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1269_run24_eq : (box17503_5_gram1269_run16.bind (run row17503Orientation.signs 8 0xa921a28091302130321093a8a09821a5829591a451a4329492a3a2939052)) = box17503_5_gram1269_run24 := by decide +kernel

private def box17503_5_gram1269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1269_run24.bind (run row17503Orientation.signs 7 0xa921a28091302130321093a8a098))).map Grid.toRows)
private def box17503_5_gram1269_run32 : Option (Grid 11) := box17503_5_gram1269_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1269_run32_eq : (box17503_5_gram1269_run24.bind (run row17503Orientation.signs 7 0xa921a28091302130321093a8a098)) = box17503_5_gram1269_run32 := by decide +kernel

private theorem box17503_5_gram1269_run : box17503_5_gram1268_left.bind (run row17503Orientation.signs 39 0xa921a28091302130321093a8a09821a5829591a451a4329492a3a293905254a14251a9419031321095a893a842a591a451a492a3a293a94354a14381a2512150a31093a891a851a850a884a1a081) = box17503_5_gram1269_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa921a28091302130321093a8a09821a5829591a451a4329492a3a293905254a14251a9419031321095a893a842a591a451a492a3a293a94354a14381a2512150a31093a891a851a850a884a1a081 box17503_5_gram1269_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa921a28091302130321093a8a09821a5829591a451a4329492a3a293905254a14251a9419031321095a893a842a591a451a492a3a293a94354a14381a251 box17503_5_gram1269_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa921a28091302130321093a8a09821a5829591a451a4329492a3a293905254a14251a9419031321095a893a842a5 box17503_5_gram1269_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa921a28091302130321093a8a09821a5829591a451a4329492a3a2939052 box17503_5_gram1269_run24_eq (box17503_5_gram1269_run32_eq))))

def box17503_5_gram1269 : Tree 11 := .close 39 0xa921a28091302130321093a8a09821a5829591a451a4329492a3a293905254a14251a9419031321095a893a842a591a451a492a3a293a94354a14381a2512150a31093a891a851a850a884a1a081
private theorem box17503_5_gram1269_checked : box17503_5_gram1269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1268_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1269_run (by decide +kernel)

private def box17503_5_gram1270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1268_right.bind (run row17503Orientation.signs 8 0xa932a251a941a3413290913021304310321032a9409884a592859052a251a94190312150913095a893a892a882a591a451a4905254a15081a2514051a941954190315031215092a882a591a451a492a3a293918354a1a251a9415031215093a853a851a891a49183))).map Grid.toRows)
private def box17503_5_gram1270_run0 : Option (Grid 11) := box17503_5_gram1270_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1270_run0_eq : (box17503_5_gram1268_right.bind (run row17503Orientation.signs 8 0xa932a251a941a3413290913021304310321032a9409884a592859052a251a94190312150913095a893a892a882a591a451a4905254a15081a2514051a941954190315031215092a882a591a451a492a3a293918354a1a251a9415031215093a853a851a891a49183)) = box17503_5_gram1270_run0 := by decide +kernel

private def box17503_5_gram1270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1270_run0.bind (run row17503Orientation.signs 8 0xa932a251a941a3413290913021304310321032a9409884a592859052a251a94190312150913095a893a892a882a591a451a4905254a15081a2514051a941954190315031215092a882a591a451a492a3a293918354a1a251))).map Grid.toRows)
private def box17503_5_gram1270_run8 : Option (Grid 11) := box17503_5_gram1270_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1270_run8_eq : (box17503_5_gram1270_run0.bind (run row17503Orientation.signs 8 0xa932a251a941a3413290913021304310321032a9409884a592859052a251a94190312150913095a893a892a882a591a451a4905254a15081a2514051a941954190315031215092a882a591a451a492a3a293918354a1a251)) = box17503_5_gram1270_run8 := by decide +kernel

private def box17503_5_gram1270_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1270_run8.bind (run row17503Orientation.signs 8 0xa932a251a941a3413290913021304310321032a9409884a592859052a251a94190312150913095a893a892a882a591a451a4905254a15081a2514051a941954190315031215092a8))).map Grid.toRows)
private def box17503_5_gram1270_run16 : Option (Grid 11) := box17503_5_gram1270_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1270_run16_eq : (box17503_5_gram1270_run8.bind (run row17503Orientation.signs 8 0xa932a251a941a3413290913021304310321032a9409884a592859052a251a94190312150913095a893a892a882a591a451a4905254a15081a2514051a941954190315031215092a8)) = box17503_5_gram1270_run16 := by decide +kernel

private def box17503_5_gram1270_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1270_run16.bind (run row17503Orientation.signs 8 0xa932a251a941a3413290913021304310321032a9409884a592859052a251a94190312150913095a893a892a882a591a451a4905254a15081))).map Grid.toRows)
private def box17503_5_gram1270_run24 : Option (Grid 11) := box17503_5_gram1270_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1270_run24_eq : (box17503_5_gram1270_run16.bind (run row17503Orientation.signs 8 0xa932a251a941a3413290913021304310321032a9409884a592859052a251a94190312150913095a893a892a882a591a451a4905254a15081)) = box17503_5_gram1270_run24 := by decide +kernel

private def box17503_5_gram1270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1270_run24.bind (run row17503Orientation.signs 8 0xa932a251a941a3413290913021304310321032a9409884a592859052a251a94190312150913095a8))).map Grid.toRows)
private def box17503_5_gram1270_run32 : Option (Grid 11) := box17503_5_gram1270_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1270_run32_eq : (box17503_5_gram1270_run24.bind (run row17503Orientation.signs 8 0xa932a251a941a3413290913021304310321032a9409884a592859052a251a94190312150913095a8)) = box17503_5_gram1270_run32 := by decide +kernel

private def box17503_5_gram1270_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1270_run32.bind (run row17503Orientation.signs 8 0xa932a251a941a3413290913021304310321032a9409884a5))).map Grid.toRows)
private def box17503_5_gram1270_run40 : Option (Grid 11) := box17503_5_gram1270_run40Rows.map Grid.ofRows
private theorem box17503_5_gram1270_run40_eq : (box17503_5_gram1270_run32.bind (run row17503Orientation.signs 8 0xa932a251a941a3413290913021304310321032a9409884a5)) = box17503_5_gram1270_run40 := by decide +kernel

private def box17503_5_gram1270_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1270_run40.bind (run row17503Orientation.signs 4 0xa932a251a941a341))).map Grid.toRows)
private def box17503_5_gram1270_run48 : Option (Grid 11) := box17503_5_gram1270_run48Rows.map Grid.ofRows
private theorem box17503_5_gram1270_run48_eq : (box17503_5_gram1270_run40.bind (run row17503Orientation.signs 4 0xa932a251a941a341)) = box17503_5_gram1270_run48 := by decide +kernel

private theorem box17503_5_gram1270_run : box17503_5_gram1268_right.bind (run row17503Orientation.signs 52 0xa932a251a941a3413290913021304310321032a9409884a592859052a251a94190312150913095a893a892a882a591a451a4905254a15081a2514051a941954190315031215092a882a591a451a492a3a293918354a1a251a9415031215093a853a851a891a49183) = box17503_5_gram1270_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0xa932a251a941a3413290913021304310321032a9409884a592859052a251a94190312150913095a893a892a882a591a451a4905254a15081a2514051a941954190315031215092a882a591a451a492a3a293918354a1a251a9415031215093a853a851a891a49183 box17503_5_gram1270_run0_eq (run_from_eq row17503Orientation.signs 8 36 0xa932a251a941a3413290913021304310321032a9409884a592859052a251a94190312150913095a893a892a882a591a451a4905254a15081a2514051a941954190315031215092a882a591a451a492a3a293918354a1a251 box17503_5_gram1270_run8_eq (run_from_eq row17503Orientation.signs 8 28 0xa932a251a941a3413290913021304310321032a9409884a592859052a251a94190312150913095a893a892a882a591a451a4905254a15081a2514051a941954190315031215092a8 box17503_5_gram1270_run16_eq (run_from_eq row17503Orientation.signs 8 20 0xa932a251a941a3413290913021304310321032a9409884a592859052a251a94190312150913095a893a892a882a591a451a4905254a15081 box17503_5_gram1270_run24_eq (run_from_eq row17503Orientation.signs 8 12 0xa932a251a941a3413290913021304310321032a9409884a592859052a251a94190312150913095a8 box17503_5_gram1270_run32_eq (run_from_eq row17503Orientation.signs 8 4 0xa932a251a941a3413290913021304310321032a9409884a5 box17503_5_gram1270_run40_eq (box17503_5_gram1270_run48_eq))))))

def box17503_5_gram1270 : Tree 11 := .close 52 0xa932a251a941a3413290913021304310321032a9409884a592859052a251a94190312150913095a893a892a882a591a451a4905254a15081a2514051a941954190315031215092a882a591a451a492a3a293918354a1a251a9415031215093a853a851a891a49183
private theorem box17503_5_gram1270_checked : box17503_5_gram1270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1268_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1270_run (by decide +kernel)

def box17503_5_gram1268 : Tree 11 := .split 29 0x321093a8a941215084a591a451a4954354a15081a94191a451a4918354a193a853a851a454a14381a941a31051a884a591a451a454a1a941a031 8 10 (-30814170640722) box17503_5_gram1269 box17503_5_gram1270
private theorem box17503_5_gram1268_checked : box17503_5_gram1268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1267_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1268_run box17503_5_gram1268_left_eq box17503_5_gram1268_right_eq box17503_5_gram1269_checked box17503_5_gram1270_checked

private def box17503_5_gram1271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1267_right.bind (run row17503Orientation.signs 3 0x108551a454a1))).map Grid.toRows)
private def box17503_5_gram1271_run0 : Option (Grid 11) := box17503_5_gram1271_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1271_run0_eq : (box17503_5_gram1267_right.bind (run row17503Orientation.signs 3 0x108551a454a1)) = box17503_5_gram1271_run0 := by decide +kernel

private theorem box17503_5_gram1271_run : box17503_5_gram1267_right.bind (run row17503Orientation.signs 3 0x108551a454a1) = box17503_5_gram1271_run0 :=
  box17503_5_gram1271_run0_eq

def box17503_5_gram1271 : Tree 11 := .close 3 0x108551a454a1
private theorem box17503_5_gram1271_checked : box17503_5_gram1271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1267_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1271_run (by decide +kernel)

def box17503_5_gram1267 : Tree 11 := .split 7 0x51a454a151a491a851a8a0818031 1 10 (184029020196662) box17503_5_gram1268 box17503_5_gram1271
private theorem box17503_5_gram1267_checked : box17503_5_gram1267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1253_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1267_run box17503_5_gram1267_left_eq box17503_5_gram1267_right_eq box17503_5_gram1268_checked box17503_5_gram1271_checked

def box17503_5_gram1253 : Tree 11 := .split 0 0x0 1 8 (172069478299726) box17503_5_gram1254 box17503_5_gram1267
private theorem box17503_5_gram1253_checked : box17503_5_gram1253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1252_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1253_run box17503_5_gram1253_left_eq box17503_5_gram1253_right_eq box17503_5_gram1254_checked box17503_5_gram1267_checked

private def box17503_5_gram1272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1252_right.bind (run row17503Orientation.signs 7 0x84a554a151a454a151a453a851a8))).map Grid.toRows)
private def box17503_5_gram1272_run0 : Option (Grid 11) := box17503_5_gram1272_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1272_run0_eq : (box17503_5_gram1252_right.bind (run row17503Orientation.signs 7 0x84a554a151a454a151a453a851a8)) = box17503_5_gram1272_run0 := by decide +kernel

private theorem box17503_5_gram1272_run : box17503_5_gram1252_right.bind (run row17503Orientation.signs 7 0x84a554a151a454a151a453a851a8) = box17503_5_gram1272_run0 :=
  box17503_5_gram1272_run0_eq

private def box17503_5_gram1272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1272_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram1272_left : Option (Grid 11) := box17503_5_gram1272_leftRows.map Grid.ofRows
private theorem box17503_5_gram1272_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1272_run0 0 0 1 8 (172069478299726) false = box17503_5_gram1272_left := by decide +kernel

private def box17503_5_gram1272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1272_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram1272_right : Option (Grid 11) := box17503_5_gram1272_rightRows.map Grid.ofRows
private theorem box17503_5_gram1272_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1272_run0 0 0 1 8 (172069478299726) true = box17503_5_gram1272_right := by decide +kernel

private def box17503_5_gram1273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1272_left.bind (run row17503Orientation.signs 3 0x918343818031))).map Grid.toRows)
private def box17503_5_gram1273_run0 : Option (Grid 11) := box17503_5_gram1273_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1273_run0_eq : (box17503_5_gram1272_left.bind (run row17503Orientation.signs 3 0x918343818031)) = box17503_5_gram1273_run0 := by decide +kernel

private theorem box17503_5_gram1273_run : box17503_5_gram1272_left.bind (run row17503Orientation.signs 3 0x918343818031) = box17503_5_gram1273_run0 :=
  box17503_5_gram1273_run0_eq

private def box17503_5_gram1273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1273_run0 0 0 1 10 (184029020196662) false).map Grid.toRows)
private def box17503_5_gram1273_left : Option (Grid 11) := box17503_5_gram1273_leftRows.map Grid.ofRows
private theorem box17503_5_gram1273_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1273_run0 0 0 1 10 (184029020196662) false = box17503_5_gram1273_left := by decide +kernel

private def box17503_5_gram1273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1273_run0 0 0 1 10 (184029020196662) true).map Grid.toRows)
private def box17503_5_gram1273_right : Option (Grid 11) := box17503_5_gram1273_rightRows.map Grid.ofRows
private theorem box17503_5_gram1273_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1273_run0 0 0 1 10 (184029020196662) true = box17503_5_gram1273_right := by decide +kernel

private def box17503_5_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1273_left.bind (run row17503Orientation.signs 7 0xa94190319184918384a19381a371))).map Grid.toRows)
private def box17503_5_gram1274_run0 : Option (Grid 11) := box17503_5_gram1274_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1274_run0_eq : (box17503_5_gram1273_left.bind (run row17503Orientation.signs 7 0xa94190319184918384a19381a371)) = box17503_5_gram1274_run0 := by decide +kernel

private theorem box17503_5_gram1274_run : box17503_5_gram1273_left.bind (run row17503Orientation.signs 7 0xa94190319184918384a19381a371) = box17503_5_gram1274_run0 :=
  box17503_5_gram1274_run0_eq

private def box17503_5_gram1274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1274_run0 0 0 8 10 (-5278362381398) false).map Grid.toRows)
private def box17503_5_gram1274_left : Option (Grid 11) := box17503_5_gram1274_leftRows.map Grid.ofRows
private theorem box17503_5_gram1274_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1274_run0 0 0 8 10 (-5278362381398) false = box17503_5_gram1274_left := by decide +kernel

private def box17503_5_gram1274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1274_run0 0 0 8 10 (-5278362381398) true).map Grid.toRows)
private def box17503_5_gram1274_right : Option (Grid 11) := box17503_5_gram1274_rightRows.map Grid.ofRows
private theorem box17503_5_gram1274_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1274_run0 0 0 8 10 (-5278362381398) true = box17503_5_gram1274_right := by decide +kernel

private def box17503_5_gram1275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1274_left.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a454a193a851a8a285))).map Grid.toRows)
private def box17503_5_gram1275_run0 : Option (Grid 11) := box17503_5_gram1275_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1275_run0_eq : (box17503_5_gram1274_left.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a454a193a851a8a285)) = box17503_5_gram1275_run0 := by decide +kernel

private def box17503_5_gram1275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1275_run0.bind (run row17503Orientation.signs 2 0xa25151a4))).map Grid.toRows)
private def box17503_5_gram1275_run8 : Option (Grid 11) := box17503_5_gram1275_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1275_run8_eq : (box17503_5_gram1275_run0.bind (run row17503Orientation.signs 2 0xa25151a4)) = box17503_5_gram1275_run8 := by decide +kernel

private theorem box17503_5_gram1275_run : box17503_5_gram1274_left.bind (run row17503Orientation.signs 10 0xa25151a454a151a454a151a454a193a851a8a285) = box17503_5_gram1275_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa25151a454a151a454a151a454a193a851a8a285 box17503_5_gram1275_run0_eq (box17503_5_gram1275_run8_eq)

private def box17503_5_gram1275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1275_run8 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram1275_left : Option (Grid 11) := box17503_5_gram1275_leftRows.map Grid.ofRows
private theorem box17503_5_gram1275_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1275_run8 0 0 1 8 (159705755286427) false = box17503_5_gram1275_left := by decide +kernel

private def box17503_5_gram1275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1275_run8 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram1275_right : Option (Grid 11) := box17503_5_gram1275_rightRows.map Grid.ofRows
private theorem box17503_5_gram1275_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1275_run8 0 0 1 8 (159705755286427) true = box17503_5_gram1275_right := by decide +kernel

private def box17503_5_gram1276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1275_left.bind (run row17503Orientation.signs 8 0x905292a8a285928582a0958090a850a8a943a3814381a08150818031))).map Grid.toRows)
private def box17503_5_gram1276_run0 : Option (Grid 11) := box17503_5_gram1276_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1276_run0_eq : (box17503_5_gram1275_left.bind (run row17503Orientation.signs 8 0x905292a8a285928582a0958090a850a8a943a3814381a08150818031)) = box17503_5_gram1276_run0 := by decide +kernel

private def box17503_5_gram1276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1276_run0.bind (run row17503Orientation.signs 6 0x905292a8a285928582a09580))).map Grid.toRows)
private def box17503_5_gram1276_run8 : Option (Grid 11) := box17503_5_gram1276_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1276_run8_eq : (box17503_5_gram1276_run0.bind (run row17503Orientation.signs 6 0x905292a8a285928582a09580)) = box17503_5_gram1276_run8 := by decide +kernel

private theorem box17503_5_gram1276_run : box17503_5_gram1275_left.bind (run row17503Orientation.signs 14 0x905292a8a285928582a0958090a850a8a943a3814381a08150818031) = box17503_5_gram1276_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x905292a8a285928582a0958090a850a8a943a3814381a08150818031 box17503_5_gram1276_run0_eq (box17503_5_gram1276_run8_eq)

def box17503_5_gram1276 : Tree 11 := .close 14 0x905292a8a285928582a0958090a850a8a943a3814381a08150818031
private theorem box17503_5_gram1276_checked : box17503_5_gram1276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1275_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1276_run (by decide +kernel)

private def box17503_5_gram1277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1275_right.bind (run row17503Orientation.signs 8 0x431040988094409390525081928551a4954354a14381408182a093a853a851a890a850a8a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_5_gram1277_run0 : Option (Grid 11) := box17503_5_gram1277_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1277_run0_eq : (box17503_5_gram1275_right.bind (run row17503Orientation.signs 8 0x431040988094409390525081928551a4954354a14381408182a093a853a851a890a850a8a94384a1a3814381a0818031)) = box17503_5_gram1277_run0 := by decide +kernel

private def box17503_5_gram1277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1277_run0.bind (run row17503Orientation.signs 8 0x431040988094409390525081928551a4954354a14381408182a093a853a851a8))).map Grid.toRows)
private def box17503_5_gram1277_run8 : Option (Grid 11) := box17503_5_gram1277_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1277_run8_eq : (box17503_5_gram1277_run0.bind (run row17503Orientation.signs 8 0x431040988094409390525081928551a4954354a14381408182a093a853a851a8)) = box17503_5_gram1277_run8 := by decide +kernel

private def box17503_5_gram1277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1277_run8.bind (run row17503Orientation.signs 8 0x431040988094409390525081928551a4))).map Grid.toRows)
private def box17503_5_gram1277_run16 : Option (Grid 11) := box17503_5_gram1277_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1277_run16_eq : (box17503_5_gram1277_run8.bind (run row17503Orientation.signs 8 0x431040988094409390525081928551a4)) = box17503_5_gram1277_run16 := by decide +kernel

private theorem box17503_5_gram1277_run : box17503_5_gram1275_right.bind (run row17503Orientation.signs 24 0x431040988094409390525081928551a4954354a14381408182a093a853a851a890a850a8a94384a1a3814381a0818031) = box17503_5_gram1277_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x431040988094409390525081928551a4954354a14381408182a093a853a851a890a850a8a94384a1a3814381a0818031 box17503_5_gram1277_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x431040988094409390525081928551a4954354a14381408182a093a853a851a8 box17503_5_gram1277_run8_eq (box17503_5_gram1277_run16_eq))

def box17503_5_gram1277 : Tree 11 := .close 24 0x431040988094409390525081928551a4954354a14381408182a093a853a851a890a850a8a94384a1a3814381a0818031
private theorem box17503_5_gram1277_checked : box17503_5_gram1277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1275_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1277_run (by decide +kernel)

def box17503_5_gram1275 : Tree 11 := .split 10 0xa25151a454a151a454a151a454a193a851a8a285 1 8 (159705755286427) box17503_5_gram1276 box17503_5_gram1277
private theorem box17503_5_gram1275_checked : box17503_5_gram1275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1274_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1275_run box17503_5_gram1275_left_eq box17503_5_gram1275_right_eq box17503_5_gram1276_checked box17503_5_gram1277_checked

private def box17503_5_gram1278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1274_right.bind (run row17503Orientation.signs 8 0xa251425151a454a151a454a193a851a4a94354a195a893a853a851a8a285))).map Grid.toRows)
private def box17503_5_gram1278_run0 : Option (Grid 11) := box17503_5_gram1278_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1278_run0_eq : (box17503_5_gram1274_right.bind (run row17503Orientation.signs 8 0xa251425151a454a151a454a193a851a4a94354a195a893a853a851a8a285)) = box17503_5_gram1278_run0 := by decide +kernel

private def box17503_5_gram1278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1278_run0.bind (run row17503Orientation.signs 7 0xa251425151a454a151a454a193a8))).map Grid.toRows)
private def box17503_5_gram1278_run8 : Option (Grid 11) := box17503_5_gram1278_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1278_run8_eq : (box17503_5_gram1278_run0.bind (run row17503Orientation.signs 7 0xa251425151a454a151a454a193a8)) = box17503_5_gram1278_run8 := by decide +kernel

private theorem box17503_5_gram1278_run : box17503_5_gram1274_right.bind (run row17503Orientation.signs 15 0xa251425151a454a151a454a193a851a4a94354a195a893a853a851a8a285) = box17503_5_gram1278_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa251425151a454a151a454a193a851a4a94354a195a893a853a851a8a285 box17503_5_gram1278_run0_eq (box17503_5_gram1278_run8_eq)

private def box17503_5_gram1278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1278_run8 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram1278_left : Option (Grid 11) := box17503_5_gram1278_leftRows.map Grid.ofRows
private theorem box17503_5_gram1278_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1278_run8 0 0 1 8 (159705755286427) false = box17503_5_gram1278_left := by decide +kernel

private def box17503_5_gram1278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1278_run8 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram1278_right : Option (Grid 11) := box17503_5_gram1278_rightRows.map Grid.ofRows
private theorem box17503_5_gram1278_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1278_run8 0 0 1 8 (159705755286427) true = box17503_5_gram1278_right := by decide +kernel

private def box17503_5_gram1279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1278_left.bind (run row17503Orientation.signs 8 0x431040989052958143814051923132a0a38091a850a83254a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_5_gram1279_run0 : Option (Grid 11) := box17503_5_gram1279_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1279_run0_eq : (box17503_5_gram1278_left.bind (run row17503Orientation.signs 8 0x431040989052958143814051923132a0a38091a850a83254a94384a1a3814381a08150818031)) = box17503_5_gram1279_run0 := by decide +kernel

private def box17503_5_gram1279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1279_run0.bind (run row17503Orientation.signs 8 0x431040989052958143814051923132a0a38091a850a8))).map Grid.toRows)
private def box17503_5_gram1279_run8 : Option (Grid 11) := box17503_5_gram1279_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1279_run8_eq : (box17503_5_gram1279_run0.bind (run row17503Orientation.signs 8 0x431040989052958143814051923132a0a38091a850a8)) = box17503_5_gram1279_run8 := by decide +kernel

private def box17503_5_gram1279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1279_run8.bind (run row17503Orientation.signs 3 0x431040989052))).map Grid.toRows)
private def box17503_5_gram1279_run16 : Option (Grid 11) := box17503_5_gram1279_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1279_run16_eq : (box17503_5_gram1279_run8.bind (run row17503Orientation.signs 3 0x431040989052)) = box17503_5_gram1279_run16 := by decide +kernel

private theorem box17503_5_gram1279_run : box17503_5_gram1278_left.bind (run row17503Orientation.signs 19 0x431040989052958143814051923132a0a38091a850a83254a94384a1a3814381a08150818031) = box17503_5_gram1279_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x431040989052958143814051923132a0a38091a850a83254a94384a1a3814381a08150818031 box17503_5_gram1279_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x431040989052958143814051923132a0a38091a850a8 box17503_5_gram1279_run8_eq (box17503_5_gram1279_run16_eq))

def box17503_5_gram1279 : Tree 11 := .close 19 0x431040989052958143814051923132a0a38091a850a83254a94384a1a3814381a08150818031
private theorem box17503_5_gram1279_checked : box17503_5_gram1279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1278_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1279_run (by decide +kernel)

private def box17503_5_gram1280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1278_right.bind (run row17503Orientation.signs 8 0x905292519541215091a851a890a850a892a39183a943a3814381a08150818031))).map Grid.toRows)
private def box17503_5_gram1280_run0 : Option (Grid 11) := box17503_5_gram1280_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1280_run0_eq : (box17503_5_gram1278_right.bind (run row17503Orientation.signs 8 0x905292519541215091a851a890a850a892a39183a943a3814381a08150818031)) = box17503_5_gram1280_run0 := by decide +kernel

private def box17503_5_gram1280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1280_run0.bind (run row17503Orientation.signs 8 0x905292519541215091a851a890a850a8))).map Grid.toRows)
private def box17503_5_gram1280_run8 : Option (Grid 11) := box17503_5_gram1280_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1280_run8_eq : (box17503_5_gram1280_run0.bind (run row17503Orientation.signs 8 0x905292519541215091a851a890a850a8)) = box17503_5_gram1280_run8 := by decide +kernel

private theorem box17503_5_gram1280_run : box17503_5_gram1278_right.bind (run row17503Orientation.signs 16 0x905292519541215091a851a890a850a892a39183a943a3814381a08150818031) = box17503_5_gram1280_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x905292519541215091a851a890a850a892a39183a943a3814381a08150818031 box17503_5_gram1280_run0_eq (box17503_5_gram1280_run8_eq)

def box17503_5_gram1280 : Tree 11 := .close 16 0x905292519541215091a851a890a850a892a39183a943a3814381a08150818031
private theorem box17503_5_gram1280_checked : box17503_5_gram1280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1278_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1280_run (by decide +kernel)

def box17503_5_gram1278 : Tree 11 := .split 15 0xa251425151a454a151a454a193a851a4a94354a195a893a853a851a8a285 1 8 (159705755286427) box17503_5_gram1279 box17503_5_gram1280
private theorem box17503_5_gram1278_checked : box17503_5_gram1278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1274_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1278_run box17503_5_gram1278_left_eq box17503_5_gram1278_right_eq box17503_5_gram1279_checked box17503_5_gram1280_checked

def box17503_5_gram1274 : Tree 11 := .split 7 0xa94190319184918384a19381a371 8 10 (-5278362381398) box17503_5_gram1275 box17503_5_gram1278
private theorem box17503_5_gram1274_checked : box17503_5_gram1274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1273_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1274_run box17503_5_gram1274_left_eq box17503_5_gram1274_right_eq box17503_5_gram1275_checked box17503_5_gram1278_checked

private def box17503_5_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1273_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a454a1a941903151a891a451a491839381a941a041))).map Grid.toRows)
private def box17503_5_gram1281_run0 : Option (Grid 11) := box17503_5_gram1281_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1281_run0_eq : (box17503_5_gram1273_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a454a1a941903151a891a451a491839381a941a041)) = box17503_5_gram1281_run0 := by decide +kernel

private def box17503_5_gram1281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1281_run0.bind (run row17503Orientation.signs 7 0x51a454a151a454a151a454a1a941))).map Grid.toRows)
private def box17503_5_gram1281_run8 : Option (Grid 11) := box17503_5_gram1281_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1281_run8_eq : (box17503_5_gram1281_run0.bind (run row17503Orientation.signs 7 0x51a454a151a454a151a454a1a941)) = box17503_5_gram1281_run8 := by decide +kernel

private theorem box17503_5_gram1281_run : box17503_5_gram1273_right.bind (run row17503Orientation.signs 15 0x51a454a151a454a151a454a1a941903151a891a451a491839381a941a041) = box17503_5_gram1281_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x51a454a151a454a151a454a1a941903151a891a451a491839381a941a041 box17503_5_gram1281_run0_eq (box17503_5_gram1281_run8_eq)

private def box17503_5_gram1281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1281_run8 0 0 8 10 (-5278362381398) false).map Grid.toRows)
private def box17503_5_gram1281_left : Option (Grid 11) := box17503_5_gram1281_leftRows.map Grid.ofRows
private theorem box17503_5_gram1281_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1281_run8 0 0 8 10 (-5278362381398) false = box17503_5_gram1281_left := by decide +kernel

private def box17503_5_gram1281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1281_run8 0 0 8 10 (-5278362381398) true).map Grid.toRows)
private def box17503_5_gram1281_right : Option (Grid 11) := box17503_5_gram1281_rightRows.map Grid.ofRows
private theorem box17503_5_gram1281_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1281_run8 0 0 8 10 (-5278362381398) true = box17503_5_gram1281_right := by decide +kernel

private def box17503_5_gram1282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1281_left.bind (run row17503Orientation.signs 8 0x93a84251a34151a4a94354a14351214093a851a4a94354a14251405151a454a1508151a454a193a853a85031a31051a8a083))).map Grid.toRows)
private def box17503_5_gram1282_run0 : Option (Grid 11) := box17503_5_gram1282_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1282_run0_eq : (box17503_5_gram1281_left.bind (run row17503Orientation.signs 8 0x93a84251a34151a4a94354a14351214093a851a4a94354a14251405151a454a1508151a454a193a853a85031a31051a8a083)) = box17503_5_gram1282_run0 := by decide +kernel

private def box17503_5_gram1282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1282_run0.bind (run row17503Orientation.signs 8 0x93a84251a34151a4a94354a14351214093a851a4a94354a14251405151a454a15081))).map Grid.toRows)
private def box17503_5_gram1282_run8 : Option (Grid 11) := box17503_5_gram1282_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1282_run8_eq : (box17503_5_gram1282_run0.bind (run row17503Orientation.signs 8 0x93a84251a34151a4a94354a14351214093a851a4a94354a14251405151a454a15081)) = box17503_5_gram1282_run8 := by decide +kernel

private def box17503_5_gram1282_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1282_run8.bind (run row17503Orientation.signs 8 0x93a84251a34151a4a94354a14351214093a8))).map Grid.toRows)
private def box17503_5_gram1282_run16 : Option (Grid 11) := box17503_5_gram1282_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1282_run16_eq : (box17503_5_gram1282_run8.bind (run row17503Orientation.signs 8 0x93a84251a34151a4a94354a14351214093a8)) = box17503_5_gram1282_run16 := by decide +kernel

private def box17503_5_gram1282_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1282_run16.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_5_gram1282_run24 : Option (Grid 11) := box17503_5_gram1282_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1282_run24_eq : (box17503_5_gram1282_run16.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_5_gram1282_run24 := by decide +kernel

private theorem box17503_5_gram1282_run : box17503_5_gram1281_left.bind (run row17503Orientation.signs 25 0x93a84251a34151a4a94354a14351214093a851a4a94354a14251405151a454a1508151a454a193a853a85031a31051a8a083) = box17503_5_gram1282_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x93a84251a34151a4a94354a14351214093a851a4a94354a14251405151a454a1508151a454a193a853a85031a31051a8a083 box17503_5_gram1282_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x93a84251a34151a4a94354a14351214093a851a4a94354a14251405151a454a15081 box17503_5_gram1282_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x93a84251a34151a4a94354a14351214093a8 box17503_5_gram1282_run16_eq (box17503_5_gram1282_run24_eq)))

private def box17503_5_gram1282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1282_run24 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram1282_left : Option (Grid 11) := box17503_5_gram1282_leftRows.map Grid.ofRows
private theorem box17503_5_gram1282_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1282_run24 0 0 1 8 (159705755286427) false = box17503_5_gram1282_left := by decide +kernel

private def box17503_5_gram1282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1282_run24 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram1282_right : Option (Grid 11) := box17503_5_gram1282_rightRows.map Grid.ofRows
private theorem box17503_5_gram1282_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1282_run24 0 0 1 8 (159705755286427) true = box17503_5_gram1282_right := by decide +kernel

private def box17503_5_gram1283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1282_left.bind (run row17503Orientation.signs 8 0x20a8a298a09882a5a28592a3a2939052a25182a02130321093a850a882a521a5a25492a342a3a293a9439543a3814381a0815081a2514251803121403210))).map Grid.toRows)
private def box17503_5_gram1283_run0 : Option (Grid 11) := box17503_5_gram1283_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1283_run0_eq : (box17503_5_gram1282_left.bind (run row17503Orientation.signs 8 0x20a8a298a09882a5a28592a3a2939052a25182a02130321093a850a882a521a5a25492a342a3a293a9439543a3814381a0815081a2514251803121403210)) = box17503_5_gram1283_run0 := by decide +kernel

private def box17503_5_gram1283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1283_run0.bind (run row17503Orientation.signs 8 0x20a8a298a09882a5a28592a3a2939052a25182a02130321093a850a882a521a5a25492a342a3a293a9439543a381))).map Grid.toRows)
private def box17503_5_gram1283_run8 : Option (Grid 11) := box17503_5_gram1283_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1283_run8_eq : (box17503_5_gram1283_run0.bind (run row17503Orientation.signs 8 0x20a8a298a09882a5a28592a3a2939052a25182a02130321093a850a882a521a5a25492a342a3a293a9439543a381)) = box17503_5_gram1283_run8 := by decide +kernel

private def box17503_5_gram1283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1283_run8.bind (run row17503Orientation.signs 8 0x20a8a298a09882a5a28592a3a2939052a25182a02130321093a850a882a5))).map Grid.toRows)
private def box17503_5_gram1283_run16 : Option (Grid 11) := box17503_5_gram1283_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1283_run16_eq : (box17503_5_gram1283_run8.bind (run row17503Orientation.signs 8 0x20a8a298a09882a5a28592a3a2939052a25182a02130321093a850a882a5)) = box17503_5_gram1283_run16 := by decide +kernel

private def box17503_5_gram1283_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1283_run16.bind (run row17503Orientation.signs 7 0x20a8a298a09882a5a28592a3a293))).map Grid.toRows)
private def box17503_5_gram1283_run24 : Option (Grid 11) := box17503_5_gram1283_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1283_run24_eq : (box17503_5_gram1283_run16.bind (run row17503Orientation.signs 7 0x20a8a298a09882a5a28592a3a293)) = box17503_5_gram1283_run24 := by decide +kernel

private theorem box17503_5_gram1283_run : box17503_5_gram1282_left.bind (run row17503Orientation.signs 31 0x20a8a298a09882a5a28592a3a2939052a25182a02130321093a850a882a521a5a25492a342a3a293a9439543a3814381a0815081a2514251803121403210) = box17503_5_gram1283_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x20a8a298a09882a5a28592a3a2939052a25182a02130321093a850a882a521a5a25492a342a3a293a9439543a3814381a0815081a2514251803121403210 box17503_5_gram1283_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x20a8a298a09882a5a28592a3a2939052a25182a02130321093a850a882a521a5a25492a342a3a293a9439543a381 box17503_5_gram1283_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x20a8a298a09882a5a28592a3a2939052a25182a02130321093a850a882a5 box17503_5_gram1283_run16_eq (box17503_5_gram1283_run24_eq)))

def box17503_5_gram1283 : Tree 11 := .close 31 0x20a8a298a09882a5a28592a3a2939052a25182a02130321093a850a882a521a5a25492a342a3a293a9439543a3814381a0815081a2514251803121403210
private theorem box17503_5_gram1283_checked : box17503_5_gram1283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1282_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1283_run (by decide +kernel)

private def box17503_5_gram1284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1282_right.bind (run row17503Orientation.signs 8 0xa932a2512150321093a851a821a5a293a943a381438150818031))).map Grid.toRows)
private def box17503_5_gram1284_run0 : Option (Grid 11) := box17503_5_gram1284_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1284_run0_eq : (box17503_5_gram1282_right.bind (run row17503Orientation.signs 8 0xa932a2512150321093a851a821a5a293a943a381438150818031)) = box17503_5_gram1284_run0 := by decide +kernel

private def box17503_5_gram1284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1284_run0.bind (run row17503Orientation.signs 5 0xa932a2512150321093a8))).map Grid.toRows)
private def box17503_5_gram1284_run8 : Option (Grid 11) := box17503_5_gram1284_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1284_run8_eq : (box17503_5_gram1284_run0.bind (run row17503Orientation.signs 5 0xa932a2512150321093a8)) = box17503_5_gram1284_run8 := by decide +kernel

private theorem box17503_5_gram1284_run : box17503_5_gram1282_right.bind (run row17503Orientation.signs 13 0xa932a2512150321093a851a821a5a293a943a381438150818031) = box17503_5_gram1284_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa932a2512150321093a851a821a5a293a943a381438150818031 box17503_5_gram1284_run0_eq (box17503_5_gram1284_run8_eq)

def box17503_5_gram1284 : Tree 11 := .close 13 0xa932a2512150321093a851a821a5a293a943a381438150818031
private theorem box17503_5_gram1284_checked : box17503_5_gram1284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1282_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1284_run (by decide +kernel)

def box17503_5_gram1282 : Tree 11 := .split 25 0x93a84251a34151a4a94354a14351214093a851a4a94354a14251405151a454a1508151a454a193a853a85031a31051a8a083 1 8 (159705755286427) box17503_5_gram1283 box17503_5_gram1284
private theorem box17503_5_gram1282_checked : box17503_5_gram1282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1281_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1282_run box17503_5_gram1282_left_eq box17503_5_gram1282_right_eq box17503_5_gram1283_checked box17503_5_gram1284_checked

private def box17503_5_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1281_right.bind (run row17503Orientation.signs 8 0x4310409884a580944093905254a1508143514051503193a892a851a890a884a5928551a4a254a154a943954354a1508143514251534182a0a31093a851a851a4a254a15454a14251a0515031a31095a853a851a842a5a285))).map Grid.toRows)
private def box17503_5_gram1285_run0 : Option (Grid 11) := box17503_5_gram1285_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1285_run0_eq : (box17503_5_gram1281_right.bind (run row17503Orientation.signs 8 0x4310409884a580944093905254a1508143514051503193a892a851a890a884a5928551a4a254a154a943954354a1508143514251534182a0a31093a851a851a4a254a15454a14251a0515031a31095a853a851a842a5a285)) = box17503_5_gram1285_run0 := by decide +kernel

private def box17503_5_gram1285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1285_run0.bind (run row17503Orientation.signs 8 0x4310409884a580944093905254a1508143514051503193a892a851a890a884a5928551a4a254a154a943954354a1508143514251534182a0a31093a851a851a4a254a15454a14251))).map Grid.toRows)
private def box17503_5_gram1285_run8 : Option (Grid 11) := box17503_5_gram1285_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1285_run8_eq : (box17503_5_gram1285_run0.bind (run row17503Orientation.signs 8 0x4310409884a580944093905254a1508143514051503193a892a851a890a884a5928551a4a254a154a943954354a1508143514251534182a0a31093a851a851a4a254a15454a14251)) = box17503_5_gram1285_run8 := by decide +kernel

private def box17503_5_gram1285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1285_run8.bind (run row17503Orientation.signs 8 0x4310409884a580944093905254a1508143514051503193a892a851a890a884a5928551a4a254a154a943954354a1508143514251534182a0))).map Grid.toRows)
private def box17503_5_gram1285_run16 : Option (Grid 11) := box17503_5_gram1285_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1285_run16_eq : (box17503_5_gram1285_run8.bind (run row17503Orientation.signs 8 0x4310409884a580944093905254a1508143514051503193a892a851a890a884a5928551a4a254a154a943954354a1508143514251534182a0)) = box17503_5_gram1285_run16 := by decide +kernel

private def box17503_5_gram1285_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1285_run16.bind (run row17503Orientation.signs 8 0x4310409884a580944093905254a1508143514051503193a892a851a890a884a5928551a4a254a154))).map Grid.toRows)
private def box17503_5_gram1285_run24 : Option (Grid 11) := box17503_5_gram1285_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1285_run24_eq : (box17503_5_gram1285_run16.bind (run row17503Orientation.signs 8 0x4310409884a580944093905254a1508143514051503193a892a851a890a884a5928551a4a254a154)) = box17503_5_gram1285_run24 := by decide +kernel

private def box17503_5_gram1285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1285_run24.bind (run row17503Orientation.signs 8 0x4310409884a580944093905254a1508143514051503193a8))).map Grid.toRows)
private def box17503_5_gram1285_run32 : Option (Grid 11) := box17503_5_gram1285_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1285_run32_eq : (box17503_5_gram1285_run24.bind (run row17503Orientation.signs 8 0x4310409884a580944093905254a1508143514051503193a8)) = box17503_5_gram1285_run32 := by decide +kernel

private def box17503_5_gram1285_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1285_run32.bind (run row17503Orientation.signs 4 0x4310409884a58094))).map Grid.toRows)
private def box17503_5_gram1285_run40 : Option (Grid 11) := box17503_5_gram1285_run40Rows.map Grid.ofRows
private theorem box17503_5_gram1285_run40_eq : (box17503_5_gram1285_run32.bind (run row17503Orientation.signs 4 0x4310409884a58094)) = box17503_5_gram1285_run40 := by decide +kernel

private theorem box17503_5_gram1285_run : box17503_5_gram1281_right.bind (run row17503Orientation.signs 44 0x4310409884a580944093905254a1508143514051503193a892a851a890a884a5928551a4a254a154a943954354a1508143514251534182a0a31093a851a851a4a254a15454a14251a0515031a31095a853a851a842a5a285) = box17503_5_gram1285_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x4310409884a580944093905254a1508143514051503193a892a851a890a884a5928551a4a254a154a943954354a1508143514251534182a0a31093a851a851a4a254a15454a14251a0515031a31095a853a851a842a5a285 box17503_5_gram1285_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x4310409884a580944093905254a1508143514051503193a892a851a890a884a5928551a4a254a154a943954354a1508143514251534182a0a31093a851a851a4a254a15454a14251 box17503_5_gram1285_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x4310409884a580944093905254a1508143514051503193a892a851a890a884a5928551a4a254a154a943954354a1508143514251534182a0 box17503_5_gram1285_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x4310409884a580944093905254a1508143514051503193a892a851a890a884a5928551a4a254a154 box17503_5_gram1285_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x4310409884a580944093905254a1508143514051503193a8 box17503_5_gram1285_run32_eq (box17503_5_gram1285_run40_eq)))))

def box17503_5_gram1285 : Tree 11 := .close 44 0x4310409884a580944093905254a1508143514051503193a892a851a890a884a5928551a4a254a154a943954354a1508143514251534182a0a31093a851a851a4a254a15454a14251a0515031a31095a853a851a842a5a285
private theorem box17503_5_gram1285_checked : box17503_5_gram1285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1281_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1285_run (by decide +kernel)

def box17503_5_gram1281 : Tree 11 := .split 15 0x51a454a151a454a151a454a1a941903151a891a451a491839381a941a041 8 10 (-5278362381398) box17503_5_gram1282 box17503_5_gram1285
private theorem box17503_5_gram1281_checked : box17503_5_gram1281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1273_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1281_run box17503_5_gram1281_left_eq box17503_5_gram1281_right_eq box17503_5_gram1282_checked box17503_5_gram1285_checked

def box17503_5_gram1273 : Tree 11 := .split 3 0x918343818031 1 10 (184029020196662) box17503_5_gram1274 box17503_5_gram1281
private theorem box17503_5_gram1273_checked : box17503_5_gram1273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1272_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1273_run box17503_5_gram1273_left_eq box17503_5_gram1273_right_eq box17503_5_gram1274_checked box17503_5_gram1281_checked

private def box17503_5_gram1286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1272_right.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a451a454a1a94151a4918354a193a8a94191a4a941a34191a451a44381a94184a591a4918354a1938151a89183))).map Grid.toRows)
private def box17503_5_gram1286_run0 : Option (Grid 11) := box17503_5_gram1286_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1286_run0_eq : (box17503_5_gram1272_right.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a451a454a1a94151a4918354a193a8a94191a4a941a34191a451a44381a94184a591a4918354a1938151a89183)) = box17503_5_gram1286_run0 := by decide +kernel

private def box17503_5_gram1286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1286_run0.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a451a454a1a94151a4918354a193a8a94191a4a941a34191a451a44381))).map Grid.toRows)
private def box17503_5_gram1286_run8 : Option (Grid 11) := box17503_5_gram1286_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1286_run8_eq : (box17503_5_gram1286_run0.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a451a454a1a94151a4918354a193a8a94191a4a941a34191a451a44381)) = box17503_5_gram1286_run8 := by decide +kernel

private def box17503_5_gram1286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1286_run8.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a451a454a1a94151a4918354a1))).map Grid.toRows)
private def box17503_5_gram1286_run16 : Option (Grid 11) := box17503_5_gram1286_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1286_run16_eq : (box17503_5_gram1286_run8.bind (run row17503Orientation.signs 8 0x93a891a49183a94193a891a451a454a1a94151a4918354a1)) = box17503_5_gram1286_run16 := by decide +kernel

private def box17503_5_gram1286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1286_run16.bind (run row17503Orientation.signs 4 0x93a891a49183a941))).map Grid.toRows)
private def box17503_5_gram1286_run24 : Option (Grid 11) := box17503_5_gram1286_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1286_run24_eq : (box17503_5_gram1286_run16.bind (run row17503Orientation.signs 4 0x93a891a49183a941)) = box17503_5_gram1286_run24 := by decide +kernel

private theorem box17503_5_gram1286_run : box17503_5_gram1272_right.bind (run row17503Orientation.signs 28 0x93a891a49183a94193a891a451a454a1a94151a4918354a193a8a94191a4a941a34191a451a44381a94184a591a4918354a1938151a89183) = box17503_5_gram1286_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x93a891a49183a94193a891a451a454a1a94151a4918354a193a8a94191a4a941a34191a451a44381a94184a591a4918354a1938151a89183 box17503_5_gram1286_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x93a891a49183a94193a891a451a454a1a94151a4918354a193a8a94191a4a941a34191a451a44381 box17503_5_gram1286_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x93a891a49183a94193a891a451a454a1a94151a4918354a1 box17503_5_gram1286_run16_eq (box17503_5_gram1286_run24_eq)))

private def box17503_5_gram1286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1286_run24 0 0 1 10 (184029020196662) false).map Grid.toRows)
private def box17503_5_gram1286_left : Option (Grid 11) := box17503_5_gram1286_leftRows.map Grid.ofRows
private theorem box17503_5_gram1286_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1286_run24 0 0 1 10 (184029020196662) false = box17503_5_gram1286_left := by decide +kernel

private def box17503_5_gram1286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1286_run24 0 0 1 10 (184029020196662) true).map Grid.toRows)
private def box17503_5_gram1286_right : Option (Grid 11) := box17503_5_gram1286_rightRows.map Grid.ofRows
private theorem box17503_5_gram1286_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1286_run24 0 0 1 10 (184029020196662) true = box17503_5_gram1286_right := by decide +kernel

private def box17503_5_gram1287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1286_left.bind (run row17503Orientation.signs 8 0x849084a5905254a150814051503192a882a551a454a192a1a251a9419541215091a451a4918354a15081a9419031503193a851a891a451a4918354a1a941))).map Grid.toRows)
private def box17503_5_gram1287_run0 : Option (Grid 11) := box17503_5_gram1287_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1287_run0_eq : (box17503_5_gram1286_left.bind (run row17503Orientation.signs 8 0x849084a5905254a150814051503192a882a551a454a192a1a251a9419541215091a451a4918354a15081a9419031503193a851a891a451a4918354a1a941)) = box17503_5_gram1287_run0 := by decide +kernel

private def box17503_5_gram1287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1287_run0.bind (run row17503Orientation.signs 8 0x849084a5905254a150814051503192a882a551a454a192a1a251a9419541215091a451a4918354a15081a9419031))).map Grid.toRows)
private def box17503_5_gram1287_run8 : Option (Grid 11) := box17503_5_gram1287_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1287_run8_eq : (box17503_5_gram1287_run0.bind (run row17503Orientation.signs 8 0x849084a5905254a150814051503192a882a551a454a192a1a251a9419541215091a451a4918354a15081a9419031)) = box17503_5_gram1287_run8 := by decide +kernel

private def box17503_5_gram1287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1287_run8.bind (run row17503Orientation.signs 8 0x849084a5905254a150814051503192a882a551a454a192a1a251a9419541))).map Grid.toRows)
private def box17503_5_gram1287_run16 : Option (Grid 11) := box17503_5_gram1287_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1287_run16_eq : (box17503_5_gram1287_run8.bind (run row17503Orientation.signs 8 0x849084a5905254a150814051503192a882a551a454a192a1a251a9419541)) = box17503_5_gram1287_run16 := by decide +kernel

private def box17503_5_gram1287_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1287_run16.bind (run row17503Orientation.signs 7 0x849084a5905254a1508140515031))).map Grid.toRows)
private def box17503_5_gram1287_run24 : Option (Grid 11) := box17503_5_gram1287_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1287_run24_eq : (box17503_5_gram1287_run16.bind (run row17503Orientation.signs 7 0x849084a5905254a1508140515031)) = box17503_5_gram1287_run24 := by decide +kernel

private theorem box17503_5_gram1287_run : box17503_5_gram1286_left.bind (run row17503Orientation.signs 31 0x849084a5905254a150814051503192a882a551a454a192a1a251a9419541215091a451a4918354a15081a9419031503193a851a891a451a4918354a1a941) = box17503_5_gram1287_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x849084a5905254a150814051503192a882a551a454a192a1a251a9419541215091a451a4918354a15081a9419031503193a851a891a451a4918354a1a941 box17503_5_gram1287_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x849084a5905254a150814051503192a882a551a454a192a1a251a9419541215091a451a4918354a15081a9419031 box17503_5_gram1287_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x849084a5905254a150814051503192a882a551a454a192a1a251a9419541 box17503_5_gram1287_run16_eq (box17503_5_gram1287_run24_eq)))

def box17503_5_gram1287 : Tree 11 := .close 31 0x849084a5905254a150814051503192a882a551a454a192a1a251a9419541215091a451a4918354a15081a9419031503193a851a891a451a4918354a1a941
private theorem box17503_5_gram1287_checked : box17503_5_gram1287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1286_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1287_run (by decide +kernel)

private def box17503_5_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1286_right.bind (run row17503Orientation.signs 2 0x108551a4))).map Grid.toRows)
private def box17503_5_gram1288_run0 : Option (Grid 11) := box17503_5_gram1288_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1288_run0_eq : (box17503_5_gram1286_right.bind (run row17503Orientation.signs 2 0x108551a4)) = box17503_5_gram1288_run0 := by decide +kernel

private theorem box17503_5_gram1288_run : box17503_5_gram1286_right.bind (run row17503Orientation.signs 2 0x108551a4) = box17503_5_gram1288_run0 :=
  box17503_5_gram1288_run0_eq

def box17503_5_gram1288 : Tree 11 := .close 2 0x108551a4
private theorem box17503_5_gram1288_checked : box17503_5_gram1288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1286_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1288_run (by decide +kernel)

def box17503_5_gram1286 : Tree 11 := .split 28 0x93a891a49183a94193a891a451a454a1a94151a4918354a193a8a94191a4a941a34191a451a44381a94184a591a4918354a1938151a89183 1 10 (184029020196662) box17503_5_gram1287 box17503_5_gram1288
private theorem box17503_5_gram1286_checked : box17503_5_gram1286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1272_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1286_run box17503_5_gram1286_left_eq box17503_5_gram1286_right_eq box17503_5_gram1287_checked box17503_5_gram1288_checked

def box17503_5_gram1272 : Tree 11 := .split 7 0x84a554a151a454a151a453a851a8 1 8 (172069478299726) box17503_5_gram1273 box17503_5_gram1286
private theorem box17503_5_gram1272_checked : box17503_5_gram1272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1252_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1272_run box17503_5_gram1272_left_eq box17503_5_gram1272_right_eq box17503_5_gram1273_checked box17503_5_gram1286_checked

def box17503_5_gram1252 : Tree 11 := .split 1 0xa041 8 10 (-18046266511060) box17503_5_gram1253 box17503_5_gram1272
theorem box17503_5_gram1252_checked : box17503_5_gram1252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1192_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1252_run box17503_5_gram1252_left_eq box17503_5_gram1252_right_eq box17503_5_gram1253_checked box17503_5_gram1272_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

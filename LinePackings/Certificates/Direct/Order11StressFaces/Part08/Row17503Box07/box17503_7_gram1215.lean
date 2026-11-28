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
private theorem box17503_7_gram1215_run : box17503_7_gram1214_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1214_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1214_left

private def box17503_7_gram1215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1214_left 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram1215_left : Option (Grid 11) := box17503_7_gram1215_leftRows.map Grid.ofRows
private theorem box17503_7_gram1215_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1214_left 0 0 1 8 (123978338667382) false = box17503_7_gram1215_left := by decide +kernel

private def box17503_7_gram1215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1214_left 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram1215_right : Option (Grid 11) := box17503_7_gram1215_rightRows.map Grid.ofRows
private theorem box17503_7_gram1215_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1214_left 0 0 1 8 (123978338667382) true = box17503_7_gram1215_right := by decide +kernel

private def box17503_7_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1215_left.bind (run row17503Orientation.signs 2 0x51a48031))).map Grid.toRows)
private def box17503_7_gram1216_run0 : Option (Grid 11) := box17503_7_gram1216_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1216_run0_eq : (box17503_7_gram1215_left.bind (run row17503Orientation.signs 2 0x51a48031)) = box17503_7_gram1216_run0 := by decide +kernel

private theorem box17503_7_gram1216_run : box17503_7_gram1215_left.bind (run row17503Orientation.signs 2 0x51a48031) = box17503_7_gram1216_run0 :=
  box17503_7_gram1216_run0_eq

private def box17503_7_gram1216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1216_run0 0 0 1 10 (184985290096838) false).map Grid.toRows)
private def box17503_7_gram1216_left : Option (Grid 11) := box17503_7_gram1216_leftRows.map Grid.ofRows
private theorem box17503_7_gram1216_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1216_run0 0 0 1 10 (184985290096838) false = box17503_7_gram1216_left := by decide +kernel

private def box17503_7_gram1216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1216_run0 0 0 1 10 (184985290096838) true).map Grid.toRows)
private def box17503_7_gram1216_right : Option (Grid 11) := box17503_7_gram1216_rightRows.map Grid.ofRows
private theorem box17503_7_gram1216_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1216_run0 0 0 1 10 (184985290096838) true = box17503_7_gram1216_right := by decide +kernel

private def box17503_7_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1216_left.bind (run row17503Orientation.signs 2 0x91a4a081))).map Grid.toRows)
private def box17503_7_gram1217_run0 : Option (Grid 11) := box17503_7_gram1217_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1217_run0_eq : (box17503_7_gram1216_left.bind (run row17503Orientation.signs 2 0x91a4a081)) = box17503_7_gram1217_run0 := by decide +kernel

private theorem box17503_7_gram1217_run : box17503_7_gram1216_left.bind (run row17503Orientation.signs 2 0x91a4a081) = box17503_7_gram1217_run0 :=
  box17503_7_gram1217_run0_eq

private def box17503_7_gram1217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1217_run0 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram1217_left : Option (Grid 11) := box17503_7_gram1217_leftRows.map Grid.ofRows
private theorem box17503_7_gram1217_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1217_run0 0 0 8 10 (-83614375205029) false = box17503_7_gram1217_left := by decide +kernel

private def box17503_7_gram1217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1217_run0 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram1217_right : Option (Grid 11) := box17503_7_gram1217_rightRows.map Grid.ofRows
private theorem box17503_7_gram1217_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1217_run0 0 0 8 10 (-83614375205029) true = box17503_7_gram1217_right := by decide +kernel

private def box17503_7_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1217_left.bind (run row17503Orientation.signs 8 0x90316052938153a891a850a882a591a484a1a981a381))).map Grid.toRows)
private def box17503_7_gram1218_run0 : Option (Grid 11) := box17503_7_gram1218_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1218_run0_eq : (box17503_7_gram1217_left.bind (run row17503Orientation.signs 8 0x90316052938153a891a850a882a591a484a1a981a381)) = box17503_7_gram1218_run0 := by decide +kernel

private def box17503_7_gram1218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1218_run0.bind (run row17503Orientation.signs 3 0x903160529381))).map Grid.toRows)
private def box17503_7_gram1218_run8 : Option (Grid 11) := box17503_7_gram1218_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1218_run8_eq : (box17503_7_gram1218_run0.bind (run row17503Orientation.signs 3 0x903160529381)) = box17503_7_gram1218_run8 := by decide +kernel

private theorem box17503_7_gram1218_run : box17503_7_gram1217_left.bind (run row17503Orientation.signs 11 0x90316052938153a891a850a882a591a484a1a981a381) = box17503_7_gram1218_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x90316052938153a891a850a882a591a484a1a981a381 box17503_7_gram1218_run0_eq (box17503_7_gram1218_run8_eq)

private def box17503_7_gram1218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1218_run8 0 0 1 8 (111698619368893) false).map Grid.toRows)
private def box17503_7_gram1218_left : Option (Grid 11) := box17503_7_gram1218_leftRows.map Grid.ofRows
private theorem box17503_7_gram1218_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1218_run8 0 0 1 8 (111698619368893) false = box17503_7_gram1218_left := by decide +kernel

private def box17503_7_gram1218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1218_run8 0 0 1 8 (111698619368893) true).map Grid.toRows)
private def box17503_7_gram1218_right : Option (Grid 11) := box17503_7_gram1218_rightRows.map Grid.ofRows
private theorem box17503_7_gram1218_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1218_run8 0 0 1 8 (111698619368893) true = box17503_7_gram1218_right := by decide +kernel

private def box17503_7_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1218_left.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9212130a920321032a921a991a8a985a285928591a4a9439543906254a193814381908182a0a250215051a850a891a4a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1219_run0 : Option (Grid 11) := box17503_7_gram1219_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1219_run0_eq : (box17503_7_gram1218_left.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9212130a920321032a921a991a8a985a285928591a4a9439543906254a193814381908182a0a250215051a850a891a4a94384a1a38193814381a0818031)) = box17503_7_gram1219_run0 := by decide +kernel

private def box17503_7_gram1219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1219_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9212130a920321032a921a991a8a985a285928591a4a9439543906254a193814381908182a0a250215051a850a8))).map Grid.toRows)
private def box17503_7_gram1219_run8 : Option (Grid 11) := box17503_7_gram1219_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1219_run8_eq : (box17503_7_gram1219_run0.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9212130a920321032a921a991a8a985a285928591a4a9439543906254a193814381908182a0a250215051a850a8)) = box17503_7_gram1219_run8 := by decide +kernel

private def box17503_7_gram1219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1219_run8.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9212130a920321032a921a991a8a985a285928591a4a9439543906254a1))).map Grid.toRows)
private def box17503_7_gram1219_run16 : Option (Grid 11) := box17503_7_gram1219_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1219_run16_eq : (box17503_7_gram1219_run8.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9212130a920321032a921a991a8a985a285928591a4a9439543906254a1)) = box17503_7_gram1219_run16 := by decide +kernel

private def box17503_7_gram1219_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1219_run16.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9212130a920321032a921a991a8))).map Grid.toRows)
private def box17503_7_gram1219_run24 : Option (Grid 11) := box17503_7_gram1219_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1219_run24_eq : (box17503_7_gram1219_run16.bind (run row17503Orientation.signs 8 0xa092905292a1a2919081a9212130a920321032a921a991a8)) = box17503_7_gram1219_run24 := by decide +kernel

private def box17503_7_gram1219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1219_run24.bind (run row17503Orientation.signs 4 0xa092905292a1a291))).map Grid.toRows)
private def box17503_7_gram1219_run32 : Option (Grid 11) := box17503_7_gram1219_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1219_run32_eq : (box17503_7_gram1219_run24.bind (run row17503Orientation.signs 4 0xa092905292a1a291)) = box17503_7_gram1219_run32 := by decide +kernel

private theorem box17503_7_gram1219_run : box17503_7_gram1218_left.bind (run row17503Orientation.signs 36 0xa092905292a1a2919081a9212130a920321032a921a991a8a985a285928591a4a9439543906254a193814381908182a0a250215051a850a891a4a94384a1a38193814381a0818031) = box17503_7_gram1219_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa092905292a1a2919081a9212130a920321032a921a991a8a985a285928591a4a9439543906254a193814381908182a0a250215051a850a891a4a94384a1a38193814381a0818031 box17503_7_gram1219_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa092905292a1a2919081a9212130a920321032a921a991a8a985a285928591a4a9439543906254a193814381908182a0a250215051a850a8 box17503_7_gram1219_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa092905292a1a2919081a9212130a920321032a921a991a8a985a285928591a4a9439543906254a1 box17503_7_gram1219_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa092905292a1a2919081a9212130a920321032a921a991a8 box17503_7_gram1219_run24_eq (box17503_7_gram1219_run32_eq))))

def box17503_7_gram1219 : Tree 11 := .close 36 0xa092905292a1a2919081a9212130a920321032a921a991a8a985a285928591a4a9439543906254a193814381908182a0a250215051a850a891a4a94384a1a38193814381a0818031
private theorem box17503_7_gram1219_checked : box17503_7_gram1219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1218_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1219_run (by decide +kernel)

private def box17503_7_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1218_right.bind (run row17503Orientation.signs 8 0x432032a993a84296a2859285a943938143814081425182a06480a25095a891a851a850a886a791a495a354a3a94387a184a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_7_gram1220_run0 : Option (Grid 11) := box17503_7_gram1220_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1220_run0_eq : (box17503_7_gram1218_right.bind (run row17503Orientation.signs 8 0x432032a993a84296a2859285a943938143814081425182a06480a25095a891a851a850a886a791a495a354a3a94387a184a1a38193814381a08140818031)) = box17503_7_gram1220_run0 := by decide +kernel

private def box17503_7_gram1220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1220_run0.bind (run row17503Orientation.signs 8 0x432032a993a84296a2859285a943938143814081425182a06480a25095a891a851a850a886a791a495a354a3a943))).map Grid.toRows)
private def box17503_7_gram1220_run8 : Option (Grid 11) := box17503_7_gram1220_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1220_run8_eq : (box17503_7_gram1220_run0.bind (run row17503Orientation.signs 8 0x432032a993a84296a2859285a943938143814081425182a06480a25095a891a851a850a886a791a495a354a3a943)) = box17503_7_gram1220_run8 := by decide +kernel

private def box17503_7_gram1220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1220_run8.bind (run row17503Orientation.signs 8 0x432032a993a84296a2859285a943938143814081425182a06480a25095a8))).map Grid.toRows)
private def box17503_7_gram1220_run16 : Option (Grid 11) := box17503_7_gram1220_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1220_run16_eq : (box17503_7_gram1220_run8.bind (run row17503Orientation.signs 8 0x432032a993a84296a2859285a943938143814081425182a06480a25095a8)) = box17503_7_gram1220_run16 := by decide +kernel

private def box17503_7_gram1220_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1220_run16.bind (run row17503Orientation.signs 7 0x432032a993a84296a2859285a943))).map Grid.toRows)
private def box17503_7_gram1220_run24 : Option (Grid 11) := box17503_7_gram1220_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1220_run24_eq : (box17503_7_gram1220_run16.bind (run row17503Orientation.signs 7 0x432032a993a84296a2859285a943)) = box17503_7_gram1220_run24 := by decide +kernel

private theorem box17503_7_gram1220_run : box17503_7_gram1218_right.bind (run row17503Orientation.signs 31 0x432032a993a84296a2859285a943938143814081425182a06480a25095a891a851a850a886a791a495a354a3a94387a184a1a38193814381a08140818031) = box17503_7_gram1220_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x432032a993a84296a2859285a943938143814081425182a06480a25095a891a851a850a886a791a495a354a3a94387a184a1a38193814381a08140818031 box17503_7_gram1220_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x432032a993a84296a2859285a943938143814081425182a06480a25095a891a851a850a886a791a495a354a3a943 box17503_7_gram1220_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x432032a993a84296a2859285a943938143814081425182a06480a25095a8 box17503_7_gram1220_run16_eq (box17503_7_gram1220_run24_eq)))

def box17503_7_gram1220 : Tree 11 := .close 31 0x432032a993a84296a2859285a943938143814081425182a06480a25095a891a851a850a886a791a495a354a3a94387a184a1a38193814381a08140818031
private theorem box17503_7_gram1220_checked : box17503_7_gram1220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1218_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1220_run (by decide +kernel)

def box17503_7_gram1218 : Tree 11 := .split 11 0x90316052938153a891a850a882a591a484a1a981a381 1 8 (111698619368893) box17503_7_gram1219 box17503_7_gram1220
private theorem box17503_7_gram1218_checked : box17503_7_gram1218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1217_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1218_run box17503_7_gram1218_left_eq box17503_7_gram1218_right_eq box17503_7_gram1219_checked box17503_7_gram1220_checked

private def box17503_7_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1217_right.bind (run row17503Orientation.signs 8 0x321021a0a28582a0a28554a182a0a25053a851a850a891a484a1a981a381a081))).map Grid.toRows)
private def box17503_7_gram1221_run0 : Option (Grid 11) := box17503_7_gram1221_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1221_run0_eq : (box17503_7_gram1217_right.bind (run row17503Orientation.signs 8 0x321021a0a28582a0a28554a182a0a25053a851a850a891a484a1a981a381a081)) = box17503_7_gram1221_run0 := by decide +kernel

private def box17503_7_gram1221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1221_run0.bind (run row17503Orientation.signs 8 0x321021a0a28582a0a28554a182a0a250))).map Grid.toRows)
private def box17503_7_gram1221_run8 : Option (Grid 11) := box17503_7_gram1221_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1221_run8_eq : (box17503_7_gram1221_run0.bind (run row17503Orientation.signs 8 0x321021a0a28582a0a28554a182a0a250)) = box17503_7_gram1221_run8 := by decide +kernel

private theorem box17503_7_gram1221_run : box17503_7_gram1217_right.bind (run row17503Orientation.signs 16 0x321021a0a28582a0a28554a182a0a25053a851a850a891a484a1a981a381a081) = box17503_7_gram1221_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x321021a0a28582a0a28554a182a0a25053a851a850a891a484a1a981a381a081 box17503_7_gram1221_run0_eq (box17503_7_gram1221_run8_eq)

private def box17503_7_gram1221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1221_run8 0 0 1 8 (111698619368893) false).map Grid.toRows)
private def box17503_7_gram1221_left : Option (Grid 11) := box17503_7_gram1221_leftRows.map Grid.ofRows
private theorem box17503_7_gram1221_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1221_run8 0 0 1 8 (111698619368893) false = box17503_7_gram1221_left := by decide +kernel

private def box17503_7_gram1221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1221_run8 0 0 1 8 (111698619368893) true).map Grid.toRows)
private def box17503_7_gram1221_right : Option (Grid 11) := box17503_7_gram1221_rightRows.map Grid.ofRows
private theorem box17503_7_gram1221_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1221_run8 0 0 1 8 (111698619368893) true = box17503_7_gram1221_right := by decide +kernel

private def box17503_7_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1221_left.bind (run row17503Orientation.signs 8 0xa4212130321032a942982198a2859285a943954354a19381438182a051a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram1222_run0 : Option (Grid 11) := box17503_7_gram1222_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1222_run0_eq : (box17503_7_gram1221_left.bind (run row17503Orientation.signs 8 0xa4212130321032a942982198a2859285a943954354a19381438182a051a8918484a1a381a0818031)) = box17503_7_gram1222_run0 := by decide +kernel

private def box17503_7_gram1222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1222_run0.bind (run row17503Orientation.signs 8 0xa4212130321032a942982198a2859285a943954354a19381))).map Grid.toRows)
private def box17503_7_gram1222_run8 : Option (Grid 11) := box17503_7_gram1222_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1222_run8_eq : (box17503_7_gram1222_run0.bind (run row17503Orientation.signs 8 0xa4212130321032a942982198a2859285a943954354a19381)) = box17503_7_gram1222_run8 := by decide +kernel

private def box17503_7_gram1222_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1222_run8.bind (run row17503Orientation.signs 4 0xa4212130321032a9))).map Grid.toRows)
private def box17503_7_gram1222_run16 : Option (Grid 11) := box17503_7_gram1222_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1222_run16_eq : (box17503_7_gram1222_run8.bind (run row17503Orientation.signs 4 0xa4212130321032a9)) = box17503_7_gram1222_run16 := by decide +kernel

private theorem box17503_7_gram1222_run : box17503_7_gram1221_left.bind (run row17503Orientation.signs 20 0xa4212130321032a942982198a2859285a943954354a19381438182a051a8918484a1a381a0818031) = box17503_7_gram1222_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa4212130321032a942982198a2859285a943954354a19381438182a051a8918484a1a381a0818031 box17503_7_gram1222_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa4212130321032a942982198a2859285a943954354a19381 box17503_7_gram1222_run8_eq (box17503_7_gram1222_run16_eq))

def box17503_7_gram1222 : Tree 11 := .close 20 0xa4212130321032a942982198a2859285a943954354a19381438182a051a8918484a1a381a0818031
private theorem box17503_7_gram1222_checked : box17503_7_gram1222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1221_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1222_run (by decide +kernel)

private def box17503_7_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1221_right.bind (run row17503Orientation.signs 8 0x905292a1a2919081a92191802130a92032a921a993a892a8a985a28591a4a9439543905254a193814381908182a091a851a891a4908492a39083a943954384a1a981a38193814381a08140818031))).map Grid.toRows)
private def box17503_7_gram1223_run0 : Option (Grid 11) := box17503_7_gram1223_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1223_run0_eq : (box17503_7_gram1221_right.bind (run row17503Orientation.signs 8 0x905292a1a2919081a92191802130a92032a921a993a892a8a985a28591a4a9439543905254a193814381908182a091a851a891a4908492a39083a943954384a1a981a38193814381a08140818031)) = box17503_7_gram1223_run0 := by decide +kernel

private def box17503_7_gram1223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1223_run0.bind (run row17503Orientation.signs 8 0x905292a1a2919081a92191802130a92032a921a993a892a8a985a28591a4a9439543905254a193814381908182a091a851a891a4908492a39083a9439543))).map Grid.toRows)
private def box17503_7_gram1223_run8 : Option (Grid 11) := box17503_7_gram1223_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1223_run8_eq : (box17503_7_gram1223_run0.bind (run row17503Orientation.signs 8 0x905292a1a2919081a92191802130a92032a921a993a892a8a985a28591a4a9439543905254a193814381908182a091a851a891a4908492a39083a9439543)) = box17503_7_gram1223_run8 := by decide +kernel

private def box17503_7_gram1223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1223_run8.bind (run row17503Orientation.signs 8 0x905292a1a2919081a92191802130a92032a921a993a892a8a985a28591a4a9439543905254a193814381908182a0))).map Grid.toRows)
private def box17503_7_gram1223_run16 : Option (Grid 11) := box17503_7_gram1223_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1223_run16_eq : (box17503_7_gram1223_run8.bind (run row17503Orientation.signs 8 0x905292a1a2919081a92191802130a92032a921a993a892a8a985a28591a4a9439543905254a193814381908182a0)) = box17503_7_gram1223_run16 := by decide +kernel

private def box17503_7_gram1223_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1223_run16.bind (run row17503Orientation.signs 8 0x905292a1a2919081a92191802130a92032a921a993a892a8a985a28591a4))).map Grid.toRows)
private def box17503_7_gram1223_run24 : Option (Grid 11) := box17503_7_gram1223_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1223_run24_eq : (box17503_7_gram1223_run16.bind (run row17503Orientation.signs 8 0x905292a1a2919081a92191802130a92032a921a993a892a8a985a28591a4)) = box17503_7_gram1223_run24 := by decide +kernel

private def box17503_7_gram1223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1223_run24.bind (run row17503Orientation.signs 7 0x905292a1a2919081a92191802130))).map Grid.toRows)
private def box17503_7_gram1223_run32 : Option (Grid 11) := box17503_7_gram1223_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1223_run32_eq : (box17503_7_gram1223_run24.bind (run row17503Orientation.signs 7 0x905292a1a2919081a92191802130)) = box17503_7_gram1223_run32 := by decide +kernel

private theorem box17503_7_gram1223_run : box17503_7_gram1221_right.bind (run row17503Orientation.signs 39 0x905292a1a2919081a92191802130a92032a921a993a892a8a985a28591a4a9439543905254a193814381908182a091a851a891a4908492a39083a943954384a1a981a38193814381a08140818031) = box17503_7_gram1223_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x905292a1a2919081a92191802130a92032a921a993a892a8a985a28591a4a9439543905254a193814381908182a091a851a891a4908492a39083a943954384a1a981a38193814381a08140818031 box17503_7_gram1223_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x905292a1a2919081a92191802130a92032a921a993a892a8a985a28591a4a9439543905254a193814381908182a091a851a891a4908492a39083a9439543 box17503_7_gram1223_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x905292a1a2919081a92191802130a92032a921a993a892a8a985a28591a4a9439543905254a193814381908182a0 box17503_7_gram1223_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x905292a1a2919081a92191802130a92032a921a993a892a8a985a28591a4 box17503_7_gram1223_run24_eq (box17503_7_gram1223_run32_eq))))

def box17503_7_gram1223 : Tree 11 := .close 39 0x905292a1a2919081a92191802130a92032a921a993a892a8a985a28591a4a9439543905254a193814381908182a091a851a891a4908492a39083a943954384a1a981a38193814381a08140818031
private theorem box17503_7_gram1223_checked : box17503_7_gram1223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1221_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1223_run (by decide +kernel)

def box17503_7_gram1221 : Tree 11 := .split 16 0x321021a0a28582a0a28554a182a0a25053a851a850a891a484a1a981a381a081 1 8 (111698619368893) box17503_7_gram1222 box17503_7_gram1223
private theorem box17503_7_gram1221_checked : box17503_7_gram1221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1217_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1221_run box17503_7_gram1221_left_eq box17503_7_gram1221_right_eq box17503_7_gram1222_checked box17503_7_gram1223_checked

def box17503_7_gram1217 : Tree 11 := .split 2 0x91a4a081 8 10 (-83614375205029) box17503_7_gram1218 box17503_7_gram1221
private theorem box17503_7_gram1217_checked : box17503_7_gram1217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1216_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1217_run box17503_7_gram1217_left_eq box17503_7_gram1217_right_eq box17503_7_gram1218_checked box17503_7_gram1221_checked

private def box17503_7_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1216_right.bind (run row17503Orientation.signs 8 0x91a450a487a154a140a1a981a381a041a031))).map Grid.toRows)
private def box17503_7_gram1224_run0 : Option (Grid 11) := box17503_7_gram1224_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1224_run0_eq : (box17503_7_gram1216_right.bind (run row17503Orientation.signs 8 0x91a450a487a154a140a1a981a381a041a031)) = box17503_7_gram1224_run0 := by decide +kernel

private def box17503_7_gram1224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1224_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_7_gram1224_run8 : Option (Grid 11) := box17503_7_gram1224_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1224_run8_eq : (box17503_7_gram1224_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_7_gram1224_run8 := by decide +kernel

private theorem box17503_7_gram1224_run : box17503_7_gram1216_right.bind (run row17503Orientation.signs 9 0x91a450a487a154a140a1a981a381a041a031) = box17503_7_gram1224_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a450a487a154a140a1a981a381a041a031 box17503_7_gram1224_run0_eq (box17503_7_gram1224_run8_eq)

private def box17503_7_gram1224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1224_run8 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram1224_left : Option (Grid 11) := box17503_7_gram1224_leftRows.map Grid.ofRows
private theorem box17503_7_gram1224_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1224_run8 0 0 8 10 (-83614375205029) false = box17503_7_gram1224_left := by decide +kernel

private def box17503_7_gram1224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1224_run8 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram1224_right : Option (Grid 11) := box17503_7_gram1224_rightRows.map Grid.ofRows
private theorem box17503_7_gram1224_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1224_run8 0 0 8 10 (-83614375205029) true = box17503_7_gram1224_right := by decide +kernel

private def box17503_7_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1224_left.bind (run row17503Orientation.signs 8 0x8190918091a4a943906293819081927192312150519891a46084a94397819381648095a893a891a8a98584a3a94360529381438195a891a495a384a3a94393814381a371903153a891a851a850a886a791a4718387a184a1a9819381))).map Grid.toRows)
private def box17503_7_gram1225_run0 : Option (Grid 11) := box17503_7_gram1225_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1225_run0_eq : (box17503_7_gram1224_left.bind (run row17503Orientation.signs 8 0x8190918091a4a943906293819081927192312150519891a46084a94397819381648095a893a891a8a98584a3a94360529381438195a891a495a384a3a94393814381a371903153a891a851a850a886a791a4718387a184a1a9819381)) = box17503_7_gram1225_run0 := by decide +kernel

private def box17503_7_gram1225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1225_run0.bind (run row17503Orientation.signs 8 0x8190918091a4a943906293819081927192312150519891a46084a94397819381648095a893a891a8a98584a3a94360529381438195a891a495a384a3a94393814381a371903153a891a851a8))).map Grid.toRows)
private def box17503_7_gram1225_run8 : Option (Grid 11) := box17503_7_gram1225_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1225_run8_eq : (box17503_7_gram1225_run0.bind (run row17503Orientation.signs 8 0x8190918091a4a943906293819081927192312150519891a46084a94397819381648095a893a891a8a98584a3a94360529381438195a891a495a384a3a94393814381a371903153a891a851a8)) = box17503_7_gram1225_run8 := by decide +kernel

private def box17503_7_gram1225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1225_run8.bind (run row17503Orientation.signs 8 0x8190918091a4a943906293819081927192312150519891a46084a94397819381648095a893a891a8a98584a3a94360529381438195a891a495a384a3))).map Grid.toRows)
private def box17503_7_gram1225_run16 : Option (Grid 11) := box17503_7_gram1225_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1225_run16_eq : (box17503_7_gram1225_run8.bind (run row17503Orientation.signs 8 0x8190918091a4a943906293819081927192312150519891a46084a94397819381648095a893a891a8a98584a3a94360529381438195a891a495a384a3)) = box17503_7_gram1225_run16 := by decide +kernel

private def box17503_7_gram1225_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1225_run16.bind (run row17503Orientation.signs 8 0x8190918091a4a943906293819081927192312150519891a46084a94397819381648095a893a891a8a98584a3))).map Grid.toRows)
private def box17503_7_gram1225_run24 : Option (Grid 11) := box17503_7_gram1225_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1225_run24_eq : (box17503_7_gram1225_run16.bind (run row17503Orientation.signs 8 0x8190918091a4a943906293819081927192312150519891a46084a94397819381648095a893a891a8a98584a3)) = box17503_7_gram1225_run24 := by decide +kernel

private def box17503_7_gram1225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1225_run24.bind (run row17503Orientation.signs 8 0x8190918091a4a943906293819081927192312150519891a46084a943))).map Grid.toRows)
private def box17503_7_gram1225_run32 : Option (Grid 11) := box17503_7_gram1225_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1225_run32_eq : (box17503_7_gram1225_run24.bind (run row17503Orientation.signs 8 0x8190918091a4a943906293819081927192312150519891a46084a943)) = box17503_7_gram1225_run32 := by decide +kernel

private def box17503_7_gram1225_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1225_run32.bind (run row17503Orientation.signs 6 0x8190918091a4a94390629381))).map Grid.toRows)
private def box17503_7_gram1225_run40 : Option (Grid 11) := box17503_7_gram1225_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1225_run40_eq : (box17503_7_gram1225_run32.bind (run row17503Orientation.signs 6 0x8190918091a4a94390629381)) = box17503_7_gram1225_run40 := by decide +kernel

private theorem box17503_7_gram1225_run : box17503_7_gram1224_left.bind (run row17503Orientation.signs 46 0x8190918091a4a943906293819081927192312150519891a46084a94397819381648095a893a891a8a98584a3a94360529381438195a891a495a384a3a94393814381a371903153a891a851a850a886a791a4718387a184a1a9819381) = box17503_7_gram1225_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x8190918091a4a943906293819081927192312150519891a46084a94397819381648095a893a891a8a98584a3a94360529381438195a891a495a384a3a94393814381a371903153a891a851a850a886a791a4718387a184a1a9819381 box17503_7_gram1225_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x8190918091a4a943906293819081927192312150519891a46084a94397819381648095a893a891a8a98584a3a94360529381438195a891a495a384a3a94393814381a371903153a891a851a8 box17503_7_gram1225_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x8190918091a4a943906293819081927192312150519891a46084a94397819381648095a893a891a8a98584a3a94360529381438195a891a495a384a3 box17503_7_gram1225_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x8190918091a4a943906293819081927192312150519891a46084a94397819381648095a893a891a8a98584a3 box17503_7_gram1225_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x8190918091a4a943906293819081927192312150519891a46084a943 box17503_7_gram1225_run32_eq (box17503_7_gram1225_run40_eq)))))

def box17503_7_gram1225 : Tree 11 := .close 46 0x8190918091a4a943906293819081927192312150519891a46084a94397819381648095a893a891a8a98584a3a94360529381438195a891a495a384a3a94393814381a371903153a891a851a850a886a791a4718387a184a1a9819381
private theorem box17503_7_gram1225_checked : box17503_7_gram1225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1224_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1225_run (by decide +kernel)

private def box17503_7_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1224_right.bind (run row17503Orientation.signs 8 0x91a46052a98153a891a850a886a791a484a1a981))).map Grid.toRows)
private def box17503_7_gram1226_run0 : Option (Grid 11) := box17503_7_gram1226_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1226_run0_eq : (box17503_7_gram1224_right.bind (run row17503Orientation.signs 8 0x91a46052a98153a891a850a886a791a484a1a981)) = box17503_7_gram1226_run0 := by decide +kernel

private def box17503_7_gram1226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1226_run0.bind (run row17503Orientation.signs 2 0x91a46052))).map Grid.toRows)
private def box17503_7_gram1226_run8 : Option (Grid 11) := box17503_7_gram1226_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1226_run8_eq : (box17503_7_gram1226_run0.bind (run row17503Orientation.signs 2 0x91a46052)) = box17503_7_gram1226_run8 := by decide +kernel

private theorem box17503_7_gram1226_run : box17503_7_gram1224_right.bind (run row17503Orientation.signs 10 0x91a46052a98153a891a850a886a791a484a1a981) = box17503_7_gram1226_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x91a46052a98153a891a850a886a791a484a1a981 box17503_7_gram1226_run0_eq (box17503_7_gram1226_run8_eq)

private def box17503_7_gram1226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1226_run8 0 0 1 8 (111698619368893) false).map Grid.toRows)
private def box17503_7_gram1226_left : Option (Grid 11) := box17503_7_gram1226_leftRows.map Grid.ofRows
private theorem box17503_7_gram1226_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1226_run8 0 0 1 8 (111698619368893) false = box17503_7_gram1226_left := by decide +kernel

private def box17503_7_gram1226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1226_run8 0 0 1 8 (111698619368893) true).map Grid.toRows)
private def box17503_7_gram1226_right : Option (Grid 11) := box17503_7_gram1226_rightRows.map Grid.ofRows
private theorem box17503_7_gram1226_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1226_run8 0 0 1 8 (111698619368893) true = box17503_7_gram1226_right := by decide +kernel

private def box17503_7_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1226_left.bind (run row17503Orientation.signs 8 0x432032a993a84296a2859285a9434381408182a06480a25050a895a3a94384a1a38193814381a081))).map Grid.toRows)
private def box17503_7_gram1227_run0 : Option (Grid 11) := box17503_7_gram1227_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1227_run0_eq : (box17503_7_gram1226_left.bind (run row17503Orientation.signs 8 0x432032a993a84296a2859285a9434381408182a06480a25050a895a3a94384a1a38193814381a081)) = box17503_7_gram1227_run0 := by decide +kernel

private def box17503_7_gram1227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1227_run0.bind (run row17503Orientation.signs 8 0x432032a993a84296a2859285a9434381408182a06480a250))).map Grid.toRows)
private def box17503_7_gram1227_run8 : Option (Grid 11) := box17503_7_gram1227_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1227_run8_eq : (box17503_7_gram1227_run0.bind (run row17503Orientation.signs 8 0x432032a993a84296a2859285a9434381408182a06480a250)) = box17503_7_gram1227_run8 := by decide +kernel

private def box17503_7_gram1227_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1227_run8.bind (run row17503Orientation.signs 4 0x432032a993a84296))).map Grid.toRows)
private def box17503_7_gram1227_run16 : Option (Grid 11) := box17503_7_gram1227_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1227_run16_eq : (box17503_7_gram1227_run8.bind (run row17503Orientation.signs 4 0x432032a993a84296)) = box17503_7_gram1227_run16 := by decide +kernel

private theorem box17503_7_gram1227_run : box17503_7_gram1226_left.bind (run row17503Orientation.signs 20 0x432032a993a84296a2859285a9434381408182a06480a25050a895a3a94384a1a38193814381a081) = box17503_7_gram1227_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x432032a993a84296a2859285a9434381408182a06480a25050a895a3a94384a1a38193814381a081 box17503_7_gram1227_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x432032a993a84296a2859285a9434381408182a06480a250 box17503_7_gram1227_run8_eq (box17503_7_gram1227_run16_eq))

def box17503_7_gram1227 : Tree 11 := .close 20 0x432032a993a84296a2859285a9434381408182a06480a25050a895a3a94384a1a38193814381a081
private theorem box17503_7_gram1227_checked : box17503_7_gram1227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1226_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1227_run (by decide +kernel)

private def box17503_7_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1226_right.bind (run row17503Orientation.signs 8 0x312032a993a82198829591a495a392a3a253a9439381438182a0a25093a853a891a850a8a98591a495a3a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1228_run0 : Option (Grid 11) := box17503_7_gram1228_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1228_run0_eq : (box17503_7_gram1226_right.bind (run row17503Orientation.signs 8 0x312032a993a82198829591a495a392a3a253a9439381438182a0a25093a853a891a850a8a98591a495a3a94384a1a38193814381a0818031)) = box17503_7_gram1228_run0 := by decide +kernel

private def box17503_7_gram1228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1228_run0.bind (run row17503Orientation.signs 8 0x312032a993a82198829591a495a392a3a253a9439381438182a0a25093a853a891a850a8a98591a4))).map Grid.toRows)
private def box17503_7_gram1228_run8 : Option (Grid 11) := box17503_7_gram1228_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1228_run8_eq : (box17503_7_gram1228_run0.bind (run row17503Orientation.signs 8 0x312032a993a82198829591a495a392a3a253a9439381438182a0a25093a853a891a850a8a98591a4)) = box17503_7_gram1228_run8 := by decide +kernel

private def box17503_7_gram1228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1228_run8.bind (run row17503Orientation.signs 8 0x312032a993a82198829591a495a392a3a253a94393814381))).map Grid.toRows)
private def box17503_7_gram1228_run16 : Option (Grid 11) := box17503_7_gram1228_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1228_run16_eq : (box17503_7_gram1228_run8.bind (run row17503Orientation.signs 8 0x312032a993a82198829591a495a392a3a253a94393814381)) = box17503_7_gram1228_run16 := by decide +kernel

private def box17503_7_gram1228_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1228_run16.bind (run row17503Orientation.signs 4 0x312032a993a82198))).map Grid.toRows)
private def box17503_7_gram1228_run24 : Option (Grid 11) := box17503_7_gram1228_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1228_run24_eq : (box17503_7_gram1228_run16.bind (run row17503Orientation.signs 4 0x312032a993a82198)) = box17503_7_gram1228_run24 := by decide +kernel

private theorem box17503_7_gram1228_run : box17503_7_gram1226_right.bind (run row17503Orientation.signs 28 0x312032a993a82198829591a495a392a3a253a9439381438182a0a25093a853a891a850a8a98591a495a3a94384a1a38193814381a0818031) = box17503_7_gram1228_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x312032a993a82198829591a495a392a3a253a9439381438182a0a25093a853a891a850a8a98591a495a3a94384a1a38193814381a0818031 box17503_7_gram1228_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a993a82198829591a495a392a3a253a9439381438182a0a25093a853a891a850a8a98591a4 box17503_7_gram1228_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a993a82198829591a495a392a3a253a94393814381 box17503_7_gram1228_run16_eq (box17503_7_gram1228_run24_eq)))

def box17503_7_gram1228 : Tree 11 := .close 28 0x312032a993a82198829591a495a392a3a253a9439381438182a0a25093a853a891a850a8a98591a495a3a94384a1a38193814381a0818031
private theorem box17503_7_gram1228_checked : box17503_7_gram1228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1226_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1228_run (by decide +kernel)

def box17503_7_gram1226 : Tree 11 := .split 10 0x91a46052a98153a891a850a886a791a484a1a981 1 8 (111698619368893) box17503_7_gram1227 box17503_7_gram1228
private theorem box17503_7_gram1226_checked : box17503_7_gram1226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1224_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1226_run box17503_7_gram1226_left_eq box17503_7_gram1226_right_eq box17503_7_gram1227_checked box17503_7_gram1228_checked

def box17503_7_gram1224 : Tree 11 := .split 9 0x91a450a487a154a140a1a981a381a041a031 8 10 (-83614375205029) box17503_7_gram1225 box17503_7_gram1226
private theorem box17503_7_gram1224_checked : box17503_7_gram1224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1216_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1224_run box17503_7_gram1224_left_eq box17503_7_gram1224_right_eq box17503_7_gram1225_checked box17503_7_gram1226_checked

def box17503_7_gram1216 : Tree 11 := .split 2 0x51a48031 1 10 (184985290096838) box17503_7_gram1217 box17503_7_gram1224
private theorem box17503_7_gram1216_checked : box17503_7_gram1216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1215_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1216_run box17503_7_gram1216_left_eq box17503_7_gram1216_right_eq box17503_7_gram1217_checked box17503_7_gram1224_checked

private def box17503_7_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1215_right.bind (run row17503Orientation.signs 8 0x9381605250a891a4504354a353a854a14381a371a94191a891a451a47183518387a184a140a1a981a0818031))).map Grid.toRows)
private def box17503_7_gram1229_run0 : Option (Grid 11) := box17503_7_gram1229_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1229_run0_eq : (box17503_7_gram1215_right.bind (run row17503Orientation.signs 8 0x9381605250a891a4504354a353a854a14381a371a94191a891a451a47183518387a184a140a1a981a0818031)) = box17503_7_gram1229_run0 := by decide +kernel

private def box17503_7_gram1229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1229_run0.bind (run row17503Orientation.signs 8 0x9381605250a891a4504354a353a854a14381a371a94191a891a451a4))).map Grid.toRows)
private def box17503_7_gram1229_run8 : Option (Grid 11) := box17503_7_gram1229_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1229_run8_eq : (box17503_7_gram1229_run0.bind (run row17503Orientation.signs 8 0x9381605250a891a4504354a353a854a14381a371a94191a891a451a4)) = box17503_7_gram1229_run8 := by decide +kernel

private def box17503_7_gram1229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1229_run8.bind (run row17503Orientation.signs 6 0x9381605250a891a4504354a3))).map Grid.toRows)
private def box17503_7_gram1229_run16 : Option (Grid 11) := box17503_7_gram1229_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1229_run16_eq : (box17503_7_gram1229_run8.bind (run row17503Orientation.signs 6 0x9381605250a891a4504354a3)) = box17503_7_gram1229_run16 := by decide +kernel

private theorem box17503_7_gram1229_run : box17503_7_gram1215_right.bind (run row17503Orientation.signs 22 0x9381605250a891a4504354a353a854a14381a371a94191a891a451a47183518387a184a140a1a981a0818031) = box17503_7_gram1229_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9381605250a891a4504354a353a854a14381a371a94191a891a451a47183518387a184a140a1a981a0818031 box17503_7_gram1229_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9381605250a891a4504354a353a854a14381a371a94191a891a451a4 box17503_7_gram1229_run8_eq (box17503_7_gram1229_run16_eq))

private def box17503_7_gram1229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1229_run16 0 0 1 10 (184985290096838) false).map Grid.toRows)
private def box17503_7_gram1229_left : Option (Grid 11) := box17503_7_gram1229_leftRows.map Grid.ofRows
private theorem box17503_7_gram1229_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1229_run16 0 0 1 10 (184985290096838) false = box17503_7_gram1229_left := by decide +kernel

private def box17503_7_gram1229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1229_run16 0 0 1 10 (184985290096838) true).map Grid.toRows)
private def box17503_7_gram1229_right : Option (Grid 11) := box17503_7_gram1229_rightRows.map Grid.ofRows
private theorem box17503_7_gram1229_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1229_run16 0 0 1 10 (184985290096838) true = box17503_7_gram1229_right := by decide +kernel

private def box17503_7_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1229_left.bind (run row17503Orientation.signs 5 0x91a4a943438184a1a031))).map Grid.toRows)
private def box17503_7_gram1230_run0 : Option (Grid 11) := box17503_7_gram1230_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1230_run0_eq : (box17503_7_gram1229_left.bind (run row17503Orientation.signs 5 0x91a4a943438184a1a031)) = box17503_7_gram1230_run0 := by decide +kernel

private theorem box17503_7_gram1230_run : box17503_7_gram1229_left.bind (run row17503Orientation.signs 5 0x91a4a943438184a1a031) = box17503_7_gram1230_run0 :=
  box17503_7_gram1230_run0_eq

private def box17503_7_gram1230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1230_run0 0 0 8 10 (-83614375205029) false).map Grid.toRows)
private def box17503_7_gram1230_left : Option (Grid 11) := box17503_7_gram1230_leftRows.map Grid.ofRows
private theorem box17503_7_gram1230_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1230_run0 0 0 8 10 (-83614375205029) false = box17503_7_gram1230_left := by decide +kernel

private def box17503_7_gram1230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1230_run0 0 0 8 10 (-83614375205029) true).map Grid.toRows)
private def box17503_7_gram1230_right : Option (Grid 11) := box17503_7_gram1230_rightRows.map Grid.ofRows
private theorem box17503_7_gram1230_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1230_run0 0 0 8 10 (-83614375205029) true = box17503_7_gram1230_right := by decide +kernel

private def box17503_7_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1230_left.bind (run row17503Orientation.signs 8 0x90525042903195a8429691a492714251a94192316480215093a8a98591a451a454a36052978193814381a371a94195a891a851a850a886a795a3718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_7_gram1231_run0 : Option (Grid 11) := box17503_7_gram1231_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1231_run0_eq : (box17503_7_gram1230_left.bind (run row17503Orientation.signs 8 0x90525042903195a8429691a492714251a94192316480215093a8a98591a451a454a36052978193814381a371a94195a891a851a850a886a795a3718387a184a140a1a981a081)) = box17503_7_gram1231_run0 := by decide +kernel

private def box17503_7_gram1231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1231_run0.bind (run row17503Orientation.signs 8 0x90525042903195a8429691a492714251a94192316480215093a8a98591a451a454a36052978193814381a371a94195a891a851a850a8))).map Grid.toRows)
private def box17503_7_gram1231_run8 : Option (Grid 11) := box17503_7_gram1231_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1231_run8_eq : (box17503_7_gram1231_run0.bind (run row17503Orientation.signs 8 0x90525042903195a8429691a492714251a94192316480215093a8a98591a451a454a36052978193814381a371a94195a891a851a850a8)) = box17503_7_gram1231_run8 := by decide +kernel

private def box17503_7_gram1231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1231_run8.bind (run row17503Orientation.signs 8 0x90525042903195a8429691a492714251a94192316480215093a8a98591a451a454a360529781))).map Grid.toRows)
private def box17503_7_gram1231_run16 : Option (Grid 11) := box17503_7_gram1231_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1231_run16_eq : (box17503_7_gram1231_run8.bind (run row17503Orientation.signs 8 0x90525042903195a8429691a492714251a94192316480215093a8a98591a451a454a360529781)) = box17503_7_gram1231_run16 := by decide +kernel

private def box17503_7_gram1231_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1231_run16.bind (run row17503Orientation.signs 8 0x90525042903195a8429691a492714251a94192316480))).map Grid.toRows)
private def box17503_7_gram1231_run24 : Option (Grid 11) := box17503_7_gram1231_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1231_run24_eq : (box17503_7_gram1231_run16.bind (run row17503Orientation.signs 8 0x90525042903195a8429691a492714251a94192316480)) = box17503_7_gram1231_run24 := by decide +kernel

private def box17503_7_gram1231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1231_run24.bind (run row17503Orientation.signs 3 0x905250429031))).map Grid.toRows)
private def box17503_7_gram1231_run32 : Option (Grid 11) := box17503_7_gram1231_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1231_run32_eq : (box17503_7_gram1231_run24.bind (run row17503Orientation.signs 3 0x905250429031)) = box17503_7_gram1231_run32 := by decide +kernel

private theorem box17503_7_gram1231_run : box17503_7_gram1230_left.bind (run row17503Orientation.signs 35 0x90525042903195a8429691a492714251a94192316480215093a8a98591a451a454a36052978193814381a371a94195a891a851a850a886a795a3718387a184a140a1a981a081) = box17503_7_gram1231_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x90525042903195a8429691a492714251a94192316480215093a8a98591a451a454a36052978193814381a371a94195a891a851a850a886a795a3718387a184a140a1a981a081 box17503_7_gram1231_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x90525042903195a8429691a492714251a94192316480215093a8a98591a451a454a36052978193814381a371a94195a891a851a850a8 box17503_7_gram1231_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x90525042903195a8429691a492714251a94192316480215093a8a98591a451a454a360529781 box17503_7_gram1231_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x90525042903195a8429691a492714251a94192316480 box17503_7_gram1231_run24_eq (box17503_7_gram1231_run32_eq))))

def box17503_7_gram1231 : Tree 11 := .close 35 0x90525042903195a8429691a492714251a94192316480215093a8a98591a451a454a36052978193814381a371a94195a891a851a850a886a795a3718387a184a140a1a981a081
private theorem box17503_7_gram1231_checked : box17503_7_gram1231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1230_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1231_run (by decide +kernel)

private def box17503_7_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1230_right.bind (run row17503Orientation.signs 8 0x91a4a94343818491321093a891a4a9434381215093a891a8a98551a484a354a3a943438195a893a895a384a3a9439381438151a850a884a3))).map Grid.toRows)
private def box17503_7_gram1232_run0 : Option (Grid 11) := box17503_7_gram1232_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1232_run0_eq : (box17503_7_gram1230_right.bind (run row17503Orientation.signs 8 0x91a4a94343818491321093a891a4a9434381215093a891a8a98551a484a354a3a943438195a893a895a384a3a9439381438151a850a884a3)) = box17503_7_gram1232_run0 := by decide +kernel

private def box17503_7_gram1232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1232_run0.bind (run row17503Orientation.signs 8 0x91a4a94343818491321093a891a4a9434381215093a891a8a98551a484a354a3a943438195a893a8))).map Grid.toRows)
private def box17503_7_gram1232_run8 : Option (Grid 11) := box17503_7_gram1232_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1232_run8_eq : (box17503_7_gram1232_run0.bind (run row17503Orientation.signs 8 0x91a4a94343818491321093a891a4a9434381215093a891a8a98551a484a354a3a943438195a893a8)) = box17503_7_gram1232_run8 := by decide +kernel

private def box17503_7_gram1232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1232_run8.bind (run row17503Orientation.signs 8 0x91a4a94343818491321093a891a4a9434381215093a891a8))).map Grid.toRows)
private def box17503_7_gram1232_run16 : Option (Grid 11) := box17503_7_gram1232_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1232_run16_eq : (box17503_7_gram1232_run8.bind (run row17503Orientation.signs 8 0x91a4a94343818491321093a891a4a9434381215093a891a8)) = box17503_7_gram1232_run16 := by decide +kernel

private def box17503_7_gram1232_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1232_run16.bind (run row17503Orientation.signs 4 0x91a4a94343818491))).map Grid.toRows)
private def box17503_7_gram1232_run24 : Option (Grid 11) := box17503_7_gram1232_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1232_run24_eq : (box17503_7_gram1232_run16.bind (run row17503Orientation.signs 4 0x91a4a94343818491)) = box17503_7_gram1232_run24 := by decide +kernel

private theorem box17503_7_gram1232_run : box17503_7_gram1230_right.bind (run row17503Orientation.signs 28 0x91a4a94343818491321093a891a4a9434381215093a891a8a98551a484a354a3a943438195a893a895a384a3a9439381438151a850a884a3) = box17503_7_gram1232_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x91a4a94343818491321093a891a4a9434381215093a891a8a98551a484a354a3a943438195a893a895a384a3a9439381438151a850a884a3 box17503_7_gram1232_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x91a4a94343818491321093a891a4a9434381215093a891a8a98551a484a354a3a943438195a893a8 box17503_7_gram1232_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x91a4a94343818491321093a891a4a9434381215093a891a8 box17503_7_gram1232_run16_eq (box17503_7_gram1232_run24_eq)))

private def box17503_7_gram1232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1232_run24 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram1232_left : Option (Grid 11) := box17503_7_gram1232_leftRows.map Grid.ofRows
private theorem box17503_7_gram1232_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1232_run24 0 0 1 8 (136258057965871) false = box17503_7_gram1232_left := by decide +kernel

private def box17503_7_gram1232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1232_run24 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram1232_right : Option (Grid 11) := box17503_7_gram1232_rightRows.map Grid.ofRows
private theorem box17503_7_gram1232_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1232_run24 0 0 1 8 (136258057965871) true = box17503_7_gram1232_right := by decide +kernel

private def box17503_7_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1232_left.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a9434381a37182a0a25095a850a8a94384a193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1233_run0 : Option (Grid 11) := box17503_7_gram1233_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1233_run0_eq : (box17503_7_gram1232_left.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a9434381a37182a0a25095a850a8a94384a193814381a0818031)) = box17503_7_gram1233_run0 := by decide +kernel

private def box17503_7_gram1233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1233_run0.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a9434381a37182a0a250))).map Grid.toRows)
private def box17503_7_gram1233_run8 : Option (Grid 11) := box17503_7_gram1233_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1233_run8_eq : (box17503_7_gram1233_run0.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a9434381a37182a0a250)) = box17503_7_gram1233_run8 := by decide +kernel

private def box17503_7_gram1233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1233_run8.bind (run row17503Orientation.signs 5 0x312032a993a821988295))).map Grid.toRows)
private def box17503_7_gram1233_run16 : Option (Grid 11) := box17503_7_gram1233_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1233_run16_eq : (box17503_7_gram1233_run8.bind (run row17503Orientation.signs 5 0x312032a993a821988295)) = box17503_7_gram1233_run16 := by decide +kernel

private theorem box17503_7_gram1233_run : box17503_7_gram1232_left.bind (run row17503Orientation.signs 21 0x312032a993a821988295a285928591a4a9434381a37182a0a25095a850a8a94384a193814381a0818031) = box17503_7_gram1233_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x312032a993a821988295a285928591a4a9434381a37182a0a25095a850a8a94384a193814381a0818031 box17503_7_gram1233_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a993a821988295a285928591a4a9434381a37182a0a250 box17503_7_gram1233_run8_eq (box17503_7_gram1233_run16_eq))

def box17503_7_gram1233 : Tree 11 := .close 21 0x312032a993a821988295a285928591a4a9434381a37182a0a25095a850a8a94384a193814381a0818031
private theorem box17503_7_gram1233_checked : box17503_7_gram1233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1232_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1233_run (by decide +kernel)

private def box17503_7_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1232_right.bind (run row17503Orientation.signs 8 0x321032a921a993a891a492a3a293a253a94393814381a371a251215053a891a851a850a891a451a454a37183a94387a184a18491a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1234_run0 : Option (Grid 11) := box17503_7_gram1234_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1234_run0_eq : (box17503_7_gram1232_right.bind (run row17503Orientation.signs 8 0x321032a921a993a891a492a3a293a253a94393814381a371a251215053a891a851a850a891a451a454a37183a94387a184a18491a38193814381a0818031)) = box17503_7_gram1234_run0 := by decide +kernel

private def box17503_7_gram1234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1234_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a492a3a293a253a94393814381a371a251215053a891a851a850a891a451a454a37183a943))).map Grid.toRows)
private def box17503_7_gram1234_run8 : Option (Grid 11) := box17503_7_gram1234_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1234_run8_eq : (box17503_7_gram1234_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a492a3a293a253a94393814381a371a251215053a891a851a850a891a451a454a37183a943)) = box17503_7_gram1234_run8 := by decide +kernel

private def box17503_7_gram1234_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1234_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a891a492a3a293a253a94393814381a371a251215053a8))).map Grid.toRows)
private def box17503_7_gram1234_run16 : Option (Grid 11) := box17503_7_gram1234_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1234_run16_eq : (box17503_7_gram1234_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a891a492a3a293a253a94393814381a371a251215053a8)) = box17503_7_gram1234_run16 := by decide +kernel

private def box17503_7_gram1234_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1234_run16.bind (run row17503Orientation.signs 7 0x321032a921a993a891a492a3a293))).map Grid.toRows)
private def box17503_7_gram1234_run24 : Option (Grid 11) := box17503_7_gram1234_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1234_run24_eq : (box17503_7_gram1234_run16.bind (run row17503Orientation.signs 7 0x321032a921a993a891a492a3a293)) = box17503_7_gram1234_run24 := by decide +kernel

private theorem box17503_7_gram1234_run : box17503_7_gram1232_right.bind (run row17503Orientation.signs 31 0x321032a921a993a891a492a3a293a253a94393814381a371a251215053a891a851a850a891a451a454a37183a94387a184a18491a38193814381a0818031) = box17503_7_gram1234_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x321032a921a993a891a492a3a293a253a94393814381a371a251215053a891a851a850a891a451a454a37183a94387a184a18491a38193814381a0818031 box17503_7_gram1234_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a921a993a891a492a3a293a253a94393814381a371a251215053a891a851a850a891a451a454a37183a943 box17503_7_gram1234_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a993a891a492a3a293a253a94393814381a371a251215053a8 box17503_7_gram1234_run16_eq (box17503_7_gram1234_run24_eq)))

def box17503_7_gram1234 : Tree 11 := .close 31 0x321032a921a993a891a492a3a293a253a94393814381a371a251215053a891a851a850a891a451a454a37183a94387a184a18491a38193814381a0818031
private theorem box17503_7_gram1234_checked : box17503_7_gram1234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1232_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1234_run (by decide +kernel)

def box17503_7_gram1232 : Tree 11 := .split 28 0x91a4a94343818491321093a891a4a9434381215093a891a8a98551a484a354a3a943438195a893a895a384a3a9439381438151a850a884a3 1 8 (136258057965871) box17503_7_gram1233 box17503_7_gram1234
private theorem box17503_7_gram1232_checked : box17503_7_gram1232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1230_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1232_run box17503_7_gram1232_left_eq box17503_7_gram1232_right_eq box17503_7_gram1233_checked box17503_7_gram1234_checked

def box17503_7_gram1230 : Tree 11 := .split 5 0x91a4a943438184a1a031 8 10 (-83614375205029) box17503_7_gram1231 box17503_7_gram1232
private theorem box17503_7_gram1230_checked : box17503_7_gram1230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1229_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1230_run box17503_7_gram1230_left_eq box17503_7_gram1230_right_eq box17503_7_gram1231_checked box17503_7_gram1232_checked

private def box17503_7_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1229_right.bind (run row17503Orientation.signs 8 0x321032a9219882a592a382a3a293a253938132403210429691a492a3a94393814381a371a27142516480215053a891a851a850a886a791a451a484a354a37183a94387a184a140a1a081a371a031))).map Grid.toRows)
private def box17503_7_gram1235_run0 : Option (Grid 11) := box17503_7_gram1235_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1235_run0_eq : (box17503_7_gram1229_right.bind (run row17503Orientation.signs 8 0x321032a9219882a592a382a3a293a253938132403210429691a492a3a94393814381a371a27142516480215053a891a851a850a886a791a451a484a354a37183a94387a184a140a1a081a371a031)) = box17503_7_gram1235_run0 := by decide +kernel

private def box17503_7_gram1235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1235_run0.bind (run row17503Orientation.signs 8 0x321032a9219882a592a382a3a293a253938132403210429691a492a3a94393814381a371a27142516480215053a891a851a850a886a791a451a484a354a3))).map Grid.toRows)
private def box17503_7_gram1235_run8 : Option (Grid 11) := box17503_7_gram1235_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1235_run8_eq : (box17503_7_gram1235_run0.bind (run row17503Orientation.signs 8 0x321032a9219882a592a382a3a293a253938132403210429691a492a3a94393814381a371a27142516480215053a891a851a850a886a791a451a484a354a3)) = box17503_7_gram1235_run8 := by decide +kernel

private def box17503_7_gram1235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1235_run8.bind (run row17503Orientation.signs 8 0x321032a9219882a592a382a3a293a253938132403210429691a492a3a94393814381a371a27142516480215053a8))).map Grid.toRows)
private def box17503_7_gram1235_run16 : Option (Grid 11) := box17503_7_gram1235_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1235_run16_eq : (box17503_7_gram1235_run8.bind (run row17503Orientation.signs 8 0x321032a9219882a592a382a3a293a253938132403210429691a492a3a94393814381a371a27142516480215053a8)) = box17503_7_gram1235_run16 := by decide +kernel

private def box17503_7_gram1235_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1235_run16.bind (run row17503Orientation.signs 8 0x321032a9219882a592a382a3a293a253938132403210429691a492a3a943))).map Grid.toRows)
private def box17503_7_gram1235_run24 : Option (Grid 11) := box17503_7_gram1235_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1235_run24_eq : (box17503_7_gram1235_run16.bind (run row17503Orientation.signs 8 0x321032a9219882a592a382a3a293a253938132403210429691a492a3a943)) = box17503_7_gram1235_run24 := by decide +kernel

private def box17503_7_gram1235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1235_run24.bind (run row17503Orientation.signs 7 0x321032a9219882a592a382a3a293))).map Grid.toRows)
private def box17503_7_gram1235_run32 : Option (Grid 11) := box17503_7_gram1235_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1235_run32_eq : (box17503_7_gram1235_run24.bind (run row17503Orientation.signs 7 0x321032a9219882a592a382a3a293)) = box17503_7_gram1235_run32 := by decide +kernel

private theorem box17503_7_gram1235_run : box17503_7_gram1229_right.bind (run row17503Orientation.signs 39 0x321032a9219882a592a382a3a293a253938132403210429691a492a3a94393814381a371a27142516480215053a891a851a850a886a791a451a484a354a37183a94387a184a140a1a081a371a031) = box17503_7_gram1235_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x321032a9219882a592a382a3a293a253938132403210429691a492a3a94393814381a371a27142516480215053a891a851a850a886a791a451a484a354a37183a94387a184a140a1a081a371a031 box17503_7_gram1235_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a9219882a592a382a3a293a253938132403210429691a492a3a94393814381a371a27142516480215053a891a851a850a886a791a451a484a354a3 box17503_7_gram1235_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a9219882a592a382a3a293a253938132403210429691a492a3a94393814381a371a27142516480215053a8 box17503_7_gram1235_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a9219882a592a382a3a293a253938132403210429691a492a3a943 box17503_7_gram1235_run24_eq (box17503_7_gram1235_run32_eq))))

def box17503_7_gram1235 : Tree 11 := .close 39 0x321032a9219882a592a382a3a293a253938132403210429691a492a3a94393814381a371a27142516480215053a891a851a850a886a791a451a484a354a37183a94387a184a140a1a081a371a031
private theorem box17503_7_gram1235_checked : box17503_7_gram1235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1229_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1235_run (by decide +kernel)

def box17503_7_gram1229 : Tree 11 := .split 22 0x9381605250a891a4504354a353a854a14381a371a94191a891a451a47183518387a184a140a1a981a0818031 1 10 (184985290096838) box17503_7_gram1230 box17503_7_gram1235
private theorem box17503_7_gram1229_checked : box17503_7_gram1229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1215_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1229_run box17503_7_gram1229_left_eq box17503_7_gram1229_right_eq box17503_7_gram1230_checked box17503_7_gram1235_checked

def box17503_7_gram1215 : Tree 11 := .split 0 0x0 1 8 (123978338667382) box17503_7_gram1216 box17503_7_gram1229
theorem box17503_7_gram1215_checked : box17503_7_gram1215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1214_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1215_run box17503_7_gram1215_left_eq box17503_7_gram1215_right_eq box17503_7_gram1216_checked box17503_7_gram1229_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

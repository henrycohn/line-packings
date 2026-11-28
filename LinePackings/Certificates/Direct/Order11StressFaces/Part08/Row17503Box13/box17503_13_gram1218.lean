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
private theorem box17503_13_gram1218_run : box17503_13_gram1217_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1217_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1217_left

private def box17503_13_gram1218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1217_left 0 0 8 10 (-51702171059240) false).map Grid.toRows)
private def box17503_13_gram1218_left : Option (Grid 11) := box17503_13_gram1218_leftRows.map Grid.ofRows
private theorem box17503_13_gram1218_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1217_left 0 0 8 10 (-51702171059240) false = box17503_13_gram1218_left := by decide +kernel

private def box17503_13_gram1218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1217_left 0 0 8 10 (-51702171059240) true).map Grid.toRows)
private def box17503_13_gram1218_right : Option (Grid 11) := box17503_13_gram1218_rightRows.map Grid.ofRows
private theorem box17503_13_gram1218_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1217_left 0 0 8 10 (-51702171059240) true = box17503_13_gram1218_right := by decide +kernel

private theorem box17503_13_gram1219_run : box17503_13_gram1218_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1218_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1218_left

private def box17503_13_gram1219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1218_left 0 0 1 8 (55969914769670) false).map Grid.toRows)
private def box17503_13_gram1219_left : Option (Grid 11) := box17503_13_gram1219_leftRows.map Grid.ofRows
private theorem box17503_13_gram1219_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1218_left 0 0 1 8 (55969914769670) false = box17503_13_gram1219_left := by decide +kernel

private def box17503_13_gram1219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1218_left 0 0 1 8 (55969914769670) true).map Grid.toRows)
private def box17503_13_gram1219_right : Option (Grid 11) := box17503_13_gram1219_rightRows.map Grid.ofRows
private theorem box17503_13_gram1219_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1218_left 0 0 1 8 (55969914769670) true = box17503_13_gram1219_right := by decide +kernel

private def box17503_13_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1219_left.bind (run row17503Orientation.signs 8 0x804184a0403143104381a041403184a0a18043104381a081a071403184a143817081))).map Grid.toRows)
private def box17503_13_gram1220_run0 : Option (Grid 11) := box17503_13_gram1220_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1220_run0_eq : (box17503_13_gram1219_left.bind (run row17503Orientation.signs 8 0x804184a0403143104381a041403184a0a18043104381a081a071403184a143817081)) = box17503_13_gram1220_run0 := by decide +kernel

private def box17503_13_gram1220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1220_run0.bind (run row17503Orientation.signs 8 0x804184a0403143104381a041403184a0a180))).map Grid.toRows)
private def box17503_13_gram1220_run8 : Option (Grid 11) := box17503_13_gram1220_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1220_run8_eq : (box17503_13_gram1220_run0.bind (run row17503Orientation.signs 8 0x804184a0403143104381a041403184a0a180)) = box17503_13_gram1220_run8 := by decide +kernel

private def box17503_13_gram1220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1220_run8.bind (run row17503Orientation.signs 1 0x8041))).map Grid.toRows)
private def box17503_13_gram1220_run16 : Option (Grid 11) := box17503_13_gram1220_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1220_run16_eq : (box17503_13_gram1220_run8.bind (run row17503Orientation.signs 1 0x8041)) = box17503_13_gram1220_run16 := by decide +kernel

private theorem box17503_13_gram1220_run : box17503_13_gram1219_left.bind (run row17503Orientation.signs 17 0x804184a0403143104381a041403184a0a18043104381a081a071403184a143817081) = box17503_13_gram1220_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x804184a0403143104381a041403184a0a18043104381a081a071403184a143817081 box17503_13_gram1220_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x804184a0403143104381a041403184a0a180 box17503_13_gram1220_run8_eq (box17503_13_gram1220_run16_eq))

def box17503_13_gram1220 : Tree 11 := .close 17 0x804184a0403143104381a041403184a0a18043104381a081a071403184a143817081
private theorem box17503_13_gram1220_checked : box17503_13_gram1220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1219_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1220_run (by decide +kernel)

private def box17503_13_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1219_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_13_gram1221_run0 : Option (Grid 11) := box17503_13_gram1221_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1221_run0_eq : (box17503_13_gram1219_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_13_gram1221_run0 := by decide +kernel

private theorem box17503_13_gram1221_run : box17503_13_gram1219_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_13_gram1221_run0 :=
  box17503_13_gram1221_run0_eq

private def box17503_13_gram1221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1221_run0 0 0 1 10 (125969007956762) false).map Grid.toRows)
private def box17503_13_gram1221_left : Option (Grid 11) := box17503_13_gram1221_leftRows.map Grid.ofRows
private theorem box17503_13_gram1221_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1221_run0 0 0 1 10 (125969007956762) false = box17503_13_gram1221_left := by decide +kernel

private def box17503_13_gram1221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1221_run0 0 0 1 10 (125969007956762) true).map Grid.toRows)
private def box17503_13_gram1221_right : Option (Grid 11) := box17503_13_gram1221_rightRows.map Grid.ofRows
private theorem box17503_13_gram1221_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1221_run0 0 0 1 10 (125969007956762) true = box17503_13_gram1221_right := by decide +kernel

private def box17503_13_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1221_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a1a28582a1a28582a1a28582a12130a21032102130321021a040a1a081a04140814031438184a1))).map Grid.toRows)
private def box17503_13_gram1222_run0 : Option (Grid 11) := box17503_13_gram1222_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1222_run0_eq : (box17503_13_gram1221_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a1a28582a1a28582a1a28582a12130a21032102130321021a040a1a081a04140814031438184a1)) = box17503_13_gram1222_run0 := by decide +kernel

private def box17503_13_gram1222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1222_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a1a28582a1a28582a1a28582a12130a210321021303210))).map Grid.toRows)
private def box17503_13_gram1222_run8 : Option (Grid 11) := box17503_13_gram1222_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1222_run8_eq : (box17503_13_gram1222_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a1a28582a1a28582a1a28582a12130a210321021303210)) = box17503_13_gram1222_run8 := by decide +kernel

private def box17503_13_gram1222_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1222_run8.bind (run row17503Orientation.signs 7 0xa28582a0a28582a1a28582a1a285))).map Grid.toRows)
private def box17503_13_gram1222_run16 : Option (Grid 11) := box17503_13_gram1222_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1222_run16_eq : (box17503_13_gram1222_run8.bind (run row17503Orientation.signs 7 0xa28582a0a28582a1a28582a1a285)) = box17503_13_gram1222_run16 := by decide +kernel

private theorem box17503_13_gram1222_run : box17503_13_gram1221_left.bind (run row17503Orientation.signs 23 0xa28582a0a28582a1a28582a1a28582a1a28582a12130a21032102130321021a040a1a081a04140814031438184a1) = box17503_13_gram1222_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa28582a0a28582a1a28582a1a28582a1a28582a12130a21032102130321021a040a1a081a04140814031438184a1 box17503_13_gram1222_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a1a28582a1a28582a1a28582a12130a210321021303210 box17503_13_gram1222_run8_eq (box17503_13_gram1222_run16_eq))

private def box17503_13_gram1222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1222_run16 0 0 8 10 (-76457783358415) false).map Grid.toRows)
private def box17503_13_gram1222_left : Option (Grid 11) := box17503_13_gram1222_leftRows.map Grid.ofRows
private theorem box17503_13_gram1222_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1222_run16 0 0 8 10 (-76457783358415) false = box17503_13_gram1222_left := by decide +kernel

private def box17503_13_gram1222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1222_run16 0 0 8 10 (-76457783358415) true).map Grid.toRows)
private def box17503_13_gram1222_right : Option (Grid 11) := box17503_13_gram1222_rightRows.map Grid.ofRows
private theorem box17503_13_gram1222_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1222_run16 0 0 8 10 (-76457783358415) true = box17503_13_gram1222_right := by decide +kernel

private def box17503_13_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1222_left.bind (run row17503Orientation.signs 8 0xa28584a082a0a2854081904184a082a0a285918482a0a285408184a082a0))).map Grid.toRows)
private def box17503_13_gram1223_run0 : Option (Grid 11) := box17503_13_gram1223_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1223_run0_eq : (box17503_13_gram1222_left.bind (run row17503Orientation.signs 8 0xa28584a082a0a2854081904184a082a0a285918482a0a285408184a082a0)) = box17503_13_gram1223_run0 := by decide +kernel

private def box17503_13_gram1223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1223_run0.bind (run row17503Orientation.signs 7 0xa28584a082a0a2854081904184a0))).map Grid.toRows)
private def box17503_13_gram1223_run8 : Option (Grid 11) := box17503_13_gram1223_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1223_run8_eq : (box17503_13_gram1223_run0.bind (run row17503Orientation.signs 7 0xa28584a082a0a2854081904184a0)) = box17503_13_gram1223_run8 := by decide +kernel

private theorem box17503_13_gram1223_run : box17503_13_gram1222_left.bind (run row17503Orientation.signs 15 0xa28584a082a0a2854081904184a082a0a285918482a0a285408184a082a0) = box17503_13_gram1223_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28584a082a0a2854081904184a082a0a285918482a0a285408184a082a0 box17503_13_gram1223_run0_eq (box17503_13_gram1223_run8_eq)

private def box17503_13_gram1223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1223_run8 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram1223_left : Option (Grid 11) := box17503_13_gram1223_leftRows.map Grid.ofRows
private theorem box17503_13_gram1223_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1223_run8 0 0 1 8 (80014236450439) false = box17503_13_gram1223_left := by decide +kernel

private def box17503_13_gram1223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1223_run8 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram1223_right : Option (Grid 11) := box17503_13_gram1223_rightRows.map Grid.ofRows
private theorem box17503_13_gram1223_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1223_run8 0 0 1 8 (80014236450439) true = box17503_13_gram1223_right := by decide +kernel

private def box17503_13_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1223_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731))).map Grid.toRows)
private def box17503_13_gram1224_run0 : Option (Grid 11) := box17503_13_gram1224_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1224_run0_eq : (box17503_13_gram1223_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731)) = box17503_13_gram1224_run0 := by decide +kernel

private theorem box17503_13_gram1224_run : box17503_13_gram1223_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731) = box17503_13_gram1224_run0 :=
  box17503_13_gram1224_run0_eq

def box17503_13_gram1224 : Tree 11 := .close 4 0xa87387a1a3818731
private theorem box17503_13_gram1224_checked : box17503_13_gram1224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1223_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1224_run (by decide +kernel)

private def box17503_13_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1223_right.bind (run row17503Orientation.signs 8 0xa941a921918021303210219891a491a290a2906292a182a0a9402130a920a2859062603292a1a9819081408184a082a03240213043104298a285918492a1a9814381408184a082a042a032a021a09184a381a08140818031))).map Grid.toRows)
private def box17503_13_gram1225_run0 : Option (Grid 11) := box17503_13_gram1225_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1225_run0_eq : (box17503_13_gram1223_right.bind (run row17503Orientation.signs 8 0xa941a921918021303210219891a491a290a2906292a182a0a9402130a920a2859062603292a1a9819081408184a082a03240213043104298a285918492a1a9814381408184a082a042a032a021a09184a381a08140818031)) = box17503_13_gram1225_run0 := by decide +kernel

private def box17503_13_gram1225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1225_run0.bind (run row17503Orientation.signs 8 0xa941a921918021303210219891a491a290a2906292a182a0a9402130a920a2859062603292a1a9819081408184a082a03240213043104298a285918492a1a9814381408184a082a0))).map Grid.toRows)
private def box17503_13_gram1225_run8 : Option (Grid 11) := box17503_13_gram1225_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1225_run8_eq : (box17503_13_gram1225_run0.bind (run row17503Orientation.signs 8 0xa941a921918021303210219891a491a290a2906292a182a0a9402130a920a2859062603292a1a9819081408184a082a03240213043104298a285918492a1a9814381408184a082a0)) = box17503_13_gram1225_run8 := by decide +kernel

private def box17503_13_gram1225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1225_run8.bind (run row17503Orientation.signs 8 0xa941a921918021303210219891a491a290a2906292a182a0a9402130a920a2859062603292a1a9819081408184a082a03240213043104298))).map Grid.toRows)
private def box17503_13_gram1225_run16 : Option (Grid 11) := box17503_13_gram1225_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1225_run16_eq : (box17503_13_gram1225_run8.bind (run row17503Orientation.signs 8 0xa941a921918021303210219891a491a290a2906292a182a0a9402130a920a2859062603292a1a9819081408184a082a03240213043104298)) = box17503_13_gram1225_run16 := by decide +kernel

private def box17503_13_gram1225_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1225_run16.bind (run row17503Orientation.signs 8 0xa941a921918021303210219891a491a290a2906292a182a0a9402130a920a2859062603292a1a981))).map Grid.toRows)
private def box17503_13_gram1225_run24 : Option (Grid 11) := box17503_13_gram1225_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1225_run24_eq : (box17503_13_gram1225_run16.bind (run row17503Orientation.signs 8 0xa941a921918021303210219891a491a290a2906292a182a0a9402130a920a2859062603292a1a981)) = box17503_13_gram1225_run24 := by decide +kernel

private def box17503_13_gram1225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1225_run24.bind (run row17503Orientation.signs 8 0xa941a921918021303210219891a491a290a2906292a182a0))).map Grid.toRows)
private def box17503_13_gram1225_run32 : Option (Grid 11) := box17503_13_gram1225_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1225_run32_eq : (box17503_13_gram1225_run24.bind (run row17503Orientation.signs 8 0xa941a921918021303210219891a491a290a2906292a182a0)) = box17503_13_gram1225_run32 := by decide +kernel

private def box17503_13_gram1225_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1225_run32.bind (run row17503Orientation.signs 4 0xa941a92191802130))).map Grid.toRows)
private def box17503_13_gram1225_run40 : Option (Grid 11) := box17503_13_gram1225_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1225_run40_eq : (box17503_13_gram1225_run32.bind (run row17503Orientation.signs 4 0xa941a92191802130)) = box17503_13_gram1225_run40 := by decide +kernel

private theorem box17503_13_gram1225_run : box17503_13_gram1223_right.bind (run row17503Orientation.signs 44 0xa941a921918021303210219891a491a290a2906292a182a0a9402130a920a2859062603292a1a9819081408184a082a03240213043104298a285918492a1a9814381408184a082a042a032a021a09184a381a08140818031) = box17503_13_gram1225_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa941a921918021303210219891a491a290a2906292a182a0a9402130a920a2859062603292a1a9819081408184a082a03240213043104298a285918492a1a9814381408184a082a042a032a021a09184a381a08140818031 box17503_13_gram1225_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa941a921918021303210219891a491a290a2906292a182a0a9402130a920a2859062603292a1a9819081408184a082a03240213043104298a285918492a1a9814381408184a082a0 box17503_13_gram1225_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa941a921918021303210219891a491a290a2906292a182a0a9402130a920a2859062603292a1a9819081408184a082a03240213043104298 box17503_13_gram1225_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa941a921918021303210219891a491a290a2906292a182a0a9402130a920a2859062603292a1a981 box17503_13_gram1225_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa941a921918021303210219891a491a290a2906292a182a0 box17503_13_gram1225_run32_eq (box17503_13_gram1225_run40_eq)))))

def box17503_13_gram1225 : Tree 11 := .close 44 0xa941a921918021303210219891a491a290a2906292a182a0a9402130a920a2859062603292a1a9819081408184a082a03240213043104298a285918492a1a9814381408184a082a042a032a021a09184a381a08140818031
private theorem box17503_13_gram1225_checked : box17503_13_gram1225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1223_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1225_run (by decide +kernel)

def box17503_13_gram1223 : Tree 11 := .split 15 0xa28584a082a0a2854081904184a082a0a285918482a0a285408184a082a0 1 8 (80014236450439) box17503_13_gram1224 box17503_13_gram1225
private theorem box17503_13_gram1223_checked : box17503_13_gram1223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1222_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1223_run box17503_13_gram1223_left_eq box17503_13_gram1223_right_eq box17503_13_gram1224_checked box17503_13_gram1225_checked

private def box17503_13_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1222_right.bind (run row17503Orientation.signs 8 0x97a1a9719761a9809180a940619891a49762906292a172a14031a980a9402130612043107296a2859062603243819231403184a082a043103210a28591a4a98193819041403182a02130321021a8a28591a4a981438184a082a021304310321021a8a285918440a1a08184a082a0))).map Grid.toRows)
private def box17503_13_gram1226_run0 : Option (Grid 11) := box17503_13_gram1226_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1226_run0_eq : (box17503_13_gram1222_right.bind (run row17503Orientation.signs 8 0x97a1a9719761a9809180a940619891a49762906292a172a14031a980a9402130612043107296a2859062603243819231403184a082a043103210a28591a4a98193819041403182a02130321021a8a28591a4a981438184a082a021304310321021a8a285918440a1a08184a082a0)) = box17503_13_gram1226_run0 := by decide +kernel

private def box17503_13_gram1226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1226_run0.bind (run row17503Orientation.signs 8 0x97a1a9719761a9809180a940619891a49762906292a172a14031a980a9402130612043107296a2859062603243819231403184a082a043103210a28591a4a98193819041403182a02130321021a8a28591a4a981438184a082a021304310))).map Grid.toRows)
private def box17503_13_gram1226_run8 : Option (Grid 11) := box17503_13_gram1226_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1226_run8_eq : (box17503_13_gram1226_run0.bind (run row17503Orientation.signs 8 0x97a1a9719761a9809180a940619891a49762906292a172a14031a980a9402130612043107296a2859062603243819231403184a082a043103210a28591a4a98193819041403182a02130321021a8a28591a4a981438184a082a021304310)) = box17503_13_gram1226_run8 := by decide +kernel

private def box17503_13_gram1226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1226_run8.bind (run row17503Orientation.signs 8 0x97a1a9719761a9809180a940619891a49762906292a172a14031a980a9402130612043107296a2859062603243819231403184a082a043103210a28591a4a98193819041403182a02130321021a8))).map Grid.toRows)
private def box17503_13_gram1226_run16 : Option (Grid 11) := box17503_13_gram1226_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1226_run16_eq : (box17503_13_gram1226_run8.bind (run row17503Orientation.signs 8 0x97a1a9719761a9809180a940619891a49762906292a172a14031a980a9402130612043107296a2859062603243819231403184a082a043103210a28591a4a98193819041403182a02130321021a8)) = box17503_13_gram1226_run16 := by decide +kernel

private def box17503_13_gram1226_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1226_run16.bind (run row17503Orientation.signs 8 0x97a1a9719761a9809180a940619891a49762906292a172a14031a980a9402130612043107296a2859062603243819231403184a082a043103210a28591a4))).map Grid.toRows)
private def box17503_13_gram1226_run24 : Option (Grid 11) := box17503_13_gram1226_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1226_run24_eq : (box17503_13_gram1226_run16.bind (run row17503Orientation.signs 8 0x97a1a9719761a9809180a940619891a49762906292a172a14031a980a9402130612043107296a2859062603243819231403184a082a043103210a28591a4)) = box17503_13_gram1226_run24 := by decide +kernel

private def box17503_13_gram1226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1226_run24.bind (run row17503Orientation.signs 8 0x97a1a9719761a9809180a940619891a49762906292a172a14031a980a9402130612043107296a285906260324381))).map Grid.toRows)
private def box17503_13_gram1226_run32 : Option (Grid 11) := box17503_13_gram1226_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1226_run32_eq : (box17503_13_gram1226_run24.bind (run row17503Orientation.signs 8 0x97a1a9719761a9809180a940619891a49762906292a172a14031a980a9402130612043107296a285906260324381)) = box17503_13_gram1226_run32 := by decide +kernel

private def box17503_13_gram1226_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1226_run32.bind (run row17503Orientation.signs 8 0x97a1a9719761a9809180a940619891a49762906292a172a14031a980a940))).map Grid.toRows)
private def box17503_13_gram1226_run40 : Option (Grid 11) := box17503_13_gram1226_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1226_run40_eq : (box17503_13_gram1226_run32.bind (run row17503Orientation.signs 8 0x97a1a9719761a9809180a940619891a49762906292a172a14031a980a940)) = box17503_13_gram1226_run40 := by decide +kernel

private def box17503_13_gram1226_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1226_run40.bind (run row17503Orientation.signs 7 0x97a1a9719761a9809180a9406198))).map Grid.toRows)
private def box17503_13_gram1226_run48 : Option (Grid 11) := box17503_13_gram1226_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1226_run48_eq : (box17503_13_gram1226_run40.bind (run row17503Orientation.signs 7 0x97a1a9719761a9809180a9406198)) = box17503_13_gram1226_run48 := by decide +kernel

private theorem box17503_13_gram1226_run : box17503_13_gram1222_right.bind (run row17503Orientation.signs 55 0x97a1a9719761a9809180a940619891a49762906292a172a14031a980a9402130612043107296a2859062603243819231403184a082a043103210a28591a4a98193819041403182a02130321021a8a28591a4a981438184a082a021304310321021a8a285918440a1a08184a082a0) = box17503_13_gram1226_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x97a1a9719761a9809180a940619891a49762906292a172a14031a980a9402130612043107296a2859062603243819231403184a082a043103210a28591a4a98193819041403182a02130321021a8a28591a4a981438184a082a021304310321021a8a285918440a1a08184a082a0 box17503_13_gram1226_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x97a1a9719761a9809180a940619891a49762906292a172a14031a980a9402130612043107296a2859062603243819231403184a082a043103210a28591a4a98193819041403182a02130321021a8a28591a4a981438184a082a021304310 box17503_13_gram1226_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x97a1a9719761a9809180a940619891a49762906292a172a14031a980a9402130612043107296a2859062603243819231403184a082a043103210a28591a4a98193819041403182a02130321021a8 box17503_13_gram1226_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x97a1a9719761a9809180a940619891a49762906292a172a14031a980a9402130612043107296a2859062603243819231403184a082a043103210a28591a4 box17503_13_gram1226_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x97a1a9719761a9809180a940619891a49762906292a172a14031a980a9402130612043107296a285906260324381 box17503_13_gram1226_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x97a1a9719761a9809180a940619891a49762906292a172a14031a980a940 box17503_13_gram1226_run40_eq (box17503_13_gram1226_run48_eq))))))

def box17503_13_gram1226 : Tree 11 := .close 55 0x97a1a9719761a9809180a940619891a49762906292a172a14031a980a9402130612043107296a2859062603243819231403184a082a043103210a28591a4a98193819041403182a02130321021a8a28591a4a981438184a082a021304310321021a8a285918440a1a08184a082a0
private theorem box17503_13_gram1226_checked : box17503_13_gram1226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1222_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1226_run (by decide +kernel)

def box17503_13_gram1222 : Tree 11 := .split 23 0xa28582a0a28582a1a28582a1a28582a1a28582a12130a21032102130321021a040a1a081a04140814031438184a1 8 10 (-76457783358415) box17503_13_gram1223 box17503_13_gram1226
private theorem box17503_13_gram1222_checked : box17503_13_gram1222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1221_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1222_run box17503_13_gram1222_left_eq box17503_13_gram1222_right_eq box17503_13_gram1223_checked box17503_13_gram1226_checked

private def box17503_13_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1221_right.bind (run row17503Orientation.signs 3 0x91a440a1a041))).map Grid.toRows)
private def box17503_13_gram1227_run0 : Option (Grid 11) := box17503_13_gram1227_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1227_run0_eq : (box17503_13_gram1221_right.bind (run row17503Orientation.signs 3 0x91a440a1a041)) = box17503_13_gram1227_run0 := by decide +kernel

private theorem box17503_13_gram1227_run : box17503_13_gram1221_right.bind (run row17503Orientation.signs 3 0x91a440a1a041) = box17503_13_gram1227_run0 :=
  box17503_13_gram1227_run0_eq

private def box17503_13_gram1227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1227_run0 0 0 8 10 (-76457783358415) false).map Grid.toRows)
private def box17503_13_gram1227_left : Option (Grid 11) := box17503_13_gram1227_leftRows.map Grid.ofRows
private theorem box17503_13_gram1227_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1227_run0 0 0 8 10 (-76457783358415) false = box17503_13_gram1227_left := by decide +kernel

private def box17503_13_gram1227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1227_run0 0 0 8 10 (-76457783358415) true).map Grid.toRows)
private def box17503_13_gram1227_right : Option (Grid 11) := box17503_13_gram1227_rightRows.map Grid.ofRows
private theorem box17503_13_gram1227_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1227_run0 0 0 8 10 (-76457783358415) true = box17503_13_gram1227_right := by decide +kernel

private theorem box17503_13_gram1228_run : box17503_13_gram1227_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1227_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1227_left

private def box17503_13_gram1228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1227_left 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram1228_left : Option (Grid 11) := box17503_13_gram1228_leftRows.map Grid.ofRows
private theorem box17503_13_gram1228_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1227_left 0 0 1 8 (80014236450439) false = box17503_13_gram1228_left := by decide +kernel

private def box17503_13_gram1228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1227_left 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram1228_right : Option (Grid 11) := box17503_13_gram1228_rightRows.map Grid.ofRows
private theorem box17503_13_gram1228_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1227_left 0 0 1 8 (80014236450439) true = box17503_13_gram1228_right := by decide +kernel

private def box17503_13_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1228_left.bind (run row17503Orientation.signs 8 0x809490626032904180419231403184a032a0213043103210a285938491844381408184a082a021a0a250a310431050a850a240a1a0818031))).map Grid.toRows)
private def box17503_13_gram1229_run0 : Option (Grid 11) := box17503_13_gram1229_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1229_run0_eq : (box17503_13_gram1228_left.bind (run row17503Orientation.signs 8 0x809490626032904180419231403184a032a0213043103210a285938491844381408184a082a021a0a250a310431050a850a240a1a0818031)) = box17503_13_gram1229_run0 := by decide +kernel

private def box17503_13_gram1229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1229_run0.bind (run row17503Orientation.signs 8 0x809490626032904180419231403184a032a0213043103210a285938491844381408184a082a021a0))).map Grid.toRows)
private def box17503_13_gram1229_run8 : Option (Grid 11) := box17503_13_gram1229_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1229_run8_eq : (box17503_13_gram1229_run0.bind (run row17503Orientation.signs 8 0x809490626032904180419231403184a032a0213043103210a285938491844381408184a082a021a0)) = box17503_13_gram1229_run8 := by decide +kernel

private def box17503_13_gram1229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1229_run8.bind (run row17503Orientation.signs 8 0x809490626032904180419231403184a032a0213043103210))).map Grid.toRows)
private def box17503_13_gram1229_run16 : Option (Grid 11) := box17503_13_gram1229_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1229_run16_eq : (box17503_13_gram1229_run8.bind (run row17503Orientation.signs 8 0x809490626032904180419231403184a032a0213043103210)) = box17503_13_gram1229_run16 := by decide +kernel

private def box17503_13_gram1229_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1229_run16.bind (run row17503Orientation.signs 4 0x8094906260329041))).map Grid.toRows)
private def box17503_13_gram1229_run24 : Option (Grid 11) := box17503_13_gram1229_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1229_run24_eq : (box17503_13_gram1229_run16.bind (run row17503Orientation.signs 4 0x8094906260329041)) = box17503_13_gram1229_run24 := by decide +kernel

private theorem box17503_13_gram1229_run : box17503_13_gram1228_left.bind (run row17503Orientation.signs 28 0x809490626032904180419231403184a032a0213043103210a285938491844381408184a082a021a0a250a310431050a850a240a1a0818031) = box17503_13_gram1229_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x809490626032904180419231403184a032a0213043103210a285938491844381408184a082a021a0a250a310431050a850a240a1a0818031 box17503_13_gram1229_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x809490626032904180419231403184a032a0213043103210a285938491844381408184a082a021a0 box17503_13_gram1229_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x809490626032904180419231403184a032a0213043103210 box17503_13_gram1229_run16_eq (box17503_13_gram1229_run24_eq)))

def box17503_13_gram1229 : Tree 11 := .close 28 0x809490626032904180419231403184a032a0213043103210a285938491844381408184a082a021a0a250a310431050a850a240a1a0818031
private theorem box17503_13_gram1229_checked : box17503_13_gram1229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1228_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1229_run (by decide +kernel)

private def box17503_13_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1228_right.bind (run row17503Orientation.signs 8 0x5198918484a0958090844081904184a051a050a840a1a0818031))).map Grid.toRows)
private def box17503_13_gram1230_run0 : Option (Grid 11) := box17503_13_gram1230_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1230_run0_eq : (box17503_13_gram1228_right.bind (run row17503Orientation.signs 8 0x5198918484a0958090844081904184a051a050a840a1a0818031)) = box17503_13_gram1230_run0 := by decide +kernel

private def box17503_13_gram1230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1230_run0.bind (run row17503Orientation.signs 5 0x5198918484a095809084))).map Grid.toRows)
private def box17503_13_gram1230_run8 : Option (Grid 11) := box17503_13_gram1230_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1230_run8_eq : (box17503_13_gram1230_run0.bind (run row17503Orientation.signs 5 0x5198918484a095809084)) = box17503_13_gram1230_run8 := by decide +kernel

private theorem box17503_13_gram1230_run : box17503_13_gram1228_right.bind (run row17503Orientation.signs 13 0x5198918484a0958090844081904184a051a050a840a1a0818031) = box17503_13_gram1230_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x5198918484a0958090844081904184a051a050a840a1a0818031 box17503_13_gram1230_run0_eq (box17503_13_gram1230_run8_eq)

private def box17503_13_gram1230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1230_run8 0 0 1 10 (138346814106349) false).map Grid.toRows)
private def box17503_13_gram1230_left : Option (Grid 11) := box17503_13_gram1230_leftRows.map Grid.ofRows
private theorem box17503_13_gram1230_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1230_run8 0 0 1 10 (138346814106349) false = box17503_13_gram1230_left := by decide +kernel

private def box17503_13_gram1230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1230_run8 0 0 1 10 (138346814106349) true).map Grid.toRows)
private def box17503_13_gram1230_right : Option (Grid 11) := box17503_13_gram1230_rightRows.map Grid.ofRows
private theorem box17503_13_gram1230_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1230_run8 0 0 1 10 (138346814106349) true = box17503_13_gram1230_right := by decide +kernel

private def box17503_13_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1230_left.bind (run row17503Orientation.signs 8 0xa940a920a285928590849052a981923184a082a032a0958021303210a285938182a0918490844081a25184a021a0a31051a850a8a081))).map Grid.toRows)
private def box17503_13_gram1231_run0 : Option (Grid 11) := box17503_13_gram1231_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1231_run0_eq : (box17503_13_gram1230_left.bind (run row17503Orientation.signs 8 0xa940a920a285928590849052a981923184a082a032a0958021303210a285938182a0918490844081a25184a021a0a31051a850a8a081)) = box17503_13_gram1231_run0 := by decide +kernel

private def box17503_13_gram1231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1231_run0.bind (run row17503Orientation.signs 8 0xa940a920a285928590849052a981923184a082a032a0958021303210a285938182a091849084))).map Grid.toRows)
private def box17503_13_gram1231_run8 : Option (Grid 11) := box17503_13_gram1231_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1231_run8_eq : (box17503_13_gram1231_run0.bind (run row17503Orientation.signs 8 0xa940a920a285928590849052a981923184a082a032a0958021303210a285938182a091849084)) = box17503_13_gram1231_run8 := by decide +kernel

private def box17503_13_gram1231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1231_run8.bind (run row17503Orientation.signs 8 0xa940a920a285928590849052a981923184a082a032a0))).map Grid.toRows)
private def box17503_13_gram1231_run16 : Option (Grid 11) := box17503_13_gram1231_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1231_run16_eq : (box17503_13_gram1231_run8.bind (run row17503Orientation.signs 8 0xa940a920a285928590849052a981923184a082a032a0)) = box17503_13_gram1231_run16 := by decide +kernel

private def box17503_13_gram1231_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1231_run16.bind (run row17503Orientation.signs 3 0xa940a920a285))).map Grid.toRows)
private def box17503_13_gram1231_run24 : Option (Grid 11) := box17503_13_gram1231_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1231_run24_eq : (box17503_13_gram1231_run16.bind (run row17503Orientation.signs 3 0xa940a920a285)) = box17503_13_gram1231_run24 := by decide +kernel

private theorem box17503_13_gram1231_run : box17503_13_gram1230_left.bind (run row17503Orientation.signs 27 0xa940a920a285928590849052a981923184a082a032a0958021303210a285938182a0918490844081a25184a021a0a31051a850a8a081) = box17503_13_gram1231_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa940a920a285928590849052a981923184a082a032a0958021303210a285938182a0918490844081a25184a021a0a31051a850a8a081 box17503_13_gram1231_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa940a920a285928590849052a981923184a082a032a0958021303210a285938182a091849084 box17503_13_gram1231_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa940a920a285928590849052a981923184a082a032a0 box17503_13_gram1231_run16_eq (box17503_13_gram1231_run24_eq)))

def box17503_13_gram1231 : Tree 11 := .close 27 0xa940a920a285928590849052a981923184a082a032a0958021303210a285938182a0918490844081a25184a021a0a31051a850a8a081
private theorem box17503_13_gram1231_checked : box17503_13_gram1231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1230_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1231_run (by decide +kernel)

private def box17503_13_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1230_right.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a09580a2859081408182a0a28582a0a25151a8a041))).map Grid.toRows)
private def box17503_13_gram1232_run0 : Option (Grid 11) := box17503_13_gram1232_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1232_run0_eq : (box17503_13_gram1230_right.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a09580a2859081408182a0a28582a0a25151a8a041)) = box17503_13_gram1232_run0 := by decide +kernel

private def box17503_13_gram1232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1232_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a98121a09580a285))).map Grid.toRows)
private def box17503_13_gram1232_run8 : Option (Grid 11) := box17503_13_gram1232_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1232_run8_eq : (box17503_13_gram1232_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a98121a09580a285)) = box17503_13_gram1232_run8 := by decide +kernel

private theorem box17503_13_gram1232_run : box17503_13_gram1230_right.bind (run row17503Orientation.signs 15 0x8094905292a1a98121a09580a2859081408182a0a28582a0a25151a8a041) = box17503_13_gram1232_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8094905292a1a98121a09580a2859081408182a0a28582a0a25151a8a041 box17503_13_gram1232_run0_eq (box17503_13_gram1232_run8_eq)

def box17503_13_gram1232 : Tree 11 := .close 15 0x8094905292a1a98121a09580a2859081408182a0a28582a0a25151a8a041
private theorem box17503_13_gram1232_checked : box17503_13_gram1232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1230_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1232_run (by decide +kernel)

def box17503_13_gram1230 : Tree 11 := .split 13 0x5198918484a0958090844081904184a051a050a840a1a0818031 1 10 (138346814106349) box17503_13_gram1231 box17503_13_gram1232
private theorem box17503_13_gram1230_checked : box17503_13_gram1230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1228_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1230_run box17503_13_gram1230_left_eq box17503_13_gram1230_right_eq box17503_13_gram1231_checked box17503_13_gram1232_checked

def box17503_13_gram1228 : Tree 11 := .split 0 0x0 1 8 (80014236450439) box17503_13_gram1229 box17503_13_gram1230
private theorem box17503_13_gram1228_checked : box17503_13_gram1228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1227_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1228_run box17503_13_gram1228_left_eq box17503_13_gram1228_right_eq box17503_13_gram1229_checked box17503_13_gram1230_checked

private def box17503_13_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1227_right.bind (run row17503Orientation.signs 8 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a2859384918490844381a3418041403184a082a04310a28543818041403184a082a04310a28582a143818041403184a0213043103210a28582a14381403184a021304310a21032104031213032104381904184a021a0431040a1a081a041403143104381408184a1))).map Grid.toRows)
private def box17503_13_gram1233_run0 : Option (Grid 11) := box17503_13_gram1233_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1233_run0_eq : (box17503_13_gram1227_right.bind (run row17503Orientation.signs 8 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a2859384918490844381a3418041403184a082a04310a28543818041403184a082a04310a28582a143818041403184a0213043103210a28582a14381403184a021304310a21032104031213032104381904184a021a0431040a1a081a041403143104381408184a1)) = box17503_13_gram1233_run0 := by decide +kernel

private def box17503_13_gram1233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1233_run0.bind (run row17503Orientation.signs 8 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a2859384918490844381a3418041403184a082a04310a28543818041403184a082a04310a28582a143818041403184a0213043103210a28582a14381403184a021304310a21032104031213032104381904184a021a04310))).map Grid.toRows)
private def box17503_13_gram1233_run8 : Option (Grid 11) := box17503_13_gram1233_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1233_run8_eq : (box17503_13_gram1233_run0.bind (run row17503Orientation.signs 8 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a2859384918490844381a3418041403184a082a04310a28543818041403184a082a04310a28582a143818041403184a0213043103210a28582a14381403184a021304310a21032104031213032104381904184a021a04310)) = box17503_13_gram1233_run8 := by decide +kernel

private def box17503_13_gram1233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1233_run8.bind (run row17503Orientation.signs 8 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a2859384918490844381a3418041403184a082a04310a28543818041403184a082a04310a28582a143818041403184a0213043103210a28582a14381403184a021304310a2103210))).map Grid.toRows)
private def box17503_13_gram1233_run16 : Option (Grid 11) := box17503_13_gram1233_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1233_run16_eq : (box17503_13_gram1233_run8.bind (run row17503Orientation.signs 8 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a2859384918490844381a3418041403184a082a04310a28543818041403184a082a04310a28582a143818041403184a0213043103210a28582a14381403184a021304310a2103210)) = box17503_13_gram1233_run16 := by decide +kernel

private def box17503_13_gram1233_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1233_run16.bind (run row17503Orientation.signs 8 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a2859384918490844381a3418041403184a082a04310a28543818041403184a082a04310a28582a143818041403184a0213043103210a285))).map Grid.toRows)
private def box17503_13_gram1233_run24 : Option (Grid 11) := box17503_13_gram1233_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1233_run24_eq : (box17503_13_gram1233_run16.bind (run row17503Orientation.signs 8 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a2859384918490844381a3418041403184a082a04310a28543818041403184a082a04310a28582a143818041403184a0213043103210a285)) = box17503_13_gram1233_run24 := by decide +kernel

private def box17503_13_gram1233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1233_run24.bind (run row17503Orientation.signs 8 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a2859384918490844381a3418041403184a082a04310a28543818041403184a082a04310a28582a1))).map Grid.toRows)
private def box17503_13_gram1233_run32 : Option (Grid 11) := box17503_13_gram1233_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1233_run32_eq : (box17503_13_gram1233_run24.bind (run row17503Orientation.signs 8 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a2859384918490844381a3418041403184a082a04310a28543818041403184a082a04310a28582a1)) = box17503_13_gram1233_run32 := by decide +kernel

private def box17503_13_gram1233_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1233_run32.bind (run row17503Orientation.signs 8 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a2859384918490844381a3418041403184a082a04310a285))).map Grid.toRows)
private def box17503_13_gram1233_run40 : Option (Grid 11) := box17503_13_gram1233_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1233_run40_eq : (box17503_13_gram1233_run32.bind (run row17503Orientation.signs 8 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a2859384918490844381a3418041403184a082a04310a285)) = box17503_13_gram1233_run40 := by decide +kernel

private def box17503_13_gram1233_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1233_run40.bind (run row17503Orientation.signs 8 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a285938491849084))).map Grid.toRows)
private def box17503_13_gram1233_run48 : Option (Grid 11) := box17503_13_gram1233_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1233_run48_eq : (box17503_13_gram1233_run40.bind (run row17503Orientation.signs 8 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a285938491849084)) = box17503_13_gram1233_run48 := by decide +kernel

private def box17503_13_gram1233_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1233_run48.bind (run row17503Orientation.signs 8 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a0))).map Grid.toRows)
private def box17503_13_gram1233_run56 : Option (Grid 11) := box17503_13_gram1233_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1233_run56_eq : (box17503_13_gram1233_run48.bind (run row17503Orientation.signs 8 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a0)) = box17503_13_gram1233_run56 := by decide +kernel

private def box17503_13_gram1233_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1233_run56.bind (run row17503Orientation.signs 8 0x809490a292a0a940a2859084906260328041))).map Grid.toRows)
private def box17503_13_gram1233_run64 : Option (Grid 11) := box17503_13_gram1233_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1233_run64_eq : (box17503_13_gram1233_run56.bind (run row17503Orientation.signs 8 0x809490a292a0a940a2859084906260328041)) = box17503_13_gram1233_run64 := by decide +kernel

private def box17503_13_gram1233_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1233_run64.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_13_gram1233_run72 : Option (Grid 11) := box17503_13_gram1233_run72Rows.map Grid.ofRows
private theorem box17503_13_gram1233_run72_eq : (box17503_13_gram1233_run64.bind (run row17503Orientation.signs 1 0x8094)) = box17503_13_gram1233_run72 := by decide +kernel

private theorem box17503_13_gram1233_run : box17503_13_gram1227_right.bind (run row17503Orientation.signs 73 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a2859384918490844381a3418041403184a082a04310a28543818041403184a082a04310a28582a143818041403184a0213043103210a28582a14381403184a021304310a21032104031213032104381904184a021a0431040a1a081a041403143104381408184a1) = box17503_13_gram1233_run72 :=
  run_from_eq row17503Orientation.signs 8 65 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a2859384918490844381a3418041403184a082a04310a28543818041403184a082a04310a28582a143818041403184a0213043103210a28582a14381403184a021304310a21032104031213032104381904184a021a0431040a1a081a041403143104381408184a1 box17503_13_gram1233_run0_eq (run_from_eq row17503Orientation.signs 8 57 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a2859384918490844381a3418041403184a082a04310a28543818041403184a082a04310a28582a143818041403184a0213043103210a28582a14381403184a021304310a21032104031213032104381904184a021a04310 box17503_13_gram1233_run8_eq (run_from_eq row17503Orientation.signs 8 49 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a2859384918490844381a3418041403184a082a04310a28543818041403184a082a04310a28582a143818041403184a0213043103210a28582a14381403184a021304310a2103210 box17503_13_gram1233_run16_eq (run_from_eq row17503Orientation.signs 8 41 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a2859384918490844381a3418041403184a082a04310a28543818041403184a082a04310a28582a143818041403184a0213043103210a285 box17503_13_gram1233_run24_eq (run_from_eq row17503Orientation.signs 8 33 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a2859384918490844381a3418041403184a082a04310a28543818041403184a082a04310a28582a1 box17503_13_gram1233_run32_eq (run_from_eq row17503Orientation.signs 8 25 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a2859384918490844381a3418041403184a082a04310a285 box17503_13_gram1233_run40_eq (run_from_eq row17503Orientation.signs 8 17 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a285938491849084 box17503_13_gram1233_run48_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a0 box17503_13_gram1233_run56_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a292a0a940a2859084906260328041 box17503_13_gram1233_run64_eq (box17503_13_gram1233_run72_eq)))))))))

def box17503_13_gram1233 : Tree 11 := .close 73 0x809490a292a0a940a28590849062603280419231a9803240213042989231403184a082a042a032a04310a2859384918490844381a3418041403184a082a04310a28543818041403184a082a04310a28582a143818041403184a0213043103210a28582a14381403184a021304310a21032104031213032104381904184a021a0431040a1a081a041403143104381408184a1
private theorem box17503_13_gram1233_checked : box17503_13_gram1233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1227_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1233_run (by decide +kernel)

def box17503_13_gram1227 : Tree 11 := .split 3 0x91a440a1a041 8 10 (-76457783358415) box17503_13_gram1228 box17503_13_gram1233
private theorem box17503_13_gram1227_checked : box17503_13_gram1227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1221_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1227_run box17503_13_gram1227_left_eq box17503_13_gram1227_right_eq box17503_13_gram1228_checked box17503_13_gram1233_checked

def box17503_13_gram1221 : Tree 11 := .split 1 0x8031 1 10 (125969007956762) box17503_13_gram1222 box17503_13_gram1227
private theorem box17503_13_gram1221_checked : box17503_13_gram1221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1219_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1221_run box17503_13_gram1221_left_eq box17503_13_gram1221_right_eq box17503_13_gram1222_checked box17503_13_gram1227_checked

def box17503_13_gram1219 : Tree 11 := .split 0 0x0 1 8 (55969914769670) box17503_13_gram1220 box17503_13_gram1221
private theorem box17503_13_gram1219_checked : box17503_13_gram1219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1218_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1219_run box17503_13_gram1219_left_eq box17503_13_gram1219_right_eq box17503_13_gram1220_checked box17503_13_gram1221_checked

private theorem box17503_13_gram1234_run : box17503_13_gram1218_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1218_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1218_right

private def box17503_13_gram1234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1218_right 0 0 1 8 (55969914769670) false).map Grid.toRows)
private def box17503_13_gram1234_left : Option (Grid 11) := box17503_13_gram1234_leftRows.map Grid.ofRows
private theorem box17503_13_gram1234_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1218_right 0 0 1 8 (55969914769670) false = box17503_13_gram1234_left := by decide +kernel

private def box17503_13_gram1234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1218_right 0 0 1 8 (55969914769670) true).map Grid.toRows)
private def box17503_13_gram1234_right : Option (Grid 11) := box17503_13_gram1234_rightRows.map Grid.ofRows
private theorem box17503_13_gram1234_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1218_right 0 0 1 8 (55969914769670) true = box17503_13_gram1234_right := by decide +kernel

private def box17503_13_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1234_left.bind (run row17503Orientation.signs 3 0xa041a180a081))).map Grid.toRows)
private def box17503_13_gram1235_run0 : Option (Grid 11) := box17503_13_gram1235_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1235_run0_eq : (box17503_13_gram1234_left.bind (run row17503Orientation.signs 3 0xa041a180a081)) = box17503_13_gram1235_run0 := by decide +kernel

private theorem box17503_13_gram1235_run : box17503_13_gram1234_left.bind (run row17503Orientation.signs 3 0xa041a180a081) = box17503_13_gram1235_run0 :=
  box17503_13_gram1235_run0_eq

def box17503_13_gram1235 : Tree 11 := .close 3 0xa041a180a081
private theorem box17503_13_gram1235_checked : box17503_13_gram1235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1234_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1235_run (by decide +kernel)

private def box17503_13_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1234_right.bind (run row17503Orientation.signs 8 0x918481434381a08180418431403184a04310814343818041403184a043104031431043818041403184a0431043818041403184a0431043818041403184a043104381403184a043104381403184a0431032104381403184a02130431032104381408184a021a040a1a081a0838031))).map Grid.toRows)
private def box17503_13_gram1236_run0 : Option (Grid 11) := box17503_13_gram1236_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1236_run0_eq : (box17503_13_gram1234_right.bind (run row17503Orientation.signs 8 0x918481434381a08180418431403184a04310814343818041403184a043104031431043818041403184a0431043818041403184a0431043818041403184a043104381403184a043104381403184a0431032104381403184a02130431032104381408184a021a040a1a081a0838031)) = box17503_13_gram1236_run0 := by decide +kernel

private def box17503_13_gram1236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1236_run0.bind (run row17503Orientation.signs 8 0x918481434381a08180418431403184a04310814343818041403184a043104031431043818041403184a0431043818041403184a0431043818041403184a043104381403184a043104381403184a0431032104381403184a0213043103210))).map Grid.toRows)
private def box17503_13_gram1236_run8 : Option (Grid 11) := box17503_13_gram1236_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1236_run8_eq : (box17503_13_gram1236_run0.bind (run row17503Orientation.signs 8 0x918481434381a08180418431403184a04310814343818041403184a043104031431043818041403184a0431043818041403184a0431043818041403184a043104381403184a043104381403184a0431032104381403184a0213043103210)) = box17503_13_gram1236_run8 := by decide +kernel

private def box17503_13_gram1236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1236_run8.bind (run row17503Orientation.signs 8 0x918481434381a08180418431403184a04310814343818041403184a043104031431043818041403184a0431043818041403184a0431043818041403184a043104381403184a043104381403184a0))).map Grid.toRows)
private def box17503_13_gram1236_run16 : Option (Grid 11) := box17503_13_gram1236_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1236_run16_eq : (box17503_13_gram1236_run8.bind (run row17503Orientation.signs 8 0x918481434381a08180418431403184a04310814343818041403184a043104031431043818041403184a0431043818041403184a0431043818041403184a043104381403184a043104381403184a0)) = box17503_13_gram1236_run16 := by decide +kernel

private def box17503_13_gram1236_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1236_run16.bind (run row17503Orientation.signs 8 0x918481434381a08180418431403184a04310814343818041403184a043104031431043818041403184a0431043818041403184a0431043818041403184a0))).map Grid.toRows)
private def box17503_13_gram1236_run24 : Option (Grid 11) := box17503_13_gram1236_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1236_run24_eq : (box17503_13_gram1236_run16.bind (run row17503Orientation.signs 8 0x918481434381a08180418431403184a04310814343818041403184a043104031431043818041403184a0431043818041403184a0431043818041403184a0)) = box17503_13_gram1236_run24 := by decide +kernel

private def box17503_13_gram1236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1236_run24.bind (run row17503Orientation.signs 8 0x918481434381a08180418431403184a04310814343818041403184a043104031431043818041403184a043104381))).map Grid.toRows)
private def box17503_13_gram1236_run32 : Option (Grid 11) := box17503_13_gram1236_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1236_run32_eq : (box17503_13_gram1236_run24.bind (run row17503Orientation.signs 8 0x918481434381a08180418431403184a04310814343818041403184a043104031431043818041403184a043104381)) = box17503_13_gram1236_run32 := by decide +kernel

private def box17503_13_gram1236_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1236_run32.bind (run row17503Orientation.signs 8 0x918481434381a08180418431403184a04310814343818041403184a04310))).map Grid.toRows)
private def box17503_13_gram1236_run40 : Option (Grid 11) := box17503_13_gram1236_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1236_run40_eq : (box17503_13_gram1236_run32.bind (run row17503Orientation.signs 8 0x918481434381a08180418431403184a04310814343818041403184a04310)) = box17503_13_gram1236_run40 := by decide +kernel

private def box17503_13_gram1236_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1236_run40.bind (run row17503Orientation.signs 7 0x918481434381a081804184314031))).map Grid.toRows)
private def box17503_13_gram1236_run48 : Option (Grid 11) := box17503_13_gram1236_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1236_run48_eq : (box17503_13_gram1236_run40.bind (run row17503Orientation.signs 7 0x918481434381a081804184314031)) = box17503_13_gram1236_run48 := by decide +kernel

private theorem box17503_13_gram1236_run : box17503_13_gram1234_right.bind (run row17503Orientation.signs 55 0x918481434381a08180418431403184a04310814343818041403184a043104031431043818041403184a0431043818041403184a0431043818041403184a043104381403184a043104381403184a0431032104381403184a02130431032104381408184a021a040a1a081a0838031) = box17503_13_gram1236_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x918481434381a08180418431403184a04310814343818041403184a043104031431043818041403184a0431043818041403184a0431043818041403184a043104381403184a043104381403184a0431032104381403184a02130431032104381408184a021a040a1a081a0838031 box17503_13_gram1236_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x918481434381a08180418431403184a04310814343818041403184a043104031431043818041403184a0431043818041403184a0431043818041403184a043104381403184a043104381403184a0431032104381403184a0213043103210 box17503_13_gram1236_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x918481434381a08180418431403184a04310814343818041403184a043104031431043818041403184a0431043818041403184a0431043818041403184a043104381403184a043104381403184a0 box17503_13_gram1236_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x918481434381a08180418431403184a04310814343818041403184a043104031431043818041403184a0431043818041403184a0431043818041403184a0 box17503_13_gram1236_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x918481434381a08180418431403184a04310814343818041403184a043104031431043818041403184a043104381 box17503_13_gram1236_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x918481434381a08180418431403184a04310814343818041403184a04310 box17503_13_gram1236_run40_eq (box17503_13_gram1236_run48_eq))))))

private def box17503_13_gram1236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1236_run48 0 0 1 10 (125969007956762) false).map Grid.toRows)
private def box17503_13_gram1236_left : Option (Grid 11) := box17503_13_gram1236_leftRows.map Grid.ofRows
private theorem box17503_13_gram1236_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1236_run48 0 0 1 10 (125969007956762) false = box17503_13_gram1236_left := by decide +kernel

private def box17503_13_gram1236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1236_run48 0 0 1 10 (125969007956762) true).map Grid.toRows)
private def box17503_13_gram1236_right : Option (Grid 11) := box17503_13_gram1236_rightRows.map Grid.ofRows
private theorem box17503_13_gram1236_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1236_run48 0 0 1 10 (125969007956762) true = box17503_13_gram1236_right := by decide +kernel

private def box17503_13_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1236_left.bind (run row17503Orientation.signs 4 0xa87387a1a3418731))).map Grid.toRows)
private def box17503_13_gram1237_run0 : Option (Grid 11) := box17503_13_gram1237_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1237_run0_eq : (box17503_13_gram1236_left.bind (run row17503Orientation.signs 4 0xa87387a1a3418731)) = box17503_13_gram1237_run0 := by decide +kernel

private theorem box17503_13_gram1237_run : box17503_13_gram1236_left.bind (run row17503Orientation.signs 4 0xa87387a1a3418731) = box17503_13_gram1237_run0 :=
  box17503_13_gram1237_run0_eq

def box17503_13_gram1237 : Tree 11 := .close 4 0xa87387a1a3418731
private theorem box17503_13_gram1237_checked : box17503_13_gram1237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1236_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1237_run (by decide +kernel)

private def box17503_13_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1236_right.bind (run row17503Orientation.signs 8 0x40989076607363929052978180419231403184a081a021a0a18021304310321070a891a4938487a3a9814381a081a341a041804187318431403184a021a0a84021304310))).map Grid.toRows)
private def box17503_13_gram1238_run0 : Option (Grid 11) := box17503_13_gram1238_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1238_run0_eq : (box17503_13_gram1236_right.bind (run row17503Orientation.signs 8 0x40989076607363929052978180419231403184a081a021a0a18021304310321070a891a4938487a3a9814381a081a341a041804187318431403184a021a0a84021304310)) = box17503_13_gram1238_run0 := by decide +kernel

private def box17503_13_gram1238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1238_run0.bind (run row17503Orientation.signs 8 0x40989076607363929052978180419231403184a081a021a0a18021304310321070a891a4938487a3a9814381a081a341a0418041))).map Grid.toRows)
private def box17503_13_gram1238_run8 : Option (Grid 11) := box17503_13_gram1238_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1238_run8_eq : (box17503_13_gram1238_run0.bind (run row17503Orientation.signs 8 0x40989076607363929052978180419231403184a081a021a0a18021304310321070a891a4938487a3a9814381a081a341a0418041)) = box17503_13_gram1238_run8 := by decide +kernel

private def box17503_13_gram1238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1238_run8.bind (run row17503Orientation.signs 8 0x40989076607363929052978180419231403184a081a021a0a18021304310321070a891a4))).map Grid.toRows)
private def box17503_13_gram1238_run16 : Option (Grid 11) := box17503_13_gram1238_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1238_run16_eq : (box17503_13_gram1238_run8.bind (run row17503Orientation.signs 8 0x40989076607363929052978180419231403184a081a021a0a18021304310321070a891a4)) = box17503_13_gram1238_run16 := by decide +kernel

private def box17503_13_gram1238_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1238_run16.bind (run row17503Orientation.signs 8 0x40989076607363929052978180419231403184a0))).map Grid.toRows)
private def box17503_13_gram1238_run24 : Option (Grid 11) := box17503_13_gram1238_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1238_run24_eq : (box17503_13_gram1238_run16.bind (run row17503Orientation.signs 8 0x40989076607363929052978180419231403184a0)) = box17503_13_gram1238_run24 := by decide +kernel

private def box17503_13_gram1238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1238_run24.bind (run row17503Orientation.signs 2 0x40989076))).map Grid.toRows)
private def box17503_13_gram1238_run32 : Option (Grid 11) := box17503_13_gram1238_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1238_run32_eq : (box17503_13_gram1238_run24.bind (run row17503Orientation.signs 2 0x40989076)) = box17503_13_gram1238_run32 := by decide +kernel

private theorem box17503_13_gram1238_run : box17503_13_gram1236_right.bind (run row17503Orientation.signs 34 0x40989076607363929052978180419231403184a081a021a0a18021304310321070a891a4938487a3a9814381a081a341a041804187318431403184a021a0a84021304310) = box17503_13_gram1238_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x40989076607363929052978180419231403184a081a021a0a18021304310321070a891a4938487a3a9814381a081a341a041804187318431403184a021a0a84021304310 box17503_13_gram1238_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x40989076607363929052978180419231403184a081a021a0a18021304310321070a891a4938487a3a9814381a081a341a0418041 box17503_13_gram1238_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x40989076607363929052978180419231403184a081a021a0a18021304310321070a891a4 box17503_13_gram1238_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x40989076607363929052978180419231403184a0 box17503_13_gram1238_run24_eq (box17503_13_gram1238_run32_eq))))

def box17503_13_gram1238 : Tree 11 := .close 34 0x40989076607363929052978180419231403184a081a021a0a18021304310321070a891a4938487a3a9814381a081a341a041804187318431403184a021a0a84021304310
private theorem box17503_13_gram1238_checked : box17503_13_gram1238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1236_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1238_run (by decide +kernel)

def box17503_13_gram1236 : Tree 11 := .split 55 0x918481434381a08180418431403184a04310814343818041403184a043104031431043818041403184a0431043818041403184a0431043818041403184a043104381403184a043104381403184a0431032104381403184a02130431032104381408184a021a040a1a081a0838031 1 10 (125969007956762) box17503_13_gram1237 box17503_13_gram1238
private theorem box17503_13_gram1236_checked : box17503_13_gram1236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1234_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1236_run box17503_13_gram1236_left_eq box17503_13_gram1236_right_eq box17503_13_gram1237_checked box17503_13_gram1238_checked

def box17503_13_gram1234 : Tree 11 := .split 0 0x0 1 8 (55969914769670) box17503_13_gram1235 box17503_13_gram1236
private theorem box17503_13_gram1234_checked : box17503_13_gram1234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1218_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1234_run box17503_13_gram1234_left_eq box17503_13_gram1234_right_eq box17503_13_gram1235_checked box17503_13_gram1236_checked

def box17503_13_gram1218 : Tree 11 := .split 0 0x0 8 10 (-51702171059240) box17503_13_gram1219 box17503_13_gram1234
theorem box17503_13_gram1218_checked : box17503_13_gram1218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1217_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1218_run box17503_13_gram1218_left_eq box17503_13_gram1218_right_eq box17503_13_gram1219_checked box17503_13_gram1234_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

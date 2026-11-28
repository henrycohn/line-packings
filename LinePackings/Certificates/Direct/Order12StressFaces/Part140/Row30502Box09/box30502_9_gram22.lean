module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box09.Bounds

/-! # Gram checks for row 30502 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram0_right.bind (run row30502Orientation.signs 4 0xb986539298323120))).map Grid.toRows)
private def box30502_9_gram22_run0 : Option (Grid 12) := box30502_9_gram22_run0Rows.map Grid.ofRows
private theorem box30502_9_gram22_run0_eq : (box30502_9_gram0_right.bind (run row30502Orientation.signs 4 0xb986539298323120)) = box30502_9_gram22_run0 := by decide +kernel

private theorem box30502_9_gram22_run : box30502_9_gram0_right.bind (run row30502Orientation.signs 4 0xb986539298323120) = box30502_9_gram22_run0 :=
  box30502_9_gram22_run0_eq

private def box30502_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram22_run0 0 0 0 5 (130003205782059) false).map Grid.toRows)
private def box30502_9_gram22_left : Option (Grid 12) := box30502_9_gram22_leftRows.map Grid.ofRows
private theorem box30502_9_gram22_left_eq : splitChild? row30502Orientation.signs box30502_9_gram22_run0 0 0 0 5 (130003205782059) false = box30502_9_gram22_left := by decide +kernel

private def box30502_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram22_run0 0 0 0 5 (130003205782059) true).map Grid.toRows)
private def box30502_9_gram22_right : Option (Grid 12) := box30502_9_gram22_rightRows.map Grid.ofRows
private theorem box30502_9_gram22_right_eq : splitChild? row30502Orientation.signs box30502_9_gram22_run0 0 0 0 5 (130003205782059) true = box30502_9_gram22_right := by decide +kernel

private def box30502_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram22_left.bind (run row30502Orientation.signs 28 0x518085608160815061508120508681b580658093905260522150508690757065809376929052605285609230852050869075706585935310))).map Grid.toRows)
private def box30502_9_gram23_run0 : Option (Grid 12) := box30502_9_gram23_run0Rows.map Grid.ofRows
private theorem box30502_9_gram23_run0_eq : (box30502_9_gram22_left.bind (run row30502Orientation.signs 28 0x518085608160815061508120508681b580658093905260522150508690757065809376929052605285609230852050869075706585935310)) = box30502_9_gram23_run0 := by decide +kernel

private theorem box30502_9_gram23_run : box30502_9_gram22_left.bind (run row30502Orientation.signs 28 0x518085608160815061508120508681b580658093905260522150508690757065809376929052605285609230852050869075706585935310) = box30502_9_gram23_run0 :=
  box30502_9_gram23_run0_eq

def box30502_9_gram23 : Tree 12 := .close 28 0x518085608160815061508120508681b580658093905260522150508690757065809376929052605285609230852050869075706585935310
private theorem box30502_9_gram23_checked : box30502_9_gram23.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box30502_9_gram23_run (by decide +kernel)

private theorem box30502_9_gram24_run : box30502_9_gram22_right.bind (run row30502Orientation.signs 0 0x0) = box30502_9_gram22_right :=
  run_from_zero row30502Orientation.signs 0 box30502_9_gram22_right

private def box30502_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram22_right 0 0 2 3 (158467059396349) false).map Grid.toRows)
private def box30502_9_gram24_left : Option (Grid 12) := box30502_9_gram24_leftRows.map Grid.ofRows
private theorem box30502_9_gram24_left_eq : splitChild? row30502Orientation.signs box30502_9_gram22_right 0 0 2 3 (158467059396349) false = box30502_9_gram24_left := by decide +kernel

private def box30502_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram22_right 0 0 2 3 (158467059396349) true).map Grid.toRows)
private def box30502_9_gram24_right : Option (Grid 12) := box30502_9_gram24_rightRows.map Grid.ofRows
private theorem box30502_9_gram24_right_eq : splitChild? row30502Orientation.signs box30502_9_gram22_right 0 0 2 3 (158467059396349) true = box30502_9_gram24_right := by decide +kernel

private def box30502_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram24_left.bind (run row30502Orientation.signs 1 0x8130))).map Grid.toRows)
private def box30502_9_gram25_run0 : Option (Grid 12) := box30502_9_gram25_run0Rows.map Grid.ofRows
private theorem box30502_9_gram25_run0_eq : (box30502_9_gram24_left.bind (run row30502Orientation.signs 1 0x8130)) = box30502_9_gram25_run0 := by decide +kernel

private theorem box30502_9_gram25_run : box30502_9_gram24_left.bind (run row30502Orientation.signs 1 0x8130) = box30502_9_gram25_run0 :=
  box30502_9_gram25_run0_eq

private def box30502_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram25_run0 0 0 0 5 (168742723994950) false).map Grid.toRows)
private def box30502_9_gram25_left : Option (Grid 12) := box30502_9_gram25_leftRows.map Grid.ofRows
private theorem box30502_9_gram25_left_eq : splitChild? row30502Orientation.signs box30502_9_gram25_run0 0 0 0 5 (168742723994950) false = box30502_9_gram25_left := by decide +kernel

private def box30502_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram25_run0 0 0 0 5 (168742723994950) true).map Grid.toRows)
private def box30502_9_gram25_right : Option (Grid 12) := box30502_9_gram25_rightRows.map Grid.ofRows
private theorem box30502_9_gram25_right_eq : splitChild? row30502Orientation.signs box30502_9_gram25_run0 0 0 0 5 (168742723994950) true = box30502_9_gram25_right := by decide +kernel

private def box30502_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram25_left.bind (run row30502Orientation.signs 32 0x932032b892b6908390b280b2b392b982b682b082b932b05182b0b680b280b160b32092b68093b0826152b932b051b680b28021808260b160b320908681b5b6858093b982b182b0829832b05185608260b1608160b0869086b685b065809385609086b6858093986390528560216063208120908692536052b051215085205320))).map Grid.toRows)
private def box30502_9_gram26_run0 : Option (Grid 12) := box30502_9_gram26_run0Rows.map Grid.ofRows
private theorem box30502_9_gram26_run0_eq : (box30502_9_gram25_left.bind (run row30502Orientation.signs 32 0x932032b892b6908390b280b2b392b982b682b082b932b05182b0b680b280b160b32092b68093b0826152b932b051b680b28021808260b160b320908681b5b6858093b982b182b0829832b05185608260b1608160b0869086b685b065809385609086b6858093986390528560216063208120908692536052b051215085205320)) = box30502_9_gram26_run0 := by decide +kernel

private def box30502_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram26_run0.bind (run row30502Orientation.signs 32 0x932032b892b6908390b280b2b392b982b682b082b932b05182b0b680b280b160b32092b68093b0826152b932b051b680b28021808260b160b320908681b5b685))).map Grid.toRows)
private def box30502_9_gram26_run32 : Option (Grid 12) := box30502_9_gram26_run32Rows.map Grid.ofRows
private theorem box30502_9_gram26_run32_eq : (box30502_9_gram26_run0.bind (run row30502Orientation.signs 32 0x932032b892b6908390b280b2b392b982b682b082b932b05182b0b680b280b160b32092b68093b0826152b932b051b680b28021808260b160b320908681b5b685)) = box30502_9_gram26_run32 := by decide +kernel

private theorem box30502_9_gram26_run : box30502_9_gram25_left.bind (run row30502Orientation.signs 64 0x932032b892b6908390b280b2b392b982b682b082b932b05182b0b680b280b160b32092b68093b0826152b932b051b680b28021808260b160b320908681b5b6858093b982b182b0829832b05185608260b1608160b0869086b685b065809385609086b6858093986390528560216063208120908692536052b051215085205320) = box30502_9_gram26_run32 :=
  run_from_eq row30502Orientation.signs 32 32 0x932032b892b6908390b280b2b392b982b682b082b932b05182b0b680b280b160b32092b68093b0826152b932b051b680b28021808260b160b320908681b5b6858093b982b182b0829832b05185608260b1608160b0869086b685b065809385609086b6858093986390528560216063208120908692536052b051215085205320 box30502_9_gram26_run0_eq (box30502_9_gram26_run32_eq)

def box30502_9_gram26 : Tree 12 := .close 64 0x932032b892b6908390b280b2b392b982b682b082b932b05182b0b680b280b160b32092b68093b0826152b932b051b680b28021808260b160b320908681b5b6858093b982b182b0829832b05185608260b1608160b0869086b685b065809385609086b6858093986390528560216063208120908692536052b051215085205320
private theorem box30502_9_gram26_checked : box30502_9_gram26.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box30502_9_gram26_run (by decide +kernel)

private def box30502_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram25_right.bind (run row30502Orientation.signs 6 0xb18281602160812060522150))).map Grid.toRows)
private def box30502_9_gram27_run0 : Option (Grid 12) := box30502_9_gram27_run0Rows.map Grid.ofRows
private theorem box30502_9_gram27_run0_eq : (box30502_9_gram25_right.bind (run row30502Orientation.signs 6 0xb18281602160812060522150)) = box30502_9_gram27_run0 := by decide +kernel

private theorem box30502_9_gram27_run : box30502_9_gram25_right.bind (run row30502Orientation.signs 6 0xb18281602160812060522150) = box30502_9_gram27_run0 :=
  box30502_9_gram27_run0_eq

private def box30502_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram27_run0 0 0 2 3 (135942117307276) false).map Grid.toRows)
private def box30502_9_gram27_left : Option (Grid 12) := box30502_9_gram27_leftRows.map Grid.ofRows
private theorem box30502_9_gram27_left_eq : splitChild? row30502Orientation.signs box30502_9_gram27_run0 0 0 2 3 (135942117307276) false = box30502_9_gram27_left := by decide +kernel

private def box30502_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram27_run0 0 0 2 3 (135942117307276) true).map Grid.toRows)
private def box30502_9_gram27_right : Option (Grid 12) := box30502_9_gram27_rightRows.map Grid.ofRows
private theorem box30502_9_gram27_right_eq : splitChild? row30502Orientation.signs box30502_9_gram27_run0 0 0 2 3 (135942117307276) true = box30502_9_gram27_right := by decide +kernel

private def box30502_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram27_left.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30502_9_gram28_run0 : Option (Grid 12) := box30502_9_gram28_run0Rows.map Grid.ofRows
private theorem box30502_9_gram28_run0_eq : (box30502_9_gram27_left.bind (run row30502Orientation.signs 1 0x7032)) = box30502_9_gram28_run0 := by decide +kernel

private theorem box30502_9_gram28_run : box30502_9_gram27_left.bind (run row30502Orientation.signs 1 0x7032) = box30502_9_gram28_run0 :=
  box30502_9_gram28_run0_eq

private def box30502_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram28_run0 0 0 0 5 (188112483101395) false).map Grid.toRows)
private def box30502_9_gram28_left : Option (Grid 12) := box30502_9_gram28_leftRows.map Grid.ofRows
private theorem box30502_9_gram28_left_eq : splitChild? row30502Orientation.signs box30502_9_gram28_run0 0 0 0 5 (188112483101395) false = box30502_9_gram28_left := by decide +kernel

private def box30502_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram28_run0 0 0 0 5 (188112483101395) true).map Grid.toRows)
private def box30502_9_gram28_right : Option (Grid 12) := box30502_9_gram28_rightRows.map Grid.ofRows
private theorem box30502_9_gram28_right_eq : splitChild? row30502Orientation.signs box30502_9_gram28_run0 0 0 0 5 (188112483101395) true = box30502_9_gram28_right := by decide +kernel

private def box30502_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram28_left.bind (run row30502Orientation.signs 32 0x2194925442737453437154313160712074ba63b832b8429792b6b495439542954375b2657194b982b932543182b0b6803160b720b32074ba63b892b69186b4954395b265809381b2b982b082b932b451b0515431b62182b0b680b160b720b32090864395b26580939863b0826381b0515431b621b680b160431042109086b265986381b2b182b0826381b0514031b621b68081603120b2658093986381b2b182907261529052b0514051b621b680816021606150632054979753925381b2b1826052b05121505320))).map Grid.toRows)
private def box30502_9_gram29_run0 : Option (Grid 12) := box30502_9_gram29_run0Rows.map Grid.ofRows
private theorem box30502_9_gram29_run0_eq : (box30502_9_gram28_left.bind (run row30502Orientation.signs 32 0x2194925442737453437154313160712074ba63b832b8429792b6b495439542954375b2657194b982b932543182b0b6803160b720b32074ba63b892b69186b4954395b265809381b2b982b082b932b451b0515431b62182b0b680b160b720b32090864395b26580939863b0826381b0515431b621b680b160431042109086b265986381b2b182b0826381b0514031b621b68081603120b2658093986381b2b182907261529052b0514051b621b680816021606150632054979753925381b2b1826052b05121505320)) = box30502_9_gram29_run0 := by decide +kernel

private def box30502_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram29_run0.bind (run row30502Orientation.signs 32 0x2194925442737453437154313160712074ba63b832b8429792b6b495439542954375b2657194b982b932543182b0b6803160b720b32074ba63b892b69186b4954395b265809381b2b982b082b932b451b0515431b62182b0b680b160b720b32090864395b26580939863b0826381b0515431b621b680b160431042109086b265986381b2b182b082))).map Grid.toRows)
private def box30502_9_gram29_run32 : Option (Grid 12) := box30502_9_gram29_run32Rows.map Grid.ofRows
private theorem box30502_9_gram29_run32_eq : (box30502_9_gram29_run0.bind (run row30502Orientation.signs 32 0x2194925442737453437154313160712074ba63b832b8429792b6b495439542954375b2657194b982b932543182b0b6803160b720b32074ba63b892b69186b4954395b265809381b2b982b082b932b451b0515431b62182b0b680b160b720b32090864395b26580939863b0826381b0515431b621b680b160431042109086b265986381b2b182b082)) = box30502_9_gram29_run32 := by decide +kernel

private def box30502_9_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram29_run32.bind (run row30502Orientation.signs 32 0x2194925442737453437154313160712074ba63b832b8429792b6b495439542954375b2657194b982b932543182b0b6803160b720b32074ba63b892b69186b4954395b265809381b2))).map Grid.toRows)
private def box30502_9_gram29_run64 : Option (Grid 12) := box30502_9_gram29_run64Rows.map Grid.ofRows
private theorem box30502_9_gram29_run64_eq : (box30502_9_gram29_run32.bind (run row30502Orientation.signs 32 0x2194925442737453437154313160712074ba63b832b8429792b6b495439542954375b2657194b982b932543182b0b6803160b720b32074ba63b892b69186b4954395b265809381b2)) = box30502_9_gram29_run64 := by decide +kernel

private def box30502_9_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram29_run64.bind (run row30502Orientation.signs 4 0x2194925442737453))).map Grid.toRows)
private def box30502_9_gram29_run96 : Option (Grid 12) := box30502_9_gram29_run96Rows.map Grid.ofRows
private theorem box30502_9_gram29_run96_eq : (box30502_9_gram29_run64.bind (run row30502Orientation.signs 4 0x2194925442737453)) = box30502_9_gram29_run96 := by decide +kernel

private theorem box30502_9_gram29_run : box30502_9_gram28_left.bind (run row30502Orientation.signs 100 0x2194925442737453437154313160712074ba63b832b8429792b6b495439542954375b2657194b982b932543182b0b6803160b720b32074ba63b892b69186b4954395b265809381b2b982b082b932b451b0515431b62182b0b680b160b720b32090864395b26580939863b0826381b0515431b621b680b160431042109086b265986381b2b182b0826381b0514031b621b68081603120b2658093986381b2b182907261529052b0514051b621b680816021606150632054979753925381b2b1826052b05121505320) = box30502_9_gram29_run96 :=
  run_from_eq row30502Orientation.signs 32 68 0x2194925442737453437154313160712074ba63b832b8429792b6b495439542954375b2657194b982b932543182b0b6803160b720b32074ba63b892b69186b4954395b265809381b2b982b082b932b451b0515431b62182b0b680b160b720b32090864395b26580939863b0826381b0515431b621b680b160431042109086b265986381b2b182b0826381b0514031b621b68081603120b2658093986381b2b182907261529052b0514051b621b680816021606150632054979753925381b2b1826052b05121505320 box30502_9_gram29_run0_eq (run_from_eq row30502Orientation.signs 32 36 0x2194925442737453437154313160712074ba63b832b8429792b6b495439542954375b2657194b982b932543182b0b6803160b720b32074ba63b892b69186b4954395b265809381b2b982b082b932b451b0515431b62182b0b680b160b720b32090864395b26580939863b0826381b0515431b621b680b160431042109086b265986381b2b182b082 box30502_9_gram29_run32_eq (run_from_eq row30502Orientation.signs 32 4 0x2194925442737453437154313160712074ba63b832b8429792b6b495439542954375b2657194b982b932543182b0b6803160b720b32074ba63b892b69186b4954395b265809381b2 box30502_9_gram29_run64_eq (box30502_9_gram29_run96_eq)))

def box30502_9_gram29 : Tree 12 := .close 100 0x2194925442737453437154313160712074ba63b832b8429792b6b495439542954375b2657194b982b932543182b0b6803160b720b32074ba63b892b69186b4954395b265809381b2b982b082b932b451b0515431b62182b0b680b160b720b32090864395b26580939863b0826381b0515431b621b680b160431042109086b265986381b2b182b0826381b0514031b621b68081603120b2658093986381b2b182907261529052b0514051b621b680816021606150632054979753925381b2b1826052b05121505320
private theorem box30502_9_gram29_checked : box30502_9_gram29.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box30502_9_gram29_run (by decide +kernel)

private def box30502_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram28_right.bind (run row30502Orientation.signs 9 0x4051816021605497975381b2605221505320))).map Grid.toRows)
private def box30502_9_gram30_run0 : Option (Grid 12) := box30502_9_gram30_run0Rows.map Grid.ofRows
private theorem box30502_9_gram30_run0_eq : (box30502_9_gram28_right.bind (run row30502Orientation.signs 9 0x4051816021605497975381b2605221505320)) = box30502_9_gram30_run0 := by decide +kernel

private theorem box30502_9_gram30_run : box30502_9_gram28_right.bind (run row30502Orientation.signs 9 0x4051816021605497975381b2605221505320) = box30502_9_gram30_run0 :=
  box30502_9_gram30_run0_eq

private def box30502_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram30_run0 0 0 2 3 (124679646262740) false).map Grid.toRows)
private def box30502_9_gram30_left : Option (Grid 12) := box30502_9_gram30_leftRows.map Grid.ofRows
private theorem box30502_9_gram30_left_eq : splitChild? row30502Orientation.signs box30502_9_gram30_run0 0 0 2 3 (124679646262740) false = box30502_9_gram30_left := by decide +kernel

private def box30502_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram30_run0 0 0 2 3 (124679646262740) true).map Grid.toRows)
private def box30502_9_gram30_right : Option (Grid 12) := box30502_9_gram30_rightRows.map Grid.ofRows
private theorem box30502_9_gram30_right_eq : splitChild? row30502Orientation.signs box30502_9_gram30_run0 0 0 2 3 (124679646262740) true = box30502_9_gram30_right := by decide +kernel

private def box30502_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram30_left.bind (run row30502Orientation.signs 19 0xb32081b2b051b265b182b68081b2b051b182b082b265b6809072b051b621925381b2b1827032))).map Grid.toRows)
private def box30502_9_gram31_run0 : Option (Grid 12) := box30502_9_gram31_run0Rows.map Grid.ofRows
private theorem box30502_9_gram31_run0_eq : (box30502_9_gram30_left.bind (run row30502Orientation.signs 19 0xb32081b2b051b265b182b68081b2b051b182b082b265b6809072b051b621925381b2b1827032)) = box30502_9_gram31_run0 := by decide +kernel

private theorem box30502_9_gram31_run : box30502_9_gram30_left.bind (run row30502Orientation.signs 19 0xb32081b2b051b265b182b68081b2b051b182b082b265b6809072b051b621925381b2b1827032) = box30502_9_gram31_run0 :=
  box30502_9_gram31_run0_eq

private def box30502_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram31_run0 0 0 0 5 (197797362654618) false).map Grid.toRows)
private def box30502_9_gram31_left : Option (Grid 12) := box30502_9_gram31_leftRows.map Grid.ofRows
private theorem box30502_9_gram31_left_eq : splitChild? row30502Orientation.signs box30502_9_gram31_run0 0 0 0 5 (197797362654618) false = box30502_9_gram31_left := by decide +kernel

private def box30502_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram31_run0 0 0 0 5 (197797362654618) true).map Grid.toRows)
private def box30502_9_gram31_right : Option (Grid 12) := box30502_9_gram31_rightRows.map Grid.ofRows
private theorem box30502_9_gram31_right_eq : splitChild? row30502Orientation.signs box30502_9_gram31_run0 0 0 0 5 (197797362654618) true = box30502_9_gram31_right := by decide +kernel

private def box30502_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram31_left.bind (run row30502Orientation.signs 32 0xb281826161802180b1608160b0868093b68390839863906381b2b382b1826381826180618160316021606150b3206320312063b8b386b265809390739863975381b2b1826352605275328261b051b621615021505320))).map Grid.toRows)
private def box30502_9_gram32_run0 : Option (Grid 12) := box30502_9_gram32_run0Rows.map Grid.ofRows
private theorem box30502_9_gram32_run0_eq : (box30502_9_gram31_left.bind (run row30502Orientation.signs 32 0xb281826161802180b1608160b0868093b68390839863906381b2b382b1826381826180618160316021606150b3206320312063b8b386b265809390739863975381b2b1826352605275328261b051b621615021505320)) = box30502_9_gram32_run0 := by decide +kernel

private def box30502_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram32_run0.bind (run row30502Orientation.signs 11 0xb281826161802180b1608160b0868093b68390839863))).map Grid.toRows)
private def box30502_9_gram32_run32 : Option (Grid 12) := box30502_9_gram32_run32Rows.map Grid.ofRows
private theorem box30502_9_gram32_run32_eq : (box30502_9_gram32_run0.bind (run row30502Orientation.signs 11 0xb281826161802180b1608160b0868093b68390839863)) = box30502_9_gram32_run32 := by decide +kernel

private theorem box30502_9_gram32_run : box30502_9_gram31_left.bind (run row30502Orientation.signs 43 0xb281826161802180b1608160b0868093b68390839863906381b2b382b1826381826180618160316021606150b3206320312063b8b386b265809390739863975381b2b1826352605275328261b051b621615021505320) = box30502_9_gram32_run32 :=
  run_from_eq row30502Orientation.signs 32 11 0xb281826161802180b1608160b0868093b68390839863906381b2b382b1826381826180618160316021606150b3206320312063b8b386b265809390739863975381b2b1826352605275328261b051b621615021505320 box30502_9_gram32_run0_eq (box30502_9_gram32_run32_eq)

def box30502_9_gram32 : Tree 12 := .close 43 0xb281826161802180b1608160b0868093b68390839863906381b2b382b1826381826180618160316021606150b3206320312063b8b386b265809390739863975381b2b1826352605275328261b051b621615021505320
private theorem box30502_9_gram32_checked : box30502_9_gram32.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box30502_9_gram32_run (by decide +kernel)

private def box30502_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram31_right.bind (run row30502Orientation.signs 29 0xb2818261618081602130318661838073816381b2b182873287618261716031602160615076206320312063b8b26581b260528261b62161502150))).map Grid.toRows)
private def box30502_9_gram33_run0 : Option (Grid 12) := box30502_9_gram33_run0Rows.map Grid.ofRows
private theorem box30502_9_gram33_run0_eq : (box30502_9_gram31_right.bind (run row30502Orientation.signs 29 0xb2818261618081602130318661838073816381b2b182873287618261716031602160615076206320312063b8b26581b260528261b62161502150)) = box30502_9_gram33_run0 := by decide +kernel

private theorem box30502_9_gram33_run : box30502_9_gram31_right.bind (run row30502Orientation.signs 29 0xb2818261618081602130318661838073816381b2b182873287618261716031602160615076206320312063b8b26581b260528261b62161502150) = box30502_9_gram33_run0 :=
  box30502_9_gram33_run0_eq

def box30502_9_gram33 : Tree 12 := .close 29 0xb2818261618081602130318661838073816381b2b182873287618261716031602160615076206320312063b8b26581b260528261b62161502150
private theorem box30502_9_gram33_checked : box30502_9_gram33.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box30502_9_gram33_run (by decide +kernel)

def box30502_9_gram31 : Tree 12 := .split 19 0xb32081b2b051b265b182b68081b2b051b182b082b265b6809072b051b621925381b2b1827032 0 5 (197797362654618) box30502_9_gram32 box30502_9_gram33
private theorem box30502_9_gram31_checked : box30502_9_gram31.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box30502_9_gram31_run box30502_9_gram31_left_eq box30502_9_gram31_right_eq box30502_9_gram32_checked box30502_9_gram33_checked

private def box30502_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram30_right.bind (run row30502Orientation.signs 32 0x7194716074ba918661b5b795b49581b2b982b182b9325431b621b6808160b3204395b265b182b082b0515431b621b6804395b265809381b2b182b0515431b621b680816076204310908680939073986397539253b182b082907275327032b051632053203120))).map Grid.toRows)
private def box30502_9_gram34_run0 : Option (Grid 12) := box30502_9_gram34_run0Rows.map Grid.ofRows
private theorem box30502_9_gram34_run0_eq : (box30502_9_gram30_right.bind (run row30502Orientation.signs 32 0x7194716074ba918661b5b795b49581b2b982b182b9325431b621b6808160b3204395b265b182b082b0515431b621b6804395b265809381b2b182b0515431b621b680816076204310908680939073986397539253b182b082907275327032b051632053203120)) = box30502_9_gram34_run0 := by decide +kernel

private def box30502_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram34_run0.bind (run row30502Orientation.signs 19 0x7194716074ba918661b5b795b49581b2b982b182b9325431b621b6808160b3204395b265b182))).map Grid.toRows)
private def box30502_9_gram34_run32 : Option (Grid 12) := box30502_9_gram34_run32Rows.map Grid.ofRows
private theorem box30502_9_gram34_run32_eq : (box30502_9_gram34_run0.bind (run row30502Orientation.signs 19 0x7194716074ba918661b5b795b49581b2b982b182b9325431b621b6808160b3204395b265b182)) = box30502_9_gram34_run32 := by decide +kernel

private theorem box30502_9_gram34_run : box30502_9_gram30_right.bind (run row30502Orientation.signs 51 0x7194716074ba918661b5b795b49581b2b982b182b9325431b621b6808160b3204395b265b182b082b0515431b621b6804395b265809381b2b182b0515431b621b680816076204310908680939073986397539253b182b082907275327032b051632053203120) = box30502_9_gram34_run32 :=
  run_from_eq row30502Orientation.signs 32 19 0x7194716074ba918661b5b795b49581b2b982b182b9325431b621b6808160b3204395b265b182b082b0515431b621b6804395b265809381b2b182b0515431b621b680816076204310908680939073986397539253b182b082907275327032b051632053203120 box30502_9_gram34_run0_eq (box30502_9_gram34_run32_eq)

def box30502_9_gram34 : Tree 12 := .close 51 0x7194716074ba918661b5b795b49581b2b982b182b9325431b621b6808160b3204395b265b182b082b0515431b621b6804395b265809381b2b182b0515431b621b680816076204310908680939073986397539253b182b082907275327032b051632053203120
private theorem box30502_9_gram34_checked : box30502_9_gram34.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box30502_9_gram34_run (by decide +kernel)

def box30502_9_gram30 : Tree 12 := .split 9 0x4051816021605497975381b2605221505320 2 3 (124679646262740) box30502_9_gram31 box30502_9_gram34
private theorem box30502_9_gram30_checked : box30502_9_gram30.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram28_right = true :=
  Tree.checkToFrom_split_eq box30502_9_gram30_run box30502_9_gram30_left_eq box30502_9_gram30_right_eq box30502_9_gram31_checked box30502_9_gram34_checked

def box30502_9_gram28 : Tree 12 := .split 1 0x7032 0 5 (188112483101395) box30502_9_gram29 box30502_9_gram30
private theorem box30502_9_gram28_checked : box30502_9_gram28.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram27_left = true :=
  Tree.checkToFrom_split_eq box30502_9_gram28_run box30502_9_gram28_left_eq box30502_9_gram28_right_eq box30502_9_gram29_checked box30502_9_gram30_checked

private def box30502_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram27_right.bind (run row30502Orientation.signs 32 0xb682b082b051b680b1609086b2958093b982b082b932b051b680b1609230b3209086b2958093b982b082b932b680b32090868093b082b051431090868093b18240515497908681b585939753925390729832703253203120))).map Grid.toRows)
private def box30502_9_gram35_run0 : Option (Grid 12) := box30502_9_gram35_run0Rows.map Grid.ofRows
private theorem box30502_9_gram35_run0_eq : (box30502_9_gram27_right.bind (run row30502Orientation.signs 32 0xb682b082b051b680b1609086b2958093b982b082b932b051b680b1609230b3209086b2958093b982b082b932b680b32090868093b082b051431090868093b18240515497908681b585939753925390729832703253203120)) = box30502_9_gram35_run0 := by decide +kernel

private def box30502_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram35_run0.bind (run row30502Orientation.signs 12 0xb682b082b051b680b1609086b2958093b982b082b932b051))).map Grid.toRows)
private def box30502_9_gram35_run32 : Option (Grid 12) := box30502_9_gram35_run32Rows.map Grid.ofRows
private theorem box30502_9_gram35_run32_eq : (box30502_9_gram35_run0.bind (run row30502Orientation.signs 12 0xb682b082b051b680b1609086b2958093b982b082b932b051)) = box30502_9_gram35_run32 := by decide +kernel

private theorem box30502_9_gram35_run : box30502_9_gram27_right.bind (run row30502Orientation.signs 44 0xb682b082b051b680b1609086b2958093b982b082b932b051b680b1609230b3209086b2958093b982b082b932b680b32090868093b082b051431090868093b18240515497908681b585939753925390729832703253203120) = box30502_9_gram35_run32 :=
  run_from_eq row30502Orientation.signs 32 12 0xb682b082b051b680b1609086b2958093b982b082b932b051b680b1609230b3209086b2958093b982b082b932b680b32090868093b082b051431090868093b18240515497908681b585939753925390729832703253203120 box30502_9_gram35_run0_eq (box30502_9_gram35_run32_eq)

private def box30502_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram35_run32 0 0 0 5 (188112483101395) false).map Grid.toRows)
private def box30502_9_gram35_left : Option (Grid 12) := box30502_9_gram35_leftRows.map Grid.ofRows
private theorem box30502_9_gram35_left_eq : splitChild? row30502Orientation.signs box30502_9_gram35_run32 0 0 0 5 (188112483101395) false = box30502_9_gram35_left := by decide +kernel

private def box30502_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram35_run32 0 0 0 5 (188112483101395) true).map Grid.toRows)
private def box30502_9_gram35_right : Option (Grid 12) := box30502_9_gram35_rightRows.map Grid.ofRows
private theorem box30502_9_gram35_right_eq : splitChild? row30502Orientation.signs box30502_9_gram35_run32 0 0 0 5 (188112483101395) true = box30502_9_gram35_right := by decide +kernel

private def box30502_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram35_left.bind (run row30502Orientation.signs 13 0xb983b392b982b93282b0b320b2958093925390b29532b0515320))).map Grid.toRows)
private def box30502_9_gram36_run0 : Option (Grid 12) := box30502_9_gram36_run0Rows.map Grid.ofRows
private theorem box30502_9_gram36_run0_eq : (box30502_9_gram35_left.bind (run row30502Orientation.signs 13 0xb983b392b982b93282b0b320b2958093925390b29532b0515320)) = box30502_9_gram36_run0 := by decide +kernel

private theorem box30502_9_gram36_run : box30502_9_gram35_left.bind (run row30502Orientation.signs 13 0xb983b392b982b93282b0b320b2958093925390b29532b0515320) = box30502_9_gram36_run0 :=
  box30502_9_gram36_run0_eq

def box30502_9_gram36 : Tree 12 := .close 13 0xb983b392b982b93282b0b320b2958093925390b29532b0515320
private theorem box30502_9_gram36_checked : box30502_9_gram36.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box30502_9_gram36_run (by decide +kernel)

private def box30502_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram35_right.bind (run row30502Orientation.signs 32 0x80748793849397418731716074ba918661b5b795b495439543757194915381b27692b982b182b93240515431b621b68081609230b320312074ba9186908661b5b795b4954395b2958093986381b2b492b982b182b932b0515431b621b680b1608160216092304230b32063203120431063b9908661b5b29580939753425381b2b9826052b9327532b05140515431b621b680b16021509230b3205320))).map Grid.toRows)
private def box30502_9_gram37_run0 : Option (Grid 12) := box30502_9_gram37_run0Rows.map Grid.ofRows
private theorem box30502_9_gram37_run0_eq : (box30502_9_gram35_right.bind (run row30502Orientation.signs 32 0x80748793849397418731716074ba918661b5b795b495439543757194915381b27692b982b182b93240515431b621b68081609230b320312074ba9186908661b5b795b4954395b2958093986381b2b492b982b182b932b0515431b621b680b1608160216092304230b32063203120431063b9908661b5b29580939753425381b2b9826052b9327532b05140515431b621b680b16021509230b3205320)) = box30502_9_gram37_run0 := by decide +kernel

private def box30502_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram37_run0.bind (run row30502Orientation.signs 32 0x80748793849397418731716074ba918661b5b795b495439543757194915381b27692b982b182b93240515431b621b68081609230b320312074ba9186908661b5b795b4954395b2958093986381b2b492b982b182b932b0515431b621))).map Grid.toRows)
private def box30502_9_gram37_run32 : Option (Grid 12) := box30502_9_gram37_run32Rows.map Grid.ofRows
private theorem box30502_9_gram37_run32_eq : (box30502_9_gram37_run0.bind (run row30502Orientation.signs 32 0x80748793849397418731716074ba918661b5b795b495439543757194915381b27692b982b182b93240515431b621b68081609230b320312074ba9186908661b5b795b4954395b2958093986381b2b492b982b182b932b0515431b621)) = box30502_9_gram37_run32 := by decide +kernel

private def box30502_9_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram37_run32.bind (run row30502Orientation.signs 14 0x80748793849397418731716074ba918661b5b795b495439543757194))).map Grid.toRows)
private def box30502_9_gram37_run64 : Option (Grid 12) := box30502_9_gram37_run64Rows.map Grid.ofRows
private theorem box30502_9_gram37_run64_eq : (box30502_9_gram37_run32.bind (run row30502Orientation.signs 14 0x80748793849397418731716074ba918661b5b795b495439543757194)) = box30502_9_gram37_run64 := by decide +kernel

private theorem box30502_9_gram37_run : box30502_9_gram35_right.bind (run row30502Orientation.signs 78 0x80748793849397418731716074ba918661b5b795b495439543757194915381b27692b982b182b93240515431b621b68081609230b320312074ba9186908661b5b795b4954395b2958093986381b2b492b982b182b932b0515431b621b680b1608160216092304230b32063203120431063b9908661b5b29580939753425381b2b9826052b9327532b05140515431b621b680b16021509230b3205320) = box30502_9_gram37_run64 :=
  run_from_eq row30502Orientation.signs 32 46 0x80748793849397418731716074ba918661b5b795b495439543757194915381b27692b982b182b93240515431b621b68081609230b320312074ba9186908661b5b795b4954395b2958093986381b2b492b982b182b932b0515431b621b680b1608160216092304230b32063203120431063b9908661b5b29580939753425381b2b9826052b9327532b05140515431b621b680b16021509230b3205320 box30502_9_gram37_run0_eq (run_from_eq row30502Orientation.signs 32 14 0x80748793849397418731716074ba918661b5b795b495439543757194915381b27692b982b182b93240515431b621b68081609230b320312074ba9186908661b5b795b4954395b2958093986381b2b492b982b182b932b0515431b621 box30502_9_gram37_run32_eq (box30502_9_gram37_run64_eq))

def box30502_9_gram37 : Tree 12 := .close 78 0x80748793849397418731716074ba918661b5b795b495439543757194915381b27692b982b182b93240515431b621b68081609230b320312074ba9186908661b5b795b4954395b2958093986381b2b492b982b182b932b0515431b621b680b1608160216092304230b32063203120431063b9908661b5b29580939753425381b2b9826052b9327532b05140515431b621b680b16021509230b3205320
private theorem box30502_9_gram37_checked : box30502_9_gram37.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box30502_9_gram37_run (by decide +kernel)

def box30502_9_gram35 : Tree 12 := .split 44 0xb682b082b051b680b1609086b2958093b982b082b932b051b680b1609230b3209086b2958093b982b082b932b680b32090868093b082b051431090868093b18240515497908681b585939753925390729832703253203120 0 5 (188112483101395) box30502_9_gram36 box30502_9_gram37
private theorem box30502_9_gram35_checked : box30502_9_gram35.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box30502_9_gram35_run box30502_9_gram35_left_eq box30502_9_gram35_right_eq box30502_9_gram36_checked box30502_9_gram37_checked

def box30502_9_gram27 : Tree 12 := .split 6 0xb18281602160812060522150 2 3 (135942117307276) box30502_9_gram28 box30502_9_gram35
private theorem box30502_9_gram27_checked : box30502_9_gram27.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box30502_9_gram27_run box30502_9_gram27_left_eq box30502_9_gram27_right_eq box30502_9_gram28_checked box30502_9_gram35_checked

def box30502_9_gram25 : Tree 12 := .split 1 0x8130 0 5 (168742723994950) box30502_9_gram26 box30502_9_gram27
private theorem box30502_9_gram25_checked : box30502_9_gram25.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box30502_9_gram25_run box30502_9_gram25_left_eq box30502_9_gram25_right_eq box30502_9_gram26_checked box30502_9_gram27_checked

private def box30502_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_gram24_right.bind (run row30502Orientation.signs 1 0x9832))).map Grid.toRows)
private def box30502_9_gram38_run0 : Option (Grid 12) := box30502_9_gram38_run0Rows.map Grid.ofRows
private theorem box30502_9_gram38_run0_eq : (box30502_9_gram24_right.bind (run row30502Orientation.signs 1 0x9832)) = box30502_9_gram38_run0 := by decide +kernel

private theorem box30502_9_gram38_run : box30502_9_gram24_right.bind (run row30502Orientation.signs 1 0x9832) = box30502_9_gram38_run0 :=
  box30502_9_gram38_run0_eq

def box30502_9_gram38 : Tree 12 := .close 1 0x9832
private theorem box30502_9_gram38_checked : box30502_9_gram38.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box30502_9_gram38_run (by decide +kernel)

def box30502_9_gram24 : Tree 12 := .split 0 0x0 2 3 (158467059396349) box30502_9_gram25 box30502_9_gram38
private theorem box30502_9_gram24_checked : box30502_9_gram24.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box30502_9_gram24_run box30502_9_gram24_left_eq box30502_9_gram24_right_eq box30502_9_gram25_checked box30502_9_gram38_checked

def box30502_9_gram22 : Tree 12 := .split 4 0xb986539298323120 0 5 (130003205782059) box30502_9_gram23 box30502_9_gram24
theorem box30502_9_gram22_checked : box30502_9_gram22.checkToFrom row30502Orientation.signs (fun _ => false) box30502_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30502_9_gram22_run box30502_9_gram22_left_eq box30502_9_gram22_right_eq box30502_9_gram23_checked box30502_9_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box11.Bounds

/-! # Gram checks for row 27719 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27719_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram9_right.bind (run row27719Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27719_11_gram23_run0 : Option (Grid 12) := box27719_11_gram23_run0Rows.map Grid.ofRows
private theorem box27719_11_gram23_run0_eq : (box27719_11_gram9_right.bind (run row27719Orientation.signs 1 0x6120)) = box27719_11_gram23_run0 := by decide +kernel

private theorem box27719_11_gram23_run : box27719_11_gram9_right.bind (run row27719Orientation.signs 1 0x6120) = box27719_11_gram23_run0 :=
  box27719_11_gram23_run0_eq

private def box27719_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram23_run0 0 0 1 6 (74998329490913) false).map Grid.toRows)
private def box27719_11_gram23_left : Option (Grid 12) := box27719_11_gram23_leftRows.map Grid.ofRows
private theorem box27719_11_gram23_left_eq : splitChild? row27719Orientation.signs box27719_11_gram23_run0 0 0 1 6 (74998329490913) false = box27719_11_gram23_left := by decide +kernel

private def box27719_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram23_run0 0 0 1 6 (74998329490913) true).map Grid.toRows)
private def box27719_11_gram23_right : Option (Grid 12) := box27719_11_gram23_rightRows.map Grid.ofRows
private theorem box27719_11_gram23_right_eq : splitChild? row27719Orientation.signs box27719_11_gram23_run0 0 0 1 6 (74998329490913) true = box27719_11_gram23_right := by decide +kernel

private def box27719_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram23_left.bind (run row27719Orientation.signs 7 0xa05182b6a186a165b26150612160))).map Grid.toRows)
private def box27719_11_gram24_run0 : Option (Grid 12) := box27719_11_gram24_run0Rows.map Grid.ofRows
private theorem box27719_11_gram24_run0_eq : (box27719_11_gram23_left.bind (run row27719Orientation.signs 7 0xa05182b6a186a165b26150612160)) = box27719_11_gram24_run0 := by decide +kernel

private theorem box27719_11_gram24_run : box27719_11_gram23_left.bind (run row27719Orientation.signs 7 0xa05182b6a186a165b26150612160) = box27719_11_gram24_run0 :=
  box27719_11_gram24_run0_eq

private def box27719_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram24_run0 0 0 0 6 (185380471069630) false).map Grid.toRows)
private def box27719_11_gram24_left : Option (Grid 12) := box27719_11_gram24_leftRows.map Grid.ofRows
private theorem box27719_11_gram24_left_eq : splitChild? row27719Orientation.signs box27719_11_gram24_run0 0 0 0 6 (185380471069630) false = box27719_11_gram24_left := by decide +kernel

private def box27719_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram24_run0 0 0 0 6 (185380471069630) true).map Grid.toRows)
private def box27719_11_gram24_right : Option (Grid 12) := box27719_11_gram24_rightRows.map Grid.ofRows
private theorem box27719_11_gram24_right_eq : splitChild? row27719Orientation.signs box27719_11_gram24_run0 0 0 0 6 (185380471069630) true = box27719_11_gram24_right := by decide +kernel

private def box27719_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram24_left.bind (run row27719Orientation.signs 3 0xa983a3866310))).map Grid.toRows)
private def box27719_11_gram25_run0 : Option (Grid 12) := box27719_11_gram25_run0Rows.map Grid.ofRows
private theorem box27719_11_gram25_run0_eq : (box27719_11_gram24_left.bind (run row27719Orientation.signs 3 0xa983a3866310)) = box27719_11_gram25_run0 := by decide +kernel

private theorem box27719_11_gram25_run : box27719_11_gram24_left.bind (run row27719Orientation.signs 3 0xa983a3866310) = box27719_11_gram25_run0 :=
  box27719_11_gram25_run0_eq

private def box27719_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram25_run0 0 0 1 6 (53036193500252) false).map Grid.toRows)
private def box27719_11_gram25_left : Option (Grid 12) := box27719_11_gram25_leftRows.map Grid.ofRows
private theorem box27719_11_gram25_left_eq : splitChild? row27719Orientation.signs box27719_11_gram25_run0 0 0 1 6 (53036193500252) false = box27719_11_gram25_left := by decide +kernel

private def box27719_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram25_run0 0 0 1 6 (53036193500252) true).map Grid.toRows)
private def box27719_11_gram25_right : Option (Grid 12) := box27719_11_gram25_rightRows.map Grid.ofRows
private theorem box27719_11_gram25_right_eq : splitChild? row27719Orientation.signs box27719_11_gram25_run0 0 0 1 6 (53036193500252) true = box27719_11_gram25_right := by decide +kernel

private def box27719_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram25_left.bind (run row27719Orientation.signs 32 0x91545493914242b1b4215421432192b021b0b490321042a752b691b6a2b5b065925343b291b2b16242b1b2613261b06121b0a4903210b3a842a752b6a2b5ba65a953a6539253b16254a1b261a0516021a9b0a4b021b0b49053103210a3b8b3a892b652b6a186ba65b365b165a165b065a06596a3a953a653b162ba615361b26152615061635121606310))).map Grid.toRows)
private def box27719_11_gram26_run0 : Option (Grid 12) := box27719_11_gram26_run0Rows.map Grid.ofRows
private theorem box27719_11_gram26_run0_eq : (box27719_11_gram25_left.bind (run row27719Orientation.signs 32 0x91545493914242b1b4215421432192b021b0b490321042a752b691b6a2b5b065925343b291b2b16242b1b2613261b06121b0a4903210b3a842a752b6a2b5ba65a953a6539253b16254a1b261a0516021a9b0a4b021b0b49053103210a3b8b3a892b652b6a186ba65b365b165a165b065a06596a3a953a653b162ba615361b26152615061635121606310)) = box27719_11_gram26_run0 := by decide +kernel

private def box27719_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram26_run0.bind (run row27719Orientation.signs 32 0x91545493914242b1b4215421432192b021b0b490321042a752b691b6a2b5b065925343b291b2b16242b1b2613261b06121b0a4903210b3a842a752b6a2b5ba65a953a6539253b16254a1))).map Grid.toRows)
private def box27719_11_gram26_run32 : Option (Grid 12) := box27719_11_gram26_run32Rows.map Grid.ofRows
private theorem box27719_11_gram26_run32_eq : (box27719_11_gram26_run0.bind (run row27719Orientation.signs 32 0x91545493914242b1b4215421432192b021b0b490321042a752b691b6a2b5b065925343b291b2b16242b1b2613261b06121b0a4903210b3a842a752b6a2b5ba65a953a6539253b16254a1)) = box27719_11_gram26_run32 := by decide +kernel

private def box27719_11_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram26_run32.bind (run row27719Orientation.signs 5 0x91545493914242b1b421))).map Grid.toRows)
private def box27719_11_gram26_run64 : Option (Grid 12) := box27719_11_gram26_run64Rows.map Grid.ofRows
private theorem box27719_11_gram26_run64_eq : (box27719_11_gram26_run32.bind (run row27719Orientation.signs 5 0x91545493914242b1b421)) = box27719_11_gram26_run64 := by decide +kernel

private theorem box27719_11_gram26_run : box27719_11_gram25_left.bind (run row27719Orientation.signs 69 0x91545493914242b1b4215421432192b021b0b490321042a752b691b6a2b5b065925343b291b2b16242b1b2613261b06121b0a4903210b3a842a752b6a2b5ba65a953a6539253b16254a1b261a0516021a9b0a4b021b0b49053103210a3b8b3a892b652b6a186ba65b365b165a165b065a06596a3a953a653b162ba615361b26152615061635121606310) = box27719_11_gram26_run64 :=
  run_from_eq row27719Orientation.signs 32 37 0x91545493914242b1b4215421432192b021b0b490321042a752b691b6a2b5b065925343b291b2b16242b1b2613261b06121b0a4903210b3a842a752b6a2b5ba65a953a6539253b16254a1b261a0516021a9b0a4b021b0b49053103210a3b8b3a892b652b6a186ba65b365b165a165b065a06596a3a953a653b162ba615361b26152615061635121606310 box27719_11_gram26_run0_eq (run_from_eq row27719Orientation.signs 32 5 0x91545493914242b1b4215421432192b021b0b490321042a752b691b6a2b5b065925343b291b2b16242b1b2613261b06121b0a4903210b3a842a752b6a2b5ba65a953a6539253b16254a1 box27719_11_gram26_run32_eq (box27719_11_gram26_run64_eq))

def box27719_11_gram26 : Tree 12 := .close 69 0x91545493914242b1b4215421432192b021b0b490321042a752b691b6a2b5b065925343b291b2b16242b1b2613261b06121b0a4903210b3a842a752b6a2b5ba65a953a6539253b16254a1b261a0516021a9b0a4b021b0b49053103210a3b8b3a892b652b6a186ba65b365b165a165b065a06596a3a953a653b162ba615361b26152615061635121606310
private theorem box27719_11_gram26_checked : box27719_11_gram26.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram26_run (by decide +kernel)

private def box27719_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram25_right.bind (run row27719Orientation.signs 10 0x86b1ba61b410b061a051b165b065816350616310))).map Grid.toRows)
private def box27719_11_gram27_run0 : Option (Grid 12) := box27719_11_gram27_run0Rows.map Grid.ofRows
private theorem box27719_11_gram27_run0_eq : (box27719_11_gram25_right.bind (run row27719Orientation.signs 10 0x86b1ba61b410b061a051b165b065816350616310)) = box27719_11_gram27_run0 := by decide +kernel

private theorem box27719_11_gram27_run : box27719_11_gram25_right.bind (run row27719Orientation.signs 10 0x86b1ba61b410b061a051b165b065816350616310) = box27719_11_gram27_run0 :=
  box27719_11_gram27_run0_eq

private def box27719_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram27_run0 0 0 0 6 (173960149593592) false).map Grid.toRows)
private def box27719_11_gram27_left : Option (Grid 12) := box27719_11_gram27_leftRows.map Grid.ofRows
private theorem box27719_11_gram27_left_eq : splitChild? row27719Orientation.signs box27719_11_gram27_run0 0 0 0 6 (173960149593592) false = box27719_11_gram27_left := by decide +kernel

private def box27719_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram27_run0 0 0 0 6 (173960149593592) true).map Grid.toRows)
private def box27719_11_gram27_right : Option (Grid 12) := box27719_11_gram27_rightRows.map Grid.ofRows
private theorem box27719_11_gram27_right_eq : splitChild? row27719Orientation.signs box27719_11_gram27_run0 0 0 0 6 (173960149593592) true = box27719_11_gram27_right := by decide +kernel

private def box27719_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram27_left.bind (run row27719Orientation.signs 26 0x431043b943b240b2b42142a7a490a2b5a083a9538061b321a9b042b0b490321052b6a386ba658163a653b2615261b06121606310))).map Grid.toRows)
private def box27719_11_gram28_run0 : Option (Grid 12) := box27719_11_gram28_run0Rows.map Grid.ofRows
private theorem box27719_11_gram28_run0_eq : (box27719_11_gram27_left.bind (run row27719Orientation.signs 26 0x431043b943b240b2b42142a7a490a2b5a083a9538061b321a9b042b0b490321052b6a386ba658163a653b2615261b06121606310)) = box27719_11_gram28_run0 := by decide +kernel

private theorem box27719_11_gram28_run : box27719_11_gram27_left.bind (run row27719Orientation.signs 26 0x431043b943b240b2b42142a7a490a2b5a083a9538061b321a9b042b0b490321052b6a386ba658163a653b2615261b06121606310) = box27719_11_gram28_run0 :=
  box27719_11_gram28_run0_eq

def box27719_11_gram28 : Tree 12 := .close 26 0x431043b943b240b2b42142a7a490a2b5a083a9538061b321a9b042b0b490321052b6a386ba658163a653b2615261b06121606310
private theorem box27719_11_gram28_checked : box27719_11_gram28.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram28_run (by decide +kernel)

private def box27719_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram27_right.bind (run row27719Orientation.signs 29 0x431043b943b240b242b1b421b32121b042a7a26342b1b261a490a953a051a386a186a98386b1b4903210a386b06581633261b061506121606310))).map Grid.toRows)
private def box27719_11_gram29_run0 : Option (Grid 12) := box27719_11_gram29_run0Rows.map Grid.ofRows
private theorem box27719_11_gram29_run0_eq : (box27719_11_gram27_right.bind (run row27719Orientation.signs 29 0x431043b943b240b242b1b421b32121b042a7a26342b1b261a490a953a051a386a186a98386b1b4903210a386b06581633261b061506121606310)) = box27719_11_gram29_run0 := by decide +kernel

private theorem box27719_11_gram29_run : box27719_11_gram27_right.bind (run row27719Orientation.signs 29 0x431043b943b240b242b1b421b32121b042a7a26342b1b261a490a953a051a386a186a98386b1b4903210a386b06581633261b061506121606310) = box27719_11_gram29_run0 :=
  box27719_11_gram29_run0_eq

def box27719_11_gram29 : Tree 12 := .close 29 0x431043b943b240b242b1b421b32121b042a7a26342b1b261a490a953a051a386a186a98386b1b4903210a386b06581633261b061506121606310
private theorem box27719_11_gram29_checked : box27719_11_gram29.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box27719_11_gram29_run (by decide +kernel)

def box27719_11_gram27 : Tree 12 := .split 10 0x86b1ba61b410b061a051b165b065816350616310 0 6 (173960149593592) box27719_11_gram28 box27719_11_gram29
private theorem box27719_11_gram27_checked : box27719_11_gram27.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram27_run box27719_11_gram27_left_eq box27719_11_gram27_right_eq box27719_11_gram28_checked box27719_11_gram29_checked

def box27719_11_gram25 : Tree 12 := .split 3 0xa983a3866310 1 6 (53036193500252) box27719_11_gram26 box27719_11_gram27
private theorem box27719_11_gram25_checked : box27719_11_gram25.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box27719_11_gram25_run box27719_11_gram25_left_eq box27719_11_gram25_right_eq box27719_11_gram26_checked box27719_11_gram27_checked

private def box27719_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram24_right.bind (run row27719Orientation.signs 32 0x42a7a486a28386b184b164b182b142b16481842142b021b0b4903210a386816386b184b1b2618261b061602121b06310b165b065b26150616021216061206410))).map Grid.toRows)
private def box27719_11_gram30_run0 : Option (Grid 12) := box27719_11_gram30_run0Rows.map Grid.ofRows
private theorem box27719_11_gram30_run0_eq : (box27719_11_gram24_right.bind (run row27719Orientation.signs 32 0x42a7a486a28386b184b164b182b142b16481842142b021b0b4903210a386816386b184b1b2618261b061602121b06310b165b065b26150616021216061206410)) = box27719_11_gram30_run0 := by decide +kernel

private theorem box27719_11_gram30_run : box27719_11_gram24_right.bind (run row27719Orientation.signs 32 0x42a7a486a28386b184b164b182b142b16481842142b021b0b4903210a386816386b184b1b2618261b061602121b06310b165b065b26150616021216061206410) = box27719_11_gram30_run0 :=
  box27719_11_gram30_run0_eq

def box27719_11_gram30 : Tree 12 := .close 32 0x42a7a486a28386b184b164b182b142b16481842142b021b0b4903210a386816386b184b1b2618261b061602121b06310b165b065b26150616021216061206410
private theorem box27719_11_gram30_checked : box27719_11_gram30.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box27719_11_gram30_run (by decide +kernel)

def box27719_11_gram24 : Tree 12 := .split 7 0xa05182b6a186a165b26150612160 0 6 (185380471069630) box27719_11_gram25 box27719_11_gram30
private theorem box27719_11_gram24_checked : box27719_11_gram24.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box27719_11_gram24_run box27719_11_gram24_left_eq box27719_11_gram24_right_eq box27719_11_gram25_checked box27719_11_gram30_checked

private def box27719_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram23_right.bind (run row27719Orientation.signs 4 0xb165b06550616451))).map Grid.toRows)
private def box27719_11_gram31_run0 : Option (Grid 12) := box27719_11_gram31_run0Rows.map Grid.ofRows
private theorem box27719_11_gram31_run0_eq : (box27719_11_gram23_right.bind (run row27719Orientation.signs 4 0xb165b06550616451)) = box27719_11_gram31_run0 := by decide +kernel

private theorem box27719_11_gram31_run : box27719_11_gram23_right.bind (run row27719Orientation.signs 4 0xb165b06550616451) = box27719_11_gram31_run0 :=
  box27719_11_gram31_run0_eq

private def box27719_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram31_run0 0 0 0 6 (185380471069630) false).map Grid.toRows)
private def box27719_11_gram31_left : Option (Grid 12) := box27719_11_gram31_leftRows.map Grid.ofRows
private theorem box27719_11_gram31_left_eq : splitChild? row27719Orientation.signs box27719_11_gram31_run0 0 0 0 6 (185380471069630) false = box27719_11_gram31_left := by decide +kernel

private def box27719_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram31_run0 0 0 0 6 (185380471069630) true).map Grid.toRows)
private def box27719_11_gram31_right : Option (Grid 12) := box27719_11_gram31_rightRows.map Grid.ofRows
private theorem box27719_11_gram31_right_eq : splitChild? row27719Orientation.signs box27719_11_gram31_run0 0 0 0 6 (185380471069630) true = box27719_11_gram31_right := by decide +kernel

private def box27719_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram31_left.bind (run row27719Orientation.signs 6 0x64b9965396a3a983a3866310))).map Grid.toRows)
private def box27719_11_gram32_run0 : Option (Grid 12) := box27719_11_gram32_run0Rows.map Grid.ofRows
private theorem box27719_11_gram32_run0_eq : (box27719_11_gram31_left.bind (run row27719Orientation.signs 6 0x64b9965396a3a983a3866310)) = box27719_11_gram32_run0 := by decide +kernel

private theorem box27719_11_gram32_run : box27719_11_gram31_left.bind (run row27719Orientation.signs 6 0x64b9965396a3a983a3866310) = box27719_11_gram32_run0 :=
  box27719_11_gram32_run0_eq

private def box27719_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram32_run0 0 0 1 6 (96960465481573) false).map Grid.toRows)
private def box27719_11_gram32_left : Option (Grid 12) := box27719_11_gram32_leftRows.map Grid.ofRows
private theorem box27719_11_gram32_left_eq : splitChild? row27719Orientation.signs box27719_11_gram32_run0 0 0 1 6 (96960465481573) false = box27719_11_gram32_left := by decide +kernel

private def box27719_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram32_run0 0 0 1 6 (96960465481573) true).map Grid.toRows)
private def box27719_11_gram32_right : Option (Grid 12) := box27719_11_gram32_rightRows.map Grid.ofRows
private theorem box27719_11_gram32_right_eq : splitChild? row27719Orientation.signs box27719_11_gram32_run0 0 0 1 6 (96960465481573) true = box27719_11_gram32_right := by decide +kernel

private def box27719_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram32_left.bind (run row27719Orientation.signs 7 0x84b986b184b1ba61b490b165b061))).map Grid.toRows)
private def box27719_11_gram33_run0 : Option (Grid 12) := box27719_11_gram33_run0Rows.map Grid.ofRows
private theorem box27719_11_gram33_run0_eq : (box27719_11_gram32_left.bind (run row27719Orientation.signs 7 0x84b986b184b1ba61b490b165b061)) = box27719_11_gram33_run0 := by decide +kernel

private theorem box27719_11_gram33_run : box27719_11_gram32_left.bind (run row27719Orientation.signs 7 0x84b986b184b1ba61b490b165b061) = box27719_11_gram33_run0 :=
  box27719_11_gram33_run0_eq

private def box27719_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram33_run0 0 0 0 6 (173960149593592) false).map Grid.toRows)
private def box27719_11_gram33_left : Option (Grid 12) := box27719_11_gram33_leftRows.map Grid.ofRows
private theorem box27719_11_gram33_left_eq : splitChild? row27719Orientation.signs box27719_11_gram33_run0 0 0 0 6 (173960149593592) false = box27719_11_gram33_left := by decide +kernel

private def box27719_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram33_run0 0 0 0 6 (173960149593592) true).map Grid.toRows)
private def box27719_11_gram33_right : Option (Grid 12) := box27719_11_gram33_rightRows.map Grid.ofRows
private theorem box27719_11_gram33_right_eq : splitChild? row27719Orientation.signs box27719_11_gram33_run0 0 0 0 6 (173960149593592) true = box27719_11_gram33_right := by decide +kernel

private def box27719_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram33_left.bind (run row27719Orientation.signs 23 0x4031431043b94062b42142a7a48686b184b164b143b142b1b490b310a2b5ba658163a653b2615261b06121606310))).map Grid.toRows)
private def box27719_11_gram34_run0 : Option (Grid 12) := box27719_11_gram34_run0Rows.map Grid.ofRows
private theorem box27719_11_gram34_run0_eq : (box27719_11_gram33_left.bind (run row27719Orientation.signs 23 0x4031431043b94062b42142a7a48686b184b164b143b142b1b490b310a2b5ba658163a653b2615261b06121606310)) = box27719_11_gram34_run0 := by decide +kernel

private theorem box27719_11_gram34_run : box27719_11_gram33_left.bind (run row27719Orientation.signs 23 0x4031431043b94062b42142a7a48686b184b164b143b142b1b490b310a2b5ba658163a653b2615261b06121606310) = box27719_11_gram34_run0 :=
  box27719_11_gram34_run0_eq

def box27719_11_gram34 : Tree 12 := .close 23 0x4031431043b94062b42142a7a48686b184b164b143b142b1b490b310a2b5ba658163a653b2615261b06121606310
private theorem box27719_11_gram34_checked : box27719_11_gram34.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram34_run (by decide +kernel)

private def box27719_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram33_right.bind (run row27719Orientation.signs 29 0xb21021b4b09440b242b1b42121b0b49042a7a486a26386b184b164b142b140b16481b26121b0b4903210a3868163a653b2613261b06121606310))).map Grid.toRows)
private def box27719_11_gram35_run0 : Option (Grid 12) := box27719_11_gram35_run0Rows.map Grid.ofRows
private theorem box27719_11_gram35_run0_eq : (box27719_11_gram33_right.bind (run row27719Orientation.signs 29 0xb21021b4b09440b242b1b42121b0b49042a7a486a26386b184b164b142b140b16481b26121b0b4903210a3868163a653b2613261b06121606310)) = box27719_11_gram35_run0 := by decide +kernel

private theorem box27719_11_gram35_run : box27719_11_gram33_right.bind (run row27719Orientation.signs 29 0xb21021b4b09440b242b1b42121b0b49042a7a486a26386b184b164b142b140b16481b26121b0b4903210a3868163a653b2613261b06121606310) = box27719_11_gram35_run0 :=
  box27719_11_gram35_run0_eq

def box27719_11_gram35 : Tree 12 := .close 29 0xb21021b4b09440b242b1b42121b0b49042a7a486a26386b184b164b142b140b16481b26121b0b4903210a3868163a653b2613261b06121606310
private theorem box27719_11_gram35_checked : box27719_11_gram35.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box27719_11_gram35_run (by decide +kernel)

def box27719_11_gram33 : Tree 12 := .split 7 0x84b986b184b1ba61b490b165b061 0 6 (173960149593592) box27719_11_gram34 box27719_11_gram35
private theorem box27719_11_gram33_checked : box27719_11_gram33.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box27719_11_gram33_run box27719_11_gram33_left_eq box27719_11_gram33_right_eq box27719_11_gram34_checked box27719_11_gram35_checked

private def box27719_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram32_right.bind (run row27719Orientation.signs 22 0x42a7a486a386a983a26384b164b1b49084b9b75286b1b261b061b4903210a386b16586b15261b06121606310))).map Grid.toRows)
private def box27719_11_gram36_run0 : Option (Grid 12) := box27719_11_gram36_run0Rows.map Grid.ofRows
private theorem box27719_11_gram36_run0_eq : (box27719_11_gram32_right.bind (run row27719Orientation.signs 22 0x42a7a486a386a983a26384b164b1b49084b9b75286b1b261b061b4903210a386b16586b15261b06121606310)) = box27719_11_gram36_run0 := by decide +kernel

private theorem box27719_11_gram36_run : box27719_11_gram32_right.bind (run row27719Orientation.signs 22 0x42a7a486a386a983a26384b164b1b49084b9b75286b1b261b061b4903210a386b16586b15261b06121606310) = box27719_11_gram36_run0 :=
  box27719_11_gram36_run0_eq

private def box27719_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram36_run0 0 0 0 6 (173960149593592) false).map Grid.toRows)
private def box27719_11_gram36_left : Option (Grid 12) := box27719_11_gram36_leftRows.map Grid.ofRows
private theorem box27719_11_gram36_left_eq : splitChild? row27719Orientation.signs box27719_11_gram36_run0 0 0 0 6 (173960149593592) false = box27719_11_gram36_left := by decide +kernel

private def box27719_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram36_run0 0 0 0 6 (173960149593592) true).map Grid.toRows)
private def box27719_11_gram36_right : Option (Grid 12) := box27719_11_gram36_rightRows.map Grid.ofRows
private theorem box27719_11_gram36_right_eq : splitChild? row27719Orientation.signs box27719_11_gram36_run0 0 0 0 6 (173960149593592) true = box27719_11_gram36_right := by decide +kernel

private def box27719_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram36_left.bind (run row27719Orientation.signs 14 0xb04242b140b1b241b421b49042a7a486a263a6533261b06121606310))).map Grid.toRows)
private def box27719_11_gram37_run0 : Option (Grid 12) := box27719_11_gram37_run0Rows.map Grid.ofRows
private theorem box27719_11_gram37_run0_eq : (box27719_11_gram36_left.bind (run row27719Orientation.signs 14 0xb04242b140b1b241b421b49042a7a486a263a6533261b06121606310)) = box27719_11_gram37_run0 := by decide +kernel

private theorem box27719_11_gram37_run : box27719_11_gram36_left.bind (run row27719Orientation.signs 14 0xb04242b140b1b241b421b49042a7a486a263a6533261b06121606310) = box27719_11_gram37_run0 :=
  box27719_11_gram37_run0_eq

def box27719_11_gram37 : Tree 12 := .close 14 0xb04242b140b1b241b421b49042a7a486a263a6533261b06121606310
private theorem box27719_11_gram37_checked : box27719_11_gram37.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram37_run (by decide +kernel)

private def box27719_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram36_right.bind (run row27719Orientation.signs 25 0xa094a074a95370b240b2a472b742b04242b140b1a051b241b421b49042a7a386a274a263a16342b15361b061506121606310))).map Grid.toRows)
private def box27719_11_gram38_run0 : Option (Grid 12) := box27719_11_gram38_run0Rows.map Grid.ofRows
private theorem box27719_11_gram38_run0_eq : (box27719_11_gram36_right.bind (run row27719Orientation.signs 25 0xa094a074a95370b240b2a472b742b04242b140b1a051b241b421b49042a7a386a274a263a16342b15361b061506121606310)) = box27719_11_gram38_run0 := by decide +kernel

private theorem box27719_11_gram38_run : box27719_11_gram36_right.bind (run row27719Orientation.signs 25 0xa094a074a95370b240b2a472b742b04242b140b1a051b241b421b49042a7a386a274a263a16342b15361b061506121606310) = box27719_11_gram38_run0 :=
  box27719_11_gram38_run0_eq

def box27719_11_gram38 : Tree 12 := .close 25 0xa094a074a95370b240b2a472b742b04242b140b1a051b241b421b49042a7a386a274a263a16342b15361b061506121606310
private theorem box27719_11_gram38_checked : box27719_11_gram38.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box27719_11_gram38_run (by decide +kernel)

def box27719_11_gram36 : Tree 12 := .split 22 0x42a7a486a386a983a26384b164b1b49084b9b75286b1b261b061b4903210a386b16586b15261b06121606310 0 6 (173960149593592) box27719_11_gram37 box27719_11_gram38
private theorem box27719_11_gram36_checked : box27719_11_gram36.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram36_run box27719_11_gram36_left_eq box27719_11_gram36_right_eq box27719_11_gram37_checked box27719_11_gram38_checked

def box27719_11_gram32 : Tree 12 := .split 6 0x64b9965396a3a983a3866310 1 6 (96960465481573) box27719_11_gram33 box27719_11_gram36
private theorem box27719_11_gram32_checked : box27719_11_gram32.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box27719_11_gram32_run box27719_11_gram32_left_eq box27719_11_gram32_right_eq box27719_11_gram33_checked box27719_11_gram36_checked

private theorem box27719_11_gram39_run : box27719_11_gram31_right.bind (run row27719Orientation.signs 0 0x0) = box27719_11_gram31_right :=
  run_from_zero row27719Orientation.signs 0 box27719_11_gram31_right

private def box27719_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram31_right 0 0 1 6 (96960465481573) false).map Grid.toRows)
private def box27719_11_gram39_left : Option (Grid 12) := box27719_11_gram39_leftRows.map Grid.ofRows
private theorem box27719_11_gram39_left_eq : splitChild? row27719Orientation.signs box27719_11_gram31_right 0 0 1 6 (96960465481573) false = box27719_11_gram39_left := by decide +kernel

private def box27719_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram31_right 0 0 1 6 (96960465481573) true).map Grid.toRows)
private def box27719_11_gram39_right : Option (Grid 12) := box27719_11_gram39_rightRows.map Grid.ofRows
private theorem box27719_11_gram39_right_eq : splitChild? row27719Orientation.signs box27719_11_gram31_right 0 0 1 6 (96960465481573) true = box27719_11_gram39_right := by decide +kernel

private def box27719_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram39_left.bind (run row27719Orientation.signs 15 0x84b9b490b49386b143b1b321321021b0b261b06121b0b165b261b0612160))).map Grid.toRows)
private def box27719_11_gram40_run0 : Option (Grid 12) := box27719_11_gram40_run0Rows.map Grid.ofRows
private theorem box27719_11_gram40_run0_eq : (box27719_11_gram39_left.bind (run row27719Orientation.signs 15 0x84b9b490b49386b143b1b321321021b0b261b06121b0b165b261b0612160)) = box27719_11_gram40_run0 := by decide +kernel

private theorem box27719_11_gram40_run : box27719_11_gram39_left.bind (run row27719Orientation.signs 15 0x84b9b490b49386b143b1b321321021b0b261b06121b0b165b261b0612160) = box27719_11_gram40_run0 :=
  box27719_11_gram40_run0_eq

private def box27719_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram40_run0 0 0 0 6 (196800792545668) false).map Grid.toRows)
private def box27719_11_gram40_left : Option (Grid 12) := box27719_11_gram40_leftRows.map Grid.ofRows
private theorem box27719_11_gram40_left_eq : splitChild? row27719Orientation.signs box27719_11_gram40_run0 0 0 0 6 (196800792545668) false = box27719_11_gram40_left := by decide +kernel

private def box27719_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram40_run0 0 0 0 6 (196800792545668) true).map Grid.toRows)
private def box27719_11_gram40_right : Option (Grid 12) := box27719_11_gram40_rightRows.map Grid.ofRows
private theorem box27719_11_gram40_right_eq : splitChild? row27719Orientation.signs box27719_11_gram40_run0 0 0 0 6 (196800792545668) true = box27719_11_gram40_right := by decide +kernel

private def box27719_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram40_left.bind (run row27719Orientation.signs 29 0x42a7a486a26386b184b164b142b16481b42121b0321042a7a486a386a263816386b184b164b142b1b26121b0b490a38681633261b06164316310))).map Grid.toRows)
private def box27719_11_gram41_run0 : Option (Grid 12) := box27719_11_gram41_run0Rows.map Grid.ofRows
private theorem box27719_11_gram41_run0_eq : (box27719_11_gram40_left.bind (run row27719Orientation.signs 29 0x42a7a486a26386b184b164b142b16481b42121b0321042a7a486a386a263816386b184b164b142b1b26121b0b490a38681633261b06164316310)) = box27719_11_gram41_run0 := by decide +kernel

private theorem box27719_11_gram41_run : box27719_11_gram40_left.bind (run row27719Orientation.signs 29 0x42a7a486a26386b184b164b142b16481b42121b0321042a7a486a386a263816386b184b164b142b1b26121b0b490a38681633261b06164316310) = box27719_11_gram41_run0 :=
  box27719_11_gram41_run0_eq

def box27719_11_gram41 : Tree 12 := .close 29 0x42a7a486a26386b184b164b142b16481b42121b0321042a7a486a386a263816386b184b164b142b1b26121b0b490a38681633261b06164316310
private theorem box27719_11_gram41_checked : box27719_11_gram41.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram41_run (by decide +kernel)

private def box27719_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram40_right.bind (run row27719Orientation.signs 23 0xb24121b0b49042a7a486a26386b184b164b140b13261b061b4906310a386b165816386b1b0616431632161206310))).map Grid.toRows)
private def box27719_11_gram42_run0 : Option (Grid 12) := box27719_11_gram42_run0Rows.map Grid.ofRows
private theorem box27719_11_gram42_run0_eq : (box27719_11_gram40_right.bind (run row27719Orientation.signs 23 0xb24121b0b49042a7a486a26386b184b164b140b13261b061b4906310a386b165816386b1b0616431632161206310)) = box27719_11_gram42_run0 := by decide +kernel

private theorem box27719_11_gram42_run : box27719_11_gram40_right.bind (run row27719Orientation.signs 23 0xb24121b0b49042a7a486a26386b184b164b140b13261b061b4906310a386b165816386b1b0616431632161206310) = box27719_11_gram42_run0 :=
  box27719_11_gram42_run0_eq

def box27719_11_gram42 : Tree 12 := .close 23 0xb24121b0b49042a7a486a26386b184b164b140b13261b061b4906310a386b165816386b1b0616431632161206310
private theorem box27719_11_gram42_checked : box27719_11_gram42.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box27719_11_gram42_run (by decide +kernel)

def box27719_11_gram40 : Tree 12 := .split 15 0x84b9b490b49386b143b1b321321021b0b261b06121b0b165b261b0612160 0 6 (196800792545668) box27719_11_gram41 box27719_11_gram42
private theorem box27719_11_gram40_checked : box27719_11_gram40.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box27719_11_gram40_run box27719_11_gram40_left_eq box27719_11_gram40_right_eq box27719_11_gram41_checked box27719_11_gram42_checked

private def box27719_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram39_right.bind (run row27719Orientation.signs 7 0x84b9b490b41086b184b1b061b165))).map Grid.toRows)
private def box27719_11_gram43_run0 : Option (Grid 12) := box27719_11_gram43_run0Rows.map Grid.ofRows
private theorem box27719_11_gram43_run0_eq : (box27719_11_gram39_right.bind (run row27719Orientation.signs 7 0x84b9b490b41086b184b1b061b165)) = box27719_11_gram43_run0 := by decide +kernel

private theorem box27719_11_gram43_run : box27719_11_gram39_right.bind (run row27719Orientation.signs 7 0x84b9b490b41086b184b1b061b165) = box27719_11_gram43_run0 :=
  box27719_11_gram43_run0_eq

private def box27719_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram43_run0 0 0 0 6 (196800792545668) false).map Grid.toRows)
private def box27719_11_gram43_left : Option (Grid 12) := box27719_11_gram43_leftRows.map Grid.ofRows
private theorem box27719_11_gram43_left_eq : splitChild? row27719Orientation.signs box27719_11_gram43_run0 0 0 0 6 (196800792545668) false = box27719_11_gram43_left := by decide +kernel

private def box27719_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_11_gram43_run0 0 0 0 6 (196800792545668) true).map Grid.toRows)
private def box27719_11_gram43_right : Option (Grid 12) := box27719_11_gram43_rightRows.map Grid.ofRows
private theorem box27719_11_gram43_right_eq : splitChild? row27719Orientation.signs box27719_11_gram43_run0 0 0 0 6 (196800792545668) true = box27719_11_gram43_right := by decide +kernel

private def box27719_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram43_left.bind (run row27719Orientation.signs 15 0x42a7a486a26384b164b142b16481b4903210a3868163b261b06121606310))).map Grid.toRows)
private def box27719_11_gram44_run0 : Option (Grid 12) := box27719_11_gram44_run0Rows.map Grid.ofRows
private theorem box27719_11_gram44_run0_eq : (box27719_11_gram43_left.bind (run row27719Orientation.signs 15 0x42a7a486a26384b164b142b16481b4903210a3868163b261b06121606310)) = box27719_11_gram44_run0 := by decide +kernel

private theorem box27719_11_gram44_run : box27719_11_gram43_left.bind (run row27719Orientation.signs 15 0x42a7a486a26384b164b142b16481b4903210a3868163b261b06121606310) = box27719_11_gram44_run0 :=
  box27719_11_gram44_run0_eq

def box27719_11_gram44 : Tree 12 := .close 15 0x42a7a486a26384b164b142b16481b4903210a3868163b261b06121606310
private theorem box27719_11_gram44_checked : box27719_11_gram44.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box27719_11_gram44_run (by decide +kernel)

private def box27719_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_11_gram43_right.bind (run row27719Orientation.signs 22 0xb24121b0b490b240b42042a7a486a26386b184b164b140b16481b261b4903210a38681633261b06121606310))).map Grid.toRows)
private def box27719_11_gram45_run0 : Option (Grid 12) := box27719_11_gram45_run0Rows.map Grid.ofRows
private theorem box27719_11_gram45_run0_eq : (box27719_11_gram43_right.bind (run row27719Orientation.signs 22 0xb24121b0b490b240b42042a7a486a26386b184b164b140b16481b261b4903210a38681633261b06121606310)) = box27719_11_gram45_run0 := by decide +kernel

private theorem box27719_11_gram45_run : box27719_11_gram43_right.bind (run row27719Orientation.signs 22 0xb24121b0b490b240b42042a7a486a26386b184b164b140b16481b261b4903210a38681633261b06121606310) = box27719_11_gram45_run0 :=
  box27719_11_gram45_run0_eq

def box27719_11_gram45 : Tree 12 := .close 22 0xb24121b0b490b240b42042a7a486a26386b184b164b140b16481b261b4903210a38681633261b06121606310
private theorem box27719_11_gram45_checked : box27719_11_gram45.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box27719_11_gram45_run (by decide +kernel)

def box27719_11_gram43 : Tree 12 := .split 7 0x84b9b490b41086b184b1b061b165 0 6 (196800792545668) box27719_11_gram44 box27719_11_gram45
private theorem box27719_11_gram43_checked : box27719_11_gram43.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram43_run box27719_11_gram43_left_eq box27719_11_gram43_right_eq box27719_11_gram44_checked box27719_11_gram45_checked

def box27719_11_gram39 : Tree 12 := .split 0 0x0 1 6 (96960465481573) box27719_11_gram40 box27719_11_gram43
private theorem box27719_11_gram39_checked : box27719_11_gram39.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram39_run box27719_11_gram39_left_eq box27719_11_gram39_right_eq box27719_11_gram40_checked box27719_11_gram43_checked

def box27719_11_gram31 : Tree 12 := .split 4 0xb165b06550616451 0 6 (185380471069630) box27719_11_gram32 box27719_11_gram39
private theorem box27719_11_gram31_checked : box27719_11_gram31.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram31_run box27719_11_gram31_left_eq box27719_11_gram31_right_eq box27719_11_gram32_checked box27719_11_gram39_checked

def box27719_11_gram23 : Tree 12 := .split 1 0x6120 1 6 (74998329490913) box27719_11_gram24 box27719_11_gram31
theorem box27719_11_gram23_checked : box27719_11_gram23.checkToFrom row27719Orientation.signs (fun _ => false) box27719_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box27719_11_gram23_run box27719_11_gram23_left_eq box27719_11_gram23_right_eq box27719_11_gram24_checked box27719_11_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

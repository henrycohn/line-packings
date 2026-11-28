module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_23_gram29_run : box30328_23_gram28_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram28_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram28_left

private def box30328_23_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram28_left 0 0 5 7 (-187456383755066) false).map Grid.toRows)
private def box30328_23_gram29_left : Option (Grid 12) := box30328_23_gram29_leftRows.map Grid.ofRows
private theorem box30328_23_gram29_left_eq : splitChild? row30328Orientation.signs box30328_23_gram28_left 0 0 5 7 (-187456383755066) false = box30328_23_gram29_left := by decide +kernel

private def box30328_23_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram28_left 0 0 5 7 (-187456383755066) true).map Grid.toRows)
private def box30328_23_gram29_right : Option (Grid 12) := box30328_23_gram29_rightRows.map Grid.ofRows
private theorem box30328_23_gram29_right_eq : splitChild? row30328Orientation.signs box30328_23_gram28_left 0 0 5 7 (-187456383755066) true = box30328_23_gram29_right := by decide +kernel

private def box30328_23_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram29_left.bind (run row30328Orientation.signs 16 0xa120b3a7a072a370721071a5a120a072721071a5a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram30_run0 : Option (Grid 12) := box30328_23_gram30_run0Rows.map Grid.ofRows
private theorem box30328_23_gram30_run0_eq : (box30328_23_gram29_left.bind (run row30328Orientation.signs 16 0xa120b3a7a072a370721071a5a120a072721071a5a051712072b5a1b5b2a5ba75)) = box30328_23_gram30_run0 := by decide +kernel

private theorem box30328_23_gram30_run : box30328_23_gram29_left.bind (run row30328Orientation.signs 16 0xa120b3a7a072a370721071a5a120a072721071a5a051712072b5a1b5b2a5ba75) = box30328_23_gram30_run0 :=
  box30328_23_gram30_run0_eq

private def box30328_23_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram30_run0 0 0 0 5 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram30_left : Option (Grid 12) := box30328_23_gram30_leftRows.map Grid.ofRows
private theorem box30328_23_gram30_left_eq : splitChild? row30328Orientation.signs box30328_23_gram30_run0 0 0 0 5 (105745263104631) false = box30328_23_gram30_left := by decide +kernel

private def box30328_23_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram30_run0 0 0 0 5 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram30_right : Option (Grid 12) := box30328_23_gram30_rightRows.map Grid.ofRows
private theorem box30328_23_gram30_right_eq : splitChild? row30328Orientation.signs box30328_23_gram30_run0 0 0 0 5 (105745263104631) true = box30328_23_gram30_right := by decide +kernel

private def box30328_23_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram30_left.bind (run row30328Orientation.signs 32 0x8276873282767483867287328276873282b6865380538052653263b8865382536372321063b882b68653637253203120321086ba43b8a853a37265b0b370b250b3105310721031505320321053b731b7a8b5b3a0a372a0726072b071327071203120721072b571a5b073b052b271a051b3a0a3703270a12071207210b073b0524251a0512150))).map Grid.toRows)
private def box30328_23_gram31_run0 : Option (Grid 12) := box30328_23_gram31_run0Rows.map Grid.ofRows
private theorem box30328_23_gram31_run0_eq : (box30328_23_gram30_left.bind (run row30328Orientation.signs 32 0x8276873282767483867287328276873282b6865380538052653263b8865382536372321063b882b68653637253203120321086ba43b8a853a37265b0b370b250b3105310721031505320321053b731b7a8b5b3a0a372a0726072b071327071203120721072b571a5b073b052b271a051b3a0a3703270a12071207210b073b0524251a0512150)) = box30328_23_gram31_run0 := by decide +kernel

private def box30328_23_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram31_run0.bind (run row30328Orientation.signs 32 0x8276873282767483867287328276873282b6865380538052653263b8865382536372321063b882b68653637253203120321086ba43b8a853a37265b0b370b250b31053107210))).map Grid.toRows)
private def box30328_23_gram31_run32 : Option (Grid 12) := box30328_23_gram31_run32Rows.map Grid.ofRows
private theorem box30328_23_gram31_run32_eq : (box30328_23_gram31_run0.bind (run row30328Orientation.signs 32 0x8276873282767483867287328276873282b6865380538052653263b8865382536372321063b882b68653637253203120321086ba43b8a853a37265b0b370b250b31053107210)) = box30328_23_gram31_run32 := by decide +kernel

private def box30328_23_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram31_run32.bind (run row30328Orientation.signs 3 0x827687328276))).map Grid.toRows)
private def box30328_23_gram31_run64 : Option (Grid 12) := box30328_23_gram31_run64Rows.map Grid.ofRows
private theorem box30328_23_gram31_run64_eq : (box30328_23_gram31_run32.bind (run row30328Orientation.signs 3 0x827687328276)) = box30328_23_gram31_run64 := by decide +kernel

private theorem box30328_23_gram31_run : box30328_23_gram30_left.bind (run row30328Orientation.signs 67 0x8276873282767483867287328276873282b6865380538052653263b8865382536372321063b882b68653637253203120321086ba43b8a853a37265b0b370b250b3105310721031505320321053b731b7a8b5b3a0a372a0726072b071327071203120721072b571a5b073b052b271a051b3a0a3703270a12071207210b073b0524251a0512150) = box30328_23_gram31_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x8276873282767483867287328276873282b6865380538052653263b8865382536372321063b882b68653637253203120321086ba43b8a853a37265b0b370b250b3105310721031505320321053b731b7a8b5b3a0a372a0726072b071327071203120721072b571a5b073b052b271a051b3a0a3703270a12071207210b073b0524251a0512150 box30328_23_gram31_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x8276873282767483867287328276873282b6865380538052653263b8865382536372321063b882b68653637253203120321086ba43b8a853a37265b0b370b250b31053107210 box30328_23_gram31_run32_eq (box30328_23_gram31_run64_eq))

private def box30328_23_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram31_run64 0 0 0 7 (82972851789725) false).map Grid.toRows)
private def box30328_23_gram31_left : Option (Grid 12) := box30328_23_gram31_leftRows.map Grid.ofRows
private theorem box30328_23_gram31_left_eq : splitChild? row30328Orientation.signs box30328_23_gram31_run64 0 0 0 7 (82972851789725) false = box30328_23_gram31_left := by decide +kernel

private def box30328_23_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram31_run64 0 0 0 7 (82972851789725) true).map Grid.toRows)
private def box30328_23_gram31_right : Option (Grid 12) := box30328_23_gram31_rightRows.map Grid.ofRows
private theorem box30328_23_gram31_right_eq : splitChild? row30328Orientation.signs box30328_23_gram31_run64 0 0 0 7 (82972851789725) true = box30328_23_gram31_right := by decide +kernel

private def box30328_23_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram31_left.bind (run row30328Orientation.signs 4 0x5071715071207210))).map Grid.toRows)
private def box30328_23_gram32_run0 : Option (Grid 12) := box30328_23_gram32_run0Rows.map Grid.ofRows
private theorem box30328_23_gram32_run0_eq : (box30328_23_gram31_left.bind (run row30328Orientation.signs 4 0x5071715071207210)) = box30328_23_gram32_run0 := by decide +kernel

private theorem box30328_23_gram32_run : box30328_23_gram31_left.bind (run row30328Orientation.signs 4 0x5071715071207210) = box30328_23_gram32_run0 :=
  box30328_23_gram32_run0_eq

def box30328_23_gram32 : Tree 12 := .close 4 0x5071715071207210
private theorem box30328_23_gram32_checked : box30328_23_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram31_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram32_run (by decide +kernel)

private def box30328_23_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram31_right.bind (run row30328Orientation.signs 32 0x634164a963b8865343a24382a37263726172a6326532a4324271423174807130532031207210321063b8658782767483a25343828672a37280528732427142314031317071307210))).map Grid.toRows)
private def box30328_23_gram33_run0 : Option (Grid 12) := box30328_23_gram33_run0Rows.map Grid.ofRows
private theorem box30328_23_gram33_run0_eq : (box30328_23_gram31_right.bind (run row30328Orientation.signs 32 0x634164a963b8865343a24382a37263726172a6326532a4324271423174807130532031207210321063b8658782767483a25343828672a37280528732427142314031317071307210)) = box30328_23_gram33_run0 := by decide +kernel

private def box30328_23_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram33_run0.bind (run row30328Orientation.signs 4 0x634164a963b88653))).map Grid.toRows)
private def box30328_23_gram33_run32 : Option (Grid 12) := box30328_23_gram33_run32Rows.map Grid.ofRows
private theorem box30328_23_gram33_run32_eq : (box30328_23_gram33_run0.bind (run row30328Orientation.signs 4 0x634164a963b88653)) = box30328_23_gram33_run32 := by decide +kernel

private theorem box30328_23_gram33_run : box30328_23_gram31_right.bind (run row30328Orientation.signs 36 0x634164a963b8865343a24382a37263726172a6326532a4324271423174807130532031207210321063b8658782767483a25343828672a37280528732427142314031317071307210) = box30328_23_gram33_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x634164a963b8865343a24382a37263726172a6326532a4324271423174807130532031207210321063b8658782767483a25343828672a37280528732427142314031317071307210 box30328_23_gram33_run0_eq (box30328_23_gram33_run32_eq)

def box30328_23_gram33 : Tree 12 := .close 36 0x634164a963b8865343a24382a37263726172a6326532a4324271423174807130532031207210321063b8658782767483a25343828672a37280528732427142314031317071307210
private theorem box30328_23_gram33_checked : box30328_23_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram31_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram33_run (by decide +kernel)

def box30328_23_gram31 : Tree 12 := .split 67 0x8276873282767483867287328276873282b6865380538052653263b8865382536372321063b882b68653637253203120321086ba43b8a853a37265b0b370b250b3105310721031505320321053b731b7a8b5b3a0a372a0726072b071327071203120721072b571a5b073b052b271a051b3a0a3703270a12071207210b073b0524251a0512150 0 7 (82972851789725) box30328_23_gram32 box30328_23_gram33
private theorem box30328_23_gram31_checked : box30328_23_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram30_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram31_run box30328_23_gram31_left_eq box30328_23_gram31_right_eq box30328_23_gram32_checked box30328_23_gram33_checked

private def box30328_23_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram30_right.bind (run row30328Orientation.signs 31 0x43b8b3a0a372321031b7b3a0a372a07274b1b07132707120721072b571a5b073b052b271a051b3a0a370a12031207210b0a5b052b2714251a05132702150))).map Grid.toRows)
private def box30328_23_gram34_run0 : Option (Grid 12) := box30328_23_gram34_run0Rows.map Grid.ofRows
private theorem box30328_23_gram34_run0_eq : (box30328_23_gram30_right.bind (run row30328Orientation.signs 31 0x43b8b3a0a372321031b7b3a0a372a07274b1b07132707120721072b571a5b073b052b271a051b3a0a370a12031207210b0a5b052b2714251a05132702150)) = box30328_23_gram34_run0 := by decide +kernel

private theorem box30328_23_gram34_run : box30328_23_gram30_right.bind (run row30328Orientation.signs 31 0x43b8b3a0a372321031b7b3a0a372a07274b1b07132707120721072b571a5b073b052b271a051b3a0a370a12031207210b0a5b052b2714251a05132702150) = box30328_23_gram34_run0 :=
  box30328_23_gram34_run0_eq

private def box30328_23_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram34_run0 0 0 0 7 (82972851789725) false).map Grid.toRows)
private def box30328_23_gram34_left : Option (Grid 12) := box30328_23_gram34_leftRows.map Grid.ofRows
private theorem box30328_23_gram34_left_eq : splitChild? row30328Orientation.signs box30328_23_gram34_run0 0 0 0 7 (82972851789725) false = box30328_23_gram34_left := by decide +kernel

private def box30328_23_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram34_run0 0 0 0 7 (82972851789725) true).map Grid.toRows)
private def box30328_23_gram34_right : Option (Grid 12) := box30328_23_gram34_rightRows.map Grid.ofRows
private theorem box30328_23_gram34_right_eq : splitChild? row30328Orientation.signs box30328_23_gram34_run0 0 0 0 7 (82972851789725) true = box30328_23_gram34_right := by decide +kernel

private def box30328_23_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram34_left.bind (run row30328Orientation.signs 32 0xa432427174614361746064a963b874838653a372617287326532a432427164314231403176b0741063b843b882b687b38653a253a372637260524031a6b065b0ba705320b410321043b853b76172a0726072b0714031b370317071207210))).map Grid.toRows)
private def box30328_23_gram35_run0 : Option (Grid 12) := box30328_23_gram35_run0Rows.map Grid.ofRows
private theorem box30328_23_gram35_run0_eq : (box30328_23_gram34_left.bind (run row30328Orientation.signs 32 0xa432427174614361746064a963b874838653a372617287326532a432427164314231403176b0741063b843b882b687b38653a253a372637260524031a6b065b0ba705320b410321043b853b76172a0726072b0714031b370317071207210)) = box30328_23_gram35_run0 := by decide +kernel

private def box30328_23_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram35_run0.bind (run row30328Orientation.signs 15 0xa432427174614361746064a963b874838653a372617287326532a4324271))).map Grid.toRows)
private def box30328_23_gram35_run32 : Option (Grid 12) := box30328_23_gram35_run32Rows.map Grid.ofRows
private theorem box30328_23_gram35_run32_eq : (box30328_23_gram35_run0.bind (run row30328Orientation.signs 15 0xa432427174614361746064a963b874838653a372617287326532a4324271)) = box30328_23_gram35_run32 := by decide +kernel

private theorem box30328_23_gram35_run : box30328_23_gram34_left.bind (run row30328Orientation.signs 47 0xa432427174614361746064a963b874838653a372617287326532a432427164314231403176b0741063b843b882b687b38653a253a372637260524031a6b065b0ba705320b410321043b853b76172a0726072b0714031b370317071207210) = box30328_23_gram35_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0xa432427174614361746064a963b874838653a372617287326532a432427164314231403176b0741063b843b882b687b38653a253a372637260524031a6b065b0ba705320b410321043b853b76172a0726072b0714031b370317071207210 box30328_23_gram35_run0_eq (box30328_23_gram35_run32_eq)

def box30328_23_gram35 : Tree 12 := .close 47 0xa432427174614361746064a963b874838653a372617287326532a432427164314231403176b0741063b843b882b687b38653a253a372637260524031a6b065b0ba705320b410321043b853b76172a0726072b0714031b370317071207210
private theorem box30328_23_gram35_checked : box30328_23_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram34_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram35_run (by decide +kernel)

private def box30328_23_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram34_right.bind (run row30328Orientation.signs 2 0x43b8b370))).map Grid.toRows)
private def box30328_23_gram36_run0 : Option (Grid 12) := box30328_23_gram36_run0Rows.map Grid.ofRows
private theorem box30328_23_gram36_run0_eq : (box30328_23_gram34_right.bind (run row30328Orientation.signs 2 0x43b8b370)) = box30328_23_gram36_run0 := by decide +kernel

private theorem box30328_23_gram36_run : box30328_23_gram34_right.bind (run row30328Orientation.signs 2 0x43b8b370) = box30328_23_gram36_run0 :=
  box30328_23_gram36_run0_eq

private def box30328_23_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram36_run0 0 0 5 7 (-197838748888387) false).map Grid.toRows)
private def box30328_23_gram36_left : Option (Grid 12) := box30328_23_gram36_leftRows.map Grid.ofRows
private theorem box30328_23_gram36_left_eq : splitChild? row30328Orientation.signs box30328_23_gram36_run0 0 0 5 7 (-197838748888387) false = box30328_23_gram36_left := by decide +kernel

private def box30328_23_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram36_run0 0 0 5 7 (-197838748888387) true).map Grid.toRows)
private def box30328_23_gram36_right : Option (Grid 12) := box30328_23_gram36_rightRows.map Grid.ofRows
private theorem box30328_23_gram36_right_eq : splitChild? row30328Orientation.signs box30328_23_gram36_run0 0 0 5 7 (-197838748888387) true = box30328_23_gram36_right := by decide +kernel

private def box30328_23_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram36_left.bind (run row30328Orientation.signs 32 0xa432427174614361746064a963b8748372638653a253a4825382438263726172a832a632763285326532a43242714231403163b8658782767483a2538672a372873282b68653a253a37286baa853a2538253a372637265b082305320321080738753607274b1b07131707120721053b731b7a8b572b571a5ba75))).map Grid.toRows)
private def box30328_23_gram37_run0 : Option (Grid 12) := box30328_23_gram37_run0Rows.map Grid.ofRows
private theorem box30328_23_gram37_run0_eq : (box30328_23_gram36_left.bind (run row30328Orientation.signs 32 0xa432427174614361746064a963b8748372638653a253a4825382438263726172a832a632763285326532a43242714231403163b8658782767483a2538672a372873282b68653a253a37286baa853a2538253a372637265b082305320321080738753607274b1b07131707120721053b731b7a8b572b571a5ba75)) = box30328_23_gram37_run0 := by decide +kernel

private def box30328_23_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram37_run0.bind (run row30328Orientation.signs 29 0xa432427174614361746064a963b8748372638653a253a4825382438263726172a832a632763285326532a43242714231403163b8658782767483))).map Grid.toRows)
private def box30328_23_gram37_run32 : Option (Grid 12) := box30328_23_gram37_run32Rows.map Grid.ofRows
private theorem box30328_23_gram37_run32_eq : (box30328_23_gram37_run0.bind (run row30328Orientation.signs 29 0xa432427174614361746064a963b8748372638653a253a4825382438263726172a832a632763285326532a43242714231403163b8658782767483)) = box30328_23_gram37_run32 := by decide +kernel

private theorem box30328_23_gram37_run : box30328_23_gram36_left.bind (run row30328Orientation.signs 61 0xa432427174614361746064a963b8748372638653a253a4825382438263726172a832a632763285326532a43242714231403163b8658782767483a2538672a372873282b68653a253a37286baa853a2538253a372637265b082305320321080738753607274b1b07131707120721053b731b7a8b572b571a5ba75) = box30328_23_gram37_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0xa432427174614361746064a963b8748372638653a253a4825382438263726172a832a632763285326532a43242714231403163b8658782767483a2538672a372873282b68653a253a37286baa853a2538253a372637265b082305320321080738753607274b1b07131707120721053b731b7a8b572b571a5ba75 box30328_23_gram37_run0_eq (box30328_23_gram37_run32_eq)

def box30328_23_gram37 : Tree 12 := .close 61 0xa432427174614361746064a963b8748372638653a253a4825382438263726172a832a632763285326532a43242714231403163b8658782767483a2538672a372873282b68653a253a37286baa853a2538253a372637265b082305320321080738753607274b1b07131707120721053b731b7a8b572b571a5ba75
private theorem box30328_23_gram37_checked : box30328_23_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram36_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram37_run (by decide +kernel)

private def box30328_23_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram36_right.bind (run row30328Orientation.signs 32 0x64b1b471b461746164317460712064a963b843b876b572b5b2656583865343a2a3726372a4324271a6b065b0b410741053103210a2b5b1a5b275a175a3726172a0726072b07142314031317071207210321053b731b772b571a5ba75))).map Grid.toRows)
private def box30328_23_gram38_run0 : Option (Grid 12) := box30328_23_gram38_run0Rows.map Grid.ofRows
private theorem box30328_23_gram38_run0_eq : (box30328_23_gram36_right.bind (run row30328Orientation.signs 32 0x64b1b471b461746164317460712064a963b843b876b572b5b2656583865343a2a3726372a4324271a6b065b0b410741053103210a2b5b1a5b275a175a3726172a0726072b07142314031317071207210321053b731b772b571a5ba75)) = box30328_23_gram38_run0 := by decide +kernel

private def box30328_23_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram38_run0.bind (run row30328Orientation.signs 14 0x64b1b471b461746164317460712064a963b843b876b572b5b2656583))).map Grid.toRows)
private def box30328_23_gram38_run32 : Option (Grid 12) := box30328_23_gram38_run32Rows.map Grid.ofRows
private theorem box30328_23_gram38_run32_eq : (box30328_23_gram38_run0.bind (run row30328Orientation.signs 14 0x64b1b471b461746164317460712064a963b843b876b572b5b2656583)) = box30328_23_gram38_run32 := by decide +kernel

private theorem box30328_23_gram38_run : box30328_23_gram36_right.bind (run row30328Orientation.signs 46 0x64b1b471b461746164317460712064a963b843b876b572b5b2656583865343a2a3726372a4324271a6b065b0b410741053103210a2b5b1a5b275a175a3726172a0726072b07142314031317071207210321053b731b772b571a5ba75) = box30328_23_gram38_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x64b1b471b461746164317460712064a963b843b876b572b5b2656583865343a2a3726372a4324271a6b065b0b410741053103210a2b5b1a5b275a175a3726172a0726072b07142314031317071207210321053b731b772b571a5ba75 box30328_23_gram38_run0_eq (box30328_23_gram38_run32_eq)

def box30328_23_gram38 : Tree 12 := .close 46 0x64b1b471b461746164317460712064a963b843b876b572b5b2656583865343a2a3726372a4324271a6b065b0b410741053103210a2b5b1a5b275a175a3726172a0726072b07142314031317071207210321053b731b772b571a5ba75
private theorem box30328_23_gram38_checked : box30328_23_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram36_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram38_run (by decide +kernel)

def box30328_23_gram36 : Tree 12 := .split 2 0x43b8b370 5 7 (-197838748888387) box30328_23_gram37 box30328_23_gram38
private theorem box30328_23_gram36_checked : box30328_23_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram34_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram36_run box30328_23_gram36_left_eq box30328_23_gram36_right_eq box30328_23_gram37_checked box30328_23_gram38_checked

def box30328_23_gram34 : Tree 12 := .split 31 0x43b8b3a0a372321031b7b3a0a372a07274b1b07132707120721072b571a5b073b052b271a051b3a0a370a12031207210b0a5b052b2714251a05132702150 0 7 (82972851789725) box30328_23_gram35 box30328_23_gram36
private theorem box30328_23_gram34_checked : box30328_23_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram30_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram34_run box30328_23_gram34_left_eq box30328_23_gram34_right_eq box30328_23_gram35_checked box30328_23_gram36_checked

def box30328_23_gram30 : Tree 12 := .split 16 0xa120b3a7a072a370721071a5a120a072721071a5a051712072b5a1b5b2a5ba75 0 5 (105745263104631) box30328_23_gram31 box30328_23_gram34
private theorem box30328_23_gram30_checked : box30328_23_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram29_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram30_run box30328_23_gram30_left_eq box30328_23_gram30_right_eq box30328_23_gram31_checked box30328_23_gram34_checked

private def box30328_23_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram29_right.bind (run row30328Orientation.signs 18 0xa075a0725071712072b571a5b271a0517210a1b771a5a1727120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_23_gram39_run0 : Option (Grid 12) := box30328_23_gram39_run0Rows.map Grid.ofRows
private theorem box30328_23_gram39_run0_eq : (box30328_23_gram29_right.bind (run row30328Orientation.signs 18 0xa075a0725071712072b571a5b271a0517210a1b771a5a1727120721072b5b2a571a5ba75)) = box30328_23_gram39_run0 := by decide +kernel

private theorem box30328_23_gram39_run : box30328_23_gram29_right.bind (run row30328Orientation.signs 18 0xa075a0725071712072b571a5b271a0517210a1b771a5a1727120721072b5b2a571a5ba75) = box30328_23_gram39_run0 :=
  box30328_23_gram39_run0_eq

def box30328_23_gram39 : Tree 12 := .close 18 0xa075a0725071712072b571a5b271a0517210a1b771a5a1727120721072b5b2a571a5ba75
private theorem box30328_23_gram39_checked : box30328_23_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram29_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram39_run (by decide +kernel)

def box30328_23_gram29 : Tree 12 := .split 0 0x0 5 7 (-187456383755066) box30328_23_gram30 box30328_23_gram39
theorem box30328_23_gram29_checked : box30328_23_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram28_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram29_run box30328_23_gram29_left_eq box30328_23_gram29_right_eq box30328_23_gram30_checked box30328_23_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

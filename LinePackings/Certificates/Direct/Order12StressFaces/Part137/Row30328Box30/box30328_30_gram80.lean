module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram66_right.bind (run row30328Orientation.signs 5 0x3120b0a54251a0512150))).map Grid.toRows)
private def box30328_30_gram80_run0 : Option (Grid 12) := box30328_30_gram80_run0Rows.map Grid.ofRows
private theorem box30328_30_gram80_run0_eq : (box30328_30_gram66_right.bind (run row30328Orientation.signs 5 0x3120b0a54251a0512150)) = box30328_30_gram80_run0 := by decide +kernel

private theorem box30328_30_gram80_run : box30328_30_gram66_right.bind (run row30328Orientation.signs 5 0x3120b0a54251a0512150) = box30328_30_gram80_run0 :=
  box30328_30_gram80_run0_eq

private def box30328_30_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram80_run0 0 0 0 7 (86013174373092) false).map Grid.toRows)
private def box30328_30_gram80_left : Option (Grid 12) := box30328_30_gram80_leftRows.map Grid.ofRows
private theorem box30328_30_gram80_left_eq : splitChild? row30328Orientation.signs box30328_30_gram80_run0 0 0 0 7 (86013174373092) false = box30328_30_gram80_left := by decide +kernel

private def box30328_30_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram80_run0 0 0 0 7 (86013174373092) true).map Grid.toRows)
private def box30328_30_gram80_right : Option (Grid 12) := box30328_30_gram80_rightRows.map Grid.ofRows
private theorem box30328_30_gram80_right_eq : splitChild? row30328Orientation.signs box30328_30_gram80_run0 0 0 0 7 (86013174373092) true = box30328_30_gram80_right := by decide +kernel

private def box30328_30_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram80_left.bind (run row30328Orientation.signs 15 0xb3a0ba70a370a072b071a0517120721072b571a5a172b052b27171207210))).map Grid.toRows)
private def box30328_30_gram81_run0 : Option (Grid 12) := box30328_30_gram81_run0Rows.map Grid.ofRows
private theorem box30328_30_gram81_run0_eq : (box30328_30_gram80_left.bind (run row30328Orientation.signs 15 0xb3a0ba70a370a072b071a0517120721072b571a5a172b052b27171207210)) = box30328_30_gram81_run0 := by decide +kernel

private theorem box30328_30_gram81_run : box30328_30_gram80_left.bind (run row30328Orientation.signs 15 0xb3a0ba70a370a072b071a0517120721072b571a5a172b052b27171207210) = box30328_30_gram81_run0 :=
  box30328_30_gram81_run0_eq

private def box30328_30_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram81_run0 0 0 5 7 (-199598293162056) false).map Grid.toRows)
private def box30328_30_gram81_left : Option (Grid 12) := box30328_30_gram81_leftRows.map Grid.ofRows
private theorem box30328_30_gram81_left_eq : splitChild? row30328Orientation.signs box30328_30_gram81_run0 0 0 5 7 (-199598293162056) false = box30328_30_gram81_left := by decide +kernel

private def box30328_30_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram81_run0 0 0 5 7 (-199598293162056) true).map Grid.toRows)
private def box30328_30_gram81_right : Option (Grid 12) := box30328_30_gram81_rightRows.map Grid.ofRows
private theorem box30328_30_gram81_right_eq : splitChild? row30328Orientation.signs box30328_30_gram81_run0 0 0 5 7 (-199598293162056) true = box30328_30_gram81_right := by decide +kernel

private def box30328_30_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram81_left.bind (run row30328Orientation.signs 32 0x82b67483867243b882b68672873282b6865382536532b41063b882b68653403186ba43b853b7a853a372637265b0b370b25053203210a072607274b1b07131707120721031b7a8b572b571a5ba75))).map Grid.toRows)
private def box30328_30_gram82_run0 : Option (Grid 12) := box30328_30_gram82_run0Rows.map Grid.ofRows
private theorem box30328_30_gram82_run0_eq : (box30328_30_gram81_left.bind (run row30328Orientation.signs 32 0x82b67483867243b882b68672873282b6865382536532b41063b882b68653403186ba43b853b7a853a372637265b0b370b25053203210a072607274b1b07131707120721031b7a8b572b571a5ba75)) = box30328_30_gram82_run0 := by decide +kernel

private def box30328_30_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram82_run0.bind (run row30328Orientation.signs 7 0x82b67483867243b882b686728732))).map Grid.toRows)
private def box30328_30_gram82_run32 : Option (Grid 12) := box30328_30_gram82_run32Rows.map Grid.ofRows
private theorem box30328_30_gram82_run32_eq : (box30328_30_gram82_run0.bind (run row30328Orientation.signs 7 0x82b67483867243b882b686728732)) = box30328_30_gram82_run32 := by decide +kernel

private theorem box30328_30_gram82_run : box30328_30_gram81_left.bind (run row30328Orientation.signs 39 0x82b67483867243b882b68672873282b6865382536532b41063b882b68653403186ba43b853b7a853a372637265b0b370b25053203210a072607274b1b07131707120721031b7a8b572b571a5ba75) = box30328_30_gram82_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x82b67483867243b882b68672873282b6865382536532b41063b882b68653403186ba43b853b7a853a372637265b0b370b25053203210a072607274b1b07131707120721031b7a8b572b571a5ba75 box30328_30_gram82_run0_eq (box30328_30_gram82_run32_eq)

private def box30328_30_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram82_run32 0 0 0 5 (114081575582837) false).map Grid.toRows)
private def box30328_30_gram82_left : Option (Grid 12) := box30328_30_gram82_leftRows.map Grid.ofRows
private theorem box30328_30_gram82_left_eq : splitChild? row30328Orientation.signs box30328_30_gram82_run32 0 0 0 5 (114081575582837) false = box30328_30_gram82_left := by decide +kernel

private def box30328_30_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram82_run32 0 0 0 5 (114081575582837) true).map Grid.toRows)
private def box30328_30_gram82_right : Option (Grid 12) := box30328_30_gram82_rightRows.map Grid.ofRows
private theorem box30328_30_gram82_right_eq : splitChild? row30328Orientation.signs box30328_30_gram82_run32 0 0 0 5 (114081575582837) true = box30328_30_gram82_right := by decide +kernel

private def box30328_30_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram82_left.bind (run row30328Orientation.signs 25 0x74a24271746164a9a43274324271a6b032107483a2534382a3726172a07260728732b0714231532071203120721032102150))).map Grid.toRows)
private def box30328_30_gram83_run0 : Option (Grid 12) := box30328_30_gram83_run0Rows.map Grid.ofRows
private theorem box30328_30_gram83_run0_eq : (box30328_30_gram82_left.bind (run row30328Orientation.signs 25 0x74a24271746164a9a43274324271a6b032107483a2534382a3726172a07260728732b0714231532071203120721032102150)) = box30328_30_gram83_run0 := by decide +kernel

private theorem box30328_30_gram83_run : box30328_30_gram82_left.bind (run row30328Orientation.signs 25 0x74a24271746164a9a43274324271a6b032107483a2534382a3726172a07260728732b0714231532071203120721032102150) = box30328_30_gram83_run0 :=
  box30328_30_gram83_run0_eq

def box30328_30_gram83 : Tree 12 := .close 25 0x74a24271746164a9a43274324271a6b032107483a2534382a3726172a07260728732b0714231532071203120721032102150
private theorem box30328_30_gram83_checked : box30328_30_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram82_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram83_run (by decide +kernel)

private def box30328_30_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram82_right.bind (run row30328Orientation.signs 32 0x764164a974a2a43242714361643164a963b8748243828672637261728732a432743242714231a6b0712031207210321074834382b05287324271a05142312150))).map Grid.toRows)
private def box30328_30_gram84_run0 : Option (Grid 12) := box30328_30_gram84_run0Rows.map Grid.ofRows
private theorem box30328_30_gram84_run0_eq : (box30328_30_gram82_right.bind (run row30328Orientation.signs 32 0x764164a974a2a43242714361643164a963b8748243828672637261728732a432743242714231a6b0712031207210321074834382b05287324271a05142312150)) = box30328_30_gram84_run0 := by decide +kernel

private theorem box30328_30_gram84_run : box30328_30_gram82_right.bind (run row30328Orientation.signs 32 0x764164a974a2a43242714361643164a963b8748243828672637261728732a432743242714231a6b0712031207210321074834382b05287324271a05142312150) = box30328_30_gram84_run0 :=
  box30328_30_gram84_run0_eq

def box30328_30_gram84 : Tree 12 := .close 32 0x764164a974a2a43242714361643164a963b8748243828672637261728732a432743242714231a6b0712031207210321074834382b05287324271a05142312150
private theorem box30328_30_gram84_checked : box30328_30_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram82_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram84_run (by decide +kernel)

def box30328_30_gram82 : Tree 12 := .split 39 0x82b67483867243b882b68672873282b6865382536532b41063b882b68653403186ba43b853b7a853a372637265b0b370b25053203210a072607274b1b07131707120721031b7a8b572b571a5ba75 0 5 (114081575582837) box30328_30_gram83 box30328_30_gram84
private theorem box30328_30_gram82_checked : box30328_30_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram81_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram82_run box30328_30_gram82_left_eq box30328_30_gram82_right_eq box30328_30_gram83_checked box30328_30_gram84_checked

private def box30328_30_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram81_right.bind (run row30328Orientation.signs 7 0x50a7a0b570b5b0a5ba75b075a075))).map Grid.toRows)
private def box30328_30_gram85_run0 : Option (Grid 12) := box30328_30_gram85_run0Rows.map Grid.ofRows
private theorem box30328_30_gram85_run0_eq : (box30328_30_gram81_right.bind (run row30328Orientation.signs 7 0x50a7a0b570b5b0a5ba75b075a075)) = box30328_30_gram85_run0 := by decide +kernel

private theorem box30328_30_gram85_run : box30328_30_gram81_right.bind (run row30328Orientation.signs 7 0x50a7a0b570b5b0a5ba75b075a075) = box30328_30_gram85_run0 :=
  box30328_30_gram85_run0_eq

def box30328_30_gram85 : Tree 12 := .close 7 0x50a7a0b570b5b0a5ba75b075a075
private theorem box30328_30_gram85_checked : box30328_30_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram81_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram85_run (by decide +kernel)

def box30328_30_gram81 : Tree 12 := .split 15 0xb3a0ba70a370a072b071a0517120721072b571a5a172b052b27171207210 5 7 (-199598293162056) box30328_30_gram82 box30328_30_gram85
private theorem box30328_30_gram81_checked : box30328_30_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram80_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram81_run box30328_30_gram81_left_eq box30328_30_gram81_right_eq box30328_30_gram82_checked box30328_30_gram85_checked

private theorem box30328_30_gram86_run : box30328_30_gram80_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram80_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram80_right

private def box30328_30_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram80_right 0 0 5 7 (-199598293162056) false).map Grid.toRows)
private def box30328_30_gram86_left : Option (Grid 12) := box30328_30_gram86_leftRows.map Grid.ofRows
private theorem box30328_30_gram86_left_eq : splitChild? row30328Orientation.signs box30328_30_gram80_right 0 0 5 7 (-199598293162056) false = box30328_30_gram86_left := by decide +kernel

private def box30328_30_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram80_right 0 0 5 7 (-199598293162056) true).map Grid.toRows)
private def box30328_30_gram86_right : Option (Grid 12) := box30328_30_gram86_rightRows.map Grid.ofRows
private theorem box30328_30_gram86_right_eq : splitChild? row30328Orientation.signs box30328_30_gram80_right 0 0 5 7 (-199598293162056) true = box30328_30_gram86_right := by decide +kernel

private def box30328_30_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram86_left.bind (run row30328Orientation.signs 6 0x74b171a5a8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram87_run0 : Option (Grid 12) := box30328_30_gram87_run0Rows.map Grid.ofRows
private theorem box30328_30_gram87_run0_eq : (box30328_30_gram86_left.bind (run row30328Orientation.signs 6 0x74b171a5a8b5a1b5b2a5ba75)) = box30328_30_gram87_run0 := by decide +kernel

private theorem box30328_30_gram87_run : box30328_30_gram86_left.bind (run row30328Orientation.signs 6 0x74b171a5a8b5a1b5b2a5ba75) = box30328_30_gram87_run0 :=
  box30328_30_gram87_run0_eq

private def box30328_30_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram87_run0 0 0 0 5 (114081575582837) false).map Grid.toRows)
private def box30328_30_gram87_left : Option (Grid 12) := box30328_30_gram87_leftRows.map Grid.ofRows
private theorem box30328_30_gram87_left_eq : splitChild? row30328Orientation.signs box30328_30_gram87_run0 0 0 0 5 (114081575582837) false = box30328_30_gram87_left := by decide +kernel

private def box30328_30_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram87_run0 0 0 0 5 (114081575582837) true).map Grid.toRows)
private def box30328_30_gram87_right : Option (Grid 12) := box30328_30_gram87_rightRows.map Grid.ofRows
private theorem box30328_30_gram87_right_eq : splitChild? row30328Orientation.signs box30328_30_gram87_run0 0 0 0 5 (114081575582837) true = box30328_30_gram87_right := by decide +kernel

private def box30328_30_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram87_left.bind (run row30328Orientation.signs 28 0x53b731b7b073b3a0a372321031b7b073b3a0a3723120321031b7b3a03120b073a372b3a0a37032707120721072b5a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_30_gram88_run0 : Option (Grid 12) := box30328_30_gram88_run0Rows.map Grid.ofRows
private theorem box30328_30_gram88_run0_eq : (box30328_30_gram87_left.bind (run row30328Orientation.signs 28 0x53b731b7b073b3a0a372321031b7b073b3a0a3723120321031b7b3a03120b073a372b3a0a37032707120721072b5a0b5b0a5b052a0512150)) = box30328_30_gram88_run0 := by decide +kernel

private theorem box30328_30_gram88_run : box30328_30_gram87_left.bind (run row30328Orientation.signs 28 0x53b731b7b073b3a0a372321031b7b073b3a0a3723120321031b7b3a03120b073a372b3a0a37032707120721072b5a0b5b0a5b052a0512150) = box30328_30_gram88_run0 :=
  box30328_30_gram88_run0_eq

private def box30328_30_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram88_run0 0 0 0 7 (91626854615041) false).map Grid.toRows)
private def box30328_30_gram88_left : Option (Grid 12) := box30328_30_gram88_leftRows.map Grid.ofRows
private theorem box30328_30_gram88_left_eq : splitChild? row30328Orientation.signs box30328_30_gram88_run0 0 0 0 7 (91626854615041) false = box30328_30_gram88_left := by decide +kernel

private def box30328_30_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram88_run0 0 0 0 7 (91626854615041) true).map Grid.toRows)
private def box30328_30_gram88_right : Option (Grid 12) := box30328_30_gram88_rightRows.map Grid.ofRows
private theorem box30328_30_gram88_right_eq : splitChild? row30328Orientation.signs box30328_30_gram88_run0 0 0 0 7 (91626854615041) true = box30328_30_gram88_right := by decide +kernel

private def box30328_30_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram88_left.bind (run row30328Orientation.signs 32 0x726442a374a24271746143616431423164a943a27482a632a43242714231748063b8827674838073a25343828672a372805287324231403143b882b686728732b41082b68653a2538253a37263726172403165b05320321086baa853823053203120321043b853b7807387536572a3726072b071b37053703270317071207210))).map Grid.toRows)
private def box30328_30_gram89_run0 : Option (Grid 12) := box30328_30_gram89_run0Rows.map Grid.ofRows
private theorem box30328_30_gram89_run0_eq : (box30328_30_gram88_left.bind (run row30328Orientation.signs 32 0x726442a374a24271746143616431423164a943a27482a632a43242714231748063b8827674838073a25343828672a372805287324231403143b882b686728732b41082b68653a2538253a37263726172403165b05320321086baa853823053203120321043b853b7807387536572a3726072b071b37053703270317071207210)) = box30328_30_gram89_run0 := by decide +kernel

private def box30328_30_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram89_run0.bind (run row30328Orientation.signs 32 0x726442a374a24271746143616431423164a943a27482a632a43242714231748063b8827674838073a25343828672a372805287324231403143b882b686728732))).map Grid.toRows)
private def box30328_30_gram89_run32 : Option (Grid 12) := box30328_30_gram89_run32Rows.map Grid.ofRows
private theorem box30328_30_gram89_run32_eq : (box30328_30_gram89_run0.bind (run row30328Orientation.signs 32 0x726442a374a24271746143616431423164a943a27482a632a43242714231748063b8827674838073a25343828672a372805287324231403143b882b686728732)) = box30328_30_gram89_run32 := by decide +kernel

private theorem box30328_30_gram89_run : box30328_30_gram88_left.bind (run row30328Orientation.signs 64 0x726442a374a24271746143616431423164a943a27482a632a43242714231748063b8827674838073a25343828672a372805287324231403143b882b686728732b41082b68653a2538253a37263726172403165b05320321086baa853823053203120321043b853b7807387536572a3726072b071b37053703270317071207210) = box30328_30_gram89_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x726442a374a24271746143616431423164a943a27482a632a43242714231748063b8827674838073a25343828672a372805287324231403143b882b686728732b41082b68653a2538253a37263726172403165b05320321086baa853823053203120321043b853b7807387536572a3726072b071b37053703270317071207210 box30328_30_gram89_run0_eq (box30328_30_gram89_run32_eq)

def box30328_30_gram89 : Tree 12 := .close 64 0x726442a374a24271746143616431423164a943a27482a632a43242714231748063b8827674838073a25343828672a372805287324231403143b882b686728732b41082b68653a2538253a37263726172403165b05320321086baa853823053203120321043b853b7807387536572a3726072b071b37053703270317071207210
private theorem box30328_30_gram89_checked : box30328_30_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram88_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram89_run (by decide +kernel)

private def box30328_30_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram88_right.bind (run row30328Orientation.signs 32 0x643242714361634164a963b8426374a243a24382867261728732a632a4326432427164a963b882767263a253748243828672a3728732a632a4324271423163b882767483a25343828672873243b882b6865382536532427142315320b4107410321063b882b68653403165b086ba43b8a853a372637231205310321053b772b53170b250712031b7b0736072b3707230))).map Grid.toRows)
private def box30328_30_gram90_run0 : Option (Grid 12) := box30328_30_gram90_run0Rows.map Grid.ofRows
private theorem box30328_30_gram90_run0_eq : (box30328_30_gram88_right.bind (run row30328Orientation.signs 32 0x643242714361634164a963b8426374a243a24382867261728732a632a4326432427164a963b882767263a253748243828672a3728732a632a4324271423163b882767483a25343828672873243b882b6865382536532427142315320b4107410321063b882b68653403165b086ba43b8a853a372637231205310321053b772b53170b250712031b7b0736072b3707230)) = box30328_30_gram90_run0 := by decide +kernel

private def box30328_30_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram90_run0.bind (run row30328Orientation.signs 32 0x643242714361634164a963b8426374a243a24382867261728732a632a4326432427164a963b882767263a253748243828672a3728732a632a4324271423163b882767483a25343828672873243b882b6))).map Grid.toRows)
private def box30328_30_gram90_run32 : Option (Grid 12) := box30328_30_gram90_run32Rows.map Grid.ofRows
private theorem box30328_30_gram90_run32_eq : (box30328_30_gram90_run0.bind (run row30328Orientation.signs 32 0x643242714361634164a963b8426374a243a24382867261728732a632a4326432427164a963b882767263a253748243828672a3728732a632a4324271423163b882767483a25343828672873243b882b6)) = box30328_30_gram90_run32 := by decide +kernel

private def box30328_30_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram90_run32.bind (run row30328Orientation.signs 8 0x643242714361634164a963b8426374a2))).map Grid.toRows)
private def box30328_30_gram90_run64 : Option (Grid 12) := box30328_30_gram90_run64Rows.map Grid.ofRows
private theorem box30328_30_gram90_run64_eq : (box30328_30_gram90_run32.bind (run row30328Orientation.signs 8 0x643242714361634164a963b8426374a2)) = box30328_30_gram90_run64 := by decide +kernel

private theorem box30328_30_gram90_run : box30328_30_gram88_right.bind (run row30328Orientation.signs 72 0x643242714361634164a963b8426374a243a24382867261728732a632a4326432427164a963b882767263a253748243828672a3728732a632a4324271423163b882767483a25343828672873243b882b6865382536532427142315320b4107410321063b882b68653403165b086ba43b8a853a372637231205310321053b772b53170b250712031b7b0736072b3707230) = box30328_30_gram90_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x643242714361634164a963b8426374a243a24382867261728732a632a4326432427164a963b882767263a253748243828672a3728732a632a4324271423163b882767483a25343828672873243b882b6865382536532427142315320b4107410321063b882b68653403165b086ba43b8a853a372637231205310321053b772b53170b250712031b7b0736072b3707230 box30328_30_gram90_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x643242714361634164a963b8426374a243a24382867261728732a632a4326432427164a963b882767263a253748243828672a3728732a632a4324271423163b882767483a25343828672873243b882b6 box30328_30_gram90_run32_eq (box30328_30_gram90_run64_eq))

def box30328_30_gram90 : Tree 12 := .close 72 0x643242714361634164a963b8426374a243a24382867261728732a632a4326432427164a963b882767263a253748243828672a3728732a632a4324271423163b882767483a25343828672873243b882b6865382536532427142315320b4107410321063b882b68653403165b086ba43b8a853a372637231205310321053b772b53170b250712031b7b0736072b3707230
private theorem box30328_30_gram90_checked : box30328_30_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram88_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram90_run (by decide +kernel)

def box30328_30_gram88 : Tree 12 := .split 28 0x53b731b7b073b3a0a372321031b7b073b3a0a3723120321031b7b3a03120b073a372b3a0a37032707120721072b5a0b5b0a5b052a0512150 0 7 (91626854615041) box30328_30_gram89 box30328_30_gram90
private theorem box30328_30_gram88_checked : box30328_30_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram87_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram88_run box30328_30_gram88_left_eq box30328_30_gram88_right_eq box30328_30_gram89_checked box30328_30_gram90_checked

private def box30328_30_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram87_right.bind (run row30328Orientation.signs 15 0x8073875353b731b772b571a5b3a0a370a1503120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_30_gram91_run0 : Option (Grid 12) := box30328_30_gram91_run0Rows.map Grid.ofRows
private theorem box30328_30_gram91_run0_eq : (box30328_30_gram87_right.bind (run row30328Orientation.signs 15 0x8073875353b731b772b571a5b3a0a370a1503120a0b5b0a5b052a0512150)) = box30328_30_gram91_run0 := by decide +kernel

private theorem box30328_30_gram91_run : box30328_30_gram87_right.bind (run row30328Orientation.signs 15 0x8073875353b731b772b571a5b3a0a370a1503120a0b5b0a5b052a0512150) = box30328_30_gram91_run0 :=
  box30328_30_gram91_run0_eq

private def box30328_30_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram91_run0 0 0 0 7 (91626854615041) false).map Grid.toRows)
private def box30328_30_gram91_left : Option (Grid 12) := box30328_30_gram91_leftRows.map Grid.ofRows
private theorem box30328_30_gram91_left_eq : splitChild? row30328Orientation.signs box30328_30_gram91_run0 0 0 0 7 (91626854615041) false = box30328_30_gram91_left := by decide +kernel

private def box30328_30_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram91_run0 0 0 0 7 (91626854615041) true).map Grid.toRows)
private def box30328_30_gram91_right : Option (Grid 12) := box30328_30_gram91_rightRows.map Grid.ofRows
private theorem box30328_30_gram91_right_eq : splitChild? row30328Orientation.signs box30328_30_gram91_run0 0 0 0 7 (91626854615041) true = box30328_30_gram91_right := by decide +kernel

private def box30328_30_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram91_left.bind (run row30328Orientation.signs 32 0x64a963b84276617474a243a286728732a632a4327432423164a963b88276426343a2438286728732a632a4326432427164a963b8827687657482438286728732a6326532a432427163b86587827687657482438286728732427165878276876574828672873265324271423163b86587827674834382867287324271423143b882b67483a2538672a3728732b41082b6a2538672a372873282b68653a25363b88253403186ba43b853b7a853a372637265b0b3708230321053b7a672657261726072b071b370317071207210))).map Grid.toRows)
private def box30328_30_gram92_run0 : Option (Grid 12) := box30328_30_gram92_run0Rows.map Grid.ofRows
private theorem box30328_30_gram92_run0_eq : (box30328_30_gram91_left.bind (run row30328Orientation.signs 32 0x64a963b84276617474a243a286728732a632a4327432423164a963b88276426343a2438286728732a632a4326432427164a963b8827687657482438286728732a6326532a432427163b86587827687657482438286728732427165878276876574828672873265324271423163b86587827674834382867287324271423143b882b67483a2538672a3728732b41082b6a2538672a372873282b68653a25363b88253403186ba43b853b7a853a372637265b0b3708230321053b7a672657261726072b071b370317071207210)) = box30328_30_gram92_run0 := by decide +kernel

private def box30328_30_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram92_run0.bind (run row30328Orientation.signs 32 0x64a963b84276617474a243a286728732a632a4327432423164a963b88276426343a2438286728732a632a4326432427164a963b8827687657482438286728732a6326532a432427163b86587827687657482438286728732427165878276876574828672873265324271423163b86587827674834382867287324271423143b882b67483a2538672a3728732))).map Grid.toRows)
private def box30328_30_gram92_run32 : Option (Grid 12) := box30328_30_gram92_run32Rows.map Grid.ofRows
private theorem box30328_30_gram92_run32_eq : (box30328_30_gram92_run0.bind (run row30328Orientation.signs 32 0x64a963b84276617474a243a286728732a632a4327432423164a963b88276426343a2438286728732a632a4326432427164a963b8827687657482438286728732a6326532a432427163b86587827687657482438286728732427165878276876574828672873265324271423163b86587827674834382867287324271423143b882b67483a2538672a3728732)) = box30328_30_gram92_run32 := by decide +kernel

private def box30328_30_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram92_run32.bind (run row30328Orientation.signs 32 0x64a963b84276617474a243a286728732a632a4327432423164a963b88276426343a2438286728732a632a4326432427164a963b8827687657482438286728732a6326532a432427163b86587))).map Grid.toRows)
private def box30328_30_gram92_run64 : Option (Grid 12) := box30328_30_gram92_run64Rows.map Grid.ofRows
private theorem box30328_30_gram92_run64_eq : (box30328_30_gram92_run32.bind (run row30328Orientation.signs 32 0x64a963b84276617474a243a286728732a632a4327432423164a963b88276426343a2438286728732a632a4326432427164a963b8827687657482438286728732a6326532a432427163b86587)) = box30328_30_gram92_run64 := by decide +kernel

private def box30328_30_gram92_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram92_run64.bind (run row30328Orientation.signs 6 0x64a963b84276617474a243a2))).map Grid.toRows)
private def box30328_30_gram92_run96 : Option (Grid 12) := box30328_30_gram92_run96Rows.map Grid.ofRows
private theorem box30328_30_gram92_run96_eq : (box30328_30_gram92_run64.bind (run row30328Orientation.signs 6 0x64a963b84276617474a243a2)) = box30328_30_gram92_run96 := by decide +kernel

private theorem box30328_30_gram92_run : box30328_30_gram91_left.bind (run row30328Orientation.signs 102 0x64a963b84276617474a243a286728732a632a4327432423164a963b88276426343a2438286728732a632a4326432427164a963b8827687657482438286728732a6326532a432427163b86587827687657482438286728732427165878276876574828672873265324271423163b86587827674834382867287324271423143b882b67483a2538672a3728732b41082b6a2538672a372873282b68653a25363b88253403186ba43b853b7a853a372637265b0b3708230321053b7a672657261726072b071b370317071207210) = box30328_30_gram92_run96 :=
  run_from_eq row30328Orientation.signs 32 70 0x64a963b84276617474a243a286728732a632a4327432423164a963b88276426343a2438286728732a632a4326432427164a963b8827687657482438286728732a6326532a432427163b86587827687657482438286728732427165878276876574828672873265324271423163b86587827674834382867287324271423143b882b67483a2538672a3728732b41082b6a2538672a372873282b68653a25363b88253403186ba43b853b7a853a372637265b0b3708230321053b7a672657261726072b071b370317071207210 box30328_30_gram92_run0_eq (run_from_eq row30328Orientation.signs 32 38 0x64a963b84276617474a243a286728732a632a4327432423164a963b88276426343a2438286728732a632a4326432427164a963b8827687657482438286728732a6326532a432427163b86587827687657482438286728732427165878276876574828672873265324271423163b86587827674834382867287324271423143b882b67483a2538672a3728732 box30328_30_gram92_run32_eq (run_from_eq row30328Orientation.signs 32 6 0x64a963b84276617474a243a286728732a632a4327432423164a963b88276426343a2438286728732a632a4326432427164a963b8827687657482438286728732a6326532a432427163b86587 box30328_30_gram92_run64_eq (box30328_30_gram92_run96_eq)))

private def box30328_30_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram92_run96 0 0 5 7 (-204556216429014) false).map Grid.toRows)
private def box30328_30_gram92_left : Option (Grid 12) := box30328_30_gram92_leftRows.map Grid.ofRows
private theorem box30328_30_gram92_left_eq : splitChild? row30328Orientation.signs box30328_30_gram92_run96 0 0 5 7 (-204556216429014) false = box30328_30_gram92_left := by decide +kernel

private def box30328_30_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram92_run96 0 0 5 7 (-204556216429014) true).map Grid.toRows)
private def box30328_30_gram92_right : Option (Grid 12) := box30328_30_gram92_rightRows.map Grid.ofRows
private theorem box30328_30_gram92_right_eq : splitChild? row30328Orientation.signs box30328_30_gram92_run96 0 0 5 7 (-204556216429014) true = box30328_30_gram92_right := by decide +kernel

private def box30328_30_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram92_left.bind (run row30328Orientation.signs 8 0xa64343a24362a342a432643242714361))).map Grid.toRows)
private def box30328_30_gram93_run0 : Option (Grid 12) := box30328_30_gram93_run0Rows.map Grid.ofRows
private theorem box30328_30_gram93_run0_eq : (box30328_30_gram92_left.bind (run row30328Orientation.signs 8 0xa64343a24362a342a432643242714361)) = box30328_30_gram93_run0 := by decide +kernel

private theorem box30328_30_gram93_run : box30328_30_gram92_left.bind (run row30328Orientation.signs 8 0xa64343a24362a342a432643242714361) = box30328_30_gram93_run0 :=
  box30328_30_gram93_run0_eq

def box30328_30_gram93 : Tree 12 := .close 8 0xa64343a24362a342a432643242714361
private theorem box30328_30_gram93_checked : box30328_30_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram92_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram93_run (by decide +kernel)

private def box30328_30_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram92_right.bind (run row30328Orientation.signs 8 0xa64343a24362a342a432643242714361))).map Grid.toRows)
private def box30328_30_gram94_run0 : Option (Grid 12) := box30328_30_gram94_run0Rows.map Grid.ofRows
private theorem box30328_30_gram94_run0_eq : (box30328_30_gram92_right.bind (run row30328Orientation.signs 8 0xa64343a24362a342a432643242714361)) = box30328_30_gram94_run0 := by decide +kernel

private theorem box30328_30_gram94_run : box30328_30_gram92_right.bind (run row30328Orientation.signs 8 0xa64343a24362a342a432643242714361) = box30328_30_gram94_run0 :=
  box30328_30_gram94_run0_eq

def box30328_30_gram94 : Tree 12 := .close 8 0xa64343a24362a342a432643242714361
private theorem box30328_30_gram94_checked : box30328_30_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram92_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram94_run (by decide +kernel)

def box30328_30_gram92 : Tree 12 := .split 102 0x64a963b84276617474a243a286728732a632a4327432423164a963b88276426343a2438286728732a632a4326432427164a963b8827687657482438286728732a6326532a432427163b86587827687657482438286728732427165878276876574828672873265324271423163b86587827674834382867287324271423143b882b67483a2538672a3728732b41082b6a2538672a372873282b68653a25363b88253403186ba43b853b7a853a372637265b0b3708230321053b7a672657261726072b071b370317071207210 5 7 (-204556216429014) box30328_30_gram93 box30328_30_gram94
private theorem box30328_30_gram92_checked : box30328_30_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram91_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram92_run box30328_30_gram92_left_eq box30328_30_gram92_right_eq box30328_30_gram93_checked box30328_30_gram94_checked

private def box30328_30_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram91_right.bind (run row30328Orientation.signs 32 0x43626432427164a963b874a243a28672a3728732a632a432427163b882767263a25382537482538243828672a37287324271423163b882767483a2538253538243828672873282768672a372873282b6a25386728732423182b6865363b886ba43b8a8538253a3726372823071303210317053b731b7807365b07120b07365726072b37072507230))).map Grid.toRows)
private def box30328_30_gram95_run0 : Option (Grid 12) := box30328_30_gram95_run0Rows.map Grid.ofRows
private theorem box30328_30_gram95_run0_eq : (box30328_30_gram91_right.bind (run row30328Orientation.signs 32 0x43626432427164a963b874a243a28672a3728732a632a432427163b882767263a25382537482538243828672a37287324271423163b882767483a2538253538243828672873282768672a372873282b6a25386728732423182b6865363b886ba43b8a8538253a3726372823071303210317053b731b7807365b07120b07365726072b37072507230)) = box30328_30_gram95_run0 := by decide +kernel

private def box30328_30_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram95_run0.bind (run row30328Orientation.signs 32 0x43626432427164a963b874a243a28672a3728732a632a432427163b882767263a25382537482538243828672a37287324271423163b882767483a253825353824382867287328276))).map Grid.toRows)
private def box30328_30_gram95_run32 : Option (Grid 12) := box30328_30_gram95_run32Rows.map Grid.ofRows
private theorem box30328_30_gram95_run32_eq : (box30328_30_gram95_run0.bind (run row30328Orientation.signs 32 0x43626432427164a963b874a243a28672a3728732a632a432427163b882767263a25382537482538243828672a37287324271423163b882767483a253825353824382867287328276)) = box30328_30_gram95_run32 := by decide +kernel

private def box30328_30_gram95_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram95_run32.bind (run row30328Orientation.signs 4 0x43626432427164a9))).map Grid.toRows)
private def box30328_30_gram95_run64 : Option (Grid 12) := box30328_30_gram95_run64Rows.map Grid.ofRows
private theorem box30328_30_gram95_run64_eq : (box30328_30_gram95_run32.bind (run row30328Orientation.signs 4 0x43626432427164a9)) = box30328_30_gram95_run64 := by decide +kernel

private theorem box30328_30_gram95_run : box30328_30_gram91_right.bind (run row30328Orientation.signs 68 0x43626432427164a963b874a243a28672a3728732a632a432427163b882767263a25382537482538243828672a37287324271423163b882767483a2538253538243828672873282768672a372873282b6a25386728732423182b6865363b886ba43b8a8538253a3726372823071303210317053b731b7807365b07120b07365726072b37072507230) = box30328_30_gram95_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x43626432427164a963b874a243a28672a3728732a632a432427163b882767263a25382537482538243828672a37287324271423163b882767483a2538253538243828672873282768672a372873282b6a25386728732423182b6865363b886ba43b8a8538253a3726372823071303210317053b731b7807365b07120b07365726072b37072507230 box30328_30_gram95_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x43626432427164a963b874a243a28672a3728732a632a432427163b882767263a25382537482538243828672a37287324271423163b882767483a253825353824382867287328276 box30328_30_gram95_run32_eq (box30328_30_gram95_run64_eq))

def box30328_30_gram95 : Tree 12 := .close 68 0x43626432427164a963b874a243a28672a3728732a632a432427163b882767263a25382537482538243828672a37287324271423163b882767483a2538253538243828672873282768672a372873282b6a25386728732423182b6865363b886ba43b8a8538253a3726372823071303210317053b731b7807365b07120b07365726072b37072507230
private theorem box30328_30_gram95_checked : box30328_30_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram91_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram95_run (by decide +kernel)

def box30328_30_gram91 : Tree 12 := .split 15 0x8073875353b731b772b571a5b3a0a370a1503120a0b5b0a5b052a0512150 0 7 (91626854615041) box30328_30_gram92 box30328_30_gram95
private theorem box30328_30_gram91_checked : box30328_30_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram87_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram91_run box30328_30_gram91_left_eq box30328_30_gram91_right_eq box30328_30_gram92_checked box30328_30_gram95_checked

def box30328_30_gram87 : Tree 12 := .split 6 0x74b171a5a8b5a1b5b2a5ba75 0 5 (114081575582837) box30328_30_gram88 box30328_30_gram91
private theorem box30328_30_gram87_checked : box30328_30_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram86_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram87_run box30328_30_gram87_left_eq box30328_30_gram87_right_eq box30328_30_gram88_checked box30328_30_gram91_checked

private def box30328_30_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram86_right.bind (run row30328Orientation.signs 32 0xa64343a2a672a372a4326432427174614361712064a9768563857285617261528732a632763285326532a43264714271748063b86587827687657483807372638653a25353824382a3728052873285326532427163b86587827687657483a2538672a372873265324231403163b843b882b68653b41063b88673875382536372403182305320321043b853b78073875365b0b370317053b731b7607274b1b071b3a0721072b571a56572a372a1726172a072b052b271a051327071207210b0a772b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_30_gram96_run0 : Option (Grid 12) := box30328_30_gram96_run0Rows.map Grid.ofRows
private theorem box30328_30_gram96_run0_eq : (box30328_30_gram86_right.bind (run row30328Orientation.signs 32 0xa64343a2a672a372a4326432427174614361712064a9768563857285617261528732a632763285326532a43264714271748063b86587827687657483807372638653a25353824382a3728052873285326532427163b86587827687657483a2538672a372873265324231403163b843b882b68653b41063b88673875382536372403182305320321043b853b78073875365b0b370317053b731b7607274b1b071b3a0721072b571a56572a372a1726172a072b052b271a051327071207210b0a772b5a1b5b2a571a5ba75)) = box30328_30_gram96_run0 := by decide +kernel

private def box30328_30_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram96_run0.bind (run row30328Orientation.signs 32 0xa64343a2a672a372a4326432427174614361712064a9768563857285617261528732a632763285326532a43264714271748063b86587827687657483807372638653a25353824382a3728052873285326532427163b86587827687657483a2538672a372873265324231403163b843b882b68653b41063b88673875382536372403182305320321043b8))).map Grid.toRows)
private def box30328_30_gram96_run32 : Option (Grid 12) := box30328_30_gram96_run32Rows.map Grid.ofRows
private theorem box30328_30_gram96_run32_eq : (box30328_30_gram96_run0.bind (run row30328Orientation.signs 32 0xa64343a2a672a372a4326432427174614361712064a9768563857285617261528732a632763285326532a43264714271748063b86587827687657483807372638653a25353824382a3728052873285326532427163b86587827687657483a2538672a372873265324231403163b843b882b68653b41063b88673875382536372403182305320321043b8)) = box30328_30_gram96_run32 := by decide +kernel

private def box30328_30_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram96_run32.bind (run row30328Orientation.signs 32 0xa64343a2a672a372a4326432427174614361712064a9768563857285617261528732a632763285326532a43264714271748063b86587827687657483807372638653a25353824382a372))).map Grid.toRows)
private def box30328_30_gram96_run64 : Option (Grid 12) := box30328_30_gram96_run64Rows.map Grid.ofRows
private theorem box30328_30_gram96_run64_eq : (box30328_30_gram96_run32.bind (run row30328Orientation.signs 32 0xa64343a2a672a372a4326432427174614361712064a9768563857285617261528732a632763285326532a43264714271748063b86587827687657483807372638653a25353824382a372)) = box30328_30_gram96_run64 := by decide +kernel

private def box30328_30_gram96_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram96_run64.bind (run row30328Orientation.signs 5 0xa64343a2a672a372a432))).map Grid.toRows)
private def box30328_30_gram96_run96 : Option (Grid 12) := box30328_30_gram96_run96Rows.map Grid.ofRows
private theorem box30328_30_gram96_run96_eq : (box30328_30_gram96_run64.bind (run row30328Orientation.signs 5 0xa64343a2a672a372a432)) = box30328_30_gram96_run96 := by decide +kernel

private theorem box30328_30_gram96_run : box30328_30_gram86_right.bind (run row30328Orientation.signs 101 0xa64343a2a672a372a4326432427174614361712064a9768563857285617261528732a632763285326532a43264714271748063b86587827687657483807372638653a25353824382a3728052873285326532427163b86587827687657483a2538672a372873265324231403163b843b882b68653b41063b88673875382536372403182305320321043b853b78073875365b0b370317053b731b7607274b1b071b3a0721072b571a56572a372a1726172a072b052b271a051327071207210b0a772b5a1b5b2a571a5ba75) = box30328_30_gram96_run96 :=
  run_from_eq row30328Orientation.signs 32 69 0xa64343a2a672a372a4326432427174614361712064a9768563857285617261528732a632763285326532a43264714271748063b86587827687657483807372638653a25353824382a3728052873285326532427163b86587827687657483a2538672a372873265324231403163b843b882b68653b41063b88673875382536372403182305320321043b853b78073875365b0b370317053b731b7607274b1b071b3a0721072b571a56572a372a1726172a072b052b271a051327071207210b0a772b5a1b5b2a571a5ba75 box30328_30_gram96_run0_eq (run_from_eq row30328Orientation.signs 32 37 0xa64343a2a672a372a4326432427174614361712064a9768563857285617261528732a632763285326532a43264714271748063b86587827687657483807372638653a25353824382a3728052873285326532427163b86587827687657483a2538672a372873265324231403163b843b882b68653b41063b88673875382536372403182305320321043b8 box30328_30_gram96_run32_eq (run_from_eq row30328Orientation.signs 32 5 0xa64343a2a672a372a4326432427174614361712064a9768563857285617261528732a632763285326532a43264714271748063b86587827687657483807372638653a25353824382a372 box30328_30_gram96_run64_eq (box30328_30_gram96_run96_eq)))

def box30328_30_gram96 : Tree 12 := .close 101 0xa64343a2a672a372a4326432427174614361712064a9768563857285617261528732a632763285326532a43264714271748063b86587827687657483807372638653a25353824382a3728052873285326532427163b86587827687657483a2538672a372873265324231403163b843b882b68653b41063b88673875382536372403182305320321043b853b78073875365b0b370317053b731b7607274b1b071b3a0721072b571a56572a372a1726172a072b052b271a051327071207210b0a772b5a1b5b2a571a5ba75
private theorem box30328_30_gram96_checked : box30328_30_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram86_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram96_run (by decide +kernel)

def box30328_30_gram86 : Tree 12 := .split 0 0x0 5 7 (-199598293162056) box30328_30_gram87 box30328_30_gram96
private theorem box30328_30_gram86_checked : box30328_30_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram80_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram86_run box30328_30_gram86_left_eq box30328_30_gram86_right_eq box30328_30_gram87_checked box30328_30_gram96_checked

def box30328_30_gram80 : Tree 12 := .split 5 0x3120b0a54251a0512150 0 7 (86013174373092) box30328_30_gram81 box30328_30_gram86
theorem box30328_30_gram80_checked : box30328_30_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram66_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram80_run box30328_30_gram80_left_eq box30328_30_gram80_right_eq box30328_30_gram81_checked box30328_30_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

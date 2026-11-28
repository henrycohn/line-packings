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
private def box17503_13_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1217_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_13_gram1239_run0 : Option (Grid 11) := box17503_13_gram1239_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1239_run0_eq : (box17503_13_gram1217_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_13_gram1239_run0 := by decide +kernel

private theorem box17503_13_gram1239_run : box17503_13_gram1217_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_13_gram1239_run0 :=
  box17503_13_gram1239_run0_eq

private def box17503_13_gram1239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1239_run0 0 0 8 10 (-51702171059240) false).map Grid.toRows)
private def box17503_13_gram1239_left : Option (Grid 11) := box17503_13_gram1239_leftRows.map Grid.ofRows
private theorem box17503_13_gram1239_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1239_run0 0 0 8 10 (-51702171059240) false = box17503_13_gram1239_left := by decide +kernel

private def box17503_13_gram1239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1239_run0 0 0 8 10 (-51702171059240) true).map Grid.toRows)
private def box17503_13_gram1239_right : Option (Grid 11) := box17503_13_gram1239_rightRows.map Grid.ofRows
private theorem box17503_13_gram1239_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1239_run0 0 0 8 10 (-51702171059240) true = box17503_13_gram1239_right := by decide +kernel

private theorem box17503_13_gram1240_run : box17503_13_gram1239_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1239_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1239_left

private def box17503_13_gram1240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1239_left 0 0 1 8 (55969914769670) false).map Grid.toRows)
private def box17503_13_gram1240_left : Option (Grid 11) := box17503_13_gram1240_leftRows.map Grid.ofRows
private theorem box17503_13_gram1240_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1239_left 0 0 1 8 (55969914769670) false = box17503_13_gram1240_left := by decide +kernel

private def box17503_13_gram1240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1239_left 0 0 1 8 (55969914769670) true).map Grid.toRows)
private def box17503_13_gram1240_right : Option (Grid 11) := box17503_13_gram1240_rightRows.map Grid.ofRows
private theorem box17503_13_gram1240_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1239_left 0 0 1 8 (55969914769670) true = box17503_13_gram1240_right := by decide +kernel

private def box17503_13_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1240_left.bind (run row17503Orientation.signs 1 0x7081))).map Grid.toRows)
private def box17503_13_gram1241_run0 : Option (Grid 11) := box17503_13_gram1241_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1241_run0_eq : (box17503_13_gram1240_left.bind (run row17503Orientation.signs 1 0x7081)) = box17503_13_gram1241_run0 := by decide +kernel

private theorem box17503_13_gram1241_run : box17503_13_gram1240_left.bind (run row17503Orientation.signs 1 0x7081) = box17503_13_gram1241_run0 :=
  box17503_13_gram1241_run0_eq

private def box17503_13_gram1241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1241_run0 0 0 1 10 (175480232555112) false).map Grid.toRows)
private def box17503_13_gram1241_left : Option (Grid 11) := box17503_13_gram1241_leftRows.map Grid.ofRows
private theorem box17503_13_gram1241_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1241_run0 0 0 1 10 (175480232555112) false = box17503_13_gram1241_left := by decide +kernel

private def box17503_13_gram1241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1241_run0 0 0 1 10 (175480232555112) true).map Grid.toRows)
private def box17503_13_gram1241_right : Option (Grid 11) := box17503_13_gram1241_rightRows.map Grid.ofRows
private theorem box17503_13_gram1241_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1241_run0 0 0 1 10 (175480232555112) true = box17503_13_gram1241_right := by decide +kernel

private def box17503_13_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1241_left.bind (run row17503Orientation.signs 5 0x804184a040a1a081a071))).map Grid.toRows)
private def box17503_13_gram1242_run0 : Option (Grid 11) := box17503_13_gram1242_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1242_run0_eq : (box17503_13_gram1241_left.bind (run row17503Orientation.signs 5 0x804184a040a1a081a071)) = box17503_13_gram1242_run0 := by decide +kernel

private theorem box17503_13_gram1242_run : box17503_13_gram1241_left.bind (run row17503Orientation.signs 5 0x804184a040a1a081a071) = box17503_13_gram1242_run0 :=
  box17503_13_gram1242_run0_eq

def box17503_13_gram1242 : Tree 11 := .close 5 0x804184a040a1a081a071
private theorem box17503_13_gram1242_checked : box17503_13_gram1242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1241_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1242_run (by decide +kernel)

private def box17503_13_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1241_right.bind (run row17503Orientation.signs 8 0x3041438184a081a080a140a1a081a071a041))).map Grid.toRows)
private def box17503_13_gram1243_run0 : Option (Grid 11) := box17503_13_gram1243_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1243_run0_eq : (box17503_13_gram1241_right.bind (run row17503Orientation.signs 8 0x3041438184a081a080a140a1a081a071a041)) = box17503_13_gram1243_run0 := by decide +kernel

private def box17503_13_gram1243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1243_run0.bind (run row17503Orientation.signs 1 0x3041))).map Grid.toRows)
private def box17503_13_gram1243_run8 : Option (Grid 11) := box17503_13_gram1243_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1243_run8_eq : (box17503_13_gram1243_run0.bind (run row17503Orientation.signs 1 0x3041)) = box17503_13_gram1243_run8 := by decide +kernel

private theorem box17503_13_gram1243_run : box17503_13_gram1241_right.bind (run row17503Orientation.signs 9 0x3041438184a081a080a140a1a081a071a041) = box17503_13_gram1243_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x3041438184a081a080a140a1a081a071a041 box17503_13_gram1243_run0_eq (box17503_13_gram1243_run8_eq)

def box17503_13_gram1243 : Tree 11 := .close 9 0x3041438184a081a080a140a1a081a071a041
private theorem box17503_13_gram1243_checked : box17503_13_gram1243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1241_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1243_run (by decide +kernel)

def box17503_13_gram1241 : Tree 11 := .split 1 0x7081 1 10 (175480232555112) box17503_13_gram1242 box17503_13_gram1243
private theorem box17503_13_gram1241_checked : box17503_13_gram1241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1240_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1241_run box17503_13_gram1241_left_eq box17503_13_gram1241_right_eq box17503_13_gram1242_checked box17503_13_gram1243_checked

private def box17503_13_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1240_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_13_gram1244_run0 : Option (Grid 11) := box17503_13_gram1244_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1244_run0_eq : (box17503_13_gram1240_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_13_gram1244_run0 := by decide +kernel

private theorem box17503_13_gram1244_run : box17503_13_gram1240_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_13_gram1244_run0 :=
  box17503_13_gram1244_run0_eq

private def box17503_13_gram1244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1244_run0 0 0 1 10 (175480232555112) false).map Grid.toRows)
private def box17503_13_gram1244_left : Option (Grid 11) := box17503_13_gram1244_leftRows.map Grid.ofRows
private theorem box17503_13_gram1244_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1244_run0 0 0 1 10 (175480232555112) false = box17503_13_gram1244_left := by decide +kernel

private def box17503_13_gram1244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1244_run0 0 0 1 10 (175480232555112) true).map Grid.toRows)
private def box17503_13_gram1244_right : Option (Grid 11) := box17503_13_gram1244_rightRows.map Grid.ofRows
private theorem box17503_13_gram1244_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1244_run0 0 0 1 10 (175480232555112) true = box17503_13_gram1244_right := by decide +kernel

private def box17503_13_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1244_left.bind (run row17503Orientation.signs 1 0xa031))).map Grid.toRows)
private def box17503_13_gram1245_run0 : Option (Grid 11) := box17503_13_gram1245_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1245_run0_eq : (box17503_13_gram1244_left.bind (run row17503Orientation.signs 1 0xa031)) = box17503_13_gram1245_run0 := by decide +kernel

private theorem box17503_13_gram1245_run : box17503_13_gram1244_left.bind (run row17503Orientation.signs 1 0xa031) = box17503_13_gram1245_run0 :=
  box17503_13_gram1245_run0_eq

private def box17503_13_gram1245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1245_run0 0 0 8 10 (-76457783358415) false).map Grid.toRows)
private def box17503_13_gram1245_left : Option (Grid 11) := box17503_13_gram1245_leftRows.map Grid.ofRows
private theorem box17503_13_gram1245_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1245_run0 0 0 8 10 (-76457783358415) false = box17503_13_gram1245_left := by decide +kernel

private def box17503_13_gram1245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1245_run0 0 0 8 10 (-76457783358415) true).map Grid.toRows)
private def box17503_13_gram1245_right : Option (Grid 11) := box17503_13_gram1245_rightRows.map Grid.ofRows
private theorem box17503_13_gram1245_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1245_run0 0 0 8 10 (-76457783358415) true = box17503_13_gram1245_right := by decide +kernel

private theorem box17503_13_gram1246_run : box17503_13_gram1245_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1245_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1245_left

private def box17503_13_gram1246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1245_left 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram1246_left : Option (Grid 11) := box17503_13_gram1246_leftRows.map Grid.ofRows
private theorem box17503_13_gram1246_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1245_left 0 0 1 8 (80014236450439) false = box17503_13_gram1246_left := by decide +kernel

private def box17503_13_gram1246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1245_left 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram1246_right : Option (Grid 11) := box17503_13_gram1246_rightRows.map Grid.ofRows
private theorem box17503_13_gram1246_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1245_left 0 0 1 8 (80014236450439) true = box17503_13_gram1246_right := by decide +kernel

private def box17503_13_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1246_left.bind (run row17503Orientation.signs 8 0xa09290529081923132a021a0a9809580a285918450a29381908184a082a0a28591844081904184a082a0a250a31050a891a440a1a0818031))).map Grid.toRows)
private def box17503_13_gram1247_run0 : Option (Grid 11) := box17503_13_gram1247_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1247_run0_eq : (box17503_13_gram1246_left.bind (run row17503Orientation.signs 8 0xa09290529081923132a021a0a9809580a285918450a29381908184a082a0a28591844081904184a082a0a250a31050a891a440a1a0818031)) = box17503_13_gram1247_run0 := by decide +kernel

private def box17503_13_gram1247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1247_run0.bind (run row17503Orientation.signs 8 0xa09290529081923132a021a0a9809580a285918450a29381908184a082a0a28591844081904184a0))).map Grid.toRows)
private def box17503_13_gram1247_run8 : Option (Grid 11) := box17503_13_gram1247_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1247_run8_eq : (box17503_13_gram1247_run0.bind (run row17503Orientation.signs 8 0xa09290529081923132a021a0a9809580a285918450a29381908184a082a0a28591844081904184a0)) = box17503_13_gram1247_run8 := by decide +kernel

private def box17503_13_gram1247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1247_run8.bind (run row17503Orientation.signs 8 0xa09290529081923132a021a0a9809580a285918450a29381))).map Grid.toRows)
private def box17503_13_gram1247_run16 : Option (Grid 11) := box17503_13_gram1247_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1247_run16_eq : (box17503_13_gram1247_run8.bind (run row17503Orientation.signs 8 0xa09290529081923132a021a0a9809580a285918450a29381)) = box17503_13_gram1247_run16 := by decide +kernel

private def box17503_13_gram1247_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1247_run16.bind (run row17503Orientation.signs 4 0xa092905290819231))).map Grid.toRows)
private def box17503_13_gram1247_run24 : Option (Grid 11) := box17503_13_gram1247_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1247_run24_eq : (box17503_13_gram1247_run16.bind (run row17503Orientation.signs 4 0xa092905290819231)) = box17503_13_gram1247_run24 := by decide +kernel

private theorem box17503_13_gram1247_run : box17503_13_gram1246_left.bind (run row17503Orientation.signs 28 0xa09290529081923132a021a0a9809580a285918450a29381908184a082a0a28591844081904184a082a0a250a31050a891a440a1a0818031) = box17503_13_gram1247_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa09290529081923132a021a0a9809580a285918450a29381908184a082a0a28591844081904184a082a0a250a31050a891a440a1a0818031 box17503_13_gram1247_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa09290529081923132a021a0a9809580a285918450a29381908184a082a0a28591844081904184a0 box17503_13_gram1247_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa09290529081923132a021a0a9809580a285918450a29381 box17503_13_gram1247_run16_eq (box17503_13_gram1247_run24_eq)))

def box17503_13_gram1247 : Tree 11 := .close 28 0xa09290529081923132a021a0a9809580a285918450a29381908184a082a0a28591844081904184a082a0a250a31050a891a440a1a0818031
private theorem box17503_13_gram1247_checked : box17503_13_gram1247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1246_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1247_run (by decide +kernel)

private def box17503_13_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1246_right.bind (run row17503Orientation.signs 7 0x90419184408184a0a08140818031))).map Grid.toRows)
private def box17503_13_gram1248_run0 : Option (Grid 11) := box17503_13_gram1248_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1248_run0_eq : (box17503_13_gram1246_right.bind (run row17503Orientation.signs 7 0x90419184408184a0a08140818031)) = box17503_13_gram1248_run0 := by decide +kernel

private theorem box17503_13_gram1248_run : box17503_13_gram1246_right.bind (run row17503Orientation.signs 7 0x90419184408184a0a08140818031) = box17503_13_gram1248_run0 :=
  box17503_13_gram1248_run0_eq

private def box17503_13_gram1248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1248_run0 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram1248_left : Option (Grid 11) := box17503_13_gram1248_leftRows.map Grid.ofRows
private theorem box17503_13_gram1248_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1248_run0 0 0 1 10 (163102426405524) false = box17503_13_gram1248_left := by decide +kernel

private def box17503_13_gram1248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1248_run0 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram1248_right : Option (Grid 11) := box17503_13_gram1248_rightRows.map Grid.ofRows
private theorem box17503_13_gram1248_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1248_run0 0 0 1 10 (163102426405524) true = box17503_13_gram1248_right := by decide +kernel

private def box17503_13_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1248_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_13_gram1249_run0 : Option (Grid 11) := box17503_13_gram1249_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1249_run0_eq : (box17503_13_gram1248_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_13_gram1249_run0 := by decide +kernel

private theorem box17503_13_gram1249_run : box17503_13_gram1248_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_13_gram1249_run0 :=
  box17503_13_gram1249_run0_eq

private def box17503_13_gram1249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1249_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram1249_left : Option (Grid 11) := box17503_13_gram1249_leftRows.map Grid.ofRows
private theorem box17503_13_gram1249_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1249_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram1249_left := by decide +kernel

private def box17503_13_gram1249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1249_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram1249_right : Option (Grid 11) := box17503_13_gram1249_rightRows.map Grid.ofRows
private theorem box17503_13_gram1249_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1249_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram1249_right := by decide +kernel

private def box17503_13_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1249_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a28591849084408184a082a0a25050a8))).map Grid.toRows)
private def box17503_13_gram1250_run0 : Option (Grid 11) := box17503_13_gram1250_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1250_run0_eq : (box17503_13_gram1249_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a28591849084408184a082a0a25050a8)) = box17503_13_gram1250_run0 := by decide +kernel

private def box17503_13_gram1250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1250_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a121a0a9809580))).map Grid.toRows)
private def box17503_13_gram1250_run8 : Option (Grid 11) := box17503_13_gram1250_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1250_run8_eq : (box17503_13_gram1250_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a121a0a9809580)) = box17503_13_gram1250_run8 := by decide +kernel

private theorem box17503_13_gram1250_run : box17503_13_gram1249_left.bind (run row17503Orientation.signs 15 0x809490a2905292a121a0a9809580a28591849084408184a082a0a25050a8) = box17503_13_gram1250_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a121a0a9809580a28591849084408184a082a0a25050a8 box17503_13_gram1250_run0_eq (box17503_13_gram1250_run8_eq)

def box17503_13_gram1250 : Tree 11 := .close 15 0x809490a2905292a121a0a9809580a28591849084408184a082a0a25050a8
private theorem box17503_13_gram1250_checked : box17503_13_gram1250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1249_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1250_run (by decide +kernel)

private def box17503_13_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1249_right.bind (run row17503Orientation.signs 8 0x905292a1a981a92121a09580a28582a0a25050a891849084a081408184a0))).map Grid.toRows)
private def box17503_13_gram1251_run0 : Option (Grid 11) := box17503_13_gram1251_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1251_run0_eq : (box17503_13_gram1249_right.bind (run row17503Orientation.signs 8 0x905292a1a981a92121a09580a28582a0a25050a891849084a081408184a0)) = box17503_13_gram1251_run0 := by decide +kernel

private def box17503_13_gram1251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1251_run0.bind (run row17503Orientation.signs 7 0x905292a1a981a92121a09580a285))).map Grid.toRows)
private def box17503_13_gram1251_run8 : Option (Grid 11) := box17503_13_gram1251_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1251_run8_eq : (box17503_13_gram1251_run0.bind (run row17503Orientation.signs 7 0x905292a1a981a92121a09580a285)) = box17503_13_gram1251_run8 := by decide +kernel

private theorem box17503_13_gram1251_run : box17503_13_gram1249_right.bind (run row17503Orientation.signs 15 0x905292a1a981a92121a09580a28582a0a25050a891849084a081408184a0) = box17503_13_gram1251_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x905292a1a981a92121a09580a28582a0a25050a891849084a081408184a0 box17503_13_gram1251_run0_eq (box17503_13_gram1251_run8_eq)

def box17503_13_gram1251 : Tree 11 := .close 15 0x905292a1a981a92121a09580a28582a0a25050a891849084a081408184a0
private theorem box17503_13_gram1251_checked : box17503_13_gram1251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1249_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1251_run (by decide +kernel)

def box17503_13_gram1249 : Tree 11 := .split 1 0xa081 8 10 (-88835589508002) box17503_13_gram1250 box17503_13_gram1251
private theorem box17503_13_gram1249_checked : box17503_13_gram1249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1248_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1249_run box17503_13_gram1249_left_eq box17503_13_gram1249_right_eq box17503_13_gram1250_checked box17503_13_gram1251_checked

private def box17503_13_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1248_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_13_gram1252_run0 : Option (Grid 11) := box17503_13_gram1252_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1252_run0_eq : (box17503_13_gram1248_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_13_gram1252_run0 := by decide +kernel

private theorem box17503_13_gram1252_run : box17503_13_gram1248_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_13_gram1252_run0 :=
  box17503_13_gram1252_run0_eq

private def box17503_13_gram1252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1252_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram1252_left : Option (Grid 11) := box17503_13_gram1252_leftRows.map Grid.ofRows
private theorem box17503_13_gram1252_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1252_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram1252_left := by decide +kernel

private def box17503_13_gram1252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1252_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram1252_right : Option (Grid 11) := box17503_13_gram1252_rightRows.map Grid.ofRows
private theorem box17503_13_gram1252_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1252_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram1252_right := by decide +kernel

private def box17503_13_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1252_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a285908182a0a285918484a082a0a25050a8))).map Grid.toRows)
private def box17503_13_gram1253_run0 : Option (Grid 11) := box17503_13_gram1253_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1253_run0_eq : (box17503_13_gram1252_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a285908182a0a285918484a082a0a25050a8)) = box17503_13_gram1253_run0 := by decide +kernel

private def box17503_13_gram1253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1253_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a285))).map Grid.toRows)
private def box17503_13_gram1253_run8 : Option (Grid 11) := box17503_13_gram1253_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1253_run8_eq : (box17503_13_gram1253_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a285)) = box17503_13_gram1253_run8 := by decide +kernel

private theorem box17503_13_gram1253_run : box17503_13_gram1252_left.bind (run row17503Orientation.signs 16 0x809490a2905292a121a0a9809580a285908182a0a285918484a082a0a25050a8) = box17503_13_gram1253_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a121a0a9809580a285908182a0a285918484a082a0a25050a8 box17503_13_gram1253_run0_eq (box17503_13_gram1253_run8_eq)

def box17503_13_gram1253 : Tree 11 := .close 16 0x809490a2905292a121a0a9809580a285908182a0a285918484a082a0a25050a8
private theorem box17503_13_gram1253_checked : box17503_13_gram1253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1252_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1253_run (by decide +kernel)

private def box17503_13_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1252_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a2859184908484a082a0a25050a8a081))).map Grid.toRows)
private def box17503_13_gram1254_run0 : Option (Grid 11) := box17503_13_gram1254_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1254_run0_eq : (box17503_13_gram1252_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a2859184908484a082a0a25050a8a081)) = box17503_13_gram1254_run0 := by decide +kernel

private def box17503_13_gram1254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1254_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a121a0a9809580))).map Grid.toRows)
private def box17503_13_gram1254_run8 : Option (Grid 11) := box17503_13_gram1254_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1254_run8_eq : (box17503_13_gram1254_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a121a0a9809580)) = box17503_13_gram1254_run8 := by decide +kernel

private theorem box17503_13_gram1254_run : box17503_13_gram1252_right.bind (run row17503Orientation.signs 15 0x809490a2905292a121a0a9809580a2859184908484a082a0a25050a8a081) = box17503_13_gram1254_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a121a0a9809580a2859184908484a082a0a25050a8a081 box17503_13_gram1254_run0_eq (box17503_13_gram1254_run8_eq)

def box17503_13_gram1254 : Tree 11 := .close 15 0x809490a2905292a121a0a9809580a2859184908484a082a0a25050a8a081
private theorem box17503_13_gram1254_checked : box17503_13_gram1254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1252_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1254_run (by decide +kernel)

def box17503_13_gram1252 : Tree 11 := .split 1 0xa041 8 10 (-88835589508002) box17503_13_gram1253 box17503_13_gram1254
private theorem box17503_13_gram1252_checked : box17503_13_gram1252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1248_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1252_run box17503_13_gram1252_left_eq box17503_13_gram1252_right_eq box17503_13_gram1253_checked box17503_13_gram1254_checked

def box17503_13_gram1248 : Tree 11 := .split 7 0x90419184408184a0a08140818031 1 10 (163102426405524) box17503_13_gram1249 box17503_13_gram1252
private theorem box17503_13_gram1248_checked : box17503_13_gram1248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1246_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1248_run box17503_13_gram1248_left_eq box17503_13_gram1248_right_eq box17503_13_gram1249_checked box17503_13_gram1252_checked

def box17503_13_gram1246 : Tree 11 := .split 0 0x0 1 8 (80014236450439) box17503_13_gram1247 box17503_13_gram1248
private theorem box17503_13_gram1246_checked : box17503_13_gram1246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1245_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1246_run box17503_13_gram1246_left_eq box17503_13_gram1246_right_eq box17503_13_gram1247_checked box17503_13_gram1248_checked

private def box17503_13_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1245_right.bind (run row17503Orientation.signs 6 0x90419184438184a040a1a081))).map Grid.toRows)
private def box17503_13_gram1255_run0 : Option (Grid 11) := box17503_13_gram1255_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1255_run0_eq : (box17503_13_gram1245_right.bind (run row17503Orientation.signs 6 0x90419184438184a040a1a081)) = box17503_13_gram1255_run0 := by decide +kernel

private theorem box17503_13_gram1255_run : box17503_13_gram1245_right.bind (run row17503Orientation.signs 6 0x90419184438184a040a1a081) = box17503_13_gram1255_run0 :=
  box17503_13_gram1255_run0_eq

private def box17503_13_gram1255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1255_run0 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram1255_left : Option (Grid 11) := box17503_13_gram1255_leftRows.map Grid.ofRows
private theorem box17503_13_gram1255_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1255_run0 0 0 1 8 (80014236450439) false = box17503_13_gram1255_left := by decide +kernel

private def box17503_13_gram1255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1255_run0 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram1255_right : Option (Grid 11) := box17503_13_gram1255_rightRows.map Grid.ofRows
private theorem box17503_13_gram1255_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1255_run0 0 0 1 8 (80014236450439) true = box17503_13_gram1255_right := by decide +kernel

private def box17503_13_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1255_left.bind (run row17503Orientation.signs 8 0x8041403184a043104381a08140818041))).map Grid.toRows)
private def box17503_13_gram1256_run0 : Option (Grid 11) := box17503_13_gram1256_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1256_run0_eq : (box17503_13_gram1255_left.bind (run row17503Orientation.signs 8 0x8041403184a043104381a08140818041)) = box17503_13_gram1256_run0 := by decide +kernel

private theorem box17503_13_gram1256_run : box17503_13_gram1255_left.bind (run row17503Orientation.signs 8 0x8041403184a043104381a08140818041) = box17503_13_gram1256_run0 :=
  box17503_13_gram1256_run0_eq

def box17503_13_gram1256 : Tree 11 := .close 8 0x8041403184a043104381a08140818041
private theorem box17503_13_gram1256_checked : box17503_13_gram1256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1255_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1256_run (by decide +kernel)

private def box17503_13_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1255_right.bind (run row17503Orientation.signs 8 0xa940a920a28590529231403182a032a021a0a98095804310a285918493819081a341403184a082a04310a28591844381403184a082a0a250431050a8a081803140314310))).map Grid.toRows)
private def box17503_13_gram1257_run0 : Option (Grid 11) := box17503_13_gram1257_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1257_run0_eq : (box17503_13_gram1255_right.bind (run row17503Orientation.signs 8 0xa940a920a28590529231403182a032a021a0a98095804310a285918493819081a341403184a082a04310a28591844381403184a082a0a250431050a8a081803140314310)) = box17503_13_gram1257_run0 := by decide +kernel

private def box17503_13_gram1257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1257_run0.bind (run row17503Orientation.signs 8 0xa940a920a28590529231403182a032a021a0a98095804310a285918493819081a341403184a082a04310a28591844381403184a0))).map Grid.toRows)
private def box17503_13_gram1257_run8 : Option (Grid 11) := box17503_13_gram1257_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1257_run8_eq : (box17503_13_gram1257_run0.bind (run row17503Orientation.signs 8 0xa940a920a28590529231403182a032a021a0a98095804310a285918493819081a341403184a082a04310a28591844381403184a0)) = box17503_13_gram1257_run8 := by decide +kernel

private def box17503_13_gram1257_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1257_run8.bind (run row17503Orientation.signs 8 0xa940a920a28590529231403182a032a021a0a98095804310a285918493819081a3414031))).map Grid.toRows)
private def box17503_13_gram1257_run16 : Option (Grid 11) := box17503_13_gram1257_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1257_run16_eq : (box17503_13_gram1257_run8.bind (run row17503Orientation.signs 8 0xa940a920a28590529231403182a032a021a0a98095804310a285918493819081a3414031)) = box17503_13_gram1257_run16 := by decide +kernel

private def box17503_13_gram1257_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1257_run16.bind (run row17503Orientation.signs 8 0xa940a920a28590529231403182a032a021a0a980))).map Grid.toRows)
private def box17503_13_gram1257_run24 : Option (Grid 11) := box17503_13_gram1257_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1257_run24_eq : (box17503_13_gram1257_run16.bind (run row17503Orientation.signs 8 0xa940a920a28590529231403182a032a021a0a980)) = box17503_13_gram1257_run24 := by decide +kernel

private def box17503_13_gram1257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1257_run24.bind (run row17503Orientation.signs 2 0xa940a920))).map Grid.toRows)
private def box17503_13_gram1257_run32 : Option (Grid 11) := box17503_13_gram1257_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1257_run32_eq : (box17503_13_gram1257_run24.bind (run row17503Orientation.signs 2 0xa940a920)) = box17503_13_gram1257_run32 := by decide +kernel

private theorem box17503_13_gram1257_run : box17503_13_gram1255_right.bind (run row17503Orientation.signs 34 0xa940a920a28590529231403182a032a021a0a98095804310a285918493819081a341403184a082a04310a28591844381403184a082a0a250431050a8a081803140314310) = box17503_13_gram1257_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa940a920a28590529231403182a032a021a0a98095804310a285918493819081a341403184a082a04310a28591844381403184a082a0a250431050a8a081803140314310 box17503_13_gram1257_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa940a920a28590529231403182a032a021a0a98095804310a285918493819081a341403184a082a04310a28591844381403184a0 box17503_13_gram1257_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa940a920a28590529231403182a032a021a0a98095804310a285918493819081a3414031 box17503_13_gram1257_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa940a920a28590529231403182a032a021a0a980 box17503_13_gram1257_run24_eq (box17503_13_gram1257_run32_eq))))

def box17503_13_gram1257 : Tree 11 := .close 34 0xa940a920a28590529231403182a032a021a0a98095804310a285918493819081a341403184a082a04310a28591844381403184a082a0a250431050a8a081803140314310
private theorem box17503_13_gram1257_checked : box17503_13_gram1257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1255_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1257_run (by decide +kernel)

def box17503_13_gram1255 : Tree 11 := .split 6 0x90419184438184a040a1a081 1 8 (80014236450439) box17503_13_gram1256 box17503_13_gram1257
private theorem box17503_13_gram1255_checked : box17503_13_gram1255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1245_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1255_run box17503_13_gram1255_left_eq box17503_13_gram1255_right_eq box17503_13_gram1256_checked box17503_13_gram1257_checked

def box17503_13_gram1245 : Tree 11 := .split 1 0xa031 8 10 (-76457783358415) box17503_13_gram1246 box17503_13_gram1255
private theorem box17503_13_gram1245_checked : box17503_13_gram1245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1244_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1245_run box17503_13_gram1245_left_eq box17503_13_gram1245_right_eq box17503_13_gram1246_checked box17503_13_gram1255_checked

private def box17503_13_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1244_right.bind (run row17503Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box17503_13_gram1258_run0 : Option (Grid 11) := box17503_13_gram1258_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1258_run0_eq : (box17503_13_gram1244_right.bind (run row17503Orientation.signs 2 0xa041a031)) = box17503_13_gram1258_run0 := by decide +kernel

private theorem box17503_13_gram1258_run : box17503_13_gram1244_right.bind (run row17503Orientation.signs 2 0xa041a031) = box17503_13_gram1258_run0 :=
  box17503_13_gram1258_run0_eq

private def box17503_13_gram1258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1258_run0 0 0 8 10 (-76457783358415) false).map Grid.toRows)
private def box17503_13_gram1258_left : Option (Grid 11) := box17503_13_gram1258_leftRows.map Grid.ofRows
private theorem box17503_13_gram1258_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1258_run0 0 0 8 10 (-76457783358415) false = box17503_13_gram1258_left := by decide +kernel

private def box17503_13_gram1258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1258_run0 0 0 8 10 (-76457783358415) true).map Grid.toRows)
private def box17503_13_gram1258_right : Option (Grid 11) := box17503_13_gram1258_rightRows.map Grid.ofRows
private theorem box17503_13_gram1258_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1258_run0 0 0 8 10 (-76457783358415) true = box17503_13_gram1258_right := by decide +kernel

private theorem box17503_13_gram1259_run : box17503_13_gram1258_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1258_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1258_left

private def box17503_13_gram1259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1258_left 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram1259_left : Option (Grid 11) := box17503_13_gram1259_leftRows.map Grid.ofRows
private theorem box17503_13_gram1259_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1258_left 0 0 1 8 (80014236450439) false = box17503_13_gram1259_left := by decide +kernel

private def box17503_13_gram1259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1258_left 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram1259_right : Option (Grid 11) := box17503_13_gram1259_rightRows.map Grid.ofRows
private theorem box17503_13_gram1259_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1258_left 0 0 1 8 (80014236450439) true = box17503_13_gram1259_right := by decide +kernel

private def box17503_13_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1259_left.bind (run row17503Orientation.signs 8 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920431091a492a3a9439381a920918492a3a943938190814081a341843132a0431091844081a34184314310a2854081843182a0a9804310a28590819041403182a043109076a2859184605297814381408184a082a050a840a1a081708187318031))).map Grid.toRows)
private def box17503_13_gram1260_run0 : Option (Grid 11) := box17503_13_gram1260_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1260_run0_eq : (box17503_13_gram1259_left.bind (run row17503Orientation.signs 8 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920431091a492a3a9439381a920918492a3a943938190814081a341843132a0431091844081a34184314310a2854081843182a0a9804310a28590819041403182a043109076a2859184605297814381408184a082a050a840a1a081708187318031)) = box17503_13_gram1260_run0 := by decide +kernel

private def box17503_13_gram1260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1260_run0.bind (run row17503Orientation.signs 8 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920431091a492a3a9439381a920918492a3a943938190814081a341843132a0431091844081a34184314310a2854081843182a0a9804310a28590819041403182a043109076a28591846052978143814081))).map Grid.toRows)
private def box17503_13_gram1260_run8 : Option (Grid 11) := box17503_13_gram1260_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1260_run8_eq : (box17503_13_gram1260_run0.bind (run row17503Orientation.signs 8 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920431091a492a3a9439381a920918492a3a943938190814081a341843132a0431091844081a34184314310a2854081843182a0a9804310a28590819041403182a043109076a28591846052978143814081)) = box17503_13_gram1260_run8 := by decide +kernel

private def box17503_13_gram1260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1260_run8.bind (run row17503Orientation.signs 8 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920431091a492a3a9439381a920918492a3a943938190814081a341843132a0431091844081a34184314310a2854081843182a0a9804310a28590819041403182a0))).map Grid.toRows)
private def box17503_13_gram1260_run16 : Option (Grid 11) := box17503_13_gram1260_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1260_run16_eq : (box17503_13_gram1260_run8.bind (run row17503Orientation.signs 8 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920431091a492a3a9439381a920918492a3a943938190814081a341843132a0431091844081a34184314310a2854081843182a0a9804310a28590819041403182a0)) = box17503_13_gram1260_run16 := by decide +kernel

private def box17503_13_gram1260_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1260_run16.bind (run row17503Orientation.signs 8 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920431091a492a3a9439381a920918492a3a943938190814081a341843132a0431091844081a34184314310a28540818431))).map Grid.toRows)
private def box17503_13_gram1260_run24 : Option (Grid 11) := box17503_13_gram1260_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1260_run24_eq : (box17503_13_gram1260_run16.bind (run row17503Orientation.signs 8 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920431091a492a3a9439381a920918492a3a943938190814081a341843132a0431091844081a34184314310a28540818431)) = box17503_13_gram1260_run24 := by decide +kernel

private def box17503_13_gram1260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1260_run24.bind (run row17503Orientation.signs 8 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920431091a492a3a9439381a920918492a3a943938190814081a341843132a04310))).map Grid.toRows)
private def box17503_13_gram1260_run32 : Option (Grid 11) := box17503_13_gram1260_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1260_run32_eq : (box17503_13_gram1260_run24.bind (run row17503Orientation.signs 8 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920431091a492a3a9439381a920918492a3a943938190814081a341843132a04310)) = box17503_13_gram1260_run32 := by decide +kernel

private def box17503_13_gram1260_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1260_run32.bind (run row17503Orientation.signs 8 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920431091a492a3a9439381a920918492a3))).map Grid.toRows)
private def box17503_13_gram1260_run40 : Option (Grid 11) := box17503_13_gram1260_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1260_run40_eq : (box17503_13_gram1260_run32.bind (run row17503Orientation.signs 8 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920431091a492a3a9439381a920918492a3)) = box17503_13_gram1260_run40 := by decide +kernel

private def box17503_13_gram1260_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1260_run40.bind (run row17503Orientation.signs 8 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920))).map Grid.toRows)
private def box17503_13_gram1260_run48 : Option (Grid 11) := box17503_13_gram1260_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1260_run48_eq : (box17503_13_gram1260_run40.bind (run row17503Orientation.signs 8 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920)) = box17503_13_gram1260_run48 := by decide +kernel

private def box17503_13_gram1260_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1260_run48.bind (run row17503Orientation.signs 8 0xa094905292a0a980a92095a890a492a3a94390529381a92091a4))).map Grid.toRows)
private def box17503_13_gram1260_run56 : Option (Grid 11) := box17503_13_gram1260_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1260_run56_eq : (box17503_13_gram1260_run48.bind (run row17503Orientation.signs 8 0xa094905292a0a980a92095a890a492a3a94390529381a92091a4)) = box17503_13_gram1260_run56 := by decide +kernel

private def box17503_13_gram1260_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1260_run56.bind (run row17503Orientation.signs 5 0xa094905292a0a980a920))).map Grid.toRows)
private def box17503_13_gram1260_run64 : Option (Grid 11) := box17503_13_gram1260_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1260_run64_eq : (box17503_13_gram1260_run56.bind (run row17503Orientation.signs 5 0xa094905292a0a980a920)) = box17503_13_gram1260_run64 := by decide +kernel

private theorem box17503_13_gram1260_run : box17503_13_gram1259_left.bind (run row17503Orientation.signs 69 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920431091a492a3a9439381a920918492a3a943938190814081a341843132a0431091844081a34184314310a2854081843182a0a9804310a28590819041403182a043109076a2859184605297814381408184a082a050a840a1a081708187318031) = box17503_13_gram1260_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920431091a492a3a9439381a920918492a3a943938190814081a341843132a0431091844081a34184314310a2854081843182a0a9804310a28590819041403182a043109076a2859184605297814381408184a082a050a840a1a081708187318031 box17503_13_gram1260_run0_eq (run_from_eq row17503Orientation.signs 8 53 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920431091a492a3a9439381a920918492a3a943938190814081a341843132a0431091844081a34184314310a2854081843182a0a9804310a28590819041403182a043109076a28591846052978143814081 box17503_13_gram1260_run8_eq (run_from_eq row17503Orientation.signs 8 45 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920431091a492a3a9439381a920918492a3a943938190814081a341843132a0431091844081a34184314310a2854081843182a0a9804310a28590819041403182a0 box17503_13_gram1260_run16_eq (run_from_eq row17503Orientation.signs 8 37 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920431091a492a3a9439381a920918492a3a943938190814081a341843132a0431091844081a34184314310a28540818431 box17503_13_gram1260_run24_eq (run_from_eq row17503Orientation.signs 8 29 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920431091a492a3a9439381a920918492a3a943938190814081a341843132a04310 box17503_13_gram1260_run32_eq (run_from_eq row17503Orientation.signs 8 21 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920431091a492a3a9439381a920918492a3 box17503_13_gram1260_run40_eq (run_from_eq row17503Orientation.signs 8 13 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920 box17503_13_gram1260_run48_eq (run_from_eq row17503Orientation.signs 8 5 0xa094905292a0a980a92095a890a492a3a94390529381a92091a4 box17503_13_gram1260_run56_eq (box17503_13_gram1260_run64_eq))))))))

def box17503_13_gram1260 : Tree 11 := .close 69 0xa094905292a0a980a92095a890a492a3a94390529381a92091a492a3a94393819081a34132a09580a920431091a492a3a9439381a920918492a3a943938190814081a341843132a0431091844081a34184314310a2854081843182a0a9804310a28590819041403182a043109076a2859184605297814381408184a082a050a840a1a081708187318031
private theorem box17503_13_gram1260_checked : box17503_13_gram1260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1259_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1260_run (by decide +kernel)

private def box17503_13_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1259_right.bind (run row17503Orientation.signs 3 0x91a4a9818031))).map Grid.toRows)
private def box17503_13_gram1261_run0 : Option (Grid 11) := box17503_13_gram1261_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1261_run0_eq : (box17503_13_gram1259_right.bind (run row17503Orientation.signs 3 0x91a4a9818031)) = box17503_13_gram1261_run0 := by decide +kernel

private theorem box17503_13_gram1261_run : box17503_13_gram1259_right.bind (run row17503Orientation.signs 3 0x91a4a9818031) = box17503_13_gram1261_run0 :=
  box17503_13_gram1261_run0_eq

private def box17503_13_gram1261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1261_run0 0 0 1 10 (187858038704699) false).map Grid.toRows)
private def box17503_13_gram1261_left : Option (Grid 11) := box17503_13_gram1261_leftRows.map Grid.ofRows
private theorem box17503_13_gram1261_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1261_run0 0 0 1 10 (187858038704699) false = box17503_13_gram1261_left := by decide +kernel

private def box17503_13_gram1261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1261_run0 0 0 1 10 (187858038704699) true).map Grid.toRows)
private def box17503_13_gram1261_right : Option (Grid 11) := box17503_13_gram1261_rightRows.map Grid.ofRows
private theorem box17503_13_gram1261_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1261_run0 0 0 1 10 (187858038704699) true = box17503_13_gram1261_right := by decide +kernel

private def box17503_13_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1261_left.bind (run row17503Orientation.signs 6 0x9081904191a440a1a981a081))).map Grid.toRows)
private def box17503_13_gram1262_run0 : Option (Grid 11) := box17503_13_gram1262_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1262_run0_eq : (box17503_13_gram1261_left.bind (run row17503Orientation.signs 6 0x9081904191a440a1a981a081)) = box17503_13_gram1262_run0 := by decide +kernel

private theorem box17503_13_gram1262_run : box17503_13_gram1261_left.bind (run row17503Orientation.signs 6 0x9081904191a440a1a981a081) = box17503_13_gram1262_run0 :=
  box17503_13_gram1262_run0_eq

private def box17503_13_gram1262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1262_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram1262_left : Option (Grid 11) := box17503_13_gram1262_leftRows.map Grid.ofRows
private theorem box17503_13_gram1262_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1262_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram1262_left := by decide +kernel

private def box17503_13_gram1262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1262_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram1262_right : Option (Grid 11) := box17503_13_gram1262_rightRows.map Grid.ofRows
private theorem box17503_13_gram1262_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1262_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram1262_right := by decide +kernel

private def box17503_13_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1262_left.bind (run row17503Orientation.signs 8 0x21a0a28582a0a2856052908182a0a25050a891a487a1a980))).map Grid.toRows)
private def box17503_13_gram1263_run0 : Option (Grid 11) := box17503_13_gram1263_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1263_run0_eq : (box17503_13_gram1262_left.bind (run row17503Orientation.signs 8 0x21a0a28582a0a2856052908182a0a25050a891a487a1a980)) = box17503_13_gram1263_run0 := by decide +kernel

private def box17503_13_gram1263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1263_run0.bind (run row17503Orientation.signs 4 0x21a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram1263_run8 : Option (Grid 11) := box17503_13_gram1263_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1263_run8_eq : (box17503_13_gram1263_run0.bind (run row17503Orientation.signs 4 0x21a0a28582a0a285)) = box17503_13_gram1263_run8 := by decide +kernel

private theorem box17503_13_gram1263_run : box17503_13_gram1262_left.bind (run row17503Orientation.signs 12 0x21a0a28582a0a2856052908182a0a25050a891a487a1a980) = box17503_13_gram1263_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x21a0a28582a0a2856052908182a0a25050a891a487a1a980 box17503_13_gram1263_run0_eq (box17503_13_gram1263_run8_eq)

private def box17503_13_gram1263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1263_run8 0 0 1 8 (92036397290824) false).map Grid.toRows)
private def box17503_13_gram1263_left : Option (Grid 11) := box17503_13_gram1263_leftRows.map Grid.ofRows
private theorem box17503_13_gram1263_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1263_run8 0 0 1 8 (92036397290824) false = box17503_13_gram1263_left := by decide +kernel

private def box17503_13_gram1263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1263_run8 0 0 1 8 (92036397290824) true).map Grid.toRows)
private def box17503_13_gram1263_right : Option (Grid 11) := box17503_13_gram1263_rightRows.map Grid.ofRows
private theorem box17503_13_gram1263_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1263_run8 0 0 1 8 (92036397290824) true = box17503_13_gram1263_right := by decide +kernel

private def box17503_13_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1263_left.bind (run row17503Orientation.signs 8 0x209690a460946084a9439052938143819281408184a092a082a021a0a98095806480a92086a79076918487a384a192a19781a381a081908170818031a980))).map Grid.toRows)
private def box17503_13_gram1264_run0 : Option (Grid 11) := box17503_13_gram1264_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1264_run0_eq : (box17503_13_gram1263_left.bind (run row17503Orientation.signs 8 0x209690a460946084a9439052938143819281408184a092a082a021a0a98095806480a92086a79076918487a384a192a19781a381a081908170818031a980)) = box17503_13_gram1264_run0 := by decide +kernel

private def box17503_13_gram1264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1264_run0.bind (run row17503Orientation.signs 8 0x209690a460946084a9439052938143819281408184a092a082a021a0a98095806480a92086a79076918487a384a1))).map Grid.toRows)
private def box17503_13_gram1264_run8 : Option (Grid 11) := box17503_13_gram1264_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1264_run8_eq : (box17503_13_gram1264_run0.bind (run row17503Orientation.signs 8 0x209690a460946084a9439052938143819281408184a092a082a021a0a98095806480a92086a79076918487a384a1)) = box17503_13_gram1264_run8 := by decide +kernel

private def box17503_13_gram1264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1264_run8.bind (run row17503Orientation.signs 8 0x209690a460946084a9439052938143819281408184a092a082a021a0a980))).map Grid.toRows)
private def box17503_13_gram1264_run16 : Option (Grid 11) := box17503_13_gram1264_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1264_run16_eq : (box17503_13_gram1264_run8.bind (run row17503Orientation.signs 8 0x209690a460946084a9439052938143819281408184a092a082a021a0a980)) = box17503_13_gram1264_run16 := by decide +kernel

private def box17503_13_gram1264_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1264_run16.bind (run row17503Orientation.signs 7 0x209690a460946084a94390529381))).map Grid.toRows)
private def box17503_13_gram1264_run24 : Option (Grid 11) := box17503_13_gram1264_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1264_run24_eq : (box17503_13_gram1264_run16.bind (run row17503Orientation.signs 7 0x209690a460946084a94390529381)) = box17503_13_gram1264_run24 := by decide +kernel

private theorem box17503_13_gram1264_run : box17503_13_gram1263_left.bind (run row17503Orientation.signs 31 0x209690a460946084a9439052938143819281408184a092a082a021a0a98095806480a92086a79076918487a384a192a19781a381a081908170818031a980) = box17503_13_gram1264_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x209690a460946084a9439052938143819281408184a092a082a021a0a98095806480a92086a79076918487a384a192a19781a381a081908170818031a980 box17503_13_gram1264_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x209690a460946084a9439052938143819281408184a092a082a021a0a98095806480a92086a79076918487a384a1 box17503_13_gram1264_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x209690a460946084a9439052938143819281408184a092a082a021a0a980 box17503_13_gram1264_run16_eq (box17503_13_gram1264_run24_eq)))

def box17503_13_gram1264 : Tree 11 := .close 31 0x209690a460946084a9439052938143819281408184a092a082a021a0a98095806480a92086a79076918487a384a192a19781a381a081908170818031a980
private theorem box17503_13_gram1264_checked : box17503_13_gram1264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1263_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1264_run (by decide +kernel)

private def box17503_13_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1263_right.bind (run row17503Orientation.signs 8 0xa2404296a28592a1408182a042a0648086a791a487a184a18031a980))).map Grid.toRows)
private def box17503_13_gram1265_run0 : Option (Grid 11) := box17503_13_gram1265_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1265_run0_eq : (box17503_13_gram1263_right.bind (run row17503Orientation.signs 8 0xa2404296a28592a1408182a042a0648086a791a487a184a18031a980)) = box17503_13_gram1265_run0 := by decide +kernel

private def box17503_13_gram1265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1265_run0.bind (run row17503Orientation.signs 6 0xa2404296a28592a1408182a0))).map Grid.toRows)
private def box17503_13_gram1265_run8 : Option (Grid 11) := box17503_13_gram1265_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1265_run8_eq : (box17503_13_gram1265_run0.bind (run row17503Orientation.signs 6 0xa2404296a28592a1408182a0)) = box17503_13_gram1265_run8 := by decide +kernel

private theorem box17503_13_gram1265_run : box17503_13_gram1263_right.bind (run row17503Orientation.signs 14 0xa2404296a28592a1408182a042a0648086a791a487a184a18031a980) = box17503_13_gram1265_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa2404296a28592a1408182a042a0648086a791a487a184a18031a980 box17503_13_gram1265_run0_eq (box17503_13_gram1265_run8_eq)

def box17503_13_gram1265 : Tree 11 := .close 14 0xa2404296a28592a1408182a042a0648086a791a487a184a18031a980
private theorem box17503_13_gram1265_checked : box17503_13_gram1265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1263_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1265_run (by decide +kernel)

def box17503_13_gram1263 : Tree 11 := .split 12 0x21a0a28582a0a2856052908182a0a25050a891a487a1a980 1 8 (92036397290824) box17503_13_gram1264 box17503_13_gram1265
private theorem box17503_13_gram1263_checked : box17503_13_gram1263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1262_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1263_run box17503_13_gram1263_left_eq box17503_13_gram1263_right_eq box17503_13_gram1264_checked box17503_13_gram1265_checked

private def box17503_13_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1262_right.bind (run row17503Orientation.signs 8 0x905292a1a98190819580918095a891a490a4905292a121a0a980a920a28592859184906292a1908184a082a021a0a9809580a285918460529081408184a082a050a8a28591a440a1a08182a0a980))).map Grid.toRows)
private def box17503_13_gram1266_run0 : Option (Grid 11) := box17503_13_gram1266_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1266_run0_eq : (box17503_13_gram1262_right.bind (run row17503Orientation.signs 8 0x905292a1a98190819580918095a891a490a4905292a121a0a980a920a28592859184906292a1908184a082a021a0a9809580a285918460529081408184a082a050a8a28591a440a1a08182a0a980)) = box17503_13_gram1266_run0 := by decide +kernel

private def box17503_13_gram1266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1266_run0.bind (run row17503Orientation.signs 8 0x905292a1a98190819580918095a891a490a4905292a121a0a980a920a28592859184906292a1908184a082a021a0a9809580a285918460529081408184a0))).map Grid.toRows)
private def box17503_13_gram1266_run8 : Option (Grid 11) := box17503_13_gram1266_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1266_run8_eq : (box17503_13_gram1266_run0.bind (run row17503Orientation.signs 8 0x905292a1a98190819580918095a891a490a4905292a121a0a980a920a28592859184906292a1908184a082a021a0a9809580a285918460529081408184a0)) = box17503_13_gram1266_run8 := by decide +kernel

private def box17503_13_gram1266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1266_run8.bind (run row17503Orientation.signs 8 0x905292a1a98190819580918095a891a490a4905292a121a0a980a920a28592859184906292a1908184a082a021a0))).map Grid.toRows)
private def box17503_13_gram1266_run16 : Option (Grid 11) := box17503_13_gram1266_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1266_run16_eq : (box17503_13_gram1266_run8.bind (run row17503Orientation.signs 8 0x905292a1a98190819580918095a891a490a4905292a121a0a980a920a28592859184906292a1908184a082a021a0)) = box17503_13_gram1266_run16 := by decide +kernel

private def box17503_13_gram1266_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1266_run16.bind (run row17503Orientation.signs 8 0x905292a1a98190819580918095a891a490a4905292a121a0a980a920a285))).map Grid.toRows)
private def box17503_13_gram1266_run24 : Option (Grid 11) := box17503_13_gram1266_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1266_run24_eq : (box17503_13_gram1266_run16.bind (run row17503Orientation.signs 8 0x905292a1a98190819580918095a891a490a4905292a121a0a980a920a285)) = box17503_13_gram1266_run24 := by decide +kernel

private def box17503_13_gram1266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1266_run24.bind (run row17503Orientation.signs 7 0x905292a1a98190819580918095a8))).map Grid.toRows)
private def box17503_13_gram1266_run32 : Option (Grid 11) := box17503_13_gram1266_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1266_run32_eq : (box17503_13_gram1266_run24.bind (run row17503Orientation.signs 7 0x905292a1a98190819580918095a8)) = box17503_13_gram1266_run32 := by decide +kernel

private theorem box17503_13_gram1266_run : box17503_13_gram1262_right.bind (run row17503Orientation.signs 39 0x905292a1a98190819580918095a891a490a4905292a121a0a980a920a28592859184906292a1908184a082a021a0a9809580a285918460529081408184a082a050a8a28591a440a1a08182a0a980) = box17503_13_gram1266_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x905292a1a98190819580918095a891a490a4905292a121a0a980a920a28592859184906292a1908184a082a021a0a9809580a285918460529081408184a082a050a8a28591a440a1a08182a0a980 box17503_13_gram1266_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x905292a1a98190819580918095a891a490a4905292a121a0a980a920a28592859184906292a1908184a082a021a0a9809580a285918460529081408184a0 box17503_13_gram1266_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x905292a1a98190819580918095a891a490a4905292a121a0a980a920a28592859184906292a1908184a082a021a0 box17503_13_gram1266_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x905292a1a98190819580918095a891a490a4905292a121a0a980a920a285 box17503_13_gram1266_run24_eq (box17503_13_gram1266_run32_eq))))

def box17503_13_gram1266 : Tree 11 := .close 39 0x905292a1a98190819580918095a891a490a4905292a121a0a980a920a28592859184906292a1908184a082a021a0a9809580a285918460529081408184a082a050a8a28591a440a1a08182a0a980
private theorem box17503_13_gram1266_checked : box17503_13_gram1266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1262_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1266_run (by decide +kernel)

def box17503_13_gram1262 : Tree 11 := .split 6 0x9081904191a440a1a981a081 8 10 (-88835589508002) box17503_13_gram1263 box17503_13_gram1266
private theorem box17503_13_gram1262_checked : box17503_13_gram1262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1261_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1262_run box17503_13_gram1262_left_eq box17503_13_gram1262_right_eq box17503_13_gram1263_checked box17503_13_gram1266_checked

private def box17503_13_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1261_right.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381608121a0a980a2856194908191808240429691a490629271a98092a39781938190816120321091a4608442a021a0a9806480a285908182a0a28591a46052a981904184a082a0a310431050a886a791a4718387a184a140a1a981a271a041a031))).map Grid.toRows)
private def box17503_13_gram1267_run0 : Option (Grid 11) := box17503_13_gram1267_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1267_run0_eq : (box17503_13_gram1261_right.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381608121a0a980a2856194908191808240429691a490629271a98092a39781938190816120321091a4608442a021a0a9806480a285908182a0a28591a46052a981904184a082a0a310431050a886a791a4718387a184a140a1a981a271a041a031)) = box17503_13_gram1267_run0 := by decide +kernel

private def box17503_13_gram1267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1267_run0.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381608121a0a980a2856194908191808240429691a490629271a98092a39781938190816120321091a4608442a021a0a9806480a285908182a0a28591a46052a981904184a082a0a310431050a886a791a4))).map Grid.toRows)
private def box17503_13_gram1267_run8 : Option (Grid 11) := box17503_13_gram1267_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1267_run8_eq : (box17503_13_gram1267_run0.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381608121a0a980a2856194908191808240429691a490629271a98092a39781938190816120321091a4608442a021a0a9806480a285908182a0a28591a46052a981904184a082a0a310431050a886a791a4)) = box17503_13_gram1267_run8 := by decide +kernel

private def box17503_13_gram1267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1267_run8.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381608121a0a980a2856194908191808240429691a490629271a98092a39781938190816120321091a4608442a021a0a9806480a285908182a0a28591a46052a981))).map Grid.toRows)
private def box17503_13_gram1267_run16 : Option (Grid 11) := box17503_13_gram1267_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1267_run16_eq : (box17503_13_gram1267_run8.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381608121a0a980a2856194908191808240429691a490629271a98092a39781938190816120321091a4608442a021a0a9806480a285908182a0a28591a46052a981)) = box17503_13_gram1267_run16 := by decide +kernel

private def box17503_13_gram1267_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1267_run16.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381608121a0a980a2856194908191808240429691a490629271a98092a39781938190816120321091a4608442a021a0a980))).map Grid.toRows)
private def box17503_13_gram1267_run24 : Option (Grid 11) := box17503_13_gram1267_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1267_run24_eq : (box17503_13_gram1267_run16.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381608121a0a980a2856194908191808240429691a490629271a98092a39781938190816120321091a4608442a021a0a980)) = box17503_13_gram1267_run24 := by decide +kernel

private def box17503_13_gram1267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1267_run24.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381608121a0a980a2856194908191808240429691a490629271a98092a397819381))).map Grid.toRows)
private def box17503_13_gram1267_run32 : Option (Grid 11) := box17503_13_gram1267_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1267_run32_eq : (box17503_13_gram1267_run24.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381608121a0a980a2856194908191808240429691a490629271a98092a397819381)) = box17503_13_gram1267_run32 := by decide +kernel

private def box17503_13_gram1267_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1267_run32.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381608121a0a980a2856194908191808240))).map Grid.toRows)
private def box17503_13_gram1267_run40 : Option (Grid 11) := box17503_13_gram1267_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1267_run40_eq : (box17503_13_gram1267_run32.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381608121a0a980a2856194908191808240)) = box17503_13_gram1267_run40 := by decide +kernel

private def box17503_13_gram1267_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1267_run40.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381))).map Grid.toRows)
private def box17503_13_gram1267_run48 : Option (Grid 11) := box17503_13_gram1267_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1267_run48_eq : (box17503_13_gram1267_run40.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381)) = box17503_13_gram1267_run48 := by decide +kernel

private def box17503_13_gram1267_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1267_run48.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a3906292a193816081a9419180))).map Grid.toRows)
private def box17503_13_gram1267_run56 : Option (Grid 11) := box17503_13_gram1267_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1267_run56_eq : (box17503_13_gram1267_run48.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a3906292a193816081a9419180)) = box17503_13_gram1267_run56 := by decide +kernel

private def box17503_13_gram1267_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1267_run56.bind (run row17503Orientation.signs 4 0xa042408184904296))).map Grid.toRows)
private def box17503_13_gram1267_run64 : Option (Grid 11) := box17503_13_gram1267_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1267_run64_eq : (box17503_13_gram1267_run56.bind (run row17503Orientation.signs 4 0xa042408184904296)) = box17503_13_gram1267_run64 := by decide +kernel

private theorem box17503_13_gram1267_run : box17503_13_gram1261_right.bind (run row17503Orientation.signs 68 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381608121a0a980a2856194908191808240429691a490629271a98092a39781938190816120321091a4608442a021a0a9806480a285908182a0a28591a46052a981904184a082a0a310431050a886a791a4718387a184a140a1a981a271a041a031) = box17503_13_gram1267_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381608121a0a980a2856194908191808240429691a490629271a98092a39781938190816120321091a4608442a021a0a9806480a285908182a0a28591a46052a981904184a082a0a310431050a886a791a4718387a184a140a1a981a271a041a031 box17503_13_gram1267_run0_eq (run_from_eq row17503Orientation.signs 8 52 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381608121a0a980a2856194908191808240429691a490629271a98092a39781938190816120321091a4608442a021a0a9806480a285908182a0a28591a46052a981904184a082a0a310431050a886a791a4 box17503_13_gram1267_run8_eq (run_from_eq row17503Orientation.signs 8 44 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381608121a0a980a2856194908191808240429691a490629271a98092a39781938190816120321091a4608442a021a0a9806480a285908182a0a28591a46052a981 box17503_13_gram1267_run16_eq (run_from_eq row17503Orientation.signs 8 36 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381608121a0a980a2856194908191808240429691a490629271a98092a39781938190816120321091a4608442a021a0a980 box17503_13_gram1267_run24_eq (run_from_eq row17503Orientation.signs 8 28 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381608121a0a980a2856194908191808240429691a490629271a98092a397819381 box17503_13_gram1267_run32_eq (run_from_eq row17503Orientation.signs 8 20 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381608121a0a980a2856194908191808240 box17503_13_gram1267_run40_eq (run_from_eq row17503Orientation.signs 8 12 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381 box17503_13_gram1267_run48_eq (run_from_eq row17503Orientation.signs 8 4 0xa042408184904296a28592a3906292a193816081a9419180 box17503_13_gram1267_run56_eq (box17503_13_gram1267_run64_eq))))))))

def box17503_13_gram1267 : Tree 11 := .close 68 0xa042408184904296a28592a3906292a193816081a94191808240324061203210429692a390629381608121a0a980a2856194908191808240429691a490629271a98092a39781938190816120321091a4608442a021a0a9806480a285908182a0a28591a46052a981904184a082a0a310431050a886a791a4718387a184a140a1a981a271a041a031
private theorem box17503_13_gram1267_checked : box17503_13_gram1267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1261_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1267_run (by decide +kernel)

def box17503_13_gram1261 : Tree 11 := .split 3 0x91a4a9818031 1 10 (187858038704699) box17503_13_gram1262 box17503_13_gram1267
private theorem box17503_13_gram1261_checked : box17503_13_gram1261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1259_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1261_run box17503_13_gram1261_left_eq box17503_13_gram1261_right_eq box17503_13_gram1262_checked box17503_13_gram1267_checked

def box17503_13_gram1259 : Tree 11 := .split 0 0x0 1 8 (80014236450439) box17503_13_gram1260 box17503_13_gram1261
private theorem box17503_13_gram1259_checked : box17503_13_gram1259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1258_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1259_run box17503_13_gram1259_left_eq box17503_13_gram1259_right_eq box17503_13_gram1260_checked box17503_13_gram1261_checked

private def box17503_13_gram1268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1258_right.bind (run row17503Orientation.signs 4 0x84a0431040a1a081))).map Grid.toRows)
private def box17503_13_gram1268_run0 : Option (Grid 11) := box17503_13_gram1268_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1268_run0_eq : (box17503_13_gram1258_right.bind (run row17503Orientation.signs 4 0x84a0431040a1a081)) = box17503_13_gram1268_run0 := by decide +kernel

private theorem box17503_13_gram1268_run : box17503_13_gram1258_right.bind (run row17503Orientation.signs 4 0x84a0431040a1a081) = box17503_13_gram1268_run0 :=
  box17503_13_gram1268_run0_eq

private def box17503_13_gram1268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1268_run0 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram1268_left : Option (Grid 11) := box17503_13_gram1268_leftRows.map Grid.ofRows
private theorem box17503_13_gram1268_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1268_run0 0 0 1 8 (80014236450439) false = box17503_13_gram1268_left := by decide +kernel

private def box17503_13_gram1268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1268_run0 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram1268_right : Option (Grid 11) := box17503_13_gram1268_rightRows.map Grid.ofRows
private theorem box17503_13_gram1268_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1268_run0 0 0 1 8 (80014236450439) true = box17503_13_gram1268_right := by decide +kernel

private def box17503_13_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1268_left.bind (run row17503Orientation.signs 8 0x5092958290529281908180419231403184a082a032a021a0958050a8a2859384918490844381904180418431403184a082a0a250a310431050a84381a081408184318031))).map Grid.toRows)
private def box17503_13_gram1269_run0 : Option (Grid 11) := box17503_13_gram1269_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1269_run0_eq : (box17503_13_gram1268_left.bind (run row17503Orientation.signs 8 0x5092958290529281908180419231403184a082a032a021a0958050a8a2859384918490844381904180418431403184a082a0a250a310431050a84381a081408184318031)) = box17503_13_gram1269_run0 := by decide +kernel

private def box17503_13_gram1269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1269_run0.bind (run row17503Orientation.signs 8 0x5092958290529281908180419231403184a082a032a021a0958050a8a2859384918490844381904180418431403184a082a0a250))).map Grid.toRows)
private def box17503_13_gram1269_run8 : Option (Grid 11) := box17503_13_gram1269_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1269_run8_eq : (box17503_13_gram1269_run0.bind (run row17503Orientation.signs 8 0x5092958290529281908180419231403184a082a032a021a0958050a8a2859384918490844381904180418431403184a082a0a250)) = box17503_13_gram1269_run8 := by decide +kernel

private def box17503_13_gram1269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1269_run8.bind (run row17503Orientation.signs 8 0x5092958290529281908180419231403184a082a032a021a0958050a8a285938491849084))).map Grid.toRows)
private def box17503_13_gram1269_run16 : Option (Grid 11) := box17503_13_gram1269_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1269_run16_eq : (box17503_13_gram1269_run8.bind (run row17503Orientation.signs 8 0x5092958290529281908180419231403184a082a032a021a0958050a8a285938491849084)) = box17503_13_gram1269_run16 := by decide +kernel

private def box17503_13_gram1269_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1269_run16.bind (run row17503Orientation.signs 8 0x5092958290529281908180419231403184a082a0))).map Grid.toRows)
private def box17503_13_gram1269_run24 : Option (Grid 11) := box17503_13_gram1269_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1269_run24_eq : (box17503_13_gram1269_run16.bind (run row17503Orientation.signs 8 0x5092958290529281908180419231403184a082a0)) = box17503_13_gram1269_run24 := by decide +kernel

private def box17503_13_gram1269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1269_run24.bind (run row17503Orientation.signs 2 0x50929582))).map Grid.toRows)
private def box17503_13_gram1269_run32 : Option (Grid 11) := box17503_13_gram1269_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1269_run32_eq : (box17503_13_gram1269_run24.bind (run row17503Orientation.signs 2 0x50929582)) = box17503_13_gram1269_run32 := by decide +kernel

private theorem box17503_13_gram1269_run : box17503_13_gram1268_left.bind (run row17503Orientation.signs 34 0x5092958290529281908180419231403184a082a032a021a0958050a8a2859384918490844381904180418431403184a082a0a250a310431050a84381a081408184318031) = box17503_13_gram1269_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x5092958290529281908180419231403184a082a032a021a0958050a8a2859384918490844381904180418431403184a082a0a250a310431050a84381a081408184318031 box17503_13_gram1269_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x5092958290529281908180419231403184a082a032a021a0958050a8a2859384918490844381904180418431403184a082a0a250 box17503_13_gram1269_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x5092958290529281908180419231403184a082a032a021a0958050a8a285938491849084 box17503_13_gram1269_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x5092958290529281908180419231403184a082a0 box17503_13_gram1269_run24_eq (box17503_13_gram1269_run32_eq))))

def box17503_13_gram1269 : Tree 11 := .close 34 0x5092958290529281908180419231403184a082a032a021a0958050a8a2859384918490844381904180418431403184a082a0a250a310431050a84381a081408184318031
private theorem box17503_13_gram1269_checked : box17503_13_gram1269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1268_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1269_run (by decide +kernel)

private def box17503_13_gram1270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1268_right.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a0818031))).map Grid.toRows)
private def box17503_13_gram1270_run0 : Option (Grid 11) := box17503_13_gram1270_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1270_run0_eq : (box17503_13_gram1268_right.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a0818031)) = box17503_13_gram1270_run0 := by decide +kernel

private theorem box17503_13_gram1270_run : box17503_13_gram1268_right.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a0818031) = box17503_13_gram1270_run0 :=
  box17503_13_gram1270_run0_eq

private def box17503_13_gram1270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1270_run0 0 0 1 10 (187858038704699) false).map Grid.toRows)
private def box17503_13_gram1270_left : Option (Grid 11) := box17503_13_gram1270_leftRows.map Grid.ofRows
private theorem box17503_13_gram1270_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1270_run0 0 0 1 10 (187858038704699) false = box17503_13_gram1270_left := by decide +kernel

private def box17503_13_gram1270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1270_run0 0 0 1 10 (187858038704699) true).map Grid.toRows)
private def box17503_13_gram1270_right : Option (Grid 11) := box17503_13_gram1270_rightRows.map Grid.ofRows
private theorem box17503_13_gram1270_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1270_run0 0 0 1 10 (187858038704699) true = box17503_13_gram1270_right := by decide +kernel

private def box17503_13_gram1271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1270_left.bind (run row17503Orientation.signs 8 0x809490a2905292a3a9439381a9809580a28591849084438184a082a032a0a310431050a890a440a1a081))).map Grid.toRows)
private def box17503_13_gram1271_run0 : Option (Grid 11) := box17503_13_gram1271_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1271_run0_eq : (box17503_13_gram1270_left.bind (run row17503Orientation.signs 8 0x809490a2905292a3a9439381a9809580a28591849084438184a082a032a0a310431050a890a440a1a081)) = box17503_13_gram1271_run0 := by decide +kernel

private def box17503_13_gram1271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1271_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a3a9439381a9809580a28591849084438184a0))).map Grid.toRows)
private def box17503_13_gram1271_run8 : Option (Grid 11) := box17503_13_gram1271_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1271_run8_eq : (box17503_13_gram1271_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a3a9439381a9809580a28591849084438184a0)) = box17503_13_gram1271_run8 := by decide +kernel

private def box17503_13_gram1271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1271_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a3a943))).map Grid.toRows)
private def box17503_13_gram1271_run16 : Option (Grid 11) := box17503_13_gram1271_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1271_run16_eq : (box17503_13_gram1271_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a3a943)) = box17503_13_gram1271_run16 := by decide +kernel

private theorem box17503_13_gram1271_run : box17503_13_gram1270_left.bind (run row17503Orientation.signs 21 0x809490a2905292a3a9439381a9809580a28591849084438184a082a032a0a310431050a890a440a1a081) = box17503_13_gram1271_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a3a9439381a9809580a28591849084438184a082a032a0a310431050a890a440a1a081 box17503_13_gram1271_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a3a9439381a9809580a28591849084438184a0 box17503_13_gram1271_run8_eq (box17503_13_gram1271_run16_eq))

def box17503_13_gram1271 : Tree 11 := .close 21 0x809490a2905292a3a9439381a9809580a28591849084438184a082a032a0a310431050a890a440a1a081
private theorem box17503_13_gram1271_checked : box17503_13_gram1271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1270_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1271_run (by decide +kernel)

private def box17503_13_gram1272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1270_right.bind (run row17503Orientation.signs 8 0x908490a28490a9409052908195a392a3a94393a891a4a943a98093819081904153a8a28591844381843184a082a032a0a310431050a840a1a041))).map Grid.toRows)
private def box17503_13_gram1272_run0 : Option (Grid 11) := box17503_13_gram1272_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1272_run0_eq : (box17503_13_gram1270_right.bind (run row17503Orientation.signs 8 0x908490a28490a9409052908195a392a3a94393a891a4a943a98093819081904153a8a28591844381843184a082a032a0a310431050a840a1a041)) = box17503_13_gram1272_run0 := by decide +kernel

private def box17503_13_gram1272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1272_run0.bind (run row17503Orientation.signs 8 0x908490a28490a9409052908195a392a3a94393a891a4a943a98093819081904153a8a285918443818431))).map Grid.toRows)
private def box17503_13_gram1272_run8 : Option (Grid 11) := box17503_13_gram1272_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1272_run8_eq : (box17503_13_gram1272_run0.bind (run row17503Orientation.signs 8 0x908490a28490a9409052908195a392a3a94393a891a4a943a98093819081904153a8a285918443818431)) = box17503_13_gram1272_run8 := by decide +kernel

private def box17503_13_gram1272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1272_run8.bind (run row17503Orientation.signs 8 0x908490a28490a9409052908195a392a3a94393a891a4a943a980))).map Grid.toRows)
private def box17503_13_gram1272_run16 : Option (Grid 11) := box17503_13_gram1272_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1272_run16_eq : (box17503_13_gram1272_run8.bind (run row17503Orientation.signs 8 0x908490a28490a9409052908195a392a3a94393a891a4a943a980)) = box17503_13_gram1272_run16 := by decide +kernel

private def box17503_13_gram1272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1272_run16.bind (run row17503Orientation.signs 5 0x908490a28490a9409052))).map Grid.toRows)
private def box17503_13_gram1272_run24 : Option (Grid 11) := box17503_13_gram1272_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1272_run24_eq : (box17503_13_gram1272_run16.bind (run row17503Orientation.signs 5 0x908490a28490a9409052)) = box17503_13_gram1272_run24 := by decide +kernel

private theorem box17503_13_gram1272_run : box17503_13_gram1270_right.bind (run row17503Orientation.signs 29 0x908490a28490a9409052908195a392a3a94393a891a4a943a98093819081904153a8a28591844381843184a082a032a0a310431050a840a1a041) = box17503_13_gram1272_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x908490a28490a9409052908195a392a3a94393a891a4a943a98093819081904153a8a28591844381843184a082a032a0a310431050a840a1a041 box17503_13_gram1272_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x908490a28490a9409052908195a392a3a94393a891a4a943a98093819081904153a8a285918443818431 box17503_13_gram1272_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x908490a28490a9409052908195a392a3a94393a891a4a943a980 box17503_13_gram1272_run16_eq (box17503_13_gram1272_run24_eq)))

def box17503_13_gram1272 : Tree 11 := .close 29 0x908490a28490a9409052908195a392a3a94393a891a4a943a98093819081904153a8a28591844381843184a082a032a0a310431050a840a1a041
private theorem box17503_13_gram1272_checked : box17503_13_gram1272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1270_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1272_run (by decide +kernel)

def box17503_13_gram1270 : Tree 11 := .split 6 0xa28582a0a28582a0a0818031 1 10 (187858038704699) box17503_13_gram1271 box17503_13_gram1272
private theorem box17503_13_gram1270_checked : box17503_13_gram1270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1268_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1270_run box17503_13_gram1270_left_eq box17503_13_gram1270_right_eq box17503_13_gram1271_checked box17503_13_gram1272_checked

def box17503_13_gram1268 : Tree 11 := .split 4 0x84a0431040a1a081 1 8 (80014236450439) box17503_13_gram1269 box17503_13_gram1270
private theorem box17503_13_gram1268_checked : box17503_13_gram1268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1258_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1268_run box17503_13_gram1268_left_eq box17503_13_gram1268_right_eq box17503_13_gram1269_checked box17503_13_gram1270_checked

def box17503_13_gram1258 : Tree 11 := .split 2 0xa041a031 8 10 (-76457783358415) box17503_13_gram1259 box17503_13_gram1268
private theorem box17503_13_gram1258_checked : box17503_13_gram1258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1244_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1258_run box17503_13_gram1258_left_eq box17503_13_gram1258_right_eq box17503_13_gram1259_checked box17503_13_gram1268_checked

def box17503_13_gram1244 : Tree 11 := .split 1 0x8031 1 10 (175480232555112) box17503_13_gram1245 box17503_13_gram1258
private theorem box17503_13_gram1244_checked : box17503_13_gram1244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1240_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1244_run box17503_13_gram1244_left_eq box17503_13_gram1244_right_eq box17503_13_gram1245_checked box17503_13_gram1258_checked

def box17503_13_gram1240 : Tree 11 := .split 0 0x0 1 8 (55969914769670) box17503_13_gram1241 box17503_13_gram1244
private theorem box17503_13_gram1240_checked : box17503_13_gram1240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1239_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1240_run box17503_13_gram1240_left_eq box17503_13_gram1240_right_eq box17503_13_gram1241_checked box17503_13_gram1244_checked

private theorem box17503_13_gram1273_run : box17503_13_gram1239_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1239_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1239_right

private def box17503_13_gram1273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1239_right 0 0 1 8 (55969914769670) false).map Grid.toRows)
private def box17503_13_gram1273_left : Option (Grid 11) := box17503_13_gram1273_leftRows.map Grid.ofRows
private theorem box17503_13_gram1273_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1239_right 0 0 1 8 (55969914769670) false = box17503_13_gram1273_left := by decide +kernel

private def box17503_13_gram1273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1239_right 0 0 1 8 (55969914769670) true).map Grid.toRows)
private def box17503_13_gram1273_right : Option (Grid 11) := box17503_13_gram1273_rightRows.map Grid.ofRows
private theorem box17503_13_gram1273_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1239_right 0 0 1 8 (55969914769670) true = box17503_13_gram1273_right := by decide +kernel

private def box17503_13_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1273_left.bind (run row17503Orientation.signs 7 0x8041403184a043a040a1a381a081))).map Grid.toRows)
private def box17503_13_gram1274_run0 : Option (Grid 11) := box17503_13_gram1274_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1274_run0_eq : (box17503_13_gram1273_left.bind (run row17503Orientation.signs 7 0x8041403184a043a040a1a381a081)) = box17503_13_gram1274_run0 := by decide +kernel

private theorem box17503_13_gram1274_run : box17503_13_gram1273_left.bind (run row17503Orientation.signs 7 0x8041403184a043a040a1a381a081) = box17503_13_gram1274_run0 :=
  box17503_13_gram1274_run0_eq

def box17503_13_gram1274 : Tree 11 := .close 7 0x8041403184a043a040a1a381a081
private theorem box17503_13_gram1274_checked : box17503_13_gram1274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1273_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1274_run (by decide +kernel)

private def box17503_13_gram1275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1273_right.bind (run row17503Orientation.signs 8 0x40314381904184a04310403143109184438184a040a1a081a0838031))).map Grid.toRows)
private def box17503_13_gram1275_run0 : Option (Grid 11) := box17503_13_gram1275_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1275_run0_eq : (box17503_13_gram1273_right.bind (run row17503Orientation.signs 8 0x40314381904184a04310403143109184438184a040a1a081a0838031)) = box17503_13_gram1275_run0 := by decide +kernel

private def box17503_13_gram1275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1275_run0.bind (run row17503Orientation.signs 6 0x40314381904184a043104031))).map Grid.toRows)
private def box17503_13_gram1275_run8 : Option (Grid 11) := box17503_13_gram1275_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1275_run8_eq : (box17503_13_gram1275_run0.bind (run row17503Orientation.signs 6 0x40314381904184a043104031)) = box17503_13_gram1275_run8 := by decide +kernel

private theorem box17503_13_gram1275_run : box17503_13_gram1273_right.bind (run row17503Orientation.signs 14 0x40314381904184a04310403143109184438184a040a1a081a0838031) = box17503_13_gram1275_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x40314381904184a04310403143109184438184a040a1a081a0838031 box17503_13_gram1275_run0_eq (box17503_13_gram1275_run8_eq)

private def box17503_13_gram1275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1275_run8 0 0 1 10 (175480232555112) false).map Grid.toRows)
private def box17503_13_gram1275_left : Option (Grid 11) := box17503_13_gram1275_leftRows.map Grid.ofRows
private theorem box17503_13_gram1275_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1275_run8 0 0 1 10 (175480232555112) false = box17503_13_gram1275_left := by decide +kernel

private def box17503_13_gram1275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1275_run8 0 0 1 10 (175480232555112) true).map Grid.toRows)
private def box17503_13_gram1275_right : Option (Grid 11) := box17503_13_gram1275_rightRows.map Grid.ofRows
private theorem box17503_13_gram1275_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1275_run8 0 0 1 10 (175480232555112) true = box17503_13_gram1275_right := by decide +kernel

private def box17503_13_gram1276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1275_left.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a38021304310321050a8a28593849184908481434381a04180418431403184a082a021a0a180a8404310a2104381a08180418431403184a081a02130431032104381a0818041403184a081a021a04310a08140314310))).map Grid.toRows)
private def box17503_13_gram1276_run0 : Option (Grid 11) := box17503_13_gram1276_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1276_run0_eq : (box17503_13_gram1275_left.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a38021304310321050a8a28593849184908481434381a04180418431403184a082a021a0a180a8404310a2104381a08180418431403184a081a02130431032104381a0818041403184a081a021a04310a08140314310)) = box17503_13_gram1276_run0 := by decide +kernel

private def box17503_13_gram1276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1276_run0.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a38021304310321050a8a28593849184908481434381a04180418431403184a082a021a0a180a8404310a2104381a08180418431403184a081a02130431032104381a0818041))).map Grid.toRows)
private def box17503_13_gram1276_run8 : Option (Grid 11) := box17503_13_gram1276_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1276_run8_eq : (box17503_13_gram1276_run0.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a38021304310321050a8a28593849184908481434381a04180418431403184a082a021a0a180a8404310a2104381a08180418431403184a081a02130431032104381a0818041)) = box17503_13_gram1276_run8 := by decide +kernel

private def box17503_13_gram1276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1276_run8.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a38021304310321050a8a28593849184908481434381a04180418431403184a082a021a0a180a8404310a2104381a081804184314031))).map Grid.toRows)
private def box17503_13_gram1276_run16 : Option (Grid 11) := box17503_13_gram1276_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1276_run16_eq : (box17503_13_gram1276_run8.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a38021304310321050a8a28593849184908481434381a04180418431403184a082a021a0a180a8404310a2104381a081804184314031)) = box17503_13_gram1276_run16 := by decide +kernel

private def box17503_13_gram1276_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1276_run16.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a38021304310321050a8a28593849184908481434381a04180418431403184a082a021a0a180))).map Grid.toRows)
private def box17503_13_gram1276_run24 : Option (Grid 11) := box17503_13_gram1276_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1276_run24_eq : (box17503_13_gram1276_run16.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a38021304310321050a8a28593849184908481434381a04180418431403184a082a021a0a180)) = box17503_13_gram1276_run24 := by decide +kernel

private def box17503_13_gram1276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1276_run24.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a38021304310321050a8a28593849184908481434381))).map Grid.toRows)
private def box17503_13_gram1276_run32 : Option (Grid 11) := box17503_13_gram1276_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1276_run32_eq : (box17503_13_gram1276_run24.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a38021304310321050a8a28593849184908481434381)) = box17503_13_gram1276_run32 := by decide +kernel

private def box17503_13_gram1276_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1276_run32.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a38021304310))).map Grid.toRows)
private def box17503_13_gram1276_run40 : Option (Grid 11) := box17503_13_gram1276_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1276_run40_eq : (box17503_13_gram1276_run32.bind (run row17503Orientation.signs 8 0x90849052804184319231403184a032a021a09580a38021304310)) = box17503_13_gram1276_run40 := by decide +kernel

private def box17503_13_gram1276_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1276_run40.bind (run row17503Orientation.signs 5 0x90849052804184319231))).map Grid.toRows)
private def box17503_13_gram1276_run48 : Option (Grid 11) := box17503_13_gram1276_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1276_run48_eq : (box17503_13_gram1276_run40.bind (run row17503Orientation.signs 5 0x90849052804184319231)) = box17503_13_gram1276_run48 := by decide +kernel

private theorem box17503_13_gram1276_run : box17503_13_gram1275_left.bind (run row17503Orientation.signs 53 0x90849052804184319231403184a032a021a09580a38021304310321050a8a28593849184908481434381a04180418431403184a082a021a0a180a8404310a2104381a08180418431403184a081a02130431032104381a0818041403184a081a021a04310a08140314310) = box17503_13_gram1276_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x90849052804184319231403184a032a021a09580a38021304310321050a8a28593849184908481434381a04180418431403184a082a021a0a180a8404310a2104381a08180418431403184a081a02130431032104381a0818041403184a081a021a04310a08140314310 box17503_13_gram1276_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x90849052804184319231403184a032a021a09580a38021304310321050a8a28593849184908481434381a04180418431403184a082a021a0a180a8404310a2104381a08180418431403184a081a02130431032104381a0818041 box17503_13_gram1276_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x90849052804184319231403184a032a021a09580a38021304310321050a8a28593849184908481434381a04180418431403184a082a021a0a180a8404310a2104381a081804184314031 box17503_13_gram1276_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x90849052804184319231403184a032a021a09580a38021304310321050a8a28593849184908481434381a04180418431403184a082a021a0a180 box17503_13_gram1276_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x90849052804184319231403184a032a021a09580a38021304310321050a8a28593849184908481434381 box17503_13_gram1276_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x90849052804184319231403184a032a021a09580a38021304310 box17503_13_gram1276_run40_eq (box17503_13_gram1276_run48_eq))))))

def box17503_13_gram1276 : Tree 11 := .close 53 0x90849052804184319231403184a032a021a09580a38021304310321050a8a28593849184908481434381a04180418431403184a082a021a0a180a8404310a2104381a08180418431403184a081a02130431032104381a0818041403184a081a021a04310a08140314310
private theorem box17503_13_gram1276_checked : box17503_13_gram1276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1275_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1276_run (by decide +kernel)

private def box17503_13_gram1277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1275_right.bind (run row17503Orientation.signs 8 0x403143104381403184a0a3104310a041))).map Grid.toRows)
private def box17503_13_gram1277_run0 : Option (Grid 11) := box17503_13_gram1277_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1277_run0_eq : (box17503_13_gram1275_right.bind (run row17503Orientation.signs 8 0x403143104381403184a0a3104310a041)) = box17503_13_gram1277_run0 := by decide +kernel

private theorem box17503_13_gram1277_run : box17503_13_gram1275_right.bind (run row17503Orientation.signs 8 0x403143104381403184a0a3104310a041) = box17503_13_gram1277_run0 :=
  box17503_13_gram1277_run0_eq

private def box17503_13_gram1277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1277_run0 0 0 8 10 (-26946558760065) false).map Grid.toRows)
private def box17503_13_gram1277_left : Option (Grid 11) := box17503_13_gram1277_leftRows.map Grid.ofRows
private theorem box17503_13_gram1277_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1277_run0 0 0 8 10 (-26946558760065) false = box17503_13_gram1277_left := by decide +kernel

private def box17503_13_gram1277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1277_run0 0 0 8 10 (-26946558760065) true).map Grid.toRows)
private def box17503_13_gram1277_right : Option (Grid 11) := box17503_13_gram1277_rightRows.map Grid.ofRows
private theorem box17503_13_gram1277_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1277_run0 0 0 8 10 (-26946558760065) true = box17503_13_gram1277_right := by decide +kernel

private def box17503_13_gram1278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1277_left.bind (run row17503Orientation.signs 8 0x214042a0a980431040314310a2859184908443818431403184a082a04310a28543818041403184a082a04310a28543818041403184a082a04310a28543818041403184a082a0431080414031431040314310))).map Grid.toRows)
private def box17503_13_gram1278_run0 : Option (Grid 11) := box17503_13_gram1278_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1278_run0_eq : (box17503_13_gram1277_left.bind (run row17503Orientation.signs 8 0x214042a0a980431040314310a2859184908443818431403184a082a04310a28543818041403184a082a04310a28543818041403184a082a04310a28543818041403184a082a0431080414031431040314310)) = box17503_13_gram1278_run0 := by decide +kernel

private def box17503_13_gram1278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1278_run0.bind (run row17503Orientation.signs 8 0x214042a0a980431040314310a2859184908443818431403184a082a04310a28543818041403184a082a04310a28543818041403184a082a04310a285438180414031))).map Grid.toRows)
private def box17503_13_gram1278_run8 : Option (Grid 11) := box17503_13_gram1278_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1278_run8_eq : (box17503_13_gram1278_run0.bind (run row17503Orientation.signs 8 0x214042a0a980431040314310a2859184908443818431403184a082a04310a28543818041403184a082a04310a28543818041403184a082a04310a285438180414031)) = box17503_13_gram1278_run8 := by decide +kernel

private def box17503_13_gram1278_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1278_run8.bind (run row17503Orientation.signs 8 0x214042a0a980431040314310a2859184908443818431403184a082a04310a28543818041403184a082a04310a28543818041))).map Grid.toRows)
private def box17503_13_gram1278_run16 : Option (Grid 11) := box17503_13_gram1278_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1278_run16_eq : (box17503_13_gram1278_run8.bind (run row17503Orientation.signs 8 0x214042a0a980431040314310a2859184908443818431403184a082a04310a28543818041403184a082a04310a28543818041)) = box17503_13_gram1278_run16 := by decide +kernel

private def box17503_13_gram1278_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1278_run16.bind (run row17503Orientation.signs 8 0x214042a0a980431040314310a2859184908443818431403184a082a04310a2854381))).map Grid.toRows)
private def box17503_13_gram1278_run24 : Option (Grid 11) := box17503_13_gram1278_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1278_run24_eq : (box17503_13_gram1278_run16.bind (run row17503Orientation.signs 8 0x214042a0a980431040314310a2859184908443818431403184a082a04310a2854381)) = box17503_13_gram1278_run24 := by decide +kernel

private def box17503_13_gram1278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1278_run24.bind (run row17503Orientation.signs 8 0x214042a0a980431040314310a28591849084))).map Grid.toRows)
private def box17503_13_gram1278_run32 : Option (Grid 11) := box17503_13_gram1278_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1278_run32_eq : (box17503_13_gram1278_run24.bind (run row17503Orientation.signs 8 0x214042a0a980431040314310a28591849084)) = box17503_13_gram1278_run32 := by decide +kernel

private def box17503_13_gram1278_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1278_run32.bind (run row17503Orientation.signs 1 0x2140))).map Grid.toRows)
private def box17503_13_gram1278_run40 : Option (Grid 11) := box17503_13_gram1278_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1278_run40_eq : (box17503_13_gram1278_run32.bind (run row17503Orientation.signs 1 0x2140)) = box17503_13_gram1278_run40 := by decide +kernel

private theorem box17503_13_gram1278_run : box17503_13_gram1277_left.bind (run row17503Orientation.signs 41 0x214042a0a980431040314310a2859184908443818431403184a082a04310a28543818041403184a082a04310a28543818041403184a082a04310a28543818041403184a082a0431080414031431040314310) = box17503_13_gram1278_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x214042a0a980431040314310a2859184908443818431403184a082a04310a28543818041403184a082a04310a28543818041403184a082a04310a28543818041403184a082a0431080414031431040314310 box17503_13_gram1278_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x214042a0a980431040314310a2859184908443818431403184a082a04310a28543818041403184a082a04310a28543818041403184a082a04310a285438180414031 box17503_13_gram1278_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x214042a0a980431040314310a2859184908443818431403184a082a04310a28543818041403184a082a04310a28543818041 box17503_13_gram1278_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x214042a0a980431040314310a2859184908443818431403184a082a04310a2854381 box17503_13_gram1278_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x214042a0a980431040314310a28591849084 box17503_13_gram1278_run32_eq (box17503_13_gram1278_run40_eq)))))

private def box17503_13_gram1278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1278_run40 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram1278_left : Option (Grid 11) := box17503_13_gram1278_leftRows.map Grid.ofRows
private theorem box17503_13_gram1278_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1278_run40 0 0 1 8 (80014236450439) false = box17503_13_gram1278_left := by decide +kernel

private def box17503_13_gram1278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1278_run40 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram1278_right : Option (Grid 11) := box17503_13_gram1278_rightRows.map Grid.ofRows
private theorem box17503_13_gram1278_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1278_run40 0 0 1 8 (80014236450439) true = box17503_13_gram1278_right := by decide +kernel

private def box17503_13_gram1279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1278_left.bind (run row17503Orientation.signs 5 0xa084a081408180418431))).map Grid.toRows)
private def box17503_13_gram1279_run0 : Option (Grid 11) := box17503_13_gram1279_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1279_run0_eq : (box17503_13_gram1278_left.bind (run row17503Orientation.signs 5 0xa084a081408180418431)) = box17503_13_gram1279_run0 := by decide +kernel

private theorem box17503_13_gram1279_run : box17503_13_gram1278_left.bind (run row17503Orientation.signs 5 0xa084a081408180418431) = box17503_13_gram1279_run0 :=
  box17503_13_gram1279_run0_eq

def box17503_13_gram1279 : Tree 11 := .close 5 0xa084a081408180418431
private theorem box17503_13_gram1279_checked : box17503_13_gram1279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1278_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1279_run (by decide +kernel)

private def box17503_13_gram1280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1278_right.bind (run row17503Orientation.signs 8 0x809490529231403184a032a0958093a850a89184a9439381438190818031))).map Grid.toRows)
private def box17503_13_gram1280_run0 : Option (Grid 11) := box17503_13_gram1280_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1280_run0_eq : (box17503_13_gram1278_right.bind (run row17503Orientation.signs 8 0x809490529231403184a032a0958093a850a89184a9439381438190818031)) = box17503_13_gram1280_run0 := by decide +kernel

private def box17503_13_gram1280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1280_run0.bind (run row17503Orientation.signs 7 0x809490529231403184a032a09580))).map Grid.toRows)
private def box17503_13_gram1280_run8 : Option (Grid 11) := box17503_13_gram1280_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1280_run8_eq : (box17503_13_gram1280_run0.bind (run row17503Orientation.signs 7 0x809490529231403184a032a09580)) = box17503_13_gram1280_run8 := by decide +kernel

private theorem box17503_13_gram1280_run : box17503_13_gram1278_right.bind (run row17503Orientation.signs 15 0x809490529231403184a032a0958093a850a89184a9439381438190818031) = box17503_13_gram1280_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490529231403184a032a0958093a850a89184a9439381438190818031 box17503_13_gram1280_run0_eq (box17503_13_gram1280_run8_eq)

def box17503_13_gram1280 : Tree 11 := .close 15 0x809490529231403184a032a0958093a850a89184a9439381438190818031
private theorem box17503_13_gram1280_checked : box17503_13_gram1280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1278_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1280_run (by decide +kernel)

def box17503_13_gram1278 : Tree 11 := .split 41 0x214042a0a980431040314310a2859184908443818431403184a082a04310a28543818041403184a082a04310a28543818041403184a082a04310a28543818041403184a082a0431080414031431040314310 1 8 (80014236450439) box17503_13_gram1279 box17503_13_gram1280
private theorem box17503_13_gram1278_checked : box17503_13_gram1278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1277_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1278_run box17503_13_gram1278_left_eq box17503_13_gram1278_right_eq box17503_13_gram1279_checked box17503_13_gram1280_checked

private def box17503_13_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1277_right.bind (run row17503Orientation.signs 8 0xa810a081a0418041403184a0a180a1404381a0818041403184a081a04310))).map Grid.toRows)
private def box17503_13_gram1281_run0 : Option (Grid 11) := box17503_13_gram1281_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1281_run0_eq : (box17503_13_gram1277_right.bind (run row17503Orientation.signs 8 0xa810a081a0418041403184a0a180a1404381a0818041403184a081a04310)) = box17503_13_gram1281_run0 := by decide +kernel

private def box17503_13_gram1281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1281_run0.bind (run row17503Orientation.signs 7 0xa810a081a0418041403184a0a180))).map Grid.toRows)
private def box17503_13_gram1281_run8 : Option (Grid 11) := box17503_13_gram1281_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1281_run8_eq : (box17503_13_gram1281_run0.bind (run row17503Orientation.signs 7 0xa810a081a0418041403184a0a180)) = box17503_13_gram1281_run8 := by decide +kernel

private theorem box17503_13_gram1281_run : box17503_13_gram1277_right.bind (run row17503Orientation.signs 15 0xa810a081a0418041403184a0a180a1404381a0818041403184a081a04310) = box17503_13_gram1281_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa810a081a0418041403184a0a180a1404381a0818041403184a081a04310 box17503_13_gram1281_run0_eq (box17503_13_gram1281_run8_eq)

def box17503_13_gram1281 : Tree 11 := .close 15 0xa810a081a0418041403184a0a180a1404381a0818041403184a081a04310
private theorem box17503_13_gram1281_checked : box17503_13_gram1281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1277_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1281_run (by decide +kernel)

def box17503_13_gram1277 : Tree 11 := .split 8 0x403143104381403184a0a3104310a041 8 10 (-26946558760065) box17503_13_gram1278 box17503_13_gram1281
private theorem box17503_13_gram1277_checked : box17503_13_gram1277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1275_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1277_run box17503_13_gram1277_left_eq box17503_13_gram1277_right_eq box17503_13_gram1278_checked box17503_13_gram1281_checked

def box17503_13_gram1275 : Tree 11 := .split 14 0x40314381904184a04310403143109184438184a040a1a081a0838031 1 10 (175480232555112) box17503_13_gram1276 box17503_13_gram1277
private theorem box17503_13_gram1275_checked : box17503_13_gram1275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1273_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1275_run box17503_13_gram1275_left_eq box17503_13_gram1275_right_eq box17503_13_gram1276_checked box17503_13_gram1277_checked

def box17503_13_gram1273 : Tree 11 := .split 0 0x0 1 8 (55969914769670) box17503_13_gram1274 box17503_13_gram1275
private theorem box17503_13_gram1273_checked : box17503_13_gram1273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1239_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1273_run box17503_13_gram1273_left_eq box17503_13_gram1273_right_eq box17503_13_gram1274_checked box17503_13_gram1275_checked

def box17503_13_gram1239 : Tree 11 := .split 1 0xa041 8 10 (-51702171059240) box17503_13_gram1240 box17503_13_gram1273
theorem box17503_13_gram1239_checked : box17503_13_gram1239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1217_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1239_run box17503_13_gram1239_left_eq box17503_13_gram1239_right_eq box17503_13_gram1240_checked box17503_13_gram1273_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

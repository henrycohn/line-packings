module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_15_gram467_run : box36653_15_gram466_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram466_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram466_left

private def box36653_15_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram466_left 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram467_left : Option (Grid 11) := box36653_15_gram467_leftRows.map Grid.ofRows
private theorem box36653_15_gram467_left_eq : splitChild? row36653Orientation.signs box36653_15_gram466_left 0 0 5 8 (-78309170554478) false = box36653_15_gram467_left := by decide +kernel

private def box36653_15_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram466_left 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram467_right : Option (Grid 11) := box36653_15_gram467_rightRows.map Grid.ofRows
private theorem box36653_15_gram467_right_eq : splitChild? row36653Orientation.signs box36653_15_gram466_left 0 0 5 8 (-78309170554478) true = box36653_15_gram467_right := by decide +kernel

private theorem box36653_15_gram468_run : box36653_15_gram467_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram467_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram467_left

private def box36653_15_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram467_left 0 0 0 5 (188816934543098) false).map Grid.toRows)
private def box36653_15_gram468_left : Option (Grid 11) := box36653_15_gram468_leftRows.map Grid.ofRows
private theorem box36653_15_gram468_left_eq : splitChild? row36653Orientation.signs box36653_15_gram467_left 0 0 0 5 (188816934543098) false = box36653_15_gram468_left := by decide +kernel

private def box36653_15_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram467_left 0 0 0 5 (188816934543098) true).map Grid.toRows)
private def box36653_15_gram468_right : Option (Grid 11) := box36653_15_gram468_rightRows.map Grid.ofRows
private theorem box36653_15_gram468_right_eq : splitChild? row36653Orientation.signs box36653_15_gram467_left 0 0 0 5 (188816934543098) true = box36653_15_gram468_right := by decide +kernel

private def box36653_15_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram468_left.bind (run row36653Orientation.signs 8 0x4051a05254a15310a285a1853180825081502150))).map Grid.toRows)
private def box36653_15_gram469_run0 : Option (Grid 11) := box36653_15_gram469_run0Rows.map Grid.ofRows
private theorem box36653_15_gram469_run0_eq : (box36653_15_gram468_left.bind (run row36653Orientation.signs 8 0x4051a05254a15310a285a1853180825081502150)) = box36653_15_gram469_run0 := by decide +kernel

private def box36653_15_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram469_run0.bind (run row36653Orientation.signs 2 0x4051a052))).map Grid.toRows)
private def box36653_15_gram469_run8 : Option (Grid 11) := box36653_15_gram469_run8Rows.map Grid.ofRows
private theorem box36653_15_gram469_run8_eq : (box36653_15_gram469_run0.bind (run row36653Orientation.signs 2 0x4051a052)) = box36653_15_gram469_run8 := by decide +kernel

private theorem box36653_15_gram469_run : box36653_15_gram468_left.bind (run row36653Orientation.signs 10 0x4051a05254a15310a285a1853180825081502150) = box36653_15_gram469_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4051a05254a15310a285a1853180825081502150 box36653_15_gram469_run0_eq (box36653_15_gram469_run8_eq)

private def box36653_15_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram469_run8 0 0 0 8 (66030530111298) false).map Grid.toRows)
private def box36653_15_gram469_left : Option (Grid 11) := box36653_15_gram469_leftRows.map Grid.ofRows
private theorem box36653_15_gram469_left_eq : splitChild? row36653Orientation.signs box36653_15_gram469_run8 0 0 0 8 (66030530111298) false = box36653_15_gram469_left := by decide +kernel

private def box36653_15_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram469_run8 0 0 0 8 (66030530111298) true).map Grid.toRows)
private def box36653_15_gram469_right : Option (Grid 11) := box36653_15_gram469_rightRows.map Grid.ofRows
private theorem box36653_15_gram469_right_eq : splitChild? row36653Orientation.signs box36653_15_gram469_run8 0 0 0 8 (66030530111298) true = box36653_15_gram469_right := by decide +kernel

private def box36653_15_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram469_left.bind (run row36653Orientation.signs 8 0x316261323261321061843162615264a03210a685a085618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_15_gram470_run0 : Option (Grid 11) := box36653_15_gram470_run0Rows.map Grid.ofRows
private theorem box36653_15_gram470_run0_eq : (box36653_15_gram469_left.bind (run row36653Orientation.signs 8 0x316261323261321061843162615264a03210a685a085618464536582408153804380318082508150)) = box36653_15_gram470_run0 := by decide +kernel

private def box36653_15_gram470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram470_run0.bind (run row36653Orientation.signs 8 0x316261323261321061843162615264a03210a685a0856184))).map Grid.toRows)
private def box36653_15_gram470_run8 : Option (Grid 11) := box36653_15_gram470_run8Rows.map Grid.ofRows
private theorem box36653_15_gram470_run8_eq : (box36653_15_gram470_run0.bind (run row36653Orientation.signs 8 0x316261323261321061843162615264a03210a685a0856184)) = box36653_15_gram470_run8 := by decide +kernel

private def box36653_15_gram470_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram470_run8.bind (run row36653Orientation.signs 4 0x3162613232613210))).map Grid.toRows)
private def box36653_15_gram470_run16 : Option (Grid 11) := box36653_15_gram470_run16Rows.map Grid.ofRows
private theorem box36653_15_gram470_run16_eq : (box36653_15_gram470_run8.bind (run row36653Orientation.signs 4 0x3162613232613210)) = box36653_15_gram470_run16 := by decide +kernel

private theorem box36653_15_gram470_run : box36653_15_gram469_left.bind (run row36653Orientation.signs 20 0x316261323261321061843162615264a03210a685a085618464536582408153804380318082508150) = box36653_15_gram470_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x316261323261321061843162615264a03210a685a085618464536582408153804380318082508150 box36653_15_gram470_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x316261323261321061843162615264a03210a685a0856184 box36653_15_gram470_run8_eq (box36653_15_gram470_run16_eq))

def box36653_15_gram470 : Tree 11 := .close 20 0x316261323261321061843162615264a03210a685a085618464536582408153804380318082508150
private theorem box36653_15_gram470_checked : box36653_15_gram470.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram469_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram470_run (by decide +kernel)

private def box36653_15_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram469_right.bind (run row36653Orientation.signs 8 0x31626132326131206184326164a06120a08360323261a3406120a08561846453a0526032548043803210a685a285658240815380318082508150))).map Grid.toRows)
private def box36653_15_gram471_run0 : Option (Grid 11) := box36653_15_gram471_run0Rows.map Grid.ofRows
private theorem box36653_15_gram471_run0_eq : (box36653_15_gram469_right.bind (run row36653Orientation.signs 8 0x31626132326131206184326164a06120a08360323261a3406120a08561846453a0526032548043803210a685a285658240815380318082508150)) = box36653_15_gram471_run0 := by decide +kernel

private def box36653_15_gram471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram471_run0.bind (run row36653Orientation.signs 8 0x31626132326131206184326164a06120a08360323261a3406120a08561846453a0526032548043803210))).map Grid.toRows)
private def box36653_15_gram471_run8 : Option (Grid 11) := box36653_15_gram471_run8Rows.map Grid.ofRows
private theorem box36653_15_gram471_run8_eq : (box36653_15_gram471_run0.bind (run row36653Orientation.signs 8 0x31626132326131206184326164a06120a08360323261a3406120a08561846453a0526032548043803210)) = box36653_15_gram471_run8 := by decide +kernel

private def box36653_15_gram471_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram471_run8.bind (run row36653Orientation.signs 8 0x31626132326131206184326164a06120a08360323261a3406120))).map Grid.toRows)
private def box36653_15_gram471_run16 : Option (Grid 11) := box36653_15_gram471_run16Rows.map Grid.ofRows
private theorem box36653_15_gram471_run16_eq : (box36653_15_gram471_run8.bind (run row36653Orientation.signs 8 0x31626132326131206184326164a06120a08360323261a3406120)) = box36653_15_gram471_run16 := by decide +kernel

private def box36653_15_gram471_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram471_run16.bind (run row36653Orientation.signs 5 0x31626132326131206184))).map Grid.toRows)
private def box36653_15_gram471_run24 : Option (Grid 11) := box36653_15_gram471_run24Rows.map Grid.ofRows
private theorem box36653_15_gram471_run24_eq : (box36653_15_gram471_run16.bind (run row36653Orientation.signs 5 0x31626132326131206184)) = box36653_15_gram471_run24 := by decide +kernel

private theorem box36653_15_gram471_run : box36653_15_gram469_right.bind (run row36653Orientation.signs 29 0x31626132326131206184326164a06120a08360323261a3406120a08561846453a0526032548043803210a685a285658240815380318082508150) = box36653_15_gram471_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x31626132326131206184326164a06120a08360323261a3406120a08561846453a0526032548043803210a685a285658240815380318082508150 box36653_15_gram471_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x31626132326131206184326164a06120a08360323261a3406120a08561846453a0526032548043803210 box36653_15_gram471_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x31626132326131206184326164a06120a08360323261a3406120 box36653_15_gram471_run16_eq (box36653_15_gram471_run24_eq)))

def box36653_15_gram471 : Tree 11 := .close 29 0x31626132326131206184326164a06120a08360323261a3406120a08561846453a0526032548043803210a685a285658240815380318082508150
private theorem box36653_15_gram471_checked : box36653_15_gram471.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram469_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram471_run (by decide +kernel)

def box36653_15_gram469 : Tree 11 := .split 10 0x4051a05254a15310a285a1853180825081502150 0 8 (66030530111298) box36653_15_gram470 box36653_15_gram471
private theorem box36653_15_gram469_checked : box36653_15_gram469.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram468_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram469_run box36653_15_gram469_left_eq box36653_15_gram469_right_eq box36653_15_gram470_checked box36653_15_gram471_checked

private def box36653_15_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram468_right.bind (run row36653Orientation.signs 5 0x53104251318081502150))).map Grid.toRows)
private def box36653_15_gram472_run0 : Option (Grid 11) := box36653_15_gram472_run0Rows.map Grid.ofRows
private theorem box36653_15_gram472_run0_eq : (box36653_15_gram468_right.bind (run row36653Orientation.signs 5 0x53104251318081502150)) = box36653_15_gram472_run0 := by decide +kernel

private theorem box36653_15_gram472_run : box36653_15_gram468_right.bind (run row36653Orientation.signs 5 0x53104251318081502150) = box36653_15_gram472_run0 :=
  box36653_15_gram472_run0_eq

private def box36653_15_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram472_run0 0 0 0 8 (66030530111298) false).map Grid.toRows)
private def box36653_15_gram472_left : Option (Grid 11) := box36653_15_gram472_leftRows.map Grid.ofRows
private theorem box36653_15_gram472_left_eq : splitChild? row36653Orientation.signs box36653_15_gram472_run0 0 0 0 8 (66030530111298) false = box36653_15_gram472_left := by decide +kernel

private def box36653_15_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram472_run0 0 0 0 8 (66030530111298) true).map Grid.toRows)
private def box36653_15_gram472_right : Option (Grid 11) := box36653_15_gram472_rightRows.map Grid.ofRows
private theorem box36653_15_gram472_right_eq : splitChild? row36653Orientation.signs box36653_15_gram472_run0 0 0 0 8 (66030530111298) true = box36653_15_gram472_right := by decide +kernel

private def box36653_15_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram472_left.bind (run row36653Orientation.signs 6 0xa0524380a285408182508150))).map Grid.toRows)
private def box36653_15_gram473_run0 : Option (Grid 11) := box36653_15_gram473_run0Rows.map Grid.ofRows
private theorem box36653_15_gram473_run0_eq : (box36653_15_gram472_left.bind (run row36653Orientation.signs 6 0xa0524380a285408182508150)) = box36653_15_gram473_run0 := by decide +kernel

private theorem box36653_15_gram473_run : box36653_15_gram472_left.bind (run row36653Orientation.signs 6 0xa0524380a285408182508150) = box36653_15_gram473_run0 :=
  box36653_15_gram473_run0_eq

private def box36653_15_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram473_run0 0 0 5 8 (-90587810997658) false).map Grid.toRows)
private def box36653_15_gram473_left : Option (Grid 11) := box36653_15_gram473_leftRows.map Grid.ofRows
private theorem box36653_15_gram473_left_eq : splitChild? row36653Orientation.signs box36653_15_gram473_run0 0 0 5 8 (-90587810997658) false = box36653_15_gram473_left := by decide +kernel

private def box36653_15_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram473_run0 0 0 5 8 (-90587810997658) true).map Grid.toRows)
private def box36653_15_gram473_right : Option (Grid 11) := box36653_15_gram473_rightRows.map Grid.ofRows
private theorem box36653_15_gram473_right_eq : splitChild? row36653Orientation.signs box36653_15_gram473_run0 0 0 5 8 (-90587810997658) true = box36653_15_gram473_right := by decide +kernel

private def box36653_15_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram473_left.bind (run row36653Orientation.signs 8 0x421042862186408681a560a4825361a2a1626032326164a0a1806120a685a285a0856184645365824081548053803280318082508150))).map Grid.toRows)
private def box36653_15_gram474_run0 : Option (Grid 11) := box36653_15_gram474_run0Rows.map Grid.ofRows
private theorem box36653_15_gram474_run0_eq : (box36653_15_gram473_left.bind (run row36653Orientation.signs 8 0x421042862186408681a560a4825361a2a1626032326164a0a1806120a685a285a0856184645365824081548053803280318082508150)) = box36653_15_gram474_run0 := by decide +kernel

private def box36653_15_gram474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram474_run0.bind (run row36653Orientation.signs 8 0x421042862186408681a560a4825361a2a1626032326164a0a1806120a685a285a08561846453))).map Grid.toRows)
private def box36653_15_gram474_run8 : Option (Grid 11) := box36653_15_gram474_run8Rows.map Grid.ofRows
private theorem box36653_15_gram474_run8_eq : (box36653_15_gram474_run0.bind (run row36653Orientation.signs 8 0x421042862186408681a560a4825361a2a1626032326164a0a1806120a685a285a08561846453)) = box36653_15_gram474_run8 := by decide +kernel

private def box36653_15_gram474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram474_run8.bind (run row36653Orientation.signs 8 0x421042862186408681a560a4825361a2a16260323261))).map Grid.toRows)
private def box36653_15_gram474_run16 : Option (Grid 11) := box36653_15_gram474_run16Rows.map Grid.ofRows
private theorem box36653_15_gram474_run16_eq : (box36653_15_gram474_run8.bind (run row36653Orientation.signs 8 0x421042862186408681a560a4825361a2a16260323261)) = box36653_15_gram474_run16 := by decide +kernel

private def box36653_15_gram474_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram474_run16.bind (run row36653Orientation.signs 3 0x421042862186))).map Grid.toRows)
private def box36653_15_gram474_run24 : Option (Grid 11) := box36653_15_gram474_run24Rows.map Grid.ofRows
private theorem box36653_15_gram474_run24_eq : (box36653_15_gram474_run16.bind (run row36653Orientation.signs 3 0x421042862186)) = box36653_15_gram474_run24 := by decide +kernel

private theorem box36653_15_gram474_run : box36653_15_gram473_left.bind (run row36653Orientation.signs 27 0x421042862186408681a560a4825361a2a1626032326164a0a1806120a685a285a0856184645365824081548053803280318082508150) = box36653_15_gram474_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x421042862186408681a560a4825361a2a1626032326164a0a1806120a685a285a0856184645365824081548053803280318082508150 box36653_15_gram474_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x421042862186408681a560a4825361a2a1626032326164a0a1806120a685a285a08561846453 box36653_15_gram474_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x421042862186408681a560a4825361a2a16260323261 box36653_15_gram474_run16_eq (box36653_15_gram474_run24_eq)))

def box36653_15_gram474 : Tree 11 := .close 27 0x421042862186408681a560a4825361a2a1626032326164a0a1806120a685a285a0856184645365824081548053803280318082508150
private theorem box36653_15_gram474_checked : box36653_15_gram474.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram473_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram474_run (by decide +kernel)

private def box36653_15_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram473_right.bind (run row36653Orientation.signs 8 0x21a5216361a2a162a142a261a180612032104286a685a285a085618460846453658240815380318082508150))).map Grid.toRows)
private def box36653_15_gram475_run0 : Option (Grid 11) := box36653_15_gram475_run0Rows.map Grid.ofRows
private theorem box36653_15_gram475_run0_eq : (box36653_15_gram473_right.bind (run row36653Orientation.signs 8 0x21a5216361a2a162a142a261a180612032104286a685a285a085618460846453658240815380318082508150)) = box36653_15_gram475_run0 := by decide +kernel

private def box36653_15_gram475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram475_run0.bind (run row36653Orientation.signs 8 0x21a5216361a2a162a142a261a180612032104286a685a285a0856184))).map Grid.toRows)
private def box36653_15_gram475_run8 : Option (Grid 11) := box36653_15_gram475_run8Rows.map Grid.ofRows
private theorem box36653_15_gram475_run8_eq : (box36653_15_gram475_run0.bind (run row36653Orientation.signs 8 0x21a5216361a2a162a142a261a180612032104286a685a285a0856184)) = box36653_15_gram475_run8 := by decide +kernel

private def box36653_15_gram475_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram475_run8.bind (run row36653Orientation.signs 6 0x21a5216361a2a162a142a261))).map Grid.toRows)
private def box36653_15_gram475_run16 : Option (Grid 11) := box36653_15_gram475_run16Rows.map Grid.ofRows
private theorem box36653_15_gram475_run16_eq : (box36653_15_gram475_run8.bind (run row36653Orientation.signs 6 0x21a5216361a2a162a142a261)) = box36653_15_gram475_run16 := by decide +kernel

private theorem box36653_15_gram475_run : box36653_15_gram473_right.bind (run row36653Orientation.signs 22 0x21a5216361a2a162a142a261a180612032104286a685a285a085618460846453658240815380318082508150) = box36653_15_gram475_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x21a5216361a2a162a142a261a180612032104286a685a285a085618460846453658240815380318082508150 box36653_15_gram475_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x21a5216361a2a162a142a261a180612032104286a685a285a0856184 box36653_15_gram475_run8_eq (box36653_15_gram475_run16_eq))

def box36653_15_gram475 : Tree 11 := .close 22 0x21a5216361a2a162a142a261a180612032104286a685a285a085618460846453658240815380318082508150
private theorem box36653_15_gram475_checked : box36653_15_gram475.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram473_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram475_run (by decide +kernel)

def box36653_15_gram473 : Tree 11 := .split 6 0xa0524380a285408182508150 5 8 (-90587810997658) box36653_15_gram474 box36653_15_gram475
private theorem box36653_15_gram473_checked : box36653_15_gram473.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram472_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram473_run box36653_15_gram473_left_eq box36653_15_gram473_right_eq box36653_15_gram474_checked box36653_15_gram475_checked

private def box36653_15_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram472_right.bind (run row36653Orientation.signs 6 0x43806120405154a1a1858150))).map Grid.toRows)
private def box36653_15_gram476_run0 : Option (Grid 11) := box36653_15_gram476_run0Rows.map Grid.ofRows
private theorem box36653_15_gram476_run0_eq : (box36653_15_gram472_right.bind (run row36653Orientation.signs 6 0x43806120405154a1a1858150)) = box36653_15_gram476_run0 := by decide +kernel

private theorem box36653_15_gram476_run : box36653_15_gram472_right.bind (run row36653Orientation.signs 6 0x43806120405154a1a1858150) = box36653_15_gram476_run0 :=
  box36653_15_gram476_run0_eq

private def box36653_15_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram476_run0 0 0 5 8 (-90587810997658) false).map Grid.toRows)
private def box36653_15_gram476_left : Option (Grid 11) := box36653_15_gram476_leftRows.map Grid.ofRows
private theorem box36653_15_gram476_left_eq : splitChild? row36653Orientation.signs box36653_15_gram476_run0 0 0 5 8 (-90587810997658) false = box36653_15_gram476_left := by decide +kernel

private def box36653_15_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram476_run0 0 0 5 8 (-90587810997658) true).map Grid.toRows)
private def box36653_15_gram476_right : Option (Grid 11) := box36653_15_gram476_rightRows.map Grid.ofRows
private theorem box36653_15_gram476_right_eq : splitChild? row36653Orientation.signs box36653_15_gram476_run0 0 0 5 8 (-90587810997658) true = box36653_15_gram476_right := by decide +kernel

private def box36653_15_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram476_left.bind (run row36653Orientation.signs 8 0x31808160316061208162615260526531618464536153658254805380318082508150))).map Grid.toRows)
private def box36653_15_gram477_run0 : Option (Grid 11) := box36653_15_gram477_run0Rows.map Grid.ofRows
private theorem box36653_15_gram477_run0_eq : (box36653_15_gram476_left.bind (run row36653Orientation.signs 8 0x31808160316061208162615260526531618464536153658254805380318082508150)) = box36653_15_gram477_run0 := by decide +kernel

private def box36653_15_gram477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram477_run0.bind (run row36653Orientation.signs 8 0x318081603160612081626152605265316184))).map Grid.toRows)
private def box36653_15_gram477_run8 : Option (Grid 11) := box36653_15_gram477_run8Rows.map Grid.ofRows
private theorem box36653_15_gram477_run8_eq : (box36653_15_gram477_run0.bind (run row36653Orientation.signs 8 0x318081603160612081626152605265316184)) = box36653_15_gram477_run8 := by decide +kernel

private def box36653_15_gram477_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram477_run8.bind (run row36653Orientation.signs 1 0x3180))).map Grid.toRows)
private def box36653_15_gram477_run16 : Option (Grid 11) := box36653_15_gram477_run16Rows.map Grid.ofRows
private theorem box36653_15_gram477_run16_eq : (box36653_15_gram477_run8.bind (run row36653Orientation.signs 1 0x3180)) = box36653_15_gram477_run16 := by decide +kernel

private theorem box36653_15_gram477_run : box36653_15_gram476_left.bind (run row36653Orientation.signs 17 0x31808160316061208162615260526531618464536153658254805380318082508150) = box36653_15_gram477_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x31808160316061208162615260526531618464536153658254805380318082508150 box36653_15_gram477_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x318081603160612081626152605265316184 box36653_15_gram477_run8_eq (box36653_15_gram477_run16_eq))

def box36653_15_gram477 : Tree 11 := .close 17 0x31808160316061208162615260526531618464536153658254805380318082508150
private theorem box36653_15_gram477_checked : box36653_15_gram477.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram476_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram477_run (by decide +kernel)

private def box36653_15_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram476_right.bind (run row36653Orientation.signs 8 0x5041542040a64286a685a08564538253a6436582a0526052a3613261824165314231548043806120321043a64286a685a285a185618464536582603240815380318082508150))).map Grid.toRows)
private def box36653_15_gram478_run0 : Option (Grid 11) := box36653_15_gram478_run0Rows.map Grid.ofRows
private theorem box36653_15_gram478_run0_eq : (box36653_15_gram476_right.bind (run row36653Orientation.signs 8 0x5041542040a64286a685a08564538253a6436582a0526052a3613261824165314231548043806120321043a64286a685a285a185618464536582603240815380318082508150)) = box36653_15_gram478_run0 := by decide +kernel

private def box36653_15_gram478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram478_run0.bind (run row36653Orientation.signs 8 0x5041542040a64286a685a08564538253a6436582a0526052a3613261824165314231548043806120321043a64286a685a285a1856184))).map Grid.toRows)
private def box36653_15_gram478_run8 : Option (Grid 11) := box36653_15_gram478_run8Rows.map Grid.ofRows
private theorem box36653_15_gram478_run8_eq : (box36653_15_gram478_run0.bind (run row36653Orientation.signs 8 0x5041542040a64286a685a08564538253a6436582a0526052a3613261824165314231548043806120321043a64286a685a285a1856184)) = box36653_15_gram478_run8 := by decide +kernel

private def box36653_15_gram478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram478_run8.bind (run row36653Orientation.signs 8 0x5041542040a64286a685a08564538253a6436582a0526052a361326182416531423154804380))).map Grid.toRows)
private def box36653_15_gram478_run16 : Option (Grid 11) := box36653_15_gram478_run16Rows.map Grid.ofRows
private theorem box36653_15_gram478_run16_eq : (box36653_15_gram478_run8.bind (run row36653Orientation.signs 8 0x5041542040a64286a685a08564538253a6436582a0526052a361326182416531423154804380)) = box36653_15_gram478_run16 := by decide +kernel

private def box36653_15_gram478_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram478_run16.bind (run row36653Orientation.signs 8 0x5041542040a64286a685a08564538253a6436582a052))).map Grid.toRows)
private def box36653_15_gram478_run24 : Option (Grid 11) := box36653_15_gram478_run24Rows.map Grid.ofRows
private theorem box36653_15_gram478_run24_eq : (box36653_15_gram478_run16.bind (run row36653Orientation.signs 8 0x5041542040a64286a685a08564538253a6436582a052)) = box36653_15_gram478_run24 := by decide +kernel

private def box36653_15_gram478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram478_run24.bind (run row36653Orientation.signs 3 0x5041542040a6))).map Grid.toRows)
private def box36653_15_gram478_run32 : Option (Grid 11) := box36653_15_gram478_run32Rows.map Grid.ofRows
private theorem box36653_15_gram478_run32_eq : (box36653_15_gram478_run24.bind (run row36653Orientation.signs 3 0x5041542040a6)) = box36653_15_gram478_run32 := by decide +kernel

private theorem box36653_15_gram478_run : box36653_15_gram476_right.bind (run row36653Orientation.signs 35 0x5041542040a64286a685a08564538253a6436582a0526052a3613261824165314231548043806120321043a64286a685a285a185618464536582603240815380318082508150) = box36653_15_gram478_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x5041542040a64286a685a08564538253a6436582a0526052a3613261824165314231548043806120321043a64286a685a285a185618464536582603240815380318082508150 box36653_15_gram478_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x5041542040a64286a685a08564538253a6436582a0526052a3613261824165314231548043806120321043a64286a685a285a1856184 box36653_15_gram478_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x5041542040a64286a685a08564538253a6436582a0526052a361326182416531423154804380 box36653_15_gram478_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x5041542040a64286a685a08564538253a6436582a052 box36653_15_gram478_run24_eq (box36653_15_gram478_run32_eq))))

def box36653_15_gram478 : Tree 11 := .close 35 0x5041542040a64286a685a08564538253a6436582a0526052a3613261824165314231548043806120321043a64286a685a285a185618464536582603240815380318082508150
private theorem box36653_15_gram478_checked : box36653_15_gram478.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram476_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram478_run (by decide +kernel)

def box36653_15_gram476 : Tree 11 := .split 6 0x43806120405154a1a1858150 5 8 (-90587810997658) box36653_15_gram477 box36653_15_gram478
private theorem box36653_15_gram476_checked : box36653_15_gram476.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram472_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram476_run box36653_15_gram476_left_eq box36653_15_gram476_right_eq box36653_15_gram477_checked box36653_15_gram478_checked

def box36653_15_gram472 : Tree 11 := .split 5 0x53104251318081502150 0 8 (66030530111298) box36653_15_gram473 box36653_15_gram476
private theorem box36653_15_gram472_checked : box36653_15_gram472.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram468_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram472_run box36653_15_gram472_left_eq box36653_15_gram472_right_eq box36653_15_gram473_checked box36653_15_gram476_checked

def box36653_15_gram468 : Tree 11 := .split 0 0x0 0 5 (188816934543098) box36653_15_gram469 box36653_15_gram472
private theorem box36653_15_gram468_checked : box36653_15_gram468.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram467_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram468_run box36653_15_gram468_left_eq box36653_15_gram468_right_eq box36653_15_gram469_checked box36653_15_gram472_checked

private theorem box36653_15_gram479_run : box36653_15_gram467_right.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram467_right :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram467_right

private def box36653_15_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram467_right 0 0 0 5 (188816934543098) false).map Grid.toRows)
private def box36653_15_gram479_left : Option (Grid 11) := box36653_15_gram479_leftRows.map Grid.ofRows
private theorem box36653_15_gram479_left_eq : splitChild? row36653Orientation.signs box36653_15_gram467_right 0 0 0 5 (188816934543098) false = box36653_15_gram479_left := by decide +kernel

private def box36653_15_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram467_right 0 0 0 5 (188816934543098) true).map Grid.toRows)
private def box36653_15_gram479_right : Option (Grid 11) := box36653_15_gram479_rightRows.map Grid.ofRows
private theorem box36653_15_gram479_right_eq : splitChild? row36653Orientation.signs box36653_15_gram467_right 0 0 0 5 (188816934543098) true = box36653_15_gram479_right := by decide +kernel

private def box36653_15_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram479_left.bind (run row36653Orientation.signs 8 0x6120a085a0525310a28540813180825081502150))).map Grid.toRows)
private def box36653_15_gram480_run0 : Option (Grid 11) := box36653_15_gram480_run0Rows.map Grid.ofRows
private theorem box36653_15_gram480_run0_eq : (box36653_15_gram479_left.bind (run row36653Orientation.signs 8 0x6120a085a0525310a28540813180825081502150)) = box36653_15_gram480_run0 := by decide +kernel

private def box36653_15_gram480_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram480_run0.bind (run row36653Orientation.signs 2 0x6120a085))).map Grid.toRows)
private def box36653_15_gram480_run8 : Option (Grid 11) := box36653_15_gram480_run8Rows.map Grid.ofRows
private theorem box36653_15_gram480_run8_eq : (box36653_15_gram480_run0.bind (run row36653Orientation.signs 2 0x6120a085)) = box36653_15_gram480_run8 := by decide +kernel

private theorem box36653_15_gram480_run : box36653_15_gram479_left.bind (run row36653Orientation.signs 10 0x6120a085a0525310a28540813180825081502150) = box36653_15_gram480_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x6120a085a0525310a28540813180825081502150 box36653_15_gram480_run0_eq (box36653_15_gram480_run8_eq)

private def box36653_15_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram480_run8 0 0 0 8 (66030530111298) false).map Grid.toRows)
private def box36653_15_gram480_left : Option (Grid 11) := box36653_15_gram480_leftRows.map Grid.ofRows
private theorem box36653_15_gram480_left_eq : splitChild? row36653Orientation.signs box36653_15_gram480_run8 0 0 0 8 (66030530111298) false = box36653_15_gram480_left := by decide +kernel

private def box36653_15_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram480_run8 0 0 0 8 (66030530111298) true).map Grid.toRows)
private def box36653_15_gram480_right : Option (Grid 11) := box36653_15_gram480_rightRows.map Grid.ofRows
private theorem box36653_15_gram480_right_eq : splitChild? row36653Orientation.signs box36653_15_gram480_run8 0 0 0 8 (66030530111298) true = box36653_15_gram480_right := by decide +kernel

private def box36653_15_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram480_left.bind (run row36653Orientation.signs 8 0x10633162613260323261632161203210618460846453658254a1408153804380a180318082508150))).map Grid.toRows)
private def box36653_15_gram481_run0 : Option (Grid 11) := box36653_15_gram481_run0Rows.map Grid.ofRows
private theorem box36653_15_gram481_run0_eq : (box36653_15_gram480_left.bind (run row36653Orientation.signs 8 0x10633162613260323261632161203210618460846453658254a1408153804380a180318082508150)) = box36653_15_gram481_run0 := by decide +kernel

private def box36653_15_gram481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram481_run0.bind (run row36653Orientation.signs 8 0x106331626132603232616321612032106184608464536582))).map Grid.toRows)
private def box36653_15_gram481_run8 : Option (Grid 11) := box36653_15_gram481_run8Rows.map Grid.ofRows
private theorem box36653_15_gram481_run8_eq : (box36653_15_gram481_run0.bind (run row36653Orientation.signs 8 0x106331626132603232616321612032106184608464536582)) = box36653_15_gram481_run8 := by decide +kernel

private def box36653_15_gram481_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram481_run8.bind (run row36653Orientation.signs 4 0x1063316261326032))).map Grid.toRows)
private def box36653_15_gram481_run16 : Option (Grid 11) := box36653_15_gram481_run16Rows.map Grid.ofRows
private theorem box36653_15_gram481_run16_eq : (box36653_15_gram481_run8.bind (run row36653Orientation.signs 4 0x1063316261326032)) = box36653_15_gram481_run16 := by decide +kernel

private theorem box36653_15_gram481_run : box36653_15_gram480_left.bind (run row36653Orientation.signs 20 0x10633162613260323261632161203210618460846453658254a1408153804380a180318082508150) = box36653_15_gram481_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x10633162613260323261632161203210618460846453658254a1408153804380a180318082508150 box36653_15_gram481_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x106331626132603232616321612032106184608464536582 box36653_15_gram481_run8_eq (box36653_15_gram481_run16_eq))

def box36653_15_gram481 : Tree 11 := .close 20 0x10633162613260323261632161203210618460846453658254a1408153804380a180318082508150
private theorem box36653_15_gram481_checked : box36653_15_gram481.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram480_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram481_run (by decide +kernel)

private def box36653_15_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram480_right.bind (run row36653Orientation.signs 8 0x432121303120321042862163645331626152326143806150321061846453658254a1408153804380a180318082508150))).map Grid.toRows)
private def box36653_15_gram482_run0 : Option (Grid 11) := box36653_15_gram482_run0Rows.map Grid.ofRows
private theorem box36653_15_gram482_run0_eq : (box36653_15_gram480_right.bind (run row36653Orientation.signs 8 0x432121303120321042862163645331626152326143806150321061846453658254a1408153804380a180318082508150)) = box36653_15_gram482_run0 := by decide +kernel

private def box36653_15_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram482_run0.bind (run row36653Orientation.signs 8 0x4321213031203210428621636453316261523261438061503210618464536582))).map Grid.toRows)
private def box36653_15_gram482_run8 : Option (Grid 11) := box36653_15_gram482_run8Rows.map Grid.ofRows
private theorem box36653_15_gram482_run8_eq : (box36653_15_gram482_run0.bind (run row36653Orientation.signs 8 0x4321213031203210428621636453316261523261438061503210618464536582)) = box36653_15_gram482_run8 := by decide +kernel

private def box36653_15_gram482_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram482_run8.bind (run row36653Orientation.signs 8 0x43212130312032104286216364533162))).map Grid.toRows)
private def box36653_15_gram482_run16 : Option (Grid 11) := box36653_15_gram482_run16Rows.map Grid.ofRows
private theorem box36653_15_gram482_run16_eq : (box36653_15_gram482_run8.bind (run row36653Orientation.signs 8 0x43212130312032104286216364533162)) = box36653_15_gram482_run16 := by decide +kernel

private theorem box36653_15_gram482_run : box36653_15_gram480_right.bind (run row36653Orientation.signs 24 0x432121303120321042862163645331626152326143806150321061846453658254a1408153804380a180318082508150) = box36653_15_gram482_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x432121303120321042862163645331626152326143806150321061846453658254a1408153804380a180318082508150 box36653_15_gram482_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x4321213031203210428621636453316261523261438061503210618464536582 box36653_15_gram482_run8_eq (box36653_15_gram482_run16_eq))

def box36653_15_gram482 : Tree 11 := .close 24 0x432121303120321042862163645331626152326143806150321061846453658254a1408153804380a180318082508150
private theorem box36653_15_gram482_checked : box36653_15_gram482.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram480_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram482_run (by decide +kernel)

def box36653_15_gram480 : Tree 11 := .split 10 0x6120a085a0525310a28540813180825081502150 0 8 (66030530111298) box36653_15_gram481 box36653_15_gram482
private theorem box36653_15_gram480_checked : box36653_15_gram480.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram479_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram480_run box36653_15_gram480_left_eq box36653_15_gram480_right_eq box36653_15_gram481_checked box36653_15_gram482_checked

private def box36653_15_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram479_right.bind (run row36653Orientation.signs 5 0x53104051318081502150))).map Grid.toRows)
private def box36653_15_gram483_run0 : Option (Grid 11) := box36653_15_gram483_run0Rows.map Grid.ofRows
private theorem box36653_15_gram483_run0_eq : (box36653_15_gram479_right.bind (run row36653Orientation.signs 5 0x53104051318081502150)) = box36653_15_gram483_run0 := by decide +kernel

private theorem box36653_15_gram483_run : box36653_15_gram479_right.bind (run row36653Orientation.signs 5 0x53104051318081502150) = box36653_15_gram483_run0 :=
  box36653_15_gram483_run0_eq

private def box36653_15_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram483_run0 0 0 0 8 (66030530111298) false).map Grid.toRows)
private def box36653_15_gram483_left : Option (Grid 11) := box36653_15_gram483_leftRows.map Grid.ofRows
private theorem box36653_15_gram483_left_eq : splitChild? row36653Orientation.signs box36653_15_gram483_run0 0 0 0 8 (66030530111298) false = box36653_15_gram483_left := by decide +kernel

private def box36653_15_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram483_run0 0 0 0 8 (66030530111298) true).map Grid.toRows)
private def box36653_15_gram483_right : Option (Grid 11) := box36653_15_gram483_rightRows.map Grid.ofRows
private theorem box36653_15_gram483_right_eq : splitChild? row36653Orientation.signs box36653_15_gram483_run0 0 0 0 8 (66030530111298) true = box36653_15_gram483_right := by decide +kernel

private def box36653_15_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram483_left.bind (run row36653Orientation.signs 8 0x32102163316261323261612032106184608464533162615260526532438053103210618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_15_gram484_run0 : Option (Grid 11) := box36653_15_gram484_run0Rows.map Grid.ofRows
private theorem box36653_15_gram484_run0_eq : (box36653_15_gram483_left.bind (run row36653Orientation.signs 8 0x32102163316261323261612032106184608464533162615260526532438053103210618464536582408153804380318082508150)) = box36653_15_gram484_run0 := by decide +kernel

private def box36653_15_gram484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram484_run0.bind (run row36653Orientation.signs 8 0x321021633162613232616120321061846084645331626152605265324380531032106184))).map Grid.toRows)
private def box36653_15_gram484_run8 : Option (Grid 11) := box36653_15_gram484_run8Rows.map Grid.ofRows
private theorem box36653_15_gram484_run8_eq : (box36653_15_gram484_run0.bind (run row36653Orientation.signs 8 0x321021633162613232616120321061846084645331626152605265324380531032106184)) = box36653_15_gram484_run8 := by decide +kernel

private def box36653_15_gram484_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram484_run8.bind (run row36653Orientation.signs 8 0x3210216331626132326161203210618460846453))).map Grid.toRows)
private def box36653_15_gram484_run16 : Option (Grid 11) := box36653_15_gram484_run16Rows.map Grid.ofRows
private theorem box36653_15_gram484_run16_eq : (box36653_15_gram484_run8.bind (run row36653Orientation.signs 8 0x3210216331626132326161203210618460846453)) = box36653_15_gram484_run16 := by decide +kernel

private def box36653_15_gram484_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram484_run16.bind (run row36653Orientation.signs 2 0x32102163))).map Grid.toRows)
private def box36653_15_gram484_run24 : Option (Grid 11) := box36653_15_gram484_run24Rows.map Grid.ofRows
private theorem box36653_15_gram484_run24_eq : (box36653_15_gram484_run16.bind (run row36653Orientation.signs 2 0x32102163)) = box36653_15_gram484_run24 := by decide +kernel

private theorem box36653_15_gram484_run : box36653_15_gram483_left.bind (run row36653Orientation.signs 26 0x32102163316261323261612032106184608464533162615260526532438053103210618464536582408153804380318082508150) = box36653_15_gram484_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x32102163316261323261612032106184608464533162615260526532438053103210618464536582408153804380318082508150 box36653_15_gram484_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x321021633162613232616120321061846084645331626152605265324380531032106184 box36653_15_gram484_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x3210216331626132326161203210618460846453 box36653_15_gram484_run16_eq (box36653_15_gram484_run24_eq)))

def box36653_15_gram484 : Tree 11 := .close 26 0x32102163316261323261612032106184608464533162615260526532438053103210618464536582408153804380318082508150
private theorem box36653_15_gram484_checked : box36653_15_gram484.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram483_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram484_run (by decide +kernel)

private def box36653_15_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram483_right.bind (run row36653Orientation.signs 8 0x612060323261612060323261618464536152a05254a1438053103210a285a185658240815380318082508150))).map Grid.toRows)
private def box36653_15_gram485_run0 : Option (Grid 11) := box36653_15_gram485_run0Rows.map Grid.ofRows
private theorem box36653_15_gram485_run0_eq : (box36653_15_gram483_right.bind (run row36653Orientation.signs 8 0x612060323261612060323261618464536152a05254a1438053103210a285a185658240815380318082508150)) = box36653_15_gram485_run0 := by decide +kernel

private def box36653_15_gram485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram485_run0.bind (run row36653Orientation.signs 8 0x612060323261612060323261618464536152a05254a1438053103210))).map Grid.toRows)
private def box36653_15_gram485_run8 : Option (Grid 11) := box36653_15_gram485_run8Rows.map Grid.ofRows
private theorem box36653_15_gram485_run8_eq : (box36653_15_gram485_run0.bind (run row36653Orientation.signs 8 0x612060323261612060323261618464536152a05254a1438053103210)) = box36653_15_gram485_run8 := by decide +kernel

private def box36653_15_gram485_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram485_run8.bind (run row36653Orientation.signs 6 0x612060323261612060323261))).map Grid.toRows)
private def box36653_15_gram485_run16 : Option (Grid 11) := box36653_15_gram485_run16Rows.map Grid.ofRows
private theorem box36653_15_gram485_run16_eq : (box36653_15_gram485_run8.bind (run row36653Orientation.signs 6 0x612060323261612060323261)) = box36653_15_gram485_run16 := by decide +kernel

private theorem box36653_15_gram485_run : box36653_15_gram483_right.bind (run row36653Orientation.signs 22 0x612060323261612060323261618464536152a05254a1438053103210a285a185658240815380318082508150) = box36653_15_gram485_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x612060323261612060323261618464536152a05254a1438053103210a285a185658240815380318082508150 box36653_15_gram485_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x612060323261612060323261618464536152a05254a1438053103210 box36653_15_gram485_run8_eq (box36653_15_gram485_run16_eq))

private def box36653_15_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram485_run16 0 0 5 8 (-66030530111298) false).map Grid.toRows)
private def box36653_15_gram485_left : Option (Grid 11) := box36653_15_gram485_leftRows.map Grid.ofRows
private theorem box36653_15_gram485_left_eq : splitChild? row36653Orientation.signs box36653_15_gram485_run16 0 0 5 8 (-66030530111298) false = box36653_15_gram485_left := by decide +kernel

private def box36653_15_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram485_run16 0 0 5 8 (-66030530111298) true).map Grid.toRows)
private def box36653_15_gram485_right : Option (Grid 11) := box36653_15_gram485_rightRows.map Grid.ofRows
private theorem box36653_15_gram485_right_eq : splitChild? row36653Orientation.signs box36653_15_gram485_run16 0 0 5 8 (-66030530111298) true = box36653_15_gram485_right := by decide +kernel

private def box36653_15_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram485_left.bind (run row36653Orientation.signs 8 0x50626051651061846084645365826032408132615380318082508150))).map Grid.toRows)
private def box36653_15_gram486_run0 : Option (Grid 11) := box36653_15_gram486_run0Rows.map Grid.ofRows
private theorem box36653_15_gram486_run0_eq : (box36653_15_gram485_left.bind (run row36653Orientation.signs 8 0x50626051651061846084645365826032408132615380318082508150)) = box36653_15_gram486_run0 := by decide +kernel

private def box36653_15_gram486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram486_run0.bind (run row36653Orientation.signs 6 0x506260516510618460846453))).map Grid.toRows)
private def box36653_15_gram486_run8 : Option (Grid 11) := box36653_15_gram486_run8Rows.map Grid.ofRows
private theorem box36653_15_gram486_run8_eq : (box36653_15_gram486_run0.bind (run row36653Orientation.signs 6 0x506260516510618460846453)) = box36653_15_gram486_run8 := by decide +kernel

private theorem box36653_15_gram486_run : box36653_15_gram485_left.bind (run row36653Orientation.signs 14 0x50626051651061846084645365826032408132615380318082508150) = box36653_15_gram486_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x50626051651061846084645365826032408132615380318082508150 box36653_15_gram486_run0_eq (box36653_15_gram486_run8_eq)

def box36653_15_gram486 : Tree 11 := .close 14 0x50626051651061846084645365826032408132615380318082508150
private theorem box36653_15_gram486_checked : box36653_15_gram486.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram485_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram486_run (by decide +kernel)

private def box36653_15_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram485_right.bind (run row36653Orientation.signs 8 0x5042403254a142a1326142514051a241a421a4804380a240324054206120421042866385a285a185a085618460846453825365826032408132615380318082508150))).map Grid.toRows)
private def box36653_15_gram487_run0 : Option (Grid 11) := box36653_15_gram487_run0Rows.map Grid.ofRows
private theorem box36653_15_gram487_run0_eq : (box36653_15_gram485_right.bind (run row36653Orientation.signs 8 0x5042403254a142a1326142514051a241a421a4804380a240324054206120421042866385a285a185a085618460846453825365826032408132615380318082508150)) = box36653_15_gram487_run0 := by decide +kernel

private def box36653_15_gram487_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram487_run0.bind (run row36653Orientation.signs 8 0x5042403254a142a1326142514051a241a421a4804380a240324054206120421042866385a285a185a0856184608464538253))).map Grid.toRows)
private def box36653_15_gram487_run8 : Option (Grid 11) := box36653_15_gram487_run8Rows.map Grid.ofRows
private theorem box36653_15_gram487_run8_eq : (box36653_15_gram487_run0.bind (run row36653Orientation.signs 8 0x5042403254a142a1326142514051a241a421a4804380a240324054206120421042866385a285a185a0856184608464538253)) = box36653_15_gram487_run8 := by decide +kernel

private def box36653_15_gram487_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram487_run8.bind (run row36653Orientation.signs 8 0x5042403254a142a1326142514051a241a421a4804380a24032405420612042104286))).map Grid.toRows)
private def box36653_15_gram487_run16 : Option (Grid 11) := box36653_15_gram487_run16Rows.map Grid.ofRows
private theorem box36653_15_gram487_run16_eq : (box36653_15_gram487_run8.bind (run row36653Orientation.signs 8 0x5042403254a142a1326142514051a241a421a4804380a24032405420612042104286)) = box36653_15_gram487_run16 := by decide +kernel

private def box36653_15_gram487_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram487_run16.bind (run row36653Orientation.signs 8 0x5042403254a142a1326142514051a241a421))).map Grid.toRows)
private def box36653_15_gram487_run24 : Option (Grid 11) := box36653_15_gram487_run24Rows.map Grid.ofRows
private theorem box36653_15_gram487_run24_eq : (box36653_15_gram487_run16.bind (run row36653Orientation.signs 8 0x5042403254a142a1326142514051a241a421)) = box36653_15_gram487_run24 := by decide +kernel

private def box36653_15_gram487_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram487_run24.bind (run row36653Orientation.signs 1 0x5042))).map Grid.toRows)
private def box36653_15_gram487_run32 : Option (Grid 11) := box36653_15_gram487_run32Rows.map Grid.ofRows
private theorem box36653_15_gram487_run32_eq : (box36653_15_gram487_run24.bind (run row36653Orientation.signs 1 0x5042)) = box36653_15_gram487_run32 := by decide +kernel

private theorem box36653_15_gram487_run : box36653_15_gram485_right.bind (run row36653Orientation.signs 33 0x5042403254a142a1326142514051a241a421a4804380a240324054206120421042866385a285a185a085618460846453825365826032408132615380318082508150) = box36653_15_gram487_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x5042403254a142a1326142514051a241a421a4804380a240324054206120421042866385a285a185a085618460846453825365826032408132615380318082508150 box36653_15_gram487_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x5042403254a142a1326142514051a241a421a4804380a240324054206120421042866385a285a185a0856184608464538253 box36653_15_gram487_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x5042403254a142a1326142514051a241a421a4804380a24032405420612042104286 box36653_15_gram487_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x5042403254a142a1326142514051a241a421 box36653_15_gram487_run24_eq (box36653_15_gram487_run32_eq))))

def box36653_15_gram487 : Tree 11 := .close 33 0x5042403254a142a1326142514051a241a421a4804380a240324054206120421042866385a285a185a085618460846453825365826032408132615380318082508150
private theorem box36653_15_gram487_checked : box36653_15_gram487.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram485_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram487_run (by decide +kernel)

def box36653_15_gram485 : Tree 11 := .split 22 0x612060323261612060323261618464536152a05254a1438053103210a285a185658240815380318082508150 5 8 (-66030530111298) box36653_15_gram486 box36653_15_gram487
private theorem box36653_15_gram485_checked : box36653_15_gram485.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram483_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram485_run box36653_15_gram485_left_eq box36653_15_gram485_right_eq box36653_15_gram486_checked box36653_15_gram487_checked

def box36653_15_gram483 : Tree 11 := .split 5 0x53104051318081502150 0 8 (66030530111298) box36653_15_gram484 box36653_15_gram485
private theorem box36653_15_gram483_checked : box36653_15_gram483.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram479_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram483_run box36653_15_gram483_left_eq box36653_15_gram483_right_eq box36653_15_gram484_checked box36653_15_gram485_checked

def box36653_15_gram479 : Tree 11 := .split 0 0x0 0 5 (188816934543098) box36653_15_gram480 box36653_15_gram483
private theorem box36653_15_gram479_checked : box36653_15_gram479.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram467_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram479_run box36653_15_gram479_left_eq box36653_15_gram479_right_eq box36653_15_gram480_checked box36653_15_gram483_checked

def box36653_15_gram467 : Tree 11 := .split 0 0x0 5 8 (-78309170554478) box36653_15_gram468 box36653_15_gram479
theorem box36653_15_gram467_checked : box36653_15_gram467.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram466_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram467_run box36653_15_gram467_left_eq box36653_15_gram467_right_eq box36653_15_gram468_checked box36653_15_gram479_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

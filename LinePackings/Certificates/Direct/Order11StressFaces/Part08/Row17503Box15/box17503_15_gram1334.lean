module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram1334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1333_left.bind (run row17503Orientation.signs 8 0x64a991a454a1a94153a891a851a8a28591a4718387a184a1a981))).map Grid.toRows)
private def box17503_15_gram1334_run0 : Option (Grid 11) := box17503_15_gram1334_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1334_run0_eq : (box17503_15_gram1333_left.bind (run row17503Orientation.signs 8 0x64a991a454a1a94153a891a851a8a28591a4718387a184a1a981)) = box17503_15_gram1334_run0 := by decide +kernel

private def box17503_15_gram1334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1334_run0.bind (run row17503Orientation.signs 5 0x64a991a454a1a94153a8))).map Grid.toRows)
private def box17503_15_gram1334_run8 : Option (Grid 11) := box17503_15_gram1334_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1334_run8_eq : (box17503_15_gram1334_run0.bind (run row17503Orientation.signs 5 0x64a991a454a1a94153a8)) = box17503_15_gram1334_run8 := by decide +kernel

private theorem box17503_15_gram1334_run : box17503_15_gram1333_left.bind (run row17503Orientation.signs 13 0x64a991a454a1a94153a891a851a8a28591a4718387a184a1a981) = box17503_15_gram1334_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x64a991a454a1a94153a891a851a8a28591a4718387a184a1a981 box17503_15_gram1334_run0_eq (box17503_15_gram1334_run8_eq)

private def box17503_15_gram1334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1334_run8 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram1334_left : Option (Grid 11) := box17503_15_gram1334_leftRows.map Grid.ofRows
private theorem box17503_15_gram1334_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1334_run8 0 0 1 8 (129488755795221) false = box17503_15_gram1334_left := by decide +kernel

private def box17503_15_gram1334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1334_run8 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram1334_right : Option (Grid 11) := box17503_15_gram1334_rightRows.map Grid.ofRows
private theorem box17503_15_gram1334_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1334_run8 0 0 1 8 (129488755795221) true = box17503_15_gram1334_right := by decide +kernel

private def box17503_15_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1334_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram1335_run0 : Option (Grid 11) := box17503_15_gram1335_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1335_run0_eq : (box17503_15_gram1334_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram1335_run0 := by decide +kernel

private theorem box17503_15_gram1335_run : box17503_15_gram1334_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram1335_run0 :=
  box17503_15_gram1335_run0_eq

private def box17503_15_gram1335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1335_run0 0 0 1 10 (164259653656738) false).map Grid.toRows)
private def box17503_15_gram1335_left : Option (Grid 11) := box17503_15_gram1335_leftRows.map Grid.ofRows
private theorem box17503_15_gram1335_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1335_run0 0 0 1 10 (164259653656738) false = box17503_15_gram1335_left := by decide +kernel

private def box17503_15_gram1335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1335_run0 0 0 1 10 (164259653656738) true).map Grid.toRows)
private def box17503_15_gram1335_right : Option (Grid 11) := box17503_15_gram1335_rightRows.map Grid.ofRows
private theorem box17503_15_gram1335_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1335_run0 0 0 1 10 (164259653656738) true = box17503_15_gram1335_right := by decide +kernel

private def box17503_15_gram1336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1335_left.bind (run row17503Orientation.signs 8 0x867161946480867161944081849064809381908140818671903161a991a4619484a1a371a941))).map Grid.toRows)
private def box17503_15_gram1336_run0 : Option (Grid 11) := box17503_15_gram1336_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1336_run0_eq : (box17503_15_gram1335_left.bind (run row17503Orientation.signs 8 0x867161946480867161944081849064809381908140818671903161a991a4619484a1a371a941)) = box17503_15_gram1336_run0 := by decide +kernel

private def box17503_15_gram1336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1336_run0.bind (run row17503Orientation.signs 8 0x86716194648086716194408184906480938190814081))).map Grid.toRows)
private def box17503_15_gram1336_run8 : Option (Grid 11) := box17503_15_gram1336_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1336_run8_eq : (box17503_15_gram1336_run0.bind (run row17503Orientation.signs 8 0x86716194648086716194408184906480938190814081)) = box17503_15_gram1336_run8 := by decide +kernel

private def box17503_15_gram1336_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1336_run8.bind (run row17503Orientation.signs 3 0x867161946480))).map Grid.toRows)
private def box17503_15_gram1336_run16 : Option (Grid 11) := box17503_15_gram1336_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1336_run16_eq : (box17503_15_gram1336_run8.bind (run row17503Orientation.signs 3 0x867161946480)) = box17503_15_gram1336_run16 := by decide +kernel

private theorem box17503_15_gram1336_run : box17503_15_gram1335_left.bind (run row17503Orientation.signs 19 0x867161946480867161944081849064809381908140818671903161a991a4619484a1a371a941) = box17503_15_gram1336_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x867161946480867161944081849064809381908140818671903161a991a4619484a1a371a941 box17503_15_gram1336_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x86716194648086716194408184906480938190814081 box17503_15_gram1336_run8_eq (box17503_15_gram1336_run16_eq))

private def box17503_15_gram1336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1336_run16 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram1336_left : Option (Grid 11) := box17503_15_gram1336_leftRows.map Grid.ofRows
private theorem box17503_15_gram1336_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1336_run16 0 0 8 10 (-139702372770378) false = box17503_15_gram1336_left := by decide +kernel

private def box17503_15_gram1336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1336_run16 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram1336_right : Option (Grid 11) := box17503_15_gram1336_rightRows.map Grid.ofRows
private theorem box17503_15_gram1336_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1336_run16 0 0 8 10 (-139702372770378) true = box17503_15_gram1336_right := by decide +kernel

private def box17503_15_gram1337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1336_left.bind (run row17503Orientation.signs 8 0x806440535062605254a140a1438160818671657161a975a853a891a851a850a85198a098619495a3718387a184a1a981a0816480))).map Grid.toRows)
private def box17503_15_gram1337_run0 : Option (Grid 11) := box17503_15_gram1337_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1337_run0_eq : (box17503_15_gram1336_left.bind (run row17503Orientation.signs 8 0x806440535062605254a140a1438160818671657161a975a853a891a851a850a85198a098619495a3718387a184a1a981a0816480)) = box17503_15_gram1337_run0 := by decide +kernel

private def box17503_15_gram1337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1337_run0.bind (run row17503Orientation.signs 8 0x806440535062605254a140a1438160818671657161a975a853a891a851a850a85198a098))).map Grid.toRows)
private def box17503_15_gram1337_run8 : Option (Grid 11) := box17503_15_gram1337_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1337_run8_eq : (box17503_15_gram1337_run0.bind (run row17503Orientation.signs 8 0x806440535062605254a140a1438160818671657161a975a853a891a851a850a85198a098)) = box17503_15_gram1337_run8 := by decide +kernel

private def box17503_15_gram1337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1337_run8.bind (run row17503Orientation.signs 8 0x806440535062605254a140a14381608186716571))).map Grid.toRows)
private def box17503_15_gram1337_run16 : Option (Grid 11) := box17503_15_gram1337_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1337_run16_eq : (box17503_15_gram1337_run8.bind (run row17503Orientation.signs 8 0x806440535062605254a140a14381608186716571)) = box17503_15_gram1337_run16 := by decide +kernel

private def box17503_15_gram1337_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1337_run16.bind (run row17503Orientation.signs 2 0x80644053))).map Grid.toRows)
private def box17503_15_gram1337_run24 : Option (Grid 11) := box17503_15_gram1337_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1337_run24_eq : (box17503_15_gram1337_run16.bind (run row17503Orientation.signs 2 0x80644053)) = box17503_15_gram1337_run24 := by decide +kernel

private theorem box17503_15_gram1337_run : box17503_15_gram1336_left.bind (run row17503Orientation.signs 26 0x806440535062605254a140a1438160818671657161a975a853a891a851a850a85198a098619495a3718387a184a1a981a0816480) = box17503_15_gram1337_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x806440535062605254a140a1438160818671657161a975a853a891a851a850a85198a098619495a3718387a184a1a981a0816480 box17503_15_gram1337_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x806440535062605254a140a1438160818671657161a975a853a891a851a850a85198a098 box17503_15_gram1337_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x806440535062605254a140a14381608186716571 box17503_15_gram1337_run16_eq (box17503_15_gram1337_run24_eq)))

def box17503_15_gram1337 : Tree 11 := .close 26 0x806440535062605254a140a1438160818671657161a975a853a891a851a850a85198a098619495a3718387a184a1a981a0816480
private theorem box17503_15_gram1337_checked : box17503_15_gram1337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1336_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1337_run (by decide +kernel)

private def box17503_15_gram1338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1336_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_15_gram1338_run0 : Option (Grid 11) := box17503_15_gram1338_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1338_run0_eq : (box17503_15_gram1336_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_15_gram1338_run0 := by decide +kernel

private theorem box17503_15_gram1338_run : box17503_15_gram1336_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_15_gram1338_run0 :=
  box17503_15_gram1338_run0_eq

private def box17503_15_gram1338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1338_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram1338_left : Option (Grid 11) := box17503_15_gram1338_leftRows.map Grid.ofRows
private theorem box17503_15_gram1338_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1338_run0 0 0 1 8 (117554285930045) false = box17503_15_gram1338_left := by decide +kernel

private def box17503_15_gram1338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1338_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram1338_right : Option (Grid 11) := box17503_15_gram1338_rightRows.map Grid.ofRows
private theorem box17503_15_gram1338_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1338_run0 0 0 1 8 (117554285930045) true = box17503_15_gram1338_right := by decide +kernel

private def box17503_15_gram1339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1338_left.bind (run row17503Orientation.signs 8 0x90626052657192717261618061306194608460524081867184906480638051a850a8a098619460849781a0819081408180316480))).map Grid.toRows)
private def box17503_15_gram1339_run0 : Option (Grid 11) := box17503_15_gram1339_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1339_run0_eq : (box17503_15_gram1338_left.bind (run row17503Orientation.signs 8 0x90626052657192717261618061306194608460524081867184906480638051a850a8a098619460849781a0819081408180316480)) = box17503_15_gram1339_run0 := by decide +kernel

private def box17503_15_gram1339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1339_run0.bind (run row17503Orientation.signs 8 0x90626052657192717261618061306194608460524081867184906480638051a850a8a098))).map Grid.toRows)
private def box17503_15_gram1339_run8 : Option (Grid 11) := box17503_15_gram1339_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1339_run8_eq : (box17503_15_gram1339_run0.bind (run row17503Orientation.signs 8 0x90626052657192717261618061306194608460524081867184906480638051a850a8a098)) = box17503_15_gram1339_run8 := by decide +kernel

private def box17503_15_gram1339_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1339_run8.bind (run row17503Orientation.signs 8 0x9062605265719271726161806130619460846052))).map Grid.toRows)
private def box17503_15_gram1339_run16 : Option (Grid 11) := box17503_15_gram1339_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1339_run16_eq : (box17503_15_gram1339_run8.bind (run row17503Orientation.signs 8 0x9062605265719271726161806130619460846052)) = box17503_15_gram1339_run16 := by decide +kernel

private def box17503_15_gram1339_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1339_run16.bind (run row17503Orientation.signs 2 0x90626052))).map Grid.toRows)
private def box17503_15_gram1339_run24 : Option (Grid 11) := box17503_15_gram1339_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1339_run24_eq : (box17503_15_gram1339_run16.bind (run row17503Orientation.signs 2 0x90626052)) = box17503_15_gram1339_run24 := by decide +kernel

private theorem box17503_15_gram1339_run : box17503_15_gram1338_left.bind (run row17503Orientation.signs 26 0x90626052657192717261618061306194608460524081867184906480638051a850a8a098619460849781a0819081408180316480) = box17503_15_gram1339_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x90626052657192717261618061306194608460524081867184906480638051a850a8a098619460849781a0819081408180316480 box17503_15_gram1339_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x90626052657192717261618061306194608460524081867184906480638051a850a8a098 box17503_15_gram1339_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9062605265719271726161806130619460846052 box17503_15_gram1339_run16_eq (box17503_15_gram1339_run24_eq)))

def box17503_15_gram1339 : Tree 11 := .close 26 0x90626052657192717261618061306194608460524081867184906480638051a850a8a098619460849781a0819081408180316480
private theorem box17503_15_gram1339_checked : box17503_15_gram1339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1338_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1339_run (by decide +kernel)

private def box17503_15_gram1340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1338_right.bind (run row17503Orientation.signs 8 0x9062605292a1608186716571a251215061a975a891a851a850a85198a09895a3718387a1a981a08190818031))).map Grid.toRows)
private def box17503_15_gram1340_run0 : Option (Grid 11) := box17503_15_gram1340_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1340_run0_eq : (box17503_15_gram1338_right.bind (run row17503Orientation.signs 8 0x9062605292a1608186716571a251215061a975a891a851a850a85198a09895a3718387a1a981a08190818031)) = box17503_15_gram1340_run0 := by decide +kernel

private def box17503_15_gram1340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1340_run0.bind (run row17503Orientation.signs 8 0x9062605292a1608186716571a251215061a975a891a851a850a85198))).map Grid.toRows)
private def box17503_15_gram1340_run8 : Option (Grid 11) := box17503_15_gram1340_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1340_run8_eq : (box17503_15_gram1340_run0.bind (run row17503Orientation.signs 8 0x9062605292a1608186716571a251215061a975a891a851a850a85198)) = box17503_15_gram1340_run8 := by decide +kernel

private def box17503_15_gram1340_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1340_run8.bind (run row17503Orientation.signs 6 0x9062605292a1608186716571))).map Grid.toRows)
private def box17503_15_gram1340_run16 : Option (Grid 11) := box17503_15_gram1340_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1340_run16_eq : (box17503_15_gram1340_run8.bind (run row17503Orientation.signs 6 0x9062605292a1608186716571)) = box17503_15_gram1340_run16 := by decide +kernel

private theorem box17503_15_gram1340_run : box17503_15_gram1338_right.bind (run row17503Orientation.signs 22 0x9062605292a1608186716571a251215061a975a891a851a850a85198a09895a3718387a1a981a08190818031) = box17503_15_gram1340_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9062605292a1608186716571a251215061a975a891a851a850a85198a09895a3718387a1a981a08190818031 box17503_15_gram1340_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9062605292a1608186716571a251215061a975a891a851a850a85198 box17503_15_gram1340_run8_eq (box17503_15_gram1340_run16_eq))

def box17503_15_gram1340 : Tree 11 := .close 22 0x9062605292a1608186716571a251215061a975a891a851a850a85198a09895a3718387a1a981a08190818031
private theorem box17503_15_gram1340_checked : box17503_15_gram1340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1338_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1340_run (by decide +kernel)

def box17503_15_gram1338 : Tree 11 := .split 1 0x75a8 1 8 (117554285930045) box17503_15_gram1339 box17503_15_gram1340
private theorem box17503_15_gram1338_checked : box17503_15_gram1338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1336_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1338_run box17503_15_gram1338_left_eq box17503_15_gram1338_right_eq box17503_15_gram1339_checked box17503_15_gram1340_checked

def box17503_15_gram1336 : Tree 11 := .split 19 0x867161946480867161944081849064809381908140818671903161a991a4619484a1a371a941 8 10 (-139702372770378) box17503_15_gram1337 box17503_15_gram1338
private theorem box17503_15_gram1336_checked : box17503_15_gram1336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1335_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1336_run box17503_15_gram1336_left_eq box17503_15_gram1336_right_eq box17503_15_gram1337_checked box17503_15_gram1338_checked

private def box17503_15_gram1341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1335_right.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519861946084508495a354a393814381a941648075a853a891a886a791a4718387a184a140a1a081a371a031))).map Grid.toRows)
private def box17503_15_gram1341_run0 : Option (Grid 11) := box17503_15_gram1341_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1341_run0_eq : (box17503_15_gram1335_right.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519861946084508495a354a393814381a941648075a853a891a886a791a4718387a184a140a1a081a371a031)) = box17503_15_gram1341_run0 := by decide +kernel

private def box17503_15_gram1341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1341_run0.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519861946084508495a354a393814381a941648075a853a891a886a7))).map Grid.toRows)
private def box17503_15_gram1341_run8 : Option (Grid 11) := box17503_15_gram1341_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1341_run8_eq : (box17503_15_gram1341_run0.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519861946084508495a354a393814381a941648075a853a891a886a7)) = box17503_15_gram1341_run8 := by decide +kernel

private def box17503_15_gram1341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1341_run8.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519861946084508495a354a3))).map Grid.toRows)
private def box17503_15_gram1341_run16 : Option (Grid 11) := box17503_15_gram1341_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1341_run16_eq : (box17503_15_gram1341_run8.bind (run row17503Orientation.signs 8 0x6052608186716571618061a9519861946084508495a354a3)) = box17503_15_gram1341_run16 := by decide +kernel

private def box17503_15_gram1341_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1341_run16.bind (run row17503Orientation.signs 4 0x6052608186716571))).map Grid.toRows)
private def box17503_15_gram1341_run24 : Option (Grid 11) := box17503_15_gram1341_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1341_run24_eq : (box17503_15_gram1341_run16.bind (run row17503Orientation.signs 4 0x6052608186716571)) = box17503_15_gram1341_run24 := by decide +kernel

private theorem box17503_15_gram1341_run : box17503_15_gram1335_right.bind (run row17503Orientation.signs 28 0x6052608186716571618061a9519861946084508495a354a393814381a941648075a853a891a886a791a4718387a184a140a1a081a371a031) = box17503_15_gram1341_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x6052608186716571618061a9519861946084508495a354a393814381a941648075a853a891a886a791a4718387a184a140a1a081a371a031 box17503_15_gram1341_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x6052608186716571618061a9519861946084508495a354a393814381a941648075a853a891a886a7 box17503_15_gram1341_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x6052608186716571618061a9519861946084508495a354a3 box17503_15_gram1341_run16_eq (box17503_15_gram1341_run24_eq)))

def box17503_15_gram1341 : Tree 11 := .close 28 0x6052608186716571618061a9519861946084508495a354a393814381a941648075a853a891a886a791a4718387a184a140a1a081a371a031
private theorem box17503_15_gram1341_checked : box17503_15_gram1341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1335_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1341_run (by decide +kernel)

def box17503_15_gram1335 : Tree 11 := .split 1 0x8031 1 10 (164259653656738) box17503_15_gram1336 box17503_15_gram1341
private theorem box17503_15_gram1335_checked : box17503_15_gram1335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1334_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1335_run box17503_15_gram1335_left_eq box17503_15_gram1335_right_eq box17503_15_gram1336_checked box17503_15_gram1341_checked

private def box17503_15_gram1342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1334_right.bind (run row17503Orientation.signs 8 0x6521218082404230213081a961a9519842968295329561946584538495a354a392a342a38491a391439193814081a6714251a941803164a981a961a953a891a8a198519886a791a495a354a387a18491a981a38193814381))).map Grid.toRows)
private def box17503_15_gram1342_run0 : Option (Grid 11) := box17503_15_gram1342_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1342_run0_eq : (box17503_15_gram1334_right.bind (run row17503Orientation.signs 8 0x6521218082404230213081a961a9519842968295329561946584538495a354a392a342a38491a391439193814081a6714251a941803164a981a961a953a891a8a198519886a791a495a354a387a18491a981a38193814381)) = box17503_15_gram1342_run0 := by decide +kernel

private def box17503_15_gram1342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1342_run0.bind (run row17503Orientation.signs 8 0x6521218082404230213081a961a9519842968295329561946584538495a354a392a342a38491a391439193814081a6714251a941803164a981a961a953a891a8a198519886a791a4))).map Grid.toRows)
private def box17503_15_gram1342_run8 : Option (Grid 11) := box17503_15_gram1342_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1342_run8_eq : (box17503_15_gram1342_run0.bind (run row17503Orientation.signs 8 0x6521218082404230213081a961a9519842968295329561946584538495a354a392a342a38491a391439193814081a6714251a941803164a981a961a953a891a8a198519886a791a4)) = box17503_15_gram1342_run8 := by decide +kernel

private def box17503_15_gram1342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1342_run8.bind (run row17503Orientation.signs 8 0x6521218082404230213081a961a9519842968295329561946584538495a354a392a342a38491a391439193814081a6714251a941803164a9))).map Grid.toRows)
private def box17503_15_gram1342_run16 : Option (Grid 11) := box17503_15_gram1342_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1342_run16_eq : (box17503_15_gram1342_run8.bind (run row17503Orientation.signs 8 0x6521218082404230213081a961a9519842968295329561946584538495a354a392a342a38491a391439193814081a6714251a941803164a9)) = box17503_15_gram1342_run16 := by decide +kernel

private def box17503_15_gram1342_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1342_run16.bind (run row17503Orientation.signs 8 0x6521218082404230213081a961a9519842968295329561946584538495a354a392a342a38491a391))).map Grid.toRows)
private def box17503_15_gram1342_run24 : Option (Grid 11) := box17503_15_gram1342_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1342_run24_eq : (box17503_15_gram1342_run16.bind (run row17503Orientation.signs 8 0x6521218082404230213081a961a9519842968295329561946584538495a354a392a342a38491a391)) = box17503_15_gram1342_run24 := by decide +kernel

private def box17503_15_gram1342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1342_run24.bind (run row17503Orientation.signs 8 0x6521218082404230213081a961a951984296829532956194))).map Grid.toRows)
private def box17503_15_gram1342_run32 : Option (Grid 11) := box17503_15_gram1342_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1342_run32_eq : (box17503_15_gram1342_run24.bind (run row17503Orientation.signs 8 0x6521218082404230213081a961a951984296829532956194)) = box17503_15_gram1342_run32 := by decide +kernel

private def box17503_15_gram1342_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1342_run32.bind (run row17503Orientation.signs 4 0x6521218082404230))).map Grid.toRows)
private def box17503_15_gram1342_run40 : Option (Grid 11) := box17503_15_gram1342_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1342_run40_eq : (box17503_15_gram1342_run32.bind (run row17503Orientation.signs 4 0x6521218082404230)) = box17503_15_gram1342_run40 := by decide +kernel

private theorem box17503_15_gram1342_run : box17503_15_gram1334_right.bind (run row17503Orientation.signs 44 0x6521218082404230213081a961a9519842968295329561946584538495a354a392a342a38491a391439193814081a6714251a941803164a981a961a953a891a8a198519886a791a495a354a387a18491a981a38193814381) = box17503_15_gram1342_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x6521218082404230213081a961a9519842968295329561946584538495a354a392a342a38491a391439193814081a6714251a941803164a981a961a953a891a8a198519886a791a495a354a387a18491a981a38193814381 box17503_15_gram1342_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x6521218082404230213081a961a9519842968295329561946584538495a354a392a342a38491a391439193814081a6714251a941803164a981a961a953a891a8a198519886a791a4 box17503_15_gram1342_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x6521218082404230213081a961a9519842968295329561946584538495a354a392a342a38491a391439193814081a6714251a941803164a9 box17503_15_gram1342_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x6521218082404230213081a961a9519842968295329561946584538495a354a392a342a38491a391 box17503_15_gram1342_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x6521218082404230213081a961a951984296829532956194 box17503_15_gram1342_run32_eq (box17503_15_gram1342_run40_eq)))))

def box17503_15_gram1342 : Tree 11 := .close 44 0x6521218082404230213081a961a9519842968295329561946584538495a354a392a342a38491a391439193814081a6714251a941803164a981a961a953a891a8a198519886a791a495a354a387a18491a981a38193814381
private theorem box17503_15_gram1342_checked : box17503_15_gram1342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1334_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1342_run (by decide +kernel)

def box17503_15_gram1334 : Tree 11 := .split 13 0x64a991a454a1a94153a891a851a8a28591a4718387a184a1a981 1 8 (129488755795221) box17503_15_gram1335 box17503_15_gram1342
theorem box17503_15_gram1334_checked : box17503_15_gram1334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1333_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1334_run box17503_15_gram1334_left_eq box17503_15_gram1334_right_eq box17503_15_gram1335_checked box17503_15_gram1342_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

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
private theorem box17503_5_gram1072_run : box17503_5_gram1048_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram1048_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram1048_right

private def box17503_5_gram1072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1048_right 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram1072_left : Option (Grid 11) := box17503_5_gram1072_leftRows.map Grid.ofRows
private theorem box17503_5_gram1072_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1048_right 0 0 1 8 (122614586246532) false = box17503_5_gram1072_left := by decide +kernel

private def box17503_5_gram1072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1048_right 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram1072_right : Option (Grid 11) := box17503_5_gram1072_rightRows.map Grid.ofRows
private theorem box17503_5_gram1072_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1048_right 0 0 1 8 (122614586246532) true = box17503_5_gram1072_right := by decide +kernel

private def box17503_5_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1072_left.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a451a8a0818031))).map Grid.toRows)
private def box17503_5_gram1073_run0 : Option (Grid 11) := box17503_5_gram1073_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1073_run0_eq : (box17503_5_gram1072_left.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a451a8a0818031)) = box17503_5_gram1073_run0 := by decide +kernel

private theorem box17503_5_gram1073_run : box17503_5_gram1072_left.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a451a8a0818031) = box17503_5_gram1073_run0 :=
  box17503_5_gram1073_run0_eq

private def box17503_5_gram1073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1073_run0 0 0 1 10 (184029020196662) false).map Grid.toRows)
private def box17503_5_gram1073_left : Option (Grid 11) := box17503_5_gram1073_leftRows.map Grid.ofRows
private theorem box17503_5_gram1073_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1073_run0 0 0 1 10 (184029020196662) false = box17503_5_gram1073_left := by decide +kernel

private def box17503_5_gram1073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1073_run0 0 0 1 10 (184029020196662) true).map Grid.toRows)
private def box17503_5_gram1073_right : Option (Grid 11) := box17503_5_gram1073_rightRows.map Grid.ofRows
private theorem box17503_5_gram1073_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1073_run0 0 0 1 10 (184029020196662) true = box17503_5_gram1073_right := by decide +kernel

private def box17503_5_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1073_left.bind (run row17503Orientation.signs 8 0x906242a0928595439381904182a053a8a2859184605254a1438184a082a0a250a310431051a850a851a454a140a1a081))).map Grid.toRows)
private def box17503_5_gram1074_run0 : Option (Grid 11) := box17503_5_gram1074_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1074_run0_eq : (box17503_5_gram1073_left.bind (run row17503Orientation.signs 8 0x906242a0928595439381904182a053a8a2859184605254a1438184a082a0a250a310431051a850a851a454a140a1a081)) = box17503_5_gram1074_run0 := by decide +kernel

private def box17503_5_gram1074_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1074_run0.bind (run row17503Orientation.signs 8 0x906242a0928595439381904182a053a8a2859184605254a1438184a082a0a250))).map Grid.toRows)
private def box17503_5_gram1074_run8 : Option (Grid 11) := box17503_5_gram1074_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1074_run8_eq : (box17503_5_gram1074_run0.bind (run row17503Orientation.signs 8 0x906242a0928595439381904182a053a8a2859184605254a1438184a082a0a250)) = box17503_5_gram1074_run8 := by decide +kernel

private def box17503_5_gram1074_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1074_run8.bind (run row17503Orientation.signs 8 0x906242a0928595439381904182a053a8))).map Grid.toRows)
private def box17503_5_gram1074_run16 : Option (Grid 11) := box17503_5_gram1074_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1074_run16_eq : (box17503_5_gram1074_run8.bind (run row17503Orientation.signs 8 0x906242a0928595439381904182a053a8)) = box17503_5_gram1074_run16 := by decide +kernel

private theorem box17503_5_gram1074_run : box17503_5_gram1073_left.bind (run row17503Orientation.signs 24 0x906242a0928595439381904182a053a8a2859184605254a1438184a082a0a250a310431051a850a851a454a140a1a081) = box17503_5_gram1074_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x906242a0928595439381904182a053a8a2859184605254a1438184a082a0a250a310431051a850a851a454a140a1a081 box17503_5_gram1074_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x906242a0928595439381904182a053a8a2859184605254a1438184a082a0a250 box17503_5_gram1074_run8_eq (box17503_5_gram1074_run16_eq))

private def box17503_5_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1074_run16 0 0 8 10 (-56349978900045) false).map Grid.toRows)
private def box17503_5_gram1074_left : Option (Grid 11) := box17503_5_gram1074_leftRows.map Grid.ofRows
private theorem box17503_5_gram1074_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1074_run16 0 0 8 10 (-56349978900045) false = box17503_5_gram1074_left := by decide +kernel

private def box17503_5_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1074_run16 0 0 8 10 (-56349978900045) true).map Grid.toRows)
private def box17503_5_gram1074_right : Option (Grid 11) := box17503_5_gram1074_rightRows.map Grid.ofRows
private theorem box17503_5_gram1074_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1074_run16 0 0 8 10 (-56349978900045) true = box17503_5_gram1074_right := by decide +kernel

private def box17503_5_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1074_left.bind (run row17503Orientation.signs 8 0x4098809490529285954354a1938153a851a8918484a0))).map Grid.toRows)
private def box17503_5_gram1075_run0 : Option (Grid 11) := box17503_5_gram1075_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1075_run0_eq : (box17503_5_gram1074_left.bind (run row17503Orientation.signs 8 0x4098809490529285954354a1938153a851a8918484a0)) = box17503_5_gram1075_run0 := by decide +kernel

private def box17503_5_gram1075_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1075_run0.bind (run row17503Orientation.signs 3 0x409880949052))).map Grid.toRows)
private def box17503_5_gram1075_run8 : Option (Grid 11) := box17503_5_gram1075_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1075_run8_eq : (box17503_5_gram1075_run0.bind (run row17503Orientation.signs 3 0x409880949052)) = box17503_5_gram1075_run8 := by decide +kernel

private theorem box17503_5_gram1075_run : box17503_5_gram1074_left.bind (run row17503Orientation.signs 11 0x4098809490529285954354a1938153a851a8918484a0) = box17503_5_gram1075_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x4098809490529285954354a1938153a851a8918484a0 box17503_5_gram1075_run0_eq (box17503_5_gram1075_run8_eq)

def box17503_5_gram1075 : Tree 11 := .close 11 0x4098809490529285954354a1938153a851a8918484a0
private theorem box17503_5_gram1075_checked : box17503_5_gram1075.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1074_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1075_run (by decide +kernel)

private def box17503_5_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1074_right.bind (run row17503Orientation.signs 8 0xa24121a042982198a285928591a482949543924354a1a9819381438184a042a03240a920431053a832a851a84298a285928591849084954384a140a14381a08184a082a0))).map Grid.toRows)
private def box17503_5_gram1076_run0 : Option (Grid 11) := box17503_5_gram1076_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1076_run0_eq : (box17503_5_gram1074_right.bind (run row17503Orientation.signs 8 0xa24121a042982198a285928591a482949543924354a1a9819381438184a042a03240a920431053a832a851a84298a285928591849084954384a140a14381a08184a082a0)) = box17503_5_gram1076_run0 := by decide +kernel

private def box17503_5_gram1076_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1076_run0.bind (run row17503Orientation.signs 8 0xa24121a042982198a285928591a482949543924354a1a9819381438184a042a03240a920431053a832a851a84298a28592859184))).map Grid.toRows)
private def box17503_5_gram1076_run8 : Option (Grid 11) := box17503_5_gram1076_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1076_run8_eq : (box17503_5_gram1076_run0.bind (run row17503Orientation.signs 8 0xa24121a042982198a285928591a482949543924354a1a9819381438184a042a03240a920431053a832a851a84298a28592859184)) = box17503_5_gram1076_run8 := by decide +kernel

private def box17503_5_gram1076_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1076_run8.bind (run row17503Orientation.signs 8 0xa24121a042982198a285928591a482949543924354a1a9819381438184a042a03240a920))).map Grid.toRows)
private def box17503_5_gram1076_run16 : Option (Grid 11) := box17503_5_gram1076_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1076_run16_eq : (box17503_5_gram1076_run8.bind (run row17503Orientation.signs 8 0xa24121a042982198a285928591a482949543924354a1a9819381438184a042a03240a920)) = box17503_5_gram1076_run16 := by decide +kernel

private def box17503_5_gram1076_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1076_run16.bind (run row17503Orientation.signs 8 0xa24121a042982198a285928591a4829495439243))).map Grid.toRows)
private def box17503_5_gram1076_run24 : Option (Grid 11) := box17503_5_gram1076_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1076_run24_eq : (box17503_5_gram1076_run16.bind (run row17503Orientation.signs 8 0xa24121a042982198a285928591a4829495439243)) = box17503_5_gram1076_run24 := by decide +kernel

private def box17503_5_gram1076_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1076_run24.bind (run row17503Orientation.signs 2 0xa24121a0))).map Grid.toRows)
private def box17503_5_gram1076_run32 : Option (Grid 11) := box17503_5_gram1076_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1076_run32_eq : (box17503_5_gram1076_run24.bind (run row17503Orientation.signs 2 0xa24121a0)) = box17503_5_gram1076_run32 := by decide +kernel

private theorem box17503_5_gram1076_run : box17503_5_gram1074_right.bind (run row17503Orientation.signs 34 0xa24121a042982198a285928591a482949543924354a1a9819381438184a042a03240a920431053a832a851a84298a285928591849084954384a140a14381a08184a082a0) = box17503_5_gram1076_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa24121a042982198a285928591a482949543924354a1a9819381438184a042a03240a920431053a832a851a84298a285928591849084954384a140a14381a08184a082a0 box17503_5_gram1076_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa24121a042982198a285928591a482949543924354a1a9819381438184a042a03240a920431053a832a851a84298a28592859184 box17503_5_gram1076_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa24121a042982198a285928591a482949543924354a1a9819381438184a042a03240a920 box17503_5_gram1076_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa24121a042982198a285928591a4829495439243 box17503_5_gram1076_run24_eq (box17503_5_gram1076_run32_eq))))

def box17503_5_gram1076 : Tree 11 := .close 34 0xa24121a042982198a285928591a482949543924354a1a9819381438184a042a03240a920431053a832a851a84298a285928591849084954384a140a14381a08184a082a0
private theorem box17503_5_gram1076_checked : box17503_5_gram1076.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1074_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1076_run (by decide +kernel)

def box17503_5_gram1074 : Tree 11 := .split 24 0x906242a0928595439381904182a053a8a2859184605254a1438184a082a0a250a310431051a850a851a454a140a1a081 8 10 (-56349978900045) box17503_5_gram1075 box17503_5_gram1076
private theorem box17503_5_gram1074_checked : box17503_5_gram1074.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1073_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1074_run box17503_5_gram1074_left_eq box17503_5_gram1074_right_eq box17503_5_gram1075_checked box17503_5_gram1076_checked

private def box17503_5_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1073_right.bind (run row17503Orientation.signs 7 0x82a0a28551a454a182a0a310a041))).map Grid.toRows)
private def box17503_5_gram1077_run0 : Option (Grid 11) := box17503_5_gram1077_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1077_run0_eq : (box17503_5_gram1073_right.bind (run row17503Orientation.signs 7 0x82a0a28551a454a182a0a310a041)) = box17503_5_gram1077_run0 := by decide +kernel

private theorem box17503_5_gram1077_run : box17503_5_gram1073_right.bind (run row17503Orientation.signs 7 0x82a0a28551a454a182a0a310a041) = box17503_5_gram1077_run0 :=
  box17503_5_gram1077_run0_eq

private def box17503_5_gram1077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1077_run0 0 0 8 10 (-56349978900045) false).map Grid.toRows)
private def box17503_5_gram1077_left : Option (Grid 11) := box17503_5_gram1077_leftRows.map Grid.ofRows
private theorem box17503_5_gram1077_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1077_run0 0 0 8 10 (-56349978900045) false = box17503_5_gram1077_left := by decide +kernel

private def box17503_5_gram1077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1077_run0 0 0 8 10 (-56349978900045) true).map Grid.toRows)
private def box17503_5_gram1077_right : Option (Grid 11) := box17503_5_gram1077_rightRows.map Grid.ofRows
private theorem box17503_5_gram1077_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1077_run0 0 0 8 10 (-56349978900045) true = box17503_5_gram1077_right := by decide +kernel

private def box17503_5_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1077_left.bind (run row17503Orientation.signs 8 0x605254a142a053a851a850a8a28591a484a1))).map Grid.toRows)
private def box17503_5_gram1078_run0 : Option (Grid 11) := box17503_5_gram1078_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1078_run0_eq : (box17503_5_gram1077_left.bind (run row17503Orientation.signs 8 0x605254a142a053a851a850a8a28591a484a1)) = box17503_5_gram1078_run0 := by decide +kernel

private def box17503_5_gram1078_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1078_run0.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_5_gram1078_run8 : Option (Grid 11) := box17503_5_gram1078_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1078_run8_eq : (box17503_5_gram1078_run0.bind (run row17503Orientation.signs 1 0x6052)) = box17503_5_gram1078_run8 := by decide +kernel

private theorem box17503_5_gram1078_run : box17503_5_gram1077_left.bind (run row17503Orientation.signs 9 0x605254a142a053a851a850a8a28591a484a1) = box17503_5_gram1078_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x605254a142a053a851a850a8a28591a484a1 box17503_5_gram1078_run0_eq (box17503_5_gram1078_run8_eq)

private def box17503_5_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1078_run8 0 0 1 8 (110250863233233) false).map Grid.toRows)
private def box17503_5_gram1078_left : Option (Grid 11) := box17503_5_gram1078_leftRows.map Grid.ofRows
private theorem box17503_5_gram1078_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1078_run8 0 0 1 8 (110250863233233) false = box17503_5_gram1078_left := by decide +kernel

private def box17503_5_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1078_run8 0 0 1 8 (110250863233233) true).map Grid.toRows)
private def box17503_5_gram1078_right : Option (Grid 11) := box17503_5_gram1078_rightRows.map Grid.ofRows
private theorem box17503_5_gram1078_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1078_run8 0 0 1 8 (110250863233233) true = box17503_5_gram1078_right := by decide +kernel

private def box17503_5_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1078_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a285928595a3a943a981938182a04310918484a140a1a3814381a081))).map Grid.toRows)
private def box17503_5_gram1079_run0 : Option (Grid 11) := box17503_5_gram1079_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1079_run0_eq : (box17503_5_gram1078_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a285928595a3a943a981938182a04310918484a140a1a3814381a081)) = box17503_5_gram1079_run0 := by decide +kernel

private def box17503_5_gram1079_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1079_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a285928595a3a943a9819381))).map Grid.toRows)
private def box17503_5_gram1079_run8 : Option (Grid 11) := box17503_5_gram1079_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1079_run8_eq : (box17503_5_gram1079_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a285928595a3a943a9819381)) = box17503_5_gram1079_run8 := by decide +kernel

private def box17503_5_gram1079_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1079_run8.bind (run row17503Orientation.signs 1 0x82a9))).map Grid.toRows)
private def box17503_5_gram1079_run16 : Option (Grid 11) := box17503_5_gram1079_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1079_run16_eq : (box17503_5_gram1079_run8.bind (run row17503Orientation.signs 1 0x82a9)) = box17503_5_gram1079_run16 := by decide +kernel

private theorem box17503_5_gram1079_run : box17503_5_gram1078_left.bind (run row17503Orientation.signs 17 0x82a992a8a298a285928595a3a943a981938182a04310918484a140a1a3814381a081) = box17503_5_gram1079_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x82a992a8a298a285928595a3a943a981938182a04310918484a140a1a3814381a081 box17503_5_gram1079_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x82a992a8a298a285928595a3a943a9819381 box17503_5_gram1079_run8_eq (box17503_5_gram1079_run16_eq))

def box17503_5_gram1079 : Tree 11 := .close 17 0x82a992a8a298a285928595a3a943a981938182a04310918484a140a1a3814381a081
private theorem box17503_5_gram1079_checked : box17503_5_gram1079.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1078_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1079_run (by decide +kernel)

private def box17503_5_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1078_right.bind (run row17503Orientation.signs 8 0x82919281824184318231432191803240423021304320321032a993a891a890a84298a985a285928591a495a3a9439062938143814081904182a021a053a892859184954384a1a981a381938143818031))).map Grid.toRows)
private def box17503_5_gram1080_run0 : Option (Grid 11) := box17503_5_gram1080_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1080_run0_eq : (box17503_5_gram1078_right.bind (run row17503Orientation.signs 8 0x82919281824184318231432191803240423021304320321032a993a891a890a84298a985a285928591a495a3a9439062938143814081904182a021a053a892859184954384a1a981a381938143818031)) = box17503_5_gram1080_run0 := by decide +kernel

private def box17503_5_gram1080_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1080_run0.bind (run row17503Orientation.signs 8 0x82919281824184318231432191803240423021304320321032a993a891a890a84298a985a285928591a495a3a9439062938143814081904182a021a053a89285))).map Grid.toRows)
private def box17503_5_gram1080_run8 : Option (Grid 11) := box17503_5_gram1080_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1080_run8_eq : (box17503_5_gram1080_run0.bind (run row17503Orientation.signs 8 0x82919281824184318231432191803240423021304320321032a993a891a890a84298a985a285928591a495a3a9439062938143814081904182a021a053a89285)) = box17503_5_gram1080_run8 := by decide +kernel

private def box17503_5_gram1080_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1080_run8.bind (run row17503Orientation.signs 8 0x82919281824184318231432191803240423021304320321032a993a891a890a84298a985a285928591a495a3a9439062))).map Grid.toRows)
private def box17503_5_gram1080_run16 : Option (Grid 11) := box17503_5_gram1080_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1080_run16_eq : (box17503_5_gram1080_run8.bind (run row17503Orientation.signs 8 0x82919281824184318231432191803240423021304320321032a993a891a890a84298a985a285928591a495a3a9439062)) = box17503_5_gram1080_run16 := by decide +kernel

private def box17503_5_gram1080_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1080_run16.bind (run row17503Orientation.signs 8 0x82919281824184318231432191803240423021304320321032a993a891a890a8))).map Grid.toRows)
private def box17503_5_gram1080_run24 : Option (Grid 11) := box17503_5_gram1080_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1080_run24_eq : (box17503_5_gram1080_run16.bind (run row17503Orientation.signs 8 0x82919281824184318231432191803240423021304320321032a993a891a890a8)) = box17503_5_gram1080_run24 := by decide +kernel

private def box17503_5_gram1080_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1080_run24.bind (run row17503Orientation.signs 8 0x82919281824184318231432191803240))).map Grid.toRows)
private def box17503_5_gram1080_run32 : Option (Grid 11) := box17503_5_gram1080_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1080_run32_eq : (box17503_5_gram1080_run24.bind (run row17503Orientation.signs 8 0x82919281824184318231432191803240)) = box17503_5_gram1080_run32 := by decide +kernel

private theorem box17503_5_gram1080_run : box17503_5_gram1078_right.bind (run row17503Orientation.signs 40 0x82919281824184318231432191803240423021304320321032a993a891a890a84298a985a285928591a495a3a9439062938143814081904182a021a053a892859184954384a1a981a381938143818031) = box17503_5_gram1080_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x82919281824184318231432191803240423021304320321032a993a891a890a84298a985a285928591a495a3a9439062938143814081904182a021a053a892859184954384a1a981a381938143818031 box17503_5_gram1080_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x82919281824184318231432191803240423021304320321032a993a891a890a84298a985a285928591a495a3a9439062938143814081904182a021a053a89285 box17503_5_gram1080_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x82919281824184318231432191803240423021304320321032a993a891a890a84298a985a285928591a495a3a9439062 box17503_5_gram1080_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x82919281824184318231432191803240423021304320321032a993a891a890a8 box17503_5_gram1080_run24_eq (box17503_5_gram1080_run32_eq))))

def box17503_5_gram1080 : Tree 11 := .close 40 0x82919281824184318231432191803240423021304320321032a993a891a890a84298a985a285928591a495a3a9439062938143814081904182a021a053a892859184954384a1a981a381938143818031
private theorem box17503_5_gram1080_checked : box17503_5_gram1080.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1078_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1080_run (by decide +kernel)

def box17503_5_gram1078 : Tree 11 := .split 9 0x605254a142a053a851a850a8a28591a484a1 1 8 (110250863233233) box17503_5_gram1079 box17503_5_gram1080
private theorem box17503_5_gram1078_checked : box17503_5_gram1078.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1077_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1078_run box17503_5_gram1078_left_eq box17503_5_gram1078_right_eq box17503_5_gram1079_checked box17503_5_gram1080_checked

private def box17503_5_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1077_right.bind (run row17503Orientation.signs 8 0x8410409890529285954354a193814381904182a0431053a851a850a8918484a140a1a081))).map Grid.toRows)
private def box17503_5_gram1081_run0 : Option (Grid 11) := box17503_5_gram1081_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1081_run0_eq : (box17503_5_gram1077_right.bind (run row17503Orientation.signs 8 0x8410409890529285954354a193814381904182a0431053a851a850a8918484a140a1a081)) = box17503_5_gram1081_run0 := by decide +kernel

private def box17503_5_gram1081_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1081_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a193814381904182a0))).map Grid.toRows)
private def box17503_5_gram1081_run8 : Option (Grid 11) := box17503_5_gram1081_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1081_run8_eq : (box17503_5_gram1081_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954354a193814381904182a0)) = box17503_5_gram1081_run8 := by decide +kernel

private def box17503_5_gram1081_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1081_run8.bind (run row17503Orientation.signs 2 0x84104098))).map Grid.toRows)
private def box17503_5_gram1081_run16 : Option (Grid 11) := box17503_5_gram1081_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1081_run16_eq : (box17503_5_gram1081_run8.bind (run row17503Orientation.signs 2 0x84104098)) = box17503_5_gram1081_run16 := by decide +kernel

private theorem box17503_5_gram1081_run : box17503_5_gram1077_right.bind (run row17503Orientation.signs 18 0x8410409890529285954354a193814381904182a0431053a851a850a8918484a140a1a081) = box17503_5_gram1081_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8410409890529285954354a193814381904182a0431053a851a850a8918484a140a1a081 box17503_5_gram1081_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8410409890529285954354a193814381904182a0 box17503_5_gram1081_run8_eq (box17503_5_gram1081_run16_eq))

def box17503_5_gram1081 : Tree 11 := .close 18 0x8410409890529285954354a193814381904182a0431053a851a850a8918484a140a1a081
private theorem box17503_5_gram1081_checked : box17503_5_gram1081.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1077_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1081_run (by decide +kernel)

def box17503_5_gram1077 : Tree 11 := .split 7 0x82a0a28551a454a182a0a310a041 8 10 (-56349978900045) box17503_5_gram1078 box17503_5_gram1081
private theorem box17503_5_gram1077_checked : box17503_5_gram1077.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1073_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1077_run box17503_5_gram1077_left_eq box17503_5_gram1077_right_eq box17503_5_gram1078_checked box17503_5_gram1081_checked

def box17503_5_gram1073 : Tree 11 := .split 8 0x51a454a151a454a151a451a8a0818031 1 10 (184029020196662) box17503_5_gram1074 box17503_5_gram1077
private theorem box17503_5_gram1073_checked : box17503_5_gram1073.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1072_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1073_run box17503_5_gram1073_left_eq box17503_5_gram1073_right_eq box17503_5_gram1074_checked box17503_5_gram1077_checked

private def box17503_5_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1072_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_5_gram1082_run0 : Option (Grid 11) := box17503_5_gram1082_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1082_run0_eq : (box17503_5_gram1072_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_5_gram1082_run0 := by decide +kernel

private theorem box17503_5_gram1082_run : box17503_5_gram1072_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_5_gram1082_run0 :=
  box17503_5_gram1082_run0_eq

private def box17503_5_gram1082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1082_run0 0 0 1 10 (184029020196662) false).map Grid.toRows)
private def box17503_5_gram1082_left : Option (Grid 11) := box17503_5_gram1082_leftRows.map Grid.ofRows
private theorem box17503_5_gram1082_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1082_run0 0 0 1 10 (184029020196662) false = box17503_5_gram1082_left := by decide +kernel

private def box17503_5_gram1082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1082_run0 0 0 1 10 (184029020196662) true).map Grid.toRows)
private def box17503_5_gram1082_right : Option (Grid 11) := box17503_5_gram1082_rightRows.map Grid.ofRows
private theorem box17503_5_gram1082_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1082_run0 0 0 1 10 (184029020196662) true = box17503_5_gram1082_right := by decide +kernel

private def box17503_5_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1082_left.bind (run row17503Orientation.signs 8 0x50a151a454a184a051a851a4a081a031))).map Grid.toRows)
private def box17503_5_gram1083_run0 : Option (Grid 11) := box17503_5_gram1083_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1083_run0_eq : (box17503_5_gram1082_left.bind (run row17503Orientation.signs 8 0x50a151a454a184a051a851a4a081a031)) = box17503_5_gram1083_run0 := by decide +kernel

private theorem box17503_5_gram1083_run : box17503_5_gram1082_left.bind (run row17503Orientation.signs 8 0x50a151a454a184a051a851a4a081a031) = box17503_5_gram1083_run0 :=
  box17503_5_gram1083_run0_eq

private def box17503_5_gram1083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1083_run0 0 0 8 10 (-56349978900045) false).map Grid.toRows)
private def box17503_5_gram1083_left : Option (Grid 11) := box17503_5_gram1083_leftRows.map Grid.ofRows
private theorem box17503_5_gram1083_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1083_run0 0 0 8 10 (-56349978900045) false = box17503_5_gram1083_left := by decide +kernel

private def box17503_5_gram1083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1083_run0 0 0 8 10 (-56349978900045) true).map Grid.toRows)
private def box17503_5_gram1083_right : Option (Grid 11) := box17503_5_gram1083_rightRows.map Grid.ofRows
private theorem box17503_5_gram1083_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1083_run0 0 0 8 10 (-56349978900045) true = box17503_5_gram1083_right := by decide +kernel

private def box17503_5_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1083_left.bind (run row17503Orientation.signs 6 0x91a450a1a98191a851a884a1))).map Grid.toRows)
private def box17503_5_gram1084_run0 : Option (Grid 11) := box17503_5_gram1084_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1084_run0_eq : (box17503_5_gram1083_left.bind (run row17503Orientation.signs 6 0x91a450a1a98191a851a884a1)) = box17503_5_gram1084_run0 := by decide +kernel

private theorem box17503_5_gram1084_run : box17503_5_gram1083_left.bind (run row17503Orientation.signs 6 0x91a450a1a98191a851a884a1) = box17503_5_gram1084_run0 :=
  box17503_5_gram1084_run0_eq

private def box17503_5_gram1084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1084_run0 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram1084_left : Option (Grid 11) := box17503_5_gram1084_leftRows.map Grid.ofRows
private theorem box17503_5_gram1084_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1084_run0 0 0 1 8 (134978309259830) false = box17503_5_gram1084_left := by decide +kernel

private def box17503_5_gram1084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1084_run0 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram1084_right : Option (Grid 11) := box17503_5_gram1084_rightRows.map Grid.ofRows
private theorem box17503_5_gram1084_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1084_run0 0 0 1 8 (134978309259830) true = box17503_5_gram1084_right := by decide +kernel

private def box17503_5_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1084_left.bind (run row17503Orientation.signs 8 0x8094905292a12130321032a995a893a891a8a985a28591a4a943954354a14381408182a0a250215053a851a850a884a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram1085_run0 : Option (Grid 11) := box17503_5_gram1085_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1085_run0_eq : (box17503_5_gram1084_left.bind (run row17503Orientation.signs 8 0x8094905292a12130321032a995a893a891a8a985a28591a4a943954354a14381408182a0a250215053a851a850a884a1a981a3819381a0818031)) = box17503_5_gram1085_run0 := by decide +kernel

private def box17503_5_gram1085_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1085_run0.bind (run row17503Orientation.signs 8 0x8094905292a12130321032a995a893a891a8a985a28591a4a943954354a14381408182a0a250215053a8))).map Grid.toRows)
private def box17503_5_gram1085_run8 : Option (Grid 11) := box17503_5_gram1085_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1085_run8_eq : (box17503_5_gram1085_run0.bind (run row17503Orientation.signs 8 0x8094905292a12130321032a995a893a891a8a985a28591a4a943954354a14381408182a0a250215053a8)) = box17503_5_gram1085_run8 := by decide +kernel

private def box17503_5_gram1085_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1085_run8.bind (run row17503Orientation.signs 8 0x8094905292a12130321032a995a893a891a8a985a28591a4a943))).map Grid.toRows)
private def box17503_5_gram1085_run16 : Option (Grid 11) := box17503_5_gram1085_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1085_run16_eq : (box17503_5_gram1085_run8.bind (run row17503Orientation.signs 8 0x8094905292a12130321032a995a893a891a8a985a28591a4a943)) = box17503_5_gram1085_run16 := by decide +kernel

private def box17503_5_gram1085_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1085_run16.bind (run row17503Orientation.signs 5 0x8094905292a121303210))).map Grid.toRows)
private def box17503_5_gram1085_run24 : Option (Grid 11) := box17503_5_gram1085_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1085_run24_eq : (box17503_5_gram1085_run16.bind (run row17503Orientation.signs 5 0x8094905292a121303210)) = box17503_5_gram1085_run24 := by decide +kernel

private theorem box17503_5_gram1085_run : box17503_5_gram1084_left.bind (run row17503Orientation.signs 29 0x8094905292a12130321032a995a893a891a8a985a28591a4a943954354a14381408182a0a250215053a851a850a884a1a981a3819381a0818031) = box17503_5_gram1085_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8094905292a12130321032a995a893a891a8a985a28591a4a943954354a14381408182a0a250215053a851a850a884a1a981a3819381a0818031 box17503_5_gram1085_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8094905292a12130321032a995a893a891a8a985a28591a4a943954354a14381408182a0a250215053a8 box17503_5_gram1085_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905292a12130321032a995a893a891a8a985a28591a4a943 box17503_5_gram1085_run16_eq (box17503_5_gram1085_run24_eq)))

def box17503_5_gram1085 : Tree 11 := .close 29 0x8094905292a12130321032a995a893a891a8a985a28591a4a943954354a14381408182a0a250215053a851a850a884a1a981a3819381a0818031
private theorem box17503_5_gram1085_checked : box17503_5_gram1085.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1084_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1085_run (by decide +kernel)

private def box17503_5_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1084_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a2512130321032a995a893a891a8a985a28591a495a3a9434381903182a0a250215093a853a851a850a8a94384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram1086_run0 : Option (Grid 11) := box17503_5_gram1086_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1086_run0_eq : (box17503_5_gram1084_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a2512130321032a995a893a891a8a985a28591a495a3a9434381903182a0a250215093a853a851a850a8a94384a140a1a981a38193814381a0818031)) = box17503_5_gram1086_run0 := by decide +kernel

private def box17503_5_gram1086_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1086_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a2512130321032a995a893a891a8a985a28591a495a3a9434381903182a0a250215093a853a851a850a8a943))).map Grid.toRows)
private def box17503_5_gram1086_run8 : Option (Grid 11) := box17503_5_gram1086_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1086_run8_eq : (box17503_5_gram1086_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a2512130321032a995a893a891a8a985a28591a495a3a9434381903182a0a250215093a853a851a850a8a943)) = box17503_5_gram1086_run8 := by decide +kernel

private def box17503_5_gram1086_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1086_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a2512130321032a995a893a891a8a985a28591a495a3a94343819031))).map Grid.toRows)
private def box17503_5_gram1086_run16 : Option (Grid 11) := box17503_5_gram1086_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1086_run16_eq : (box17503_5_gram1086_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a2512130321032a995a893a891a8a985a28591a495a3a94343819031)) = box17503_5_gram1086_run16 := by decide +kernel

private def box17503_5_gram1086_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1086_run16.bind (run row17503Orientation.signs 8 0x80944093905292a1a2512130321032a995a893a8))).map Grid.toRows)
private def box17503_5_gram1086_run24 : Option (Grid 11) := box17503_5_gram1086_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1086_run24_eq : (box17503_5_gram1086_run16.bind (run row17503Orientation.signs 8 0x80944093905292a1a2512130321032a995a893a8)) = box17503_5_gram1086_run24 := by decide +kernel

private def box17503_5_gram1086_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1086_run24.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_5_gram1086_run32 : Option (Grid 11) := box17503_5_gram1086_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1086_run32_eq : (box17503_5_gram1086_run24.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_5_gram1086_run32 := by decide +kernel

private theorem box17503_5_gram1086_run : box17503_5_gram1084_right.bind (run row17503Orientation.signs 34 0x80944093905292a1a2512130321032a995a893a891a8a985a28591a495a3a9434381903182a0a250215093a853a851a850a8a94384a140a1a981a38193814381a0818031) = box17503_5_gram1086_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x80944093905292a1a2512130321032a995a893a891a8a985a28591a495a3a9434381903182a0a250215093a853a851a850a8a94384a140a1a981a38193814381a0818031 box17503_5_gram1086_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x80944093905292a1a2512130321032a995a893a891a8a985a28591a495a3a9434381903182a0a250215093a853a851a850a8a943 box17503_5_gram1086_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x80944093905292a1a2512130321032a995a893a891a8a985a28591a495a3a94343819031 box17503_5_gram1086_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x80944093905292a1a2512130321032a995a893a8 box17503_5_gram1086_run24_eq (box17503_5_gram1086_run32_eq))))

def box17503_5_gram1086 : Tree 11 := .close 34 0x80944093905292a1a2512130321032a995a893a891a8a985a28591a495a3a9434381903182a0a250215093a853a851a850a8a94384a140a1a981a38193814381a0818031
private theorem box17503_5_gram1086_checked : box17503_5_gram1086.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1084_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1086_run (by decide +kernel)

def box17503_5_gram1084 : Tree 11 := .split 6 0x91a450a1a98191a851a884a1 1 8 (134978309259830) box17503_5_gram1085 box17503_5_gram1086
private theorem box17503_5_gram1084_checked : box17503_5_gram1084.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1083_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1084_run box17503_5_gram1084_left_eq box17503_5_gram1084_right_eq box17503_5_gram1085_checked box17503_5_gram1086_checked

private def box17503_5_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1083_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a25151a8a081))).map Grid.toRows)
private def box17503_5_gram1087_run0 : Option (Grid 11) := box17503_5_gram1087_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1087_run0_eq : (box17503_5_gram1083_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a25151a8a081)) = box17503_5_gram1087_run0 := by decide +kernel

private theorem box17503_5_gram1087_run : box17503_5_gram1083_right.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a25151a8a081) = box17503_5_gram1087_run0 :=
  box17503_5_gram1087_run0_eq

private def box17503_5_gram1087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1087_run0 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram1087_left : Option (Grid 11) := box17503_5_gram1087_leftRows.map Grid.ofRows
private theorem box17503_5_gram1087_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1087_run0 0 0 1 8 (134978309259830) false = box17503_5_gram1087_left := by decide +kernel

private def box17503_5_gram1087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1087_run0 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram1087_right : Option (Grid 11) := box17503_5_gram1087_rightRows.map Grid.ofRows
private theorem box17503_5_gram1087_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1087_run0 0 0 1 8 (134978309259830) true = box17503_5_gram1087_right := by decide +kernel

private def box17503_5_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1087_left.bind (run row17503Orientation.signs 8 0x328082a932a993a892a8a28592a3a943a9819381438182a0918484a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram1088_run0 : Option (Grid 11) := box17503_5_gram1088_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1088_run0_eq : (box17503_5_gram1087_left.bind (run row17503Orientation.signs 8 0x328082a932a993a892a8a28592a3a943a9819381438182a0918484a1a381a0818031)) = box17503_5_gram1088_run0 := by decide +kernel

private def box17503_5_gram1088_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1088_run0.bind (run row17503Orientation.signs 8 0x328082a932a993a892a8a28592a3a943a981))).map Grid.toRows)
private def box17503_5_gram1088_run8 : Option (Grid 11) := box17503_5_gram1088_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1088_run8_eq : (box17503_5_gram1088_run0.bind (run row17503Orientation.signs 8 0x328082a932a993a892a8a28592a3a943a981)) = box17503_5_gram1088_run8 := by decide +kernel

private def box17503_5_gram1088_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1088_run8.bind (run row17503Orientation.signs 1 0x3280))).map Grid.toRows)
private def box17503_5_gram1088_run16 : Option (Grid 11) := box17503_5_gram1088_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1088_run16_eq : (box17503_5_gram1088_run8.bind (run row17503Orientation.signs 1 0x3280)) = box17503_5_gram1088_run16 := by decide +kernel

private theorem box17503_5_gram1088_run : box17503_5_gram1087_left.bind (run row17503Orientation.signs 17 0x328082a932a993a892a8a28592a3a943a9819381438182a0918484a1a381a0818031) = box17503_5_gram1088_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x328082a932a993a892a8a28592a3a943a9819381438182a0918484a1a381a0818031 box17503_5_gram1088_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x328082a932a993a892a8a28592a3a943a981 box17503_5_gram1088_run8_eq (box17503_5_gram1088_run16_eq))

def box17503_5_gram1088 : Tree 11 := .close 17 0x328082a932a993a892a8a28592a3a943a9819381438182a0918484a1a381a0818031
private theorem box17503_5_gram1088_checked : box17503_5_gram1088.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1087_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1088_run (by decide +kernel)

private def box17503_5_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1087_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a891a851a850a890a4918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram1089_run0 : Option (Grid 11) := box17503_5_gram1089_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1089_run0_eq : (box17503_5_gram1087_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a891a851a850a890a4918484a140a1a381a0818031)) = box17503_5_gram1089_run0 := by decide +kernel

private def box17503_5_gram1089_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1089_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a891a851a8))).map Grid.toRows)
private def box17503_5_gram1089_run8 : Option (Grid 11) := box17503_5_gram1089_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1089_run8_eq : (box17503_5_gram1089_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a891a851a8)) = box17503_5_gram1089_run8 := by decide +kernel

private def box17503_5_gram1089_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1089_run8.bind (run row17503Orientation.signs 4 0x8094905292859543))).map Grid.toRows)
private def box17503_5_gram1089_run16 : Option (Grid 11) := box17503_5_gram1089_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1089_run16_eq : (box17503_5_gram1089_run8.bind (run row17503Orientation.signs 4 0x8094905292859543)) = box17503_5_gram1089_run16 := by decide +kernel

private theorem box17503_5_gram1089_run : box17503_5_gram1087_right.bind (run row17503Orientation.signs 20 0x809490529285954354a193814381408182a053a891a851a850a890a4918484a140a1a381a0818031) = box17503_5_gram1089_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490529285954354a193814381408182a053a891a851a850a890a4918484a140a1a381a0818031 box17503_5_gram1089_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490529285954354a193814381408182a053a891a851a8 box17503_5_gram1089_run8_eq (box17503_5_gram1089_run16_eq))

def box17503_5_gram1089 : Tree 11 := .close 20 0x809490529285954354a193814381408182a053a891a851a850a890a4918484a140a1a381a0818031
private theorem box17503_5_gram1089_checked : box17503_5_gram1089.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1087_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1089_run (by decide +kernel)

def box17503_5_gram1087 : Tree 11 := .split 7 0xa28582a0a28582a0a25151a8a081 1 8 (134978309259830) box17503_5_gram1088 box17503_5_gram1089
private theorem box17503_5_gram1087_checked : box17503_5_gram1087.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1083_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1087_run box17503_5_gram1087_left_eq box17503_5_gram1087_right_eq box17503_5_gram1088_checked box17503_5_gram1089_checked

def box17503_5_gram1083 : Tree 11 := .split 8 0x50a151a454a184a051a851a4a081a031 8 10 (-56349978900045) box17503_5_gram1084 box17503_5_gram1087
private theorem box17503_5_gram1083_checked : box17503_5_gram1083.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1082_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1083_run box17503_5_gram1083_left_eq box17503_5_gram1083_right_eq box17503_5_gram1084_checked box17503_5_gram1087_checked

private def box17503_5_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1082_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a98191a451a454a150a1a98191a451a487a384a354a1a9814381a37184a051a891a451a4718387a184a1a041a031))).map Grid.toRows)
private def box17503_5_gram1090_run0 : Option (Grid 11) := box17503_5_gram1090_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1090_run0_eq : (box17503_5_gram1082_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a98191a451a454a150a1a98191a451a487a384a354a1a9814381a37184a051a891a451a4718387a184a1a041a031)) = box17503_5_gram1090_run0 := by decide +kernel

private def box17503_5_gram1090_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1090_run0.bind (run row17503Orientation.signs 8 0x91a451a454a1a98191a451a454a150a1a98191a451a487a384a354a1a9814381a37184a0))).map Grid.toRows)
private def box17503_5_gram1090_run8 : Option (Grid 11) := box17503_5_gram1090_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1090_run8_eq : (box17503_5_gram1090_run0.bind (run row17503Orientation.signs 8 0x91a451a454a1a98191a451a454a150a1a98191a451a487a384a354a1a9814381a37184a0)) = box17503_5_gram1090_run8 := by decide +kernel

private def box17503_5_gram1090_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1090_run8.bind (run row17503Orientation.signs 8 0x91a451a454a1a98191a451a454a150a1a98191a4))).map Grid.toRows)
private def box17503_5_gram1090_run16 : Option (Grid 11) := box17503_5_gram1090_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1090_run16_eq : (box17503_5_gram1090_run8.bind (run row17503Orientation.signs 8 0x91a451a454a1a98191a451a454a150a1a98191a4)) = box17503_5_gram1090_run16 := by decide +kernel

private def box17503_5_gram1090_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1090_run16.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_5_gram1090_run24 : Option (Grid 11) := box17503_5_gram1090_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1090_run24_eq : (box17503_5_gram1090_run16.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_5_gram1090_run24 := by decide +kernel

private theorem box17503_5_gram1090_run : box17503_5_gram1082_right.bind (run row17503Orientation.signs 26 0x91a451a454a1a98191a451a454a150a1a98191a451a487a384a354a1a9814381a37184a051a891a451a4718387a184a1a041a031) = box17503_5_gram1090_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x91a451a454a1a98191a451a454a150a1a98191a451a487a384a354a1a9814381a37184a051a891a451a4718387a184a1a041a031 box17503_5_gram1090_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x91a451a454a1a98191a451a454a150a1a98191a451a487a384a354a1a9814381a37184a0 box17503_5_gram1090_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x91a451a454a1a98191a451a454a150a1a98191a4 box17503_5_gram1090_run16_eq (box17503_5_gram1090_run24_eq)))

private def box17503_5_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1090_run24 0 0 8 10 (-56349978900045) false).map Grid.toRows)
private def box17503_5_gram1090_left : Option (Grid 11) := box17503_5_gram1090_leftRows.map Grid.ofRows
private theorem box17503_5_gram1090_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1090_run24 0 0 8 10 (-56349978900045) false = box17503_5_gram1090_left := by decide +kernel

private def box17503_5_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1090_run24 0 0 8 10 (-56349978900045) true).map Grid.toRows)
private def box17503_5_gram1090_right : Option (Grid 11) := box17503_5_gram1090_rightRows.map Grid.ofRows
private theorem box17503_5_gram1090_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1090_run24 0 0 8 10 (-56349978900045) true = box17503_5_gram1090_right := by decide +kernel

private def box17503_5_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1090_left.bind (run row17503Orientation.signs 8 0x913093109052923190312130321095a893a8329591a492a3a943a251215095a893a853a891a8a98551a495a354a3a94393814381a37153a891a851a850a891a4718387a184a150a1a981a081))).map Grid.toRows)
private def box17503_5_gram1091_run0 : Option (Grid 11) := box17503_5_gram1091_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1091_run0_eq : (box17503_5_gram1090_left.bind (run row17503Orientation.signs 8 0x913093109052923190312130321095a893a8329591a492a3a943a251215095a893a853a891a8a98551a495a354a3a94393814381a37153a891a851a850a891a4718387a184a150a1a981a081)) = box17503_5_gram1091_run0 := by decide +kernel

private def box17503_5_gram1091_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1091_run0.bind (run row17503Orientation.signs 8 0x913093109052923190312130321095a893a8329591a492a3a943a251215095a893a853a891a8a98551a495a354a3a94393814381a37153a891a851a8))).map Grid.toRows)
private def box17503_5_gram1091_run8 : Option (Grid 11) := box17503_5_gram1091_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1091_run8_eq : (box17503_5_gram1091_run0.bind (run row17503Orientation.signs 8 0x913093109052923190312130321095a893a8329591a492a3a943a251215095a893a853a891a8a98551a495a354a3a94393814381a37153a891a851a8)) = box17503_5_gram1091_run8 := by decide +kernel

private def box17503_5_gram1091_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1091_run8.bind (run row17503Orientation.signs 8 0x913093109052923190312130321095a893a8329591a492a3a943a251215095a893a853a891a8a98551a495a3))).map Grid.toRows)
private def box17503_5_gram1091_run16 : Option (Grid 11) := box17503_5_gram1091_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1091_run16_eq : (box17503_5_gram1091_run8.bind (run row17503Orientation.signs 8 0x913093109052923190312130321095a893a8329591a492a3a943a251215095a893a853a891a8a98551a495a3)) = box17503_5_gram1091_run16 := by decide +kernel

private def box17503_5_gram1091_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1091_run16.bind (run row17503Orientation.signs 8 0x913093109052923190312130321095a893a8329591a492a3a943a251))).map Grid.toRows)
private def box17503_5_gram1091_run24 : Option (Grid 11) := box17503_5_gram1091_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1091_run24_eq : (box17503_5_gram1091_run16.bind (run row17503Orientation.signs 8 0x913093109052923190312130321095a893a8329591a492a3a943a251)) = box17503_5_gram1091_run24 := by decide +kernel

private def box17503_5_gram1091_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1091_run24.bind (run row17503Orientation.signs 6 0x913093109052923190312130))).map Grid.toRows)
private def box17503_5_gram1091_run32 : Option (Grid 11) := box17503_5_gram1091_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1091_run32_eq : (box17503_5_gram1091_run24.bind (run row17503Orientation.signs 6 0x913093109052923190312130)) = box17503_5_gram1091_run32 := by decide +kernel

private theorem box17503_5_gram1091_run : box17503_5_gram1090_left.bind (run row17503Orientation.signs 38 0x913093109052923190312130321095a893a8329591a492a3a943a251215095a893a853a891a8a98551a495a354a3a94393814381a37153a891a851a850a891a4718387a184a150a1a981a081) = box17503_5_gram1091_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x913093109052923190312130321095a893a8329591a492a3a943a251215095a893a853a891a8a98551a495a354a3a94393814381a37153a891a851a850a891a4718387a184a150a1a981a081 box17503_5_gram1091_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x913093109052923190312130321095a893a8329591a492a3a943a251215095a893a853a891a8a98551a495a354a3a94393814381a37153a891a851a8 box17503_5_gram1091_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x913093109052923190312130321095a893a8329591a492a3a943a251215095a893a853a891a8a98551a495a3 box17503_5_gram1091_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x913093109052923190312130321095a893a8329591a492a3a943a251 box17503_5_gram1091_run24_eq (box17503_5_gram1091_run32_eq))))

def box17503_5_gram1091 : Tree 11 := .close 38 0x913093109052923190312130321095a893a8329591a492a3a943a251215095a893a853a891a8a98551a495a354a3a94393814381a37153a891a851a850a891a4718387a184a150a1a981a081
private theorem box17503_5_gram1091_checked : box17503_5_gram1091.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1090_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1091_run (by decide +kernel)

private def box17503_5_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1090_right.bind (run row17503Orientation.signs 8 0x91a4a981503153a891a851a891a487a384a1a981))).map Grid.toRows)
private def box17503_5_gram1092_run0 : Option (Grid 11) := box17503_5_gram1092_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1092_run0_eq : (box17503_5_gram1090_right.bind (run row17503Orientation.signs 8 0x91a4a981503153a891a851a891a487a384a1a981)) = box17503_5_gram1092_run0 := by decide +kernel

private def box17503_5_gram1092_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1092_run0.bind (run row17503Orientation.signs 2 0x91a4a981))).map Grid.toRows)
private def box17503_5_gram1092_run8 : Option (Grid 11) := box17503_5_gram1092_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1092_run8_eq : (box17503_5_gram1092_run0.bind (run row17503Orientation.signs 2 0x91a4a981)) = box17503_5_gram1092_run8 := by decide +kernel

private theorem box17503_5_gram1092_run : box17503_5_gram1090_right.bind (run row17503Orientation.signs 10 0x91a4a981503153a891a851a891a487a384a1a981) = box17503_5_gram1092_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x91a4a981503153a891a851a891a487a384a1a981 box17503_5_gram1092_run0_eq (box17503_5_gram1092_run8_eq)

private def box17503_5_gram1092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1092_run8 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram1092_left : Option (Grid 11) := box17503_5_gram1092_leftRows.map Grid.ofRows
private theorem box17503_5_gram1092_left_eq : splitChild? row17503Orientation.signs box17503_5_gram1092_run8 0 0 1 8 (134978309259830) false = box17503_5_gram1092_left := by decide +kernel

private def box17503_5_gram1092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram1092_run8 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram1092_right : Option (Grid 11) := box17503_5_gram1092_rightRows.map Grid.ofRows
private theorem box17503_5_gram1092_right_eq : splitChild? row17503Orientation.signs box17503_5_gram1092_run8 0 0 1 8 (134978309259830) true = box17503_5_gram1092_right := by decide +kernel

private def box17503_5_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1092_left.bind (run row17503Orientation.signs 8 0x1094409393a291a290a2a09291529052a932a28192818231a32182a02130321032a993a891a890a8a985a285928591a495a3a9434381408182a0a250215093a851a850a890a4a94384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram1093_run0 : Option (Grid 11) := box17503_5_gram1093_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1093_run0_eq : (box17503_5_gram1092_left.bind (run row17503Orientation.signs 8 0x1094409393a291a290a2a09291529052a932a28192818231a32182a02130321032a993a891a890a8a985a285928591a495a3a9434381408182a0a250215093a851a850a890a4a94384a140a1a981a38193814381a0818031)) = box17503_5_gram1093_run0 := by decide +kernel

private def box17503_5_gram1093_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1093_run0.bind (run row17503Orientation.signs 8 0x1094409393a291a290a2a09291529052a932a28192818231a32182a02130321032a993a891a890a8a985a285928591a495a3a9434381408182a0a250215093a851a850a890a4a943))).map Grid.toRows)
private def box17503_5_gram1093_run8 : Option (Grid 11) := box17503_5_gram1093_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1093_run8_eq : (box17503_5_gram1093_run0.bind (run row17503Orientation.signs 8 0x1094409393a291a290a2a09291529052a932a28192818231a32182a02130321032a993a891a890a8a985a285928591a495a3a9434381408182a0a250215093a851a850a890a4a943)) = box17503_5_gram1093_run8 := by decide +kernel

private def box17503_5_gram1093_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1093_run8.bind (run row17503Orientation.signs 8 0x1094409393a291a290a2a09291529052a932a28192818231a32182a02130321032a993a891a890a8a985a285928591a495a3a94343814081))).map Grid.toRows)
private def box17503_5_gram1093_run16 : Option (Grid 11) := box17503_5_gram1093_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1093_run16_eq : (box17503_5_gram1093_run8.bind (run row17503Orientation.signs 8 0x1094409393a291a290a2a09291529052a932a28192818231a32182a02130321032a993a891a890a8a985a285928591a495a3a94343814081)) = box17503_5_gram1093_run16 := by decide +kernel

private def box17503_5_gram1093_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1093_run16.bind (run row17503Orientation.signs 8 0x1094409393a291a290a2a09291529052a932a28192818231a32182a02130321032a993a891a890a8))).map Grid.toRows)
private def box17503_5_gram1093_run24 : Option (Grid 11) := box17503_5_gram1093_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1093_run24_eq : (box17503_5_gram1093_run16.bind (run row17503Orientation.signs 8 0x1094409393a291a290a2a09291529052a932a28192818231a32182a02130321032a993a891a890a8)) = box17503_5_gram1093_run24 := by decide +kernel

private def box17503_5_gram1093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1093_run24.bind (run row17503Orientation.signs 8 0x1094409393a291a290a2a09291529052a932a28192818231))).map Grid.toRows)
private def box17503_5_gram1093_run32 : Option (Grid 11) := box17503_5_gram1093_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1093_run32_eq : (box17503_5_gram1093_run24.bind (run row17503Orientation.signs 8 0x1094409393a291a290a2a09291529052a932a28192818231)) = box17503_5_gram1093_run32 := by decide +kernel

private def box17503_5_gram1093_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1093_run32.bind (run row17503Orientation.signs 4 0x1094409393a291a2))).map Grid.toRows)
private def box17503_5_gram1093_run40 : Option (Grid 11) := box17503_5_gram1093_run40Rows.map Grid.ofRows
private theorem box17503_5_gram1093_run40_eq : (box17503_5_gram1093_run32.bind (run row17503Orientation.signs 4 0x1094409393a291a2)) = box17503_5_gram1093_run40 := by decide +kernel

private theorem box17503_5_gram1093_run : box17503_5_gram1092_left.bind (run row17503Orientation.signs 44 0x1094409393a291a290a2a09291529052a932a28192818231a32182a02130321032a993a891a890a8a985a285928591a495a3a9434381408182a0a250215093a851a850a890a4a94384a140a1a981a38193814381a0818031) = box17503_5_gram1093_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x1094409393a291a290a2a09291529052a932a28192818231a32182a02130321032a993a891a890a8a985a285928591a495a3a9434381408182a0a250215093a851a850a890a4a94384a140a1a981a38193814381a0818031 box17503_5_gram1093_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x1094409393a291a290a2a09291529052a932a28192818231a32182a02130321032a993a891a890a8a985a285928591a495a3a9434381408182a0a250215093a851a850a890a4a943 box17503_5_gram1093_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x1094409393a291a290a2a09291529052a932a28192818231a32182a02130321032a993a891a890a8a985a285928591a495a3a94343814081 box17503_5_gram1093_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x1094409393a291a290a2a09291529052a932a28192818231a32182a02130321032a993a891a890a8 box17503_5_gram1093_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x1094409393a291a290a2a09291529052a932a28192818231 box17503_5_gram1093_run32_eq (box17503_5_gram1093_run40_eq)))))

def box17503_5_gram1093 : Tree 11 := .close 44 0x1094409393a291a290a2a09291529052a932a28192818231a32182a02130321032a993a891a890a8a985a285928591a495a3a9434381408182a0a250215093a851a850a890a4a94384a140a1a981a38193814381a0818031
private theorem box17503_5_gram1093_checked : box17503_5_gram1093.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1092_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1093_run (by decide +kernel)

private def box17503_5_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1092_right.bind (run row17503Orientation.signs 8 0x908390529271726121306120321032a997a893a8619886a77296a28591a492a3a94360524381a371a25182a0a250215093a851a850a851a495a354a37183a083a94387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram1094_run0 : Option (Grid 11) := box17503_5_gram1094_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1094_run0_eq : (box17503_5_gram1092_right.bind (run row17503Orientation.signs 8 0x908390529271726121306120321032a997a893a8619886a77296a28591a492a3a94360524381a371a25182a0a250215093a851a850a851a495a354a37183a083a94387a184a1a38193814381a0818031)) = box17503_5_gram1094_run0 := by decide +kernel

private def box17503_5_gram1094_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1094_run0.bind (run row17503Orientation.signs 8 0x908390529271726121306120321032a997a893a8619886a77296a28591a492a3a94360524381a371a25182a0a250215093a851a850a851a495a354a37183a083))).map Grid.toRows)
private def box17503_5_gram1094_run8 : Option (Grid 11) := box17503_5_gram1094_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1094_run8_eq : (box17503_5_gram1094_run0.bind (run row17503Orientation.signs 8 0x908390529271726121306120321032a997a893a8619886a77296a28591a492a3a94360524381a371a25182a0a250215093a851a850a851a495a354a37183a083)) = box17503_5_gram1094_run8 := by decide +kernel

private def box17503_5_gram1094_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1094_run8.bind (run row17503Orientation.signs 8 0x908390529271726121306120321032a997a893a8619886a77296a28591a492a3a94360524381a371a25182a0a2502150))).map Grid.toRows)
private def box17503_5_gram1094_run16 : Option (Grid 11) := box17503_5_gram1094_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1094_run16_eq : (box17503_5_gram1094_run8.bind (run row17503Orientation.signs 8 0x908390529271726121306120321032a997a893a8619886a77296a28591a492a3a94360524381a371a25182a0a2502150)) = box17503_5_gram1094_run16 := by decide +kernel

private def box17503_5_gram1094_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1094_run16.bind (run row17503Orientation.signs 8 0x908390529271726121306120321032a997a893a8619886a77296a28591a492a3))).map Grid.toRows)
private def box17503_5_gram1094_run24 : Option (Grid 11) := box17503_5_gram1094_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1094_run24_eq : (box17503_5_gram1094_run16.bind (run row17503Orientation.signs 8 0x908390529271726121306120321032a997a893a8619886a77296a28591a492a3)) = box17503_5_gram1094_run24 := by decide +kernel

private def box17503_5_gram1094_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1094_run24.bind (run row17503Orientation.signs 8 0x908390529271726121306120321032a9))).map Grid.toRows)
private def box17503_5_gram1094_run32 : Option (Grid 11) := box17503_5_gram1094_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1094_run32_eq : (box17503_5_gram1094_run24.bind (run row17503Orientation.signs 8 0x908390529271726121306120321032a9)) = box17503_5_gram1094_run32 := by decide +kernel

private theorem box17503_5_gram1094_run : box17503_5_gram1092_right.bind (run row17503Orientation.signs 40 0x908390529271726121306120321032a997a893a8619886a77296a28591a492a3a94360524381a371a25182a0a250215093a851a850a851a495a354a37183a083a94387a184a1a38193814381a0818031) = box17503_5_gram1094_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x908390529271726121306120321032a997a893a8619886a77296a28591a492a3a94360524381a371a25182a0a250215093a851a850a851a495a354a37183a083a94387a184a1a38193814381a0818031 box17503_5_gram1094_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x908390529271726121306120321032a997a893a8619886a77296a28591a492a3a94360524381a371a25182a0a250215093a851a850a851a495a354a37183a083 box17503_5_gram1094_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x908390529271726121306120321032a997a893a8619886a77296a28591a492a3a94360524381a371a25182a0a2502150 box17503_5_gram1094_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x908390529271726121306120321032a997a893a8619886a77296a28591a492a3 box17503_5_gram1094_run24_eq (box17503_5_gram1094_run32_eq))))

def box17503_5_gram1094 : Tree 11 := .close 40 0x908390529271726121306120321032a997a893a8619886a77296a28591a492a3a94360524381a371a25182a0a250215093a851a850a851a495a354a37183a083a94387a184a1a38193814381a0818031
private theorem box17503_5_gram1094_checked : box17503_5_gram1094.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1092_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1094_run (by decide +kernel)

def box17503_5_gram1092 : Tree 11 := .split 10 0x91a4a981503153a891a851a891a487a384a1a981 1 8 (134978309259830) box17503_5_gram1093 box17503_5_gram1094
private theorem box17503_5_gram1092_checked : box17503_5_gram1092.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1090_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1092_run box17503_5_gram1092_left_eq box17503_5_gram1092_right_eq box17503_5_gram1093_checked box17503_5_gram1094_checked

def box17503_5_gram1090 : Tree 11 := .split 26 0x91a451a454a1a98191a451a454a150a1a98191a451a487a384a354a1a9814381a37184a051a891a451a4718387a184a1a041a031 8 10 (-56349978900045) box17503_5_gram1091 box17503_5_gram1092
private theorem box17503_5_gram1090_checked : box17503_5_gram1090.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1082_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1090_run box17503_5_gram1090_left_eq box17503_5_gram1090_right_eq box17503_5_gram1091_checked box17503_5_gram1092_checked

def box17503_5_gram1082 : Tree 11 := .split 1 0x8031 1 10 (184029020196662) box17503_5_gram1083 box17503_5_gram1090
private theorem box17503_5_gram1082_checked : box17503_5_gram1082.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1072_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1082_run box17503_5_gram1082_left_eq box17503_5_gram1082_right_eq box17503_5_gram1083_checked box17503_5_gram1090_checked

def box17503_5_gram1072 : Tree 11 := .split 0 0x0 1 8 (122614586246532) box17503_5_gram1073 box17503_5_gram1082
theorem box17503_5_gram1072_checked : box17503_5_gram1072.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram1048_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram1072_run box17503_5_gram1072_left_eq box17503_5_gram1072_right_eq box17503_5_gram1073_checked box17503_5_gram1082_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

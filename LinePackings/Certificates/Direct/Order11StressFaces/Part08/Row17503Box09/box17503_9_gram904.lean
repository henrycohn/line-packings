module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram903_left.bind (run row17503Orientation.signs 6 0x903191a4938191a882a5a285))).map Grid.toRows)
private def box17503_9_gram904_run0 : Option (Grid 11) := box17503_9_gram904_run0Rows.map Grid.ofRows
private theorem box17503_9_gram904_run0_eq : (box17503_9_gram903_left.bind (run row17503Orientation.signs 6 0x903191a4938191a882a5a285)) = box17503_9_gram904_run0 := by decide +kernel

private theorem box17503_9_gram904_run : box17503_9_gram903_left.bind (run row17503Orientation.signs 6 0x903191a4938191a882a5a285) = box17503_9_gram904_run0 :=
  box17503_9_gram904_run0_eq

private def box17503_9_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram904_run0 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram904_left : Option (Grid 11) := box17503_9_gram904_leftRows.map Grid.ofRows
private theorem box17503_9_gram904_left_eq : splitChild? row17503Orientation.signs box17503_9_gram904_run0 0 0 1 8 (125347651575098) false = box17503_9_gram904_left := by decide +kernel

private def box17503_9_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram904_run0 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram904_right : Option (Grid 11) := box17503_9_gram904_rightRows.map Grid.ofRows
private theorem box17503_9_gram904_right_eq : splitChild? row17503Orientation.signs box17503_9_gram904_run0 0 0 1 8 (125347651575098) true = box17503_9_gram904_right := by decide +kernel

private def box17503_9_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram904_left.bind (run row17503Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box17503_9_gram905_run0 : Option (Grid 11) := box17503_9_gram905_run0Rows.map Grid.ofRows
private theorem box17503_9_gram905_run0_eq : (box17503_9_gram904_left.bind (run row17503Orientation.signs 2 0x40818031)) = box17503_9_gram905_run0 := by decide +kernel

private theorem box17503_9_gram905_run : box17503_9_gram904_left.bind (run row17503Orientation.signs 2 0x40818031) = box17503_9_gram905_run0 :=
  box17503_9_gram905_run0_eq

private def box17503_9_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram905_run0 0 0 1 10 (160793880264098) false).map Grid.toRows)
private def box17503_9_gram905_left : Option (Grid 11) := box17503_9_gram905_leftRows.map Grid.ofRows
private theorem box17503_9_gram905_left_eq : splitChild? row17503Orientation.signs box17503_9_gram905_run0 0 0 1 10 (160793880264098) false = box17503_9_gram905_left := by decide +kernel

private def box17503_9_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram905_run0 0 0 1 10 (160793880264098) true).map Grid.toRows)
private def box17503_9_gram905_right : Option (Grid 11) := box17503_9_gram905_rightRows.map Grid.ofRows
private theorem box17503_9_gram905_right_eq : splitChild? row17503Orientation.signs box17503_9_gram905_run0 0 0 1 10 (160793880264098) true = box17503_9_gram905_right := by decide +kernel

private def box17503_9_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram905_left.bind (run row17503Orientation.signs 8 0x6194504354a1438153a891a484a1a981a371))).map Grid.toRows)
private def box17503_9_gram906_run0 : Option (Grid 11) := box17503_9_gram906_run0Rows.map Grid.ofRows
private theorem box17503_9_gram906_run0_eq : (box17503_9_gram905_left.bind (run row17503Orientation.signs 8 0x6194504354a1438153a891a484a1a981a371)) = box17503_9_gram906_run0 := by decide +kernel

private def box17503_9_gram906_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram906_run0.bind (run row17503Orientation.signs 1 0x6194))).map Grid.toRows)
private def box17503_9_gram906_run8 : Option (Grid 11) := box17503_9_gram906_run8Rows.map Grid.ofRows
private theorem box17503_9_gram906_run8_eq : (box17503_9_gram906_run0.bind (run row17503Orientation.signs 1 0x6194)) = box17503_9_gram906_run8 := by decide +kernel

private theorem box17503_9_gram906_run : box17503_9_gram905_left.bind (run row17503Orientation.signs 9 0x6194504354a1438153a891a484a1a981a371) = box17503_9_gram906_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x6194504354a1438153a891a484a1a981a371 box17503_9_gram906_run0_eq (box17503_9_gram906_run8_eq)

private def box17503_9_gram906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram906_run8 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram906_left : Option (Grid 11) := box17503_9_gram906_leftRows.map Grid.ofRows
private theorem box17503_9_gram906_left_eq : splitChild? row17503Orientation.signs box17503_9_gram906_run8 0 0 8 10 (-135645544046629) false = box17503_9_gram906_left := by decide +kernel

private def box17503_9_gram906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram906_run8 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram906_right : Option (Grid 11) := box17503_9_gram906_rightRows.map Grid.ofRows
private theorem box17503_9_gram906_right_eq : splitChild? row17503Orientation.signs box17503_9_gram906_run8 0 0 8 10 (-135645544046629) true = box17503_9_gram906_right := by decide +kernel

private def box17503_9_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram906_left.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692a1938142516480408186716194a941849064806120605254a14081867150a85198a09891a4619495a393819081a94164a953a891a8a28591a4718387a184a1a981a381a081))).map Grid.toRows)
private def box17503_9_gram907_run0 : Option (Grid 11) := box17503_9_gram907_run0Rows.map Grid.ofRows
private theorem box17503_9_gram907_run0_eq : (box17503_9_gram906_left.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692a1938142516480408186716194a941849064806120605254a14081867150a85198a09891a4619495a393819081a94164a953a891a8a28591a4718387a184a1a981a381a081)) = box17503_9_gram907_run0 := by decide +kernel

private def box17503_9_gram907_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram907_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692a1938142516480408186716194a941849064806120605254a14081867150a85198a09891a4619495a393819081a94164a953a891a8))).map Grid.toRows)
private def box17503_9_gram907_run8 : Option (Grid 11) := box17503_9_gram907_run8Rows.map Grid.ofRows
private theorem box17503_9_gram907_run8_eq : (box17503_9_gram907_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692a1938142516480408186716194a941849064806120605254a14081867150a85198a09891a4619495a393819081a94164a953a891a8)) = box17503_9_gram907_run8 := by decide +kernel

private def box17503_9_gram907_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram907_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692a1938142516480408186716194a941849064806120605254a14081867150a85198a09891a4))).map Grid.toRows)
private def box17503_9_gram907_run16 : Option (Grid 11) := box17503_9_gram907_run16Rows.map Grid.ofRows
private theorem box17503_9_gram907_run16_eq : (box17503_9_gram907_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692a1938142516480408186716194a941849064806120605254a14081867150a85198a09891a4)) = box17503_9_gram907_run16 := by decide +kernel

private def box17503_9_gram907_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram907_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692a1938142516480408186716194a941849064806120))).map Grid.toRows)
private def box17503_9_gram907_run24 : Option (Grid 11) := box17503_9_gram907_run24Rows.map Grid.ofRows
private theorem box17503_9_gram907_run24_eq : (box17503_9_gram907_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692a1938142516480408186716194a941849064806120)) = box17503_9_gram907_run24 := by decide +kernel

private def box17503_9_gram907_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram907_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692a193814251))).map Grid.toRows)
private def box17503_9_gram907_run32 : Option (Grid 11) := box17503_9_gram907_run32Rows.map Grid.ofRows
private theorem box17503_9_gram907_run32_eq : (box17503_9_gram907_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692a193814251)) = box17503_9_gram907_run32 := by decide +kernel

private def box17503_9_gram907_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram907_run32.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_9_gram907_run40 : Option (Grid 11) := box17503_9_gram907_run40Rows.map Grid.ofRows
private theorem box17503_9_gram907_run40_eq : (box17503_9_gram907_run32.bind (run row17503Orientation.signs 1 0x3120)) = box17503_9_gram907_run40 := by decide +kernel

private theorem box17503_9_gram907_run : box17503_9_gram906_left.bind (run row17503Orientation.signs 41 0x312032a921a9a2858240429692a1938142516480408186716194a941849064806120605254a14081867150a85198a09891a4619495a393819081a94164a953a891a8a28591a4718387a184a1a981a381a081) = box17503_9_gram907_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x312032a921a9a2858240429692a1938142516480408186716194a941849064806120605254a14081867150a85198a09891a4619495a393819081a94164a953a891a8a28591a4718387a184a1a981a381a081 box17503_9_gram907_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x312032a921a9a2858240429692a1938142516480408186716194a941849064806120605254a14081867150a85198a09891a4619495a393819081a94164a953a891a8 box17503_9_gram907_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x312032a921a9a2858240429692a1938142516480408186716194a941849064806120605254a14081867150a85198a09891a4 box17503_9_gram907_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x312032a921a9a2858240429692a1938142516480408186716194a941849064806120 box17503_9_gram907_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a921a9a2858240429692a193814251 box17503_9_gram907_run32_eq (box17503_9_gram907_run40_eq)))))

def box17503_9_gram907 : Tree 11 := .close 41 0x312032a921a9a2858240429692a1938142516480408186716194a941849064806120605254a14081867150a85198a09891a4619495a393819081a94164a953a891a8a28591a4718387a184a1a981a381a081
private theorem box17503_9_gram907_checked : box17503_9_gram907.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram906_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram907_run (by decide +kernel)

private def box17503_9_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram906_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_9_gram908_run0 : Option (Grid 11) := box17503_9_gram908_run0Rows.map Grid.ofRows
private theorem box17503_9_gram908_run0_eq : (box17503_9_gram906_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_9_gram908_run0 := by decide +kernel

private theorem box17503_9_gram908_run : box17503_9_gram906_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_9_gram908_run0 :=
  box17503_9_gram908_run0_eq

private def box17503_9_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram908_run0 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram908_left : Option (Grid 11) := box17503_9_gram908_leftRows.map Grid.ofRows
private theorem box17503_9_gram908_left_eq : splitChild? row17503Orientation.signs box17503_9_gram908_run0 0 0 1 8 (113152862739230) false = box17503_9_gram908_left := by decide +kernel

private def box17503_9_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram908_run0 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram908_right : Option (Grid 11) := box17503_9_gram908_rightRows.map Grid.ofRows
private theorem box17503_9_gram908_right_eq : splitChild? row17503Orientation.signs box17503_9_gram908_run0 0 0 1 8 (113152862739230) true = box17503_9_gram908_right := by decide +kernel

private def box17503_9_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram908_left.bind (run row17503Orientation.signs 8 0x806486926092905292a191802180a920a28591a49052605292a1a25182a0a9802180a250215050a8954354a1a0819081a04151a840818031))).map Grid.toRows)
private def box17503_9_gram909_run0 : Option (Grid 11) := box17503_9_gram909_run0Rows.map Grid.ofRows
private theorem box17503_9_gram909_run0_eq : (box17503_9_gram908_left.bind (run row17503Orientation.signs 8 0x806486926092905292a191802180a920a28591a49052605292a1a25182a0a9802180a250215050a8954354a1a0819081a04151a840818031)) = box17503_9_gram909_run0 := by decide +kernel

private def box17503_9_gram909_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram909_run0.bind (run row17503Orientation.signs 8 0x806486926092905292a191802180a920a28591a49052605292a1a25182a0a9802180a250215050a8))).map Grid.toRows)
private def box17503_9_gram909_run8 : Option (Grid 11) := box17503_9_gram909_run8Rows.map Grid.ofRows
private theorem box17503_9_gram909_run8_eq : (box17503_9_gram909_run0.bind (run row17503Orientation.signs 8 0x806486926092905292a191802180a920a28591a49052605292a1a25182a0a9802180a250215050a8)) = box17503_9_gram909_run8 := by decide +kernel

private def box17503_9_gram909_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram909_run8.bind (run row17503Orientation.signs 8 0x806486926092905292a191802180a920a28591a490526052))).map Grid.toRows)
private def box17503_9_gram909_run16 : Option (Grid 11) := box17503_9_gram909_run16Rows.map Grid.ofRows
private theorem box17503_9_gram909_run16_eq : (box17503_9_gram909_run8.bind (run row17503Orientation.signs 8 0x806486926092905292a191802180a920a28591a490526052)) = box17503_9_gram909_run16 := by decide +kernel

private def box17503_9_gram909_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram909_run16.bind (run row17503Orientation.signs 4 0x8064869260929052))).map Grid.toRows)
private def box17503_9_gram909_run24 : Option (Grid 11) := box17503_9_gram909_run24Rows.map Grid.ofRows
private theorem box17503_9_gram909_run24_eq : (box17503_9_gram909_run16.bind (run row17503Orientation.signs 4 0x8064869260929052)) = box17503_9_gram909_run24 := by decide +kernel

private theorem box17503_9_gram909_run : box17503_9_gram908_left.bind (run row17503Orientation.signs 28 0x806486926092905292a191802180a920a28591a49052605292a1a25182a0a9802180a250215050a8954354a1a0819081a04151a840818031) = box17503_9_gram909_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x806486926092905292a191802180a920a28591a49052605292a1a25182a0a9802180a250215050a8954354a1a0819081a04151a840818031 box17503_9_gram909_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x806486926092905292a191802180a920a28591a49052605292a1a25182a0a9802180a250215050a8 box17503_9_gram909_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x806486926092905292a191802180a920a28591a490526052 box17503_9_gram909_run16_eq (box17503_9_gram909_run24_eq)))

def box17503_9_gram909 : Tree 11 := .close 28 0x806486926092905292a191802180a920a28591a49052605292a1a25182a0a9802180a250215050a8954354a1a0819081a04151a840818031
private theorem box17503_9_gram909_checked : box17503_9_gram909.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram908_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram909_run (by decide +kernel)

private def box17503_9_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram908_right.bind (run row17503Orientation.signs 8 0x914242a19281a251218082405198429691a49271648042802180215095a85043605254a1978143814081867172514251a9418490215075a853a891a851a890a850a85198a09891a495a354a3718387a184a1a981a38193814381a081908140818031))).map Grid.toRows)
private def box17503_9_gram910_run0 : Option (Grid 11) := box17503_9_gram910_run0Rows.map Grid.ofRows
private theorem box17503_9_gram910_run0_eq : (box17503_9_gram908_right.bind (run row17503Orientation.signs 8 0x914242a19281a251218082405198429691a49271648042802180215095a85043605254a1978143814081867172514251a9418490215075a853a891a851a890a850a85198a09891a495a354a3718387a184a1a981a38193814381a081908140818031)) = box17503_9_gram910_run0 := by decide +kernel

private def box17503_9_gram910_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram910_run0.bind (run row17503Orientation.signs 8 0x914242a19281a251218082405198429691a49271648042802180215095a85043605254a1978143814081867172514251a9418490215075a853a891a851a890a850a85198a09891a495a354a3718387a184a1))).map Grid.toRows)
private def box17503_9_gram910_run8 : Option (Grid 11) := box17503_9_gram910_run8Rows.map Grid.ofRows
private theorem box17503_9_gram910_run8_eq : (box17503_9_gram910_run0.bind (run row17503Orientation.signs 8 0x914242a19281a251218082405198429691a49271648042802180215095a85043605254a1978143814081867172514251a9418490215075a853a891a851a890a850a85198a09891a495a354a3718387a184a1)) = box17503_9_gram910_run8 := by decide +kernel

private def box17503_9_gram910_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram910_run8.bind (run row17503Orientation.signs 8 0x914242a19281a251218082405198429691a49271648042802180215095a85043605254a1978143814081867172514251a9418490215075a853a891a851a890a850a8))).map Grid.toRows)
private def box17503_9_gram910_run16 : Option (Grid 11) := box17503_9_gram910_run16Rows.map Grid.ofRows
private theorem box17503_9_gram910_run16_eq : (box17503_9_gram910_run8.bind (run row17503Orientation.signs 8 0x914242a19281a251218082405198429691a49271648042802180215095a85043605254a1978143814081867172514251a9418490215075a853a891a851a890a850a8)) = box17503_9_gram910_run16 := by decide +kernel

private def box17503_9_gram910_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram910_run16.bind (run row17503Orientation.signs 8 0x914242a19281a251218082405198429691a49271648042802180215095a85043605254a1978143814081867172514251a941))).map Grid.toRows)
private def box17503_9_gram910_run24 : Option (Grid 11) := box17503_9_gram910_run24Rows.map Grid.ofRows
private theorem box17503_9_gram910_run24_eq : (box17503_9_gram910_run16.bind (run row17503Orientation.signs 8 0x914242a19281a251218082405198429691a49271648042802180215095a85043605254a1978143814081867172514251a941)) = box17503_9_gram910_run24 := by decide +kernel

private def box17503_9_gram910_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram910_run24.bind (run row17503Orientation.signs 8 0x914242a19281a251218082405198429691a49271648042802180215095a850436052))).map Grid.toRows)
private def box17503_9_gram910_run32 : Option (Grid 11) := box17503_9_gram910_run32Rows.map Grid.ofRows
private theorem box17503_9_gram910_run32_eq : (box17503_9_gram910_run24.bind (run row17503Orientation.signs 8 0x914242a19281a251218082405198429691a49271648042802180215095a850436052)) = box17503_9_gram910_run32 := by decide +kernel

private def box17503_9_gram910_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram910_run32.bind (run row17503Orientation.signs 8 0x914242a19281a251218082405198429691a4))).map Grid.toRows)
private def box17503_9_gram910_run40 : Option (Grid 11) := box17503_9_gram910_run40Rows.map Grid.ofRows
private theorem box17503_9_gram910_run40_eq : (box17503_9_gram910_run32.bind (run row17503Orientation.signs 8 0x914242a19281a251218082405198429691a4)) = box17503_9_gram910_run40 := by decide +kernel

private def box17503_9_gram910_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram910_run40.bind (run row17503Orientation.signs 1 0x9142))).map Grid.toRows)
private def box17503_9_gram910_run48 : Option (Grid 11) := box17503_9_gram910_run48Rows.map Grid.ofRows
private theorem box17503_9_gram910_run48_eq : (box17503_9_gram910_run40.bind (run row17503Orientation.signs 1 0x9142)) = box17503_9_gram910_run48 := by decide +kernel

private theorem box17503_9_gram910_run : box17503_9_gram908_right.bind (run row17503Orientation.signs 49 0x914242a19281a251218082405198429691a49271648042802180215095a85043605254a1978143814081867172514251a9418490215075a853a891a851a890a850a85198a09891a495a354a3718387a184a1a981a38193814381a081908140818031) = box17503_9_gram910_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x914242a19281a251218082405198429691a49271648042802180215095a85043605254a1978143814081867172514251a9418490215075a853a891a851a890a850a85198a09891a495a354a3718387a184a1a981a38193814381a081908140818031 box17503_9_gram910_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x914242a19281a251218082405198429691a49271648042802180215095a85043605254a1978143814081867172514251a9418490215075a853a891a851a890a850a85198a09891a495a354a3718387a184a1 box17503_9_gram910_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x914242a19281a251218082405198429691a49271648042802180215095a85043605254a1978143814081867172514251a9418490215075a853a891a851a890a850a8 box17503_9_gram910_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x914242a19281a251218082405198429691a49271648042802180215095a85043605254a1978143814081867172514251a941 box17503_9_gram910_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x914242a19281a251218082405198429691a49271648042802180215095a850436052 box17503_9_gram910_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x914242a19281a251218082405198429691a4 box17503_9_gram910_run40_eq (box17503_9_gram910_run48_eq))))))

def box17503_9_gram910 : Tree 11 := .close 49 0x914242a19281a251218082405198429691a49271648042802180215095a85043605254a1978143814081867172514251a9418490215075a853a891a851a890a850a85198a09891a495a354a3718387a184a1a981a38193814381a081908140818031
private theorem box17503_9_gram910_checked : box17503_9_gram910.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram908_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram910_run (by decide +kernel)

def box17503_9_gram908 : Tree 11 := .split 1 0x53a8 1 8 (113152862739230) box17503_9_gram909 box17503_9_gram910
private theorem box17503_9_gram908_checked : box17503_9_gram908.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram906_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram908_run box17503_9_gram908_left_eq box17503_9_gram908_right_eq box17503_9_gram909_checked box17503_9_gram910_checked

def box17503_9_gram906 : Tree 11 := .split 9 0x6194504354a1438153a891a484a1a981a371 8 10 (-135645544046629) box17503_9_gram907 box17503_9_gram908
private theorem box17503_9_gram906_checked : box17503_9_gram906.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram905_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram906_run box17503_9_gram906_left_eq box17503_9_gram906_right_eq box17503_9_gram907_checked box17503_9_gram908_checked

private def box17503_9_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram905_right.bind (run row17503Orientation.signs 8 0x6194648060529081867191a46194504343814081a9418490648060529081867154a3504353a891a4619454a343814081a371a94153a891a891a4718387a184a154a1a981a371))).map Grid.toRows)
private def box17503_9_gram911_run0 : Option (Grid 11) := box17503_9_gram911_run0Rows.map Grid.ofRows
private theorem box17503_9_gram911_run0_eq : (box17503_9_gram905_right.bind (run row17503Orientation.signs 8 0x6194648060529081867191a46194504343814081a9418490648060529081867154a3504353a891a4619454a343814081a371a94153a891a891a4718387a184a154a1a981a371)) = box17503_9_gram911_run0 := by decide +kernel

private def box17503_9_gram911_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram911_run0.bind (run row17503Orientation.signs 8 0x6194648060529081867191a46194504343814081a9418490648060529081867154a3504353a891a4619454a343814081a371a94153a8))).map Grid.toRows)
private def box17503_9_gram911_run8 : Option (Grid 11) := box17503_9_gram911_run8Rows.map Grid.ofRows
private theorem box17503_9_gram911_run8_eq : (box17503_9_gram911_run0.bind (run row17503Orientation.signs 8 0x6194648060529081867191a46194504343814081a9418490648060529081867154a3504353a891a4619454a343814081a371a94153a8)) = box17503_9_gram911_run8 := by decide +kernel

private def box17503_9_gram911_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram911_run8.bind (run row17503Orientation.signs 8 0x6194648060529081867191a46194504343814081a9418490648060529081867154a3504353a8))).map Grid.toRows)
private def box17503_9_gram911_run16 : Option (Grid 11) := box17503_9_gram911_run16Rows.map Grid.ofRows
private theorem box17503_9_gram911_run16_eq : (box17503_9_gram911_run8.bind (run row17503Orientation.signs 8 0x6194648060529081867191a46194504343814081a9418490648060529081867154a3504353a8)) = box17503_9_gram911_run16 := by decide +kernel

private def box17503_9_gram911_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram911_run16.bind (run row17503Orientation.signs 8 0x6194648060529081867191a46194504343814081a941))).map Grid.toRows)
private def box17503_9_gram911_run24 : Option (Grid 11) := box17503_9_gram911_run24Rows.map Grid.ofRows
private theorem box17503_9_gram911_run24_eq : (box17503_9_gram911_run16.bind (run row17503Orientation.signs 8 0x6194648060529081867191a46194504343814081a941)) = box17503_9_gram911_run24 := by decide +kernel

private def box17503_9_gram911_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram911_run24.bind (run row17503Orientation.signs 3 0x619464806052))).map Grid.toRows)
private def box17503_9_gram911_run32 : Option (Grid 11) := box17503_9_gram911_run32Rows.map Grid.ofRows
private theorem box17503_9_gram911_run32_eq : (box17503_9_gram911_run24.bind (run row17503Orientation.signs 3 0x619464806052)) = box17503_9_gram911_run32 := by decide +kernel

private theorem box17503_9_gram911_run : box17503_9_gram905_right.bind (run row17503Orientation.signs 35 0x6194648060529081867191a46194504343814081a9418490648060529081867154a3504353a891a4619454a343814081a371a94153a891a891a4718387a184a154a1a981a371) = box17503_9_gram911_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x6194648060529081867191a46194504343814081a9418490648060529081867154a3504353a891a4619454a343814081a371a94153a891a891a4718387a184a154a1a981a371 box17503_9_gram911_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x6194648060529081867191a46194504343814081a9418490648060529081867154a3504353a891a4619454a343814081a371a94153a8 box17503_9_gram911_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x6194648060529081867191a46194504343814081a9418490648060529081867154a3504353a8 box17503_9_gram911_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x6194648060529081867191a46194504343814081a941 box17503_9_gram911_run24_eq (box17503_9_gram911_run32_eq))))

private def box17503_9_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram911_run32 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram911_left : Option (Grid 11) := box17503_9_gram911_leftRows.map Grid.ofRows
private theorem box17503_9_gram911_left_eq : splitChild? row17503Orientation.signs box17503_9_gram911_run32 0 0 8 10 (-135645544046629) false = box17503_9_gram911_left := by decide +kernel

private def box17503_9_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram911_run32 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram911_right : Option (Grid 11) := box17503_9_gram911_rightRows.map Grid.ofRows
private theorem box17503_9_gram911_right_eq : splitChild? row17503Orientation.signs box17503_9_gram911_run32 0 0 8 10 (-135645544046629) true = box17503_9_gram911_right := by decide +kernel

private def box17503_9_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram911_left.bind (run row17503Orientation.signs 8 0x6052608186716571652061a975a891a851a850a8a0986084718387a1a981a081))).map Grid.toRows)
private def box17503_9_gram912_run0 : Option (Grid 11) := box17503_9_gram912_run0Rows.map Grid.ofRows
private theorem box17503_9_gram912_run0_eq : (box17503_9_gram911_left.bind (run row17503Orientation.signs 8 0x6052608186716571652061a975a891a851a850a8a0986084718387a1a981a081)) = box17503_9_gram912_run0 := by decide +kernel

private def box17503_9_gram912_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram912_run0.bind (run row17503Orientation.signs 8 0x6052608186716571652061a975a891a8))).map Grid.toRows)
private def box17503_9_gram912_run8 : Option (Grid 11) := box17503_9_gram912_run8Rows.map Grid.ofRows
private theorem box17503_9_gram912_run8_eq : (box17503_9_gram912_run0.bind (run row17503Orientation.signs 8 0x6052608186716571652061a975a891a8)) = box17503_9_gram912_run8 := by decide +kernel

private theorem box17503_9_gram912_run : box17503_9_gram911_left.bind (run row17503Orientation.signs 16 0x6052608186716571652061a975a891a851a850a8a0986084718387a1a981a081) = box17503_9_gram912_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x6052608186716571652061a975a891a851a850a8a0986084718387a1a981a081 box17503_9_gram912_run0_eq (box17503_9_gram912_run8_eq)

def box17503_9_gram912 : Tree 11 := .close 16 0x6052608186716571652061a975a891a851a850a8a0986084718387a1a981a081
private theorem box17503_9_gram912_checked : box17503_9_gram912.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram911_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram912_run (by decide +kernel)

private def box17503_9_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram911_right.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692716480605292a197819381867191a450434251a94153a891a851a8))).map Grid.toRows)
private def box17503_9_gram913_run0 : Option (Grid 11) := box17503_9_gram913_run0Rows.map Grid.ofRows
private theorem box17503_9_gram913_run0_eq : (box17503_9_gram911_right.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692716480605292a197819381867191a450434251a94153a891a851a8)) = box17503_9_gram913_run0 := by decide +kernel

private def box17503_9_gram913_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram913_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692716480605292a197819381))).map Grid.toRows)
private def box17503_9_gram913_run8 : Option (Grid 11) := box17503_9_gram913_run8Rows.map Grid.ofRows
private theorem box17503_9_gram913_run8_eq : (box17503_9_gram913_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692716480605292a197819381)) = box17503_9_gram913_run8 := by decide +kernel

private def box17503_9_gram913_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram913_run8.bind (run row17503Orientation.signs 4 0x312032a921a9a285))).map Grid.toRows)
private def box17503_9_gram913_run16 : Option (Grid 11) := box17503_9_gram913_run16Rows.map Grid.ofRows
private theorem box17503_9_gram913_run16_eq : (box17503_9_gram913_run8.bind (run row17503Orientation.signs 4 0x312032a921a9a285)) = box17503_9_gram913_run16 := by decide +kernel

private theorem box17503_9_gram913_run : box17503_9_gram911_right.bind (run row17503Orientation.signs 20 0x312032a921a9a2858240429692716480605292a197819381867191a450434251a94153a891a851a8) = box17503_9_gram913_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x312032a921a9a2858240429692716480605292a197819381867191a450434251a94153a891a851a8 box17503_9_gram913_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a9a2858240429692716480605292a197819381 box17503_9_gram913_run8_eq (box17503_9_gram913_run16_eq))

def box17503_9_gram913 : Tree 11 := .close 20 0x312032a921a9a2858240429692716480605292a197819381867191a450434251a94153a891a851a8
private theorem box17503_9_gram913_checked : box17503_9_gram913.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram911_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram913_run (by decide +kernel)

def box17503_9_gram911 : Tree 11 := .split 35 0x6194648060529081867191a46194504343814081a9418490648060529081867154a3504353a891a4619454a343814081a371a94153a891a891a4718387a184a154a1a981a371 8 10 (-135645544046629) box17503_9_gram912 box17503_9_gram913
private theorem box17503_9_gram911_checked : box17503_9_gram911.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram905_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram911_run box17503_9_gram911_left_eq box17503_9_gram911_right_eq box17503_9_gram912_checked box17503_9_gram913_checked

def box17503_9_gram905 : Tree 11 := .split 2 0x40818031 1 10 (160793880264098) box17503_9_gram906 box17503_9_gram911
private theorem box17503_9_gram905_checked : box17503_9_gram905.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram904_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram905_run box17503_9_gram905_left_eq box17503_9_gram905_right_eq box17503_9_gram906_checked box17503_9_gram911_checked

private def box17503_9_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram904_right.bind (run row17503Orientation.signs 8 0x6052608165718690613063105098608490626052867165716194608450434381648060528671657163719271725161a9519891a46194a9416480908140818671619495a354a3849164a953a850a891a4508454a392a354a1978193814381a371a94175a853a891a861a891a4718387a184a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_9_gram914_run0 : Option (Grid 11) := box17503_9_gram914_run0Rows.map Grid.ofRows
private theorem box17503_9_gram914_run0_eq : (box17503_9_gram904_right.bind (run row17503Orientation.signs 8 0x6052608165718690613063105098608490626052867165716194608450434381648060528671657163719271725161a9519891a46194a9416480908140818671619495a354a3849164a953a850a891a4508454a392a354a1978193814381a371a94175a853a891a861a891a4718387a184a140a1a981a381a0818031)) = box17503_9_gram914_run0 := by decide +kernel

private def box17503_9_gram914_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram914_run0.bind (run row17503Orientation.signs 8 0x6052608165718690613063105098608490626052867165716194608450434381648060528671657163719271725161a9519891a46194a9416480908140818671619495a354a3849164a953a850a891a4508454a392a354a1978193814381a371a94175a853a891a861a891a4))).map Grid.toRows)
private def box17503_9_gram914_run8 : Option (Grid 11) := box17503_9_gram914_run8Rows.map Grid.ofRows
private theorem box17503_9_gram914_run8_eq : (box17503_9_gram914_run0.bind (run row17503Orientation.signs 8 0x6052608165718690613063105098608490626052867165716194608450434381648060528671657163719271725161a9519891a46194a9416480908140818671619495a354a3849164a953a850a891a4508454a392a354a1978193814381a371a94175a853a891a861a891a4)) = box17503_9_gram914_run8 := by decide +kernel

private def box17503_9_gram914_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram914_run8.bind (run row17503Orientation.signs 8 0x6052608165718690613063105098608490626052867165716194608450434381648060528671657163719271725161a9519891a46194a9416480908140818671619495a354a3849164a953a850a891a4508454a392a354a197819381))).map Grid.toRows)
private def box17503_9_gram914_run16 : Option (Grid 11) := box17503_9_gram914_run16Rows.map Grid.ofRows
private theorem box17503_9_gram914_run16_eq : (box17503_9_gram914_run8.bind (run row17503Orientation.signs 8 0x6052608165718690613063105098608490626052867165716194608450434381648060528671657163719271725161a9519891a46194a9416480908140818671619495a354a3849164a953a850a891a4508454a392a354a197819381)) = box17503_9_gram914_run16 := by decide +kernel

private def box17503_9_gram914_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram914_run16.bind (run row17503Orientation.signs 8 0x6052608165718690613063105098608490626052867165716194608450434381648060528671657163719271725161a9519891a46194a9416480908140818671619495a354a3849164a953a8))).map Grid.toRows)
private def box17503_9_gram914_run24 : Option (Grid 11) := box17503_9_gram914_run24Rows.map Grid.ofRows
private theorem box17503_9_gram914_run24_eq : (box17503_9_gram914_run16.bind (run row17503Orientation.signs 8 0x6052608165718690613063105098608490626052867165716194608450434381648060528671657163719271725161a9519891a46194a9416480908140818671619495a354a3849164a953a8)) = box17503_9_gram914_run24 := by decide +kernel

private def box17503_9_gram914_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram914_run24.bind (run row17503Orientation.signs 8 0x6052608165718690613063105098608490626052867165716194608450434381648060528671657163719271725161a9519891a46194a94164809081))).map Grid.toRows)
private def box17503_9_gram914_run32 : Option (Grid 11) := box17503_9_gram914_run32Rows.map Grid.ofRows
private theorem box17503_9_gram914_run32_eq : (box17503_9_gram914_run24.bind (run row17503Orientation.signs 8 0x6052608165718690613063105098608490626052867165716194608450434381648060528671657163719271725161a9519891a46194a94164809081)) = box17503_9_gram914_run32 := by decide +kernel

private def box17503_9_gram914_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram914_run32.bind (run row17503Orientation.signs 8 0x6052608165718690613063105098608490626052867165716194608450434381648060528671657163719271))).map Grid.toRows)
private def box17503_9_gram914_run40 : Option (Grid 11) := box17503_9_gram914_run40Rows.map Grid.ofRows
private theorem box17503_9_gram914_run40_eq : (box17503_9_gram914_run32.bind (run row17503Orientation.signs 8 0x6052608165718690613063105098608490626052867165716194608450434381648060528671657163719271)) = box17503_9_gram914_run40 := by decide +kernel

private def box17503_9_gram914_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram914_run40.bind (run row17503Orientation.signs 8 0x60526081657186906130631050986084906260528671657161946084))).map Grid.toRows)
private def box17503_9_gram914_run48 : Option (Grid 11) := box17503_9_gram914_run48Rows.map Grid.ofRows
private theorem box17503_9_gram914_run48_eq : (box17503_9_gram914_run40.bind (run row17503Orientation.signs 8 0x60526081657186906130631050986084906260528671657161946084)) = box17503_9_gram914_run48 := by decide +kernel

private def box17503_9_gram914_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram914_run48.bind (run row17503Orientation.signs 6 0x605260816571869061306310))).map Grid.toRows)
private def box17503_9_gram914_run56 : Option (Grid 11) := box17503_9_gram914_run56Rows.map Grid.ofRows
private theorem box17503_9_gram914_run56_eq : (box17503_9_gram914_run48.bind (run row17503Orientation.signs 6 0x605260816571869061306310)) = box17503_9_gram914_run56 := by decide +kernel

private theorem box17503_9_gram914_run : box17503_9_gram904_right.bind (run row17503Orientation.signs 62 0x6052608165718690613063105098608490626052867165716194608450434381648060528671657163719271725161a9519891a46194a9416480908140818671619495a354a3849164a953a850a891a4508454a392a354a1978193814381a371a94175a853a891a861a891a4718387a184a140a1a981a381a0818031) = box17503_9_gram914_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x6052608165718690613063105098608490626052867165716194608450434381648060528671657163719271725161a9519891a46194a9416480908140818671619495a354a3849164a953a850a891a4508454a392a354a1978193814381a371a94175a853a891a861a891a4718387a184a140a1a981a381a0818031 box17503_9_gram914_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x6052608165718690613063105098608490626052867165716194608450434381648060528671657163719271725161a9519891a46194a9416480908140818671619495a354a3849164a953a850a891a4508454a392a354a1978193814381a371a94175a853a891a861a891a4 box17503_9_gram914_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x6052608165718690613063105098608490626052867165716194608450434381648060528671657163719271725161a9519891a46194a9416480908140818671619495a354a3849164a953a850a891a4508454a392a354a197819381 box17503_9_gram914_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x6052608165718690613063105098608490626052867165716194608450434381648060528671657163719271725161a9519891a46194a9416480908140818671619495a354a3849164a953a8 box17503_9_gram914_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x6052608165718690613063105098608490626052867165716194608450434381648060528671657163719271725161a9519891a46194a94164809081 box17503_9_gram914_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x6052608165718690613063105098608490626052867165716194608450434381648060528671657163719271 box17503_9_gram914_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x60526081657186906130631050986084906260528671657161946084 box17503_9_gram914_run48_eq (box17503_9_gram914_run56_eq)))))))

def box17503_9_gram914 : Tree 11 := .close 62 0x6052608165718690613063105098608490626052867165716194608450434381648060528671657163719271725161a9519891a46194a9416480908140818671619495a354a3849164a953a850a891a4508454a392a354a1978193814381a371a94175a853a891a861a891a4718387a184a140a1a981a381a0818031
private theorem box17503_9_gram914_checked : box17503_9_gram914.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram904_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram914_run (by decide +kernel)

def box17503_9_gram904 : Tree 11 := .split 6 0x903191a4938191a882a5a285 1 8 (125347651575098) box17503_9_gram905 box17503_9_gram914
theorem box17503_9_gram904_checked : box17503_9_gram904.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram903_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram904_run box17503_9_gram904_left_eq box17503_9_gram904_right_eq box17503_9_gram905_checked box17503_9_gram914_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

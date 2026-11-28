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
private def box17503_9_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram620_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_9_gram621_run0 : Option (Grid 11) := box17503_9_gram621_run0Rows.map Grid.ofRows
private theorem box17503_9_gram621_run0_eq : (box17503_9_gram620_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_9_gram621_run0 := by decide +kernel

private theorem box17503_9_gram621_run : box17503_9_gram620_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_9_gram621_run0 :=
  box17503_9_gram621_run0_eq

private def box17503_9_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram621_run0 0 0 8 10 (-173368048372835) false).map Grid.toRows)
private def box17503_9_gram621_left : Option (Grid 11) := box17503_9_gram621_leftRows.map Grid.ofRows
private theorem box17503_9_gram621_left_eq : splitChild? row17503Orientation.signs box17503_9_gram621_run0 0 0 8 10 (-173368048372835) false = box17503_9_gram621_left := by decide +kernel

private def box17503_9_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram621_run0 0 0 8 10 (-173368048372835) true).map Grid.toRows)
private def box17503_9_gram621_right : Option (Grid 11) := box17503_9_gram621_rightRows.map Grid.ofRows
private theorem box17503_9_gram621_right_eq : splitChild? row17503Orientation.signs box17503_9_gram621_run0 0 0 8 10 (-173368048372835) true = box17503_9_gram621_right := by decide +kernel

private def box17503_9_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram621_left.bind (run row17503Orientation.signs 5 0x90a1a941903191a8a081))).map Grid.toRows)
private def box17503_9_gram622_run0 : Option (Grid 11) := box17503_9_gram622_run0Rows.map Grid.ofRows
private theorem box17503_9_gram622_run0_eq : (box17503_9_gram621_left.bind (run row17503Orientation.signs 5 0x90a1a941903191a8a081)) = box17503_9_gram622_run0 := by decide +kernel

private theorem box17503_9_gram622_run : box17503_9_gram621_left.bind (run row17503Orientation.signs 5 0x90a1a941903191a8a081) = box17503_9_gram622_run0 :=
  box17503_9_gram622_run0_eq

private def box17503_9_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram622_run0 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram622_left : Option (Grid 11) := box17503_9_gram622_leftRows.map Grid.ofRows
private theorem box17503_9_gram622_left_eq : splitChild? row17503Orientation.signs box17503_9_gram622_run0 0 0 1 8 (125347651575098) false = box17503_9_gram622_left := by decide +kernel

private def box17503_9_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram622_run0 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram622_right : Option (Grid 11) := box17503_9_gram622_rightRows.map Grid.ofRows
private theorem box17503_9_gram622_right_eq : splitChild? row17503Orientation.signs box17503_9_gram622_run0 0 0 1 8 (125347651575098) true = box17503_9_gram622_right := by decide +kernel

private def box17503_9_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram622_left.bind (run row17503Orientation.signs 7 0x64a9a041a980a081908140818031))).map Grid.toRows)
private def box17503_9_gram623_run0 : Option (Grid 11) := box17503_9_gram623_run0Rows.map Grid.ofRows
private theorem box17503_9_gram623_run0_eq : (box17503_9_gram622_left.bind (run row17503Orientation.signs 7 0x64a9a041a980a081908140818031)) = box17503_9_gram623_run0 := by decide +kernel

private theorem box17503_9_gram623_run : box17503_9_gram622_left.bind (run row17503Orientation.signs 7 0x64a9a041a980a081908140818031) = box17503_9_gram623_run0 :=
  box17503_9_gram623_run0_eq

private def box17503_9_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram623_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram623_left : Option (Grid 11) := box17503_9_gram623_leftRows.map Grid.ofRows
private theorem box17503_9_gram623_left_eq : splitChild? row17503Orientation.signs box17503_9_gram623_run0 0 0 1 10 (110497207829156) false = box17503_9_gram623_left := by decide +kernel

private def box17503_9_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram623_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram623_right : Option (Grid 11) := box17503_9_gram623_rightRows.map Grid.ofRows
private theorem box17503_9_gram623_right_eq : splitChild? row17503Orientation.signs box17503_9_gram623_run0 0 0 1 10 (110497207829156) true = box17503_9_gram623_right := by decide +kernel

private def box17503_9_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram623_left.bind (run row17503Orientation.signs 8 0x321032a821a72187729682a5a385a285824392a1a2714210321053a872964296a38592a1218097a14381a37121a0a98053a8718387a184a1a371a041))).map Grid.toRows)
private def box17503_9_gram624_run0 : Option (Grid 11) := box17503_9_gram624_run0Rows.map Grid.ofRows
private theorem box17503_9_gram624_run0_eq : (box17503_9_gram623_left.bind (run row17503Orientation.signs 8 0x321032a821a72187729682a5a385a285824392a1a2714210321053a872964296a38592a1218097a14381a37121a0a98053a8718387a184a1a371a041)) = box17503_9_gram624_run0 := by decide +kernel

private def box17503_9_gram624_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram624_run0.bind (run row17503Orientation.signs 8 0x321032a821a72187729682a5a385a285824392a1a2714210321053a872964296a38592a1218097a14381a371))).map Grid.toRows)
private def box17503_9_gram624_run8 : Option (Grid 11) := box17503_9_gram624_run8Rows.map Grid.ofRows
private theorem box17503_9_gram624_run8_eq : (box17503_9_gram624_run0.bind (run row17503Orientation.signs 8 0x321032a821a72187729682a5a385a285824392a1a2714210321053a872964296a38592a1218097a14381a371)) = box17503_9_gram624_run8 := by decide +kernel

private def box17503_9_gram624_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram624_run8.bind (run row17503Orientation.signs 8 0x321032a821a72187729682a5a385a285824392a1a2714210321053a8))).map Grid.toRows)
private def box17503_9_gram624_run16 : Option (Grid 11) := box17503_9_gram624_run16Rows.map Grid.ofRows
private theorem box17503_9_gram624_run16_eq : (box17503_9_gram624_run8.bind (run row17503Orientation.signs 8 0x321032a821a72187729682a5a385a285824392a1a2714210321053a8)) = box17503_9_gram624_run16 := by decide +kernel

private def box17503_9_gram624_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram624_run16.bind (run row17503Orientation.signs 6 0x321032a821a72187729682a5))).map Grid.toRows)
private def box17503_9_gram624_run24 : Option (Grid 11) := box17503_9_gram624_run24Rows.map Grid.ofRows
private theorem box17503_9_gram624_run24_eq : (box17503_9_gram624_run16.bind (run row17503Orientation.signs 6 0x321032a821a72187729682a5)) = box17503_9_gram624_run24 := by decide +kernel

private theorem box17503_9_gram624_run : box17503_9_gram623_left.bind (run row17503Orientation.signs 30 0x321032a821a72187729682a5a385a285824392a1a2714210321053a872964296a38592a1218097a14381a37121a0a98053a8718387a184a1a371a041) = box17503_9_gram624_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x321032a821a72187729682a5a385a285824392a1a2714210321053a872964296a38592a1218097a14381a37121a0a98053a8718387a184a1a371a041 box17503_9_gram624_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a821a72187729682a5a385a285824392a1a2714210321053a872964296a38592a1218097a14381a371 box17503_9_gram624_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a821a72187729682a5a385a285824392a1a2714210321053a8 box17503_9_gram624_run16_eq (box17503_9_gram624_run24_eq)))

def box17503_9_gram624 : Tree 11 := .close 30 0x321032a821a72187729682a5a385a285824392a1a2714210321053a872964296a38592a1218097a14381a37121a0a98053a8718387a184a1a371a041
private theorem box17503_9_gram624_checked : box17503_9_gram624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram623_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram624_run (by decide +kernel)

private def box17503_9_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram623_right.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a27182717261218061a97296619497a192a1a94121a091a891a4718387a1a081))).map Grid.toRows)
private def box17503_9_gram625_run0 : Option (Grid 11) := box17503_9_gram625_run0Rows.map Grid.ofRows
private theorem box17503_9_gram625_run0_eq : (box17503_9_gram623_right.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a27182717261218061a97296619497a192a1a94121a091a891a4718387a1a081)) = box17503_9_gram625_run0 := by decide +kernel

private def box17503_9_gram625_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram625_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a27182717261218061a97296619497a1))).map Grid.toRows)
private def box17503_9_gram625_run8 : Option (Grid 11) := box17503_9_gram625_run8Rows.map Grid.ofRows
private theorem box17503_9_gram625_run8_eq : (box17503_9_gram625_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a27182717261218061a97296619497a1)) = box17503_9_gram625_run8 := by decide +kernel

private def box17503_9_gram625_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram625_run8.bind (run row17503Orientation.signs 6 0x21a72187729682a5a28592a1))).map Grid.toRows)
private def box17503_9_gram625_run16 : Option (Grid 11) := box17503_9_gram625_run16Rows.map Grid.ofRows
private theorem box17503_9_gram625_run16_eq : (box17503_9_gram625_run8.bind (run row17503Orientation.signs 6 0x21a72187729682a5a28592a1)) = box17503_9_gram625_run16 := by decide +kernel

private theorem box17503_9_gram625_run : box17503_9_gram623_right.bind (run row17503Orientation.signs 22 0x21a72187729682a5a28592a1a27182717261218061a97296619497a192a1a94121a091a891a4718387a1a081) = box17503_9_gram625_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a72187729682a5a28592a1a27182717261218061a97296619497a192a1a94121a091a891a4718387a1a081 box17503_9_gram625_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a72187729682a5a28592a1a27182717261218061a97296619497a1 box17503_9_gram625_run8_eq (box17503_9_gram625_run16_eq))

def box17503_9_gram625 : Tree 11 := .close 22 0x21a72187729682a5a28592a1a27182717261218061a97296619497a192a1a94121a091a891a4718387a1a081
private theorem box17503_9_gram625_checked : box17503_9_gram625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram623_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram625_run (by decide +kernel)

def box17503_9_gram623 : Tree 11 := .split 7 0x64a9a041a980a081908140818031 1 10 (110497207829156) box17503_9_gram624 box17503_9_gram625
private theorem box17503_9_gram623_checked : box17503_9_gram623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram622_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram623_run box17503_9_gram623_left_eq box17503_9_gram623_right_eq box17503_9_gram624_checked box17503_9_gram625_checked

private def box17503_9_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram622_right.bind (run row17503Orientation.signs 8 0x7261725151a021a0a21061a9a09650626052a671657161a960a9504375a1a671619454a354a1403164a961a953a8a3985198a098a69495a393814381a371a941903175a853a891a851a8a398718387a184a140a19381a08190818031))).map Grid.toRows)
private def box17503_9_gram626_run0 : Option (Grid 11) := box17503_9_gram626_run0Rows.map Grid.ofRows
private theorem box17503_9_gram626_run0_eq : (box17503_9_gram622_right.bind (run row17503Orientation.signs 8 0x7261725151a021a0a21061a9a09650626052a671657161a960a9504375a1a671619454a354a1403164a961a953a8a3985198a098a69495a393814381a371a941903175a853a891a851a8a398718387a184a140a19381a08190818031)) = box17503_9_gram626_run0 := by decide +kernel

private def box17503_9_gram626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram626_run0.bind (run row17503Orientation.signs 8 0x7261725151a021a0a21061a9a09650626052a671657161a960a9504375a1a671619454a354a1403164a961a953a8a3985198a098a69495a393814381a371a941903175a853a891a851a8a398))).map Grid.toRows)
private def box17503_9_gram626_run8 : Option (Grid 11) := box17503_9_gram626_run8Rows.map Grid.ofRows
private theorem box17503_9_gram626_run8_eq : (box17503_9_gram626_run0.bind (run row17503Orientation.signs 8 0x7261725151a021a0a21061a9a09650626052a671657161a960a9504375a1a671619454a354a1403164a961a953a8a3985198a098a69495a393814381a371a941903175a853a891a851a8a398)) = box17503_9_gram626_run8 := by decide +kernel

private def box17503_9_gram626_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram626_run8.bind (run row17503Orientation.signs 8 0x7261725151a021a0a21061a9a09650626052a671657161a960a9504375a1a671619454a354a1403164a961a953a8a3985198a098a69495a393814381))).map Grid.toRows)
private def box17503_9_gram626_run16 : Option (Grid 11) := box17503_9_gram626_run16Rows.map Grid.ofRows
private theorem box17503_9_gram626_run16_eq : (box17503_9_gram626_run8.bind (run row17503Orientation.signs 8 0x7261725151a021a0a21061a9a09650626052a671657161a960a9504375a1a671619454a354a1403164a961a953a8a3985198a098a69495a393814381)) = box17503_9_gram626_run16 := by decide +kernel

private def box17503_9_gram626_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram626_run16.bind (run row17503Orientation.signs 8 0x7261725151a021a0a21061a9a09650626052a671657161a960a9504375a1a671619454a354a1403164a961a9))).map Grid.toRows)
private def box17503_9_gram626_run24 : Option (Grid 11) := box17503_9_gram626_run24Rows.map Grid.ofRows
private theorem box17503_9_gram626_run24_eq : (box17503_9_gram626_run16.bind (run row17503Orientation.signs 8 0x7261725151a021a0a21061a9a09650626052a671657161a960a9504375a1a671619454a354a1403164a961a9)) = box17503_9_gram626_run24 := by decide +kernel

private def box17503_9_gram626_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram626_run24.bind (run row17503Orientation.signs 8 0x7261725151a021a0a21061a9a09650626052a671657161a960a95043))).map Grid.toRows)
private def box17503_9_gram626_run32 : Option (Grid 11) := box17503_9_gram626_run32Rows.map Grid.ofRows
private theorem box17503_9_gram626_run32_eq : (box17503_9_gram626_run24.bind (run row17503Orientation.signs 8 0x7261725151a021a0a21061a9a09650626052a671657161a960a95043)) = box17503_9_gram626_run32 := by decide +kernel

private def box17503_9_gram626_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram626_run32.bind (run row17503Orientation.signs 6 0x7261725151a021a0a21061a9))).map Grid.toRows)
private def box17503_9_gram626_run40 : Option (Grid 11) := box17503_9_gram626_run40Rows.map Grid.ofRows
private theorem box17503_9_gram626_run40_eq : (box17503_9_gram626_run32.bind (run row17503Orientation.signs 6 0x7261725151a021a0a21061a9)) = box17503_9_gram626_run40 := by decide +kernel

private theorem box17503_9_gram626_run : box17503_9_gram622_right.bind (run row17503Orientation.signs 46 0x7261725151a021a0a21061a9a09650626052a671657161a960a9504375a1a671619454a354a1403164a961a953a8a3985198a098a69495a393814381a371a941903175a853a891a851a8a398718387a184a140a19381a08190818031) = box17503_9_gram626_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x7261725151a021a0a21061a9a09650626052a671657161a960a9504375a1a671619454a354a1403164a961a953a8a3985198a098a69495a393814381a371a941903175a853a891a851a8a398718387a184a140a19381a08190818031 box17503_9_gram626_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x7261725151a021a0a21061a9a09650626052a671657161a960a9504375a1a671619454a354a1403164a961a953a8a3985198a098a69495a393814381a371a941903175a853a891a851a8a398 box17503_9_gram626_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x7261725151a021a0a21061a9a09650626052a671657161a960a9504375a1a671619454a354a1403164a961a953a8a3985198a098a69495a393814381 box17503_9_gram626_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x7261725151a021a0a21061a9a09650626052a671657161a960a9504375a1a671619454a354a1403164a961a9 box17503_9_gram626_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x7261725151a021a0a21061a9a09650626052a671657161a960a95043 box17503_9_gram626_run32_eq (box17503_9_gram626_run40_eq)))))

def box17503_9_gram626 : Tree 11 := .close 46 0x7261725151a021a0a21061a9a09650626052a671657161a960a9504375a1a671619454a354a1403164a961a953a8a3985198a098a69495a393814381a371a941903175a853a891a851a8a398718387a184a140a19381a08190818031
private theorem box17503_9_gram626_checked : box17503_9_gram626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram622_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram626_run (by decide +kernel)

def box17503_9_gram622 : Tree 11 := .split 5 0x90a1a941903191a8a081 1 8 (125347651575098) box17503_9_gram623 box17503_9_gram626
private theorem box17503_9_gram622_checked : box17503_9_gram622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram621_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram622_run box17503_9_gram622_left_eq box17503_9_gram622_right_eq box17503_9_gram623_checked box17503_9_gram626_checked

private theorem box17503_9_gram627_run : box17503_9_gram621_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram621_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram621_right

private def box17503_9_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram621_right 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram627_left : Option (Grid 11) := box17503_9_gram627_leftRows.map Grid.ofRows
private theorem box17503_9_gram627_left_eq : splitChild? row17503Orientation.signs box17503_9_gram621_right 0 0 1 8 (125347651575098) false = box17503_9_gram627_left := by decide +kernel

private def box17503_9_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram621_right 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram627_right : Option (Grid 11) := box17503_9_gram627_rightRows.map Grid.ofRows
private theorem box17503_9_gram627_right_eq : splitChild? row17503Orientation.signs box17503_9_gram621_right 0 0 1 8 (125347651575098) true = box17503_9_gram627_right := by decide +kernel

private def box17503_9_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram627_left.bind (run row17503Orientation.signs 4 0xa041904140818031))).map Grid.toRows)
private def box17503_9_gram628_run0 : Option (Grid 11) := box17503_9_gram628_run0Rows.map Grid.ofRows
private theorem box17503_9_gram628_run0_eq : (box17503_9_gram627_left.bind (run row17503Orientation.signs 4 0xa041904140818031)) = box17503_9_gram628_run0 := by decide +kernel

private theorem box17503_9_gram628_run : box17503_9_gram627_left.bind (run row17503Orientation.signs 4 0xa041904140818031) = box17503_9_gram628_run0 :=
  box17503_9_gram628_run0_eq

private def box17503_9_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram628_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram628_left : Option (Grid 11) := box17503_9_gram628_leftRows.map Grid.ofRows
private theorem box17503_9_gram628_left_eq : splitChild? row17503Orientation.signs box17503_9_gram628_run0 0 0 1 10 (110497207829156) false = box17503_9_gram628_left := by decide +kernel

private def box17503_9_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram628_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram628_right : Option (Grid 11) := box17503_9_gram628_rightRows.map Grid.ofRows
private theorem box17503_9_gram628_right_eq : splitChild? row17503Orientation.signs box17503_9_gram628_run0 0 0 1 10 (110497207829156) true = box17503_9_gram628_right := by decide +kernel

private def box17503_9_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram628_left.bind (run row17503Orientation.signs 3 0x918484a1a041))).map Grid.toRows)
private def box17503_9_gram629_run0 : Option (Grid 11) := box17503_9_gram629_run0Rows.map Grid.ofRows
private theorem box17503_9_gram629_run0_eq : (box17503_9_gram628_left.bind (run row17503Orientation.signs 3 0x918484a1a041)) = box17503_9_gram629_run0 := by decide +kernel

private theorem box17503_9_gram629_run : box17503_9_gram628_left.bind (run row17503Orientation.signs 3 0x918484a1a041) = box17503_9_gram629_run0 :=
  box17503_9_gram629_run0_eq

private def box17503_9_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram629_run0 0 0 8 10 (-160793880264100) false).map Grid.toRows)
private def box17503_9_gram629_left : Option (Grid 11) := box17503_9_gram629_leftRows.map Grid.ofRows
private theorem box17503_9_gram629_left_eq : splitChild? row17503Orientation.signs box17503_9_gram629_run0 0 0 8 10 (-160793880264100) false = box17503_9_gram629_left := by decide +kernel

private def box17503_9_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram629_run0 0 0 8 10 (-160793880264100) true).map Grid.toRows)
private def box17503_9_gram629_right : Option (Grid 11) := box17503_9_gram629_rightRows.map Grid.ofRows
private theorem box17503_9_gram629_right_eq : splitChild? row17503Orientation.signs box17503_9_gram629_run0 0 0 8 10 (-160793880264100) true = box17503_9_gram629_right := by decide +kernel

private def box17503_9_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram629_left.bind (run row17503Orientation.signs 8 0xa980605297a174a17481908142a0512091a850a884a190a1a981a081))).map Grid.toRows)
private def box17503_9_gram630_run0 : Option (Grid 11) := box17503_9_gram630_run0Rows.map Grid.ofRows
private theorem box17503_9_gram630_run0_eq : (box17503_9_gram629_left.bind (run row17503Orientation.signs 8 0xa980605297a174a17481908142a0512091a850a884a190a1a981a081)) = box17503_9_gram630_run0 := by decide +kernel

private def box17503_9_gram630_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram630_run0.bind (run row17503Orientation.signs 6 0xa980605297a174a174819081))).map Grid.toRows)
private def box17503_9_gram630_run8 : Option (Grid 11) := box17503_9_gram630_run8Rows.map Grid.ofRows
private theorem box17503_9_gram630_run8_eq : (box17503_9_gram630_run0.bind (run row17503Orientation.signs 6 0xa980605297a174a174819081)) = box17503_9_gram630_run8 := by decide +kernel

private theorem box17503_9_gram630_run : box17503_9_gram629_left.bind (run row17503Orientation.signs 14 0xa980605297a174a17481908142a0512091a850a884a190a1a981a081) = box17503_9_gram630_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa980605297a174a17481908142a0512091a850a884a190a1a981a081 box17503_9_gram630_run0_eq (box17503_9_gram630_run8_eq)

private def box17503_9_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram630_run8 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram630_left : Option (Grid 11) := box17503_9_gram630_leftRows.map Grid.ofRows
private theorem box17503_9_gram630_left_eq : splitChild? row17503Orientation.signs box17503_9_gram630_run8 0 0 1 8 (113152862739230) false = box17503_9_gram630_left := by decide +kernel

private def box17503_9_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram630_run8 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram630_right : Option (Grid 11) := box17503_9_gram630_rightRows.map Grid.ofRows
private theorem box17503_9_gram630_right_eq : splitChild? row17503Orientation.signs box17503_9_gram630_run8 0 0 1 8 (113152862739230) true = box17503_9_gram630_right := by decide +kernel

private def box17503_9_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram630_left.bind (run row17503Orientation.signs 8 0x427672a5a28575a182a06480428075a851a8729684a192a14281a081408180312180))).map Grid.toRows)
private def box17503_9_gram631_run0 : Option (Grid 11) := box17503_9_gram631_run0Rows.map Grid.ofRows
private theorem box17503_9_gram631_run0_eq : (box17503_9_gram630_left.bind (run row17503Orientation.signs 8 0x427672a5a28575a182a06480428075a851a8729684a192a14281a081408180312180)) = box17503_9_gram631_run0 := by decide +kernel

private def box17503_9_gram631_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram631_run0.bind (run row17503Orientation.signs 8 0x427672a5a28575a182a06480428075a851a8))).map Grid.toRows)
private def box17503_9_gram631_run8 : Option (Grid 11) := box17503_9_gram631_run8Rows.map Grid.ofRows
private theorem box17503_9_gram631_run8_eq : (box17503_9_gram631_run0.bind (run row17503Orientation.signs 8 0x427672a5a28575a182a06480428075a851a8)) = box17503_9_gram631_run8 := by decide +kernel

private def box17503_9_gram631_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram631_run8.bind (run row17503Orientation.signs 1 0x4276))).map Grid.toRows)
private def box17503_9_gram631_run16 : Option (Grid 11) := box17503_9_gram631_run16Rows.map Grid.ofRows
private theorem box17503_9_gram631_run16_eq : (box17503_9_gram631_run8.bind (run row17503Orientation.signs 1 0x4276)) = box17503_9_gram631_run16 := by decide +kernel

private theorem box17503_9_gram631_run : box17503_9_gram630_left.bind (run row17503Orientation.signs 17 0x427672a5a28575a182a06480428075a851a8729684a192a14281a081408180312180) = box17503_9_gram631_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x427672a5a28575a182a06480428075a851a8729684a192a14281a081408180312180 box17503_9_gram631_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x427672a5a28575a182a06480428075a851a8 box17503_9_gram631_run8_eq (box17503_9_gram631_run16_eq))

def box17503_9_gram631 : Tree 11 := .close 17 0x427672a5a28575a182a06480428075a851a8729684a192a14281a081408180312180
private theorem box17503_9_gram631_checked : box17503_9_gram631.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram630_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram631_run (by decide +kernel)

private def box17503_9_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram630_right.bind (run row17503Orientation.signs 8 0xa85282a1a27121a77296a28597a192a1a25182a0a9802180512091a851a850a8718387a1a08190818031))).map Grid.toRows)
private def box17503_9_gram632_run0 : Option (Grid 11) := box17503_9_gram632_run0Rows.map Grid.ofRows
private theorem box17503_9_gram632_run0_eq : (box17503_9_gram630_right.bind (run row17503Orientation.signs 8 0xa85282a1a27121a77296a28597a192a1a25182a0a9802180512091a851a850a8718387a1a08190818031)) = box17503_9_gram632_run0 := by decide +kernel

private def box17503_9_gram632_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram632_run0.bind (run row17503Orientation.signs 8 0xa85282a1a27121a77296a28597a192a1a25182a0a98021805120))).map Grid.toRows)
private def box17503_9_gram632_run8 : Option (Grid 11) := box17503_9_gram632_run8Rows.map Grid.ofRows
private theorem box17503_9_gram632_run8_eq : (box17503_9_gram632_run0.bind (run row17503Orientation.signs 8 0xa85282a1a27121a77296a28597a192a1a25182a0a98021805120)) = box17503_9_gram632_run8 := by decide +kernel

private def box17503_9_gram632_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram632_run8.bind (run row17503Orientation.signs 5 0xa85282a1a27121a77296))).map Grid.toRows)
private def box17503_9_gram632_run16 : Option (Grid 11) := box17503_9_gram632_run16Rows.map Grid.ofRows
private theorem box17503_9_gram632_run16_eq : (box17503_9_gram632_run8.bind (run row17503Orientation.signs 5 0xa85282a1a27121a77296)) = box17503_9_gram632_run16 := by decide +kernel

private theorem box17503_9_gram632_run : box17503_9_gram630_right.bind (run row17503Orientation.signs 21 0xa85282a1a27121a77296a28597a192a1a25182a0a9802180512091a851a850a8718387a1a08190818031) = box17503_9_gram632_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa85282a1a27121a77296a28597a192a1a25182a0a9802180512091a851a850a8718387a1a08190818031 box17503_9_gram632_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa85282a1a27121a77296a28597a192a1a25182a0a98021805120 box17503_9_gram632_run8_eq (box17503_9_gram632_run16_eq))

def box17503_9_gram632 : Tree 11 := .close 21 0xa85282a1a27121a77296a28597a192a1a25182a0a9802180512091a851a850a8718387a1a08190818031
private theorem box17503_9_gram632_checked : box17503_9_gram632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram630_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram632_run (by decide +kernel)

def box17503_9_gram630 : Tree 11 := .split 14 0xa980605297a174a17481908142a0512091a850a884a190a1a981a081 1 8 (113152862739230) box17503_9_gram631 box17503_9_gram632
private theorem box17503_9_gram630_checked : box17503_9_gram630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram629_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram630_run box17503_9_gram630_left_eq box17503_9_gram630_right_eq box17503_9_gram631_checked box17503_9_gram632_checked

private def box17503_9_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram629_right.bind (run row17503Orientation.signs 8 0x97a175a154a1a980648051a8605290a1408184a0a980512075a850a884a140a1a081))).map Grid.toRows)
private def box17503_9_gram633_run0 : Option (Grid 11) := box17503_9_gram633_run0Rows.map Grid.ofRows
private theorem box17503_9_gram633_run0_eq : (box17503_9_gram629_right.bind (run row17503Orientation.signs 8 0x97a175a154a1a980648051a8605290a1408184a0a980512075a850a884a140a1a081)) = box17503_9_gram633_run0 := by decide +kernel

private def box17503_9_gram633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram633_run0.bind (run row17503Orientation.signs 8 0x97a175a154a1a980648051a8605290a14081))).map Grid.toRows)
private def box17503_9_gram633_run8 : Option (Grid 11) := box17503_9_gram633_run8Rows.map Grid.ofRows
private theorem box17503_9_gram633_run8_eq : (box17503_9_gram633_run0.bind (run row17503Orientation.signs 8 0x97a175a154a1a980648051a8605290a14081)) = box17503_9_gram633_run8 := by decide +kernel

private def box17503_9_gram633_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram633_run8.bind (run row17503Orientation.signs 1 0x97a1))).map Grid.toRows)
private def box17503_9_gram633_run16 : Option (Grid 11) := box17503_9_gram633_run16Rows.map Grid.ofRows
private theorem box17503_9_gram633_run16_eq : (box17503_9_gram633_run8.bind (run row17503Orientation.signs 1 0x97a1)) = box17503_9_gram633_run16 := by decide +kernel

private theorem box17503_9_gram633_run : box17503_9_gram629_right.bind (run row17503Orientation.signs 17 0x97a175a154a1a980648051a8605290a1408184a0a980512075a850a884a140a1a081) = box17503_9_gram633_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x97a175a154a1a980648051a8605290a1408184a0a980512075a850a884a140a1a081 box17503_9_gram633_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x97a175a154a1a980648051a8605290a14081 box17503_9_gram633_run8_eq (box17503_9_gram633_run16_eq))

private def box17503_9_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram633_run16 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram633_left : Option (Grid 11) := box17503_9_gram633_leftRows.map Grid.ofRows
private theorem box17503_9_gram633_left_eq : splitChild? row17503Orientation.signs box17503_9_gram633_run16 0 0 1 8 (113152862739230) false = box17503_9_gram633_left := by decide +kernel

private def box17503_9_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram633_run16 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram633_right : Option (Grid 11) := box17503_9_gram633_rightRows.map Grid.ofRows
private theorem box17503_9_gram633_right_eq : splitChild? row17503Orientation.signs box17503_9_gram633_run16 0 0 1 8 (113152862739230) true = box17503_9_gram633_right := by decide +kernel

private def box17503_9_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram633_left.bind (run row17503Orientation.signs 8 0x84204296927682a572a5a28584a192a182a142814081a251425180312180))).map Grid.toRows)
private def box17503_9_gram634_run0 : Option (Grid 11) := box17503_9_gram634_run0Rows.map Grid.ofRows
private theorem box17503_9_gram634_run0_eq : (box17503_9_gram633_left.bind (run row17503Orientation.signs 8 0x84204296927682a572a5a28584a192a182a142814081a251425180312180)) = box17503_9_gram634_run0 := by decide +kernel

private def box17503_9_gram634_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram634_run0.bind (run row17503Orientation.signs 7 0x84204296927682a572a5a28584a1))).map Grid.toRows)
private def box17503_9_gram634_run8 : Option (Grid 11) := box17503_9_gram634_run8Rows.map Grid.ofRows
private theorem box17503_9_gram634_run8_eq : (box17503_9_gram634_run0.bind (run row17503Orientation.signs 7 0x84204296927682a572a5a28584a1)) = box17503_9_gram634_run8 := by decide +kernel

private theorem box17503_9_gram634_run : box17503_9_gram633_left.bind (run row17503Orientation.signs 15 0x84204296927682a572a5a28584a192a182a142814081a251425180312180) = box17503_9_gram634_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x84204296927682a572a5a28584a192a182a142814081a251425180312180 box17503_9_gram634_run0_eq (box17503_9_gram634_run8_eq)

def box17503_9_gram634 : Tree 11 := .close 15 0x84204296927682a572a5a28584a192a182a142814081a251425180312180
private theorem box17503_9_gram634_checked : box17503_9_gram634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram633_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram634_run (by decide +kernel)

private def box17503_9_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram633_right.bind (run row17503Orientation.signs 8 0x84204296927682a572a5a28575a192a142a14081a25182a042a06480218051a884a1a0818031))).map Grid.toRows)
private def box17503_9_gram635_run0 : Option (Grid 11) := box17503_9_gram635_run0Rows.map Grid.ofRows
private theorem box17503_9_gram635_run0_eq : (box17503_9_gram633_right.bind (run row17503Orientation.signs 8 0x84204296927682a572a5a28575a192a142a14081a25182a042a06480218051a884a1a0818031)) = box17503_9_gram635_run0 := by decide +kernel

private def box17503_9_gram635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram635_run0.bind (run row17503Orientation.signs 8 0x84204296927682a572a5a28575a192a142a14081a251))).map Grid.toRows)
private def box17503_9_gram635_run8 : Option (Grid 11) := box17503_9_gram635_run8Rows.map Grid.ofRows
private theorem box17503_9_gram635_run8_eq : (box17503_9_gram635_run0.bind (run row17503Orientation.signs 8 0x84204296927682a572a5a28575a192a142a14081a251)) = box17503_9_gram635_run8 := by decide +kernel

private def box17503_9_gram635_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram635_run8.bind (run row17503Orientation.signs 3 0x842042969276))).map Grid.toRows)
private def box17503_9_gram635_run16 : Option (Grid 11) := box17503_9_gram635_run16Rows.map Grid.ofRows
private theorem box17503_9_gram635_run16_eq : (box17503_9_gram635_run8.bind (run row17503Orientation.signs 3 0x842042969276)) = box17503_9_gram635_run16 := by decide +kernel

private theorem box17503_9_gram635_run : box17503_9_gram633_right.bind (run row17503Orientation.signs 19 0x84204296927682a572a5a28575a192a142a14081a25182a042a06480218051a884a1a0818031) = box17503_9_gram635_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x84204296927682a572a5a28575a192a142a14081a25182a042a06480218051a884a1a0818031 box17503_9_gram635_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x84204296927682a572a5a28575a192a142a14081a251 box17503_9_gram635_run8_eq (box17503_9_gram635_run16_eq))

def box17503_9_gram635 : Tree 11 := .close 19 0x84204296927682a572a5a28575a192a142a14081a25182a042a06480218051a884a1a0818031
private theorem box17503_9_gram635_checked : box17503_9_gram635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram633_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram635_run (by decide +kernel)

def box17503_9_gram633 : Tree 11 := .split 17 0x97a175a154a1a980648051a8605290a1408184a0a980512075a850a884a140a1a081 1 8 (113152862739230) box17503_9_gram634 box17503_9_gram635
private theorem box17503_9_gram633_checked : box17503_9_gram633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram629_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram633_run box17503_9_gram633_left_eq box17503_9_gram633_right_eq box17503_9_gram634_checked box17503_9_gram635_checked

def box17503_9_gram629 : Tree 11 := .split 3 0x918484a1a041 8 10 (-160793880264100) box17503_9_gram630 box17503_9_gram633
private theorem box17503_9_gram629_checked : box17503_9_gram629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram628_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram629_run box17503_9_gram629_left_eq box17503_9_gram629_right_eq box17503_9_gram630_checked box17503_9_gram633_checked

private def box17503_9_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram628_right.bind (run row17503Orientation.signs 7 0x908190a1a98191a4918484a1a081))).map Grid.toRows)
private def box17503_9_gram636_run0 : Option (Grid 11) := box17503_9_gram636_run0Rows.map Grid.ofRows
private theorem box17503_9_gram636_run0_eq : (box17503_9_gram628_right.bind (run row17503Orientation.signs 7 0x908190a1a98191a4918484a1a081)) = box17503_9_gram636_run0 := by decide +kernel

private theorem box17503_9_gram636_run : box17503_9_gram628_right.bind (run row17503Orientation.signs 7 0x908190a1a98191a4918484a1a081) = box17503_9_gram636_run0 :=
  box17503_9_gram636_run0_eq

private def box17503_9_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram636_run0 0 0 8 10 (-160793880264100) false).map Grid.toRows)
private def box17503_9_gram636_left : Option (Grid 11) := box17503_9_gram636_leftRows.map Grid.ofRows
private theorem box17503_9_gram636_left_eq : splitChild? row17503Orientation.signs box17503_9_gram636_run0 0 0 8 10 (-160793880264100) false = box17503_9_gram636_left := by decide +kernel

private def box17503_9_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram636_run0 0 0 8 10 (-160793880264100) true).map Grid.toRows)
private def box17503_9_gram636_right : Option (Grid 11) := box17503_9_gram636_rightRows.map Grid.ofRows
private theorem box17503_9_gram636_right_eq : splitChild? row17503Orientation.signs box17503_9_gram636_run0 0 0 8 10 (-160793880264100) true = box17503_9_gram636_right := by decide +kernel

private def box17503_9_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram636_left.bind (run row17503Orientation.signs 8 0xa385619464a9a98053a891a890a8a381a081))).map Grid.toRows)
private def box17503_9_gram637_run0 : Option (Grid 11) := box17503_9_gram637_run0Rows.map Grid.ofRows
private theorem box17503_9_gram637_run0_eq : (box17503_9_gram636_left.bind (run row17503Orientation.signs 8 0xa385619464a9a98053a891a890a8a381a081)) = box17503_9_gram637_run0 := by decide +kernel

private def box17503_9_gram637_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram637_run0.bind (run row17503Orientation.signs 1 0xa385))).map Grid.toRows)
private def box17503_9_gram637_run8 : Option (Grid 11) := box17503_9_gram637_run8Rows.map Grid.ofRows
private theorem box17503_9_gram637_run8_eq : (box17503_9_gram637_run0.bind (run row17503Orientation.signs 1 0xa385)) = box17503_9_gram637_run8 := by decide +kernel

private theorem box17503_9_gram637_run : box17503_9_gram636_left.bind (run row17503Orientation.signs 9 0xa385619464a9a98053a891a890a8a381a081) = box17503_9_gram637_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa385619464a9a98053a891a890a8a381a081 box17503_9_gram637_run0_eq (box17503_9_gram637_run8_eq)

private def box17503_9_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram637_run8 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram637_left : Option (Grid 11) := box17503_9_gram637_leftRows.map Grid.ofRows
private theorem box17503_9_gram637_left_eq : splitChild? row17503Orientation.signs box17503_9_gram637_run8 0 0 1 8 (113152862739230) false = box17503_9_gram637_left := by decide +kernel

private def box17503_9_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram637_run8 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram637_right : Option (Grid 11) := box17503_9_gram637_rightRows.map Grid.ofRows
private theorem box17503_9_gram637_right_eq : splitChild? row17503Orientation.signs box17503_9_gram637_run8 0 0 1 8 (113152862739230) true = box17503_9_gram637_right := by decide +kernel

private def box17503_9_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram637_left.bind (run row17503Orientation.signs 8 0x32a832a7729682a5a285976297a192a172a1a2717261a25182312180824061204210321051a851987296429695a3718387a184a192a1a3819381408180312180))).map Grid.toRows)
private def box17503_9_gram638_run0 : Option (Grid 11) := box17503_9_gram638_run0Rows.map Grid.ofRows
private theorem box17503_9_gram638_run0_eq : (box17503_9_gram637_left.bind (run row17503Orientation.signs 8 0x32a832a7729682a5a285976297a192a172a1a2717261a25182312180824061204210321051a851987296429695a3718387a184a192a1a3819381408180312180)) = box17503_9_gram638_run0 := by decide +kernel

private def box17503_9_gram638_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram638_run0.bind (run row17503Orientation.signs 8 0x32a832a7729682a5a285976297a192a172a1a2717261a25182312180824061204210321051a851987296429695a37183))).map Grid.toRows)
private def box17503_9_gram638_run8 : Option (Grid 11) := box17503_9_gram638_run8Rows.map Grid.ofRows
private theorem box17503_9_gram638_run8_eq : (box17503_9_gram638_run0.bind (run row17503Orientation.signs 8 0x32a832a7729682a5a285976297a192a172a1a2717261a25182312180824061204210321051a851987296429695a37183)) = box17503_9_gram638_run8 := by decide +kernel

private def box17503_9_gram638_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram638_run8.bind (run row17503Orientation.signs 8 0x32a832a7729682a5a285976297a192a172a1a2717261a2518231218082406120))).map Grid.toRows)
private def box17503_9_gram638_run16 : Option (Grid 11) := box17503_9_gram638_run16Rows.map Grid.ofRows
private theorem box17503_9_gram638_run16_eq : (box17503_9_gram638_run8.bind (run row17503Orientation.signs 8 0x32a832a7729682a5a285976297a192a172a1a2717261a2518231218082406120)) = box17503_9_gram638_run16 := by decide +kernel

private def box17503_9_gram638_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram638_run16.bind (run row17503Orientation.signs 8 0x32a832a7729682a5a285976297a192a1))).map Grid.toRows)
private def box17503_9_gram638_run24 : Option (Grid 11) := box17503_9_gram638_run24Rows.map Grid.ofRows
private theorem box17503_9_gram638_run24_eq : (box17503_9_gram638_run16.bind (run row17503Orientation.signs 8 0x32a832a7729682a5a285976297a192a1)) = box17503_9_gram638_run24 := by decide +kernel

private theorem box17503_9_gram638_run : box17503_9_gram637_left.bind (run row17503Orientation.signs 32 0x32a832a7729682a5a285976297a192a172a1a2717261a25182312180824061204210321051a851987296429695a3718387a184a192a1a3819381408180312180) = box17503_9_gram638_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x32a832a7729682a5a285976297a192a172a1a2717261a25182312180824061204210321051a851987296429695a3718387a184a192a1a3819381408180312180 box17503_9_gram638_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x32a832a7729682a5a285976297a192a172a1a2717261a25182312180824061204210321051a851987296429695a37183 box17503_9_gram638_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x32a832a7729682a5a285976297a192a172a1a2717261a2518231218082406120 box17503_9_gram638_run16_eq (box17503_9_gram638_run24_eq)))

def box17503_9_gram638 : Tree 11 := .close 32 0x32a832a7729682a5a285976297a192a172a1a2717261a25182312180824061204210321051a851987296429695a3718387a184a192a1a3819381408180312180
private theorem box17503_9_gram638_checked : box17503_9_gram638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram637_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram638_run (by decide +kernel)

private def box17503_9_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram637_right.bind (run row17503Orientation.signs 8 0x80212180824021a9a29772964296927682a597a192a197814281a2517251a94142a0218075a891a851a8519895a3718387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram639_run0 : Option (Grid 11) := box17503_9_gram639_run0Rows.map Grid.ofRows
private theorem box17503_9_gram639_run0_eq : (box17503_9_gram637_right.bind (run row17503Orientation.signs 8 0x80212180824021a9a29772964296927682a597a192a197814281a2517251a94142a0218075a891a851a8519895a3718387a184a1a3819381a0818031)) = box17503_9_gram639_run0 := by decide +kernel

private def box17503_9_gram639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram639_run0.bind (run row17503Orientation.signs 8 0x80212180824021a9a29772964296927682a597a192a197814281a2517251a94142a0218075a891a851a85198))).map Grid.toRows)
private def box17503_9_gram639_run8 : Option (Grid 11) := box17503_9_gram639_run8Rows.map Grid.ofRows
private theorem box17503_9_gram639_run8_eq : (box17503_9_gram639_run0.bind (run row17503Orientation.signs 8 0x80212180824021a9a29772964296927682a597a192a197814281a2517251a94142a0218075a891a851a85198)) = box17503_9_gram639_run8 := by decide +kernel

private def box17503_9_gram639_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram639_run8.bind (run row17503Orientation.signs 8 0x80212180824021a9a29772964296927682a597a192a197814281a251))).map Grid.toRows)
private def box17503_9_gram639_run16 : Option (Grid 11) := box17503_9_gram639_run16Rows.map Grid.ofRows
private theorem box17503_9_gram639_run16_eq : (box17503_9_gram639_run8.bind (run row17503Orientation.signs 8 0x80212180824021a9a29772964296927682a597a192a197814281a251)) = box17503_9_gram639_run16 := by decide +kernel

private def box17503_9_gram639_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram639_run16.bind (run row17503Orientation.signs 6 0x80212180824021a9a2977296))).map Grid.toRows)
private def box17503_9_gram639_run24 : Option (Grid 11) := box17503_9_gram639_run24Rows.map Grid.ofRows
private theorem box17503_9_gram639_run24_eq : (box17503_9_gram639_run16.bind (run row17503Orientation.signs 6 0x80212180824021a9a2977296)) = box17503_9_gram639_run24 := by decide +kernel

private theorem box17503_9_gram639_run : box17503_9_gram637_right.bind (run row17503Orientation.signs 30 0x80212180824021a9a29772964296927682a597a192a197814281a2517251a94142a0218075a891a851a8519895a3718387a184a1a3819381a0818031) = box17503_9_gram639_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x80212180824021a9a29772964296927682a597a192a197814281a2517251a94142a0218075a891a851a8519895a3718387a184a1a3819381a0818031 box17503_9_gram639_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x80212180824021a9a29772964296927682a597a192a197814281a2517251a94142a0218075a891a851a85198 box17503_9_gram639_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x80212180824021a9a29772964296927682a597a192a197814281a251 box17503_9_gram639_run16_eq (box17503_9_gram639_run24_eq)))

def box17503_9_gram639 : Tree 11 := .close 30 0x80212180824021a9a29772964296927682a597a192a197814281a2517251a94142a0218075a891a851a8519895a3718387a184a1a3819381a0818031
private theorem box17503_9_gram639_checked : box17503_9_gram639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram637_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram639_run (by decide +kernel)

def box17503_9_gram637 : Tree 11 := .split 9 0xa385619464a9a98053a891a890a8a381a081 1 8 (113152862739230) box17503_9_gram638 box17503_9_gram639
private theorem box17503_9_gram637_checked : box17503_9_gram637.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram636_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram637_run box17503_9_gram637_left_eq box17503_9_gram637_right_eq box17503_9_gram638_checked box17503_9_gram639_checked

private def box17503_9_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram636_right.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_9_gram640_run0 : Option (Grid 11) := box17503_9_gram640_run0Rows.map Grid.ofRows
private theorem box17503_9_gram640_run0_eq : (box17503_9_gram636_right.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_9_gram640_run0 := by decide +kernel

private theorem box17503_9_gram640_run : box17503_9_gram636_right.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_9_gram640_run0 :=
  box17503_9_gram640_run0_eq

private def box17503_9_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram640_run0 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram640_left : Option (Grid 11) := box17503_9_gram640_leftRows.map Grid.ofRows
private theorem box17503_9_gram640_left_eq : splitChild? row17503Orientation.signs box17503_9_gram640_run0 0 0 1 8 (113152862739230) false = box17503_9_gram640_left := by decide +kernel

private def box17503_9_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram640_run0 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram640_right : Option (Grid 11) := box17503_9_gram640_rightRows.map Grid.ofRows
private theorem box17503_9_gram640_right_eq : splitChild? row17503Orientation.signs box17503_9_gram640_run0 0 0 1 8 (113152862739230) true = box17503_9_gram640_right := by decide +kernel

private def box17503_9_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram640_left.bind (run row17503Orientation.signs 8 0x806486926082605292a082a082a5a28586926592a082905292a1a25182a0a9809580218051a850a85183a081908140818031))).map Grid.toRows)
private def box17503_9_gram641_run0 : Option (Grid 11) := box17503_9_gram641_run0Rows.map Grid.ofRows
private theorem box17503_9_gram641_run0_eq : (box17503_9_gram640_left.bind (run row17503Orientation.signs 8 0x806486926082605292a082a082a5a28586926592a082905292a1a25182a0a9809580218051a850a85183a081908140818031)) = box17503_9_gram641_run0 := by decide +kernel

private def box17503_9_gram641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram641_run0.bind (run row17503Orientation.signs 8 0x806486926082605292a082a082a5a28586926592a082905292a1a25182a0a9809580))).map Grid.toRows)
private def box17503_9_gram641_run8 : Option (Grid 11) := box17503_9_gram641_run8Rows.map Grid.ofRows
private theorem box17503_9_gram641_run8_eq : (box17503_9_gram641_run0.bind (run row17503Orientation.signs 8 0x806486926082605292a082a082a5a28586926592a082905292a1a25182a0a9809580)) = box17503_9_gram641_run8 := by decide +kernel

private def box17503_9_gram641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram641_run8.bind (run row17503Orientation.signs 8 0x806486926082605292a082a082a5a2858692))).map Grid.toRows)
private def box17503_9_gram641_run16 : Option (Grid 11) := box17503_9_gram641_run16Rows.map Grid.ofRows
private theorem box17503_9_gram641_run16_eq : (box17503_9_gram641_run8.bind (run row17503Orientation.signs 8 0x806486926082605292a082a082a5a2858692)) = box17503_9_gram641_run16 := by decide +kernel

private def box17503_9_gram641_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram641_run16.bind (run row17503Orientation.signs 1 0x8064))).map Grid.toRows)
private def box17503_9_gram641_run24 : Option (Grid 11) := box17503_9_gram641_run24Rows.map Grid.ofRows
private theorem box17503_9_gram641_run24_eq : (box17503_9_gram641_run16.bind (run row17503Orientation.signs 1 0x8064)) = box17503_9_gram641_run24 := by decide +kernel

private theorem box17503_9_gram641_run : box17503_9_gram640_left.bind (run row17503Orientation.signs 25 0x806486926082605292a082a082a5a28586926592a082905292a1a25182a0a9809580218051a850a85183a081908140818031) = box17503_9_gram641_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x806486926082605292a082a082a5a28586926592a082905292a1a25182a0a9809580218051a850a85183a081908140818031 box17503_9_gram641_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x806486926082605292a082a082a5a28586926592a082905292a1a25182a0a9809580 box17503_9_gram641_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x806486926082605292a082a082a5a2858692 box17503_9_gram641_run16_eq (box17503_9_gram641_run24_eq)))

def box17503_9_gram641 : Tree 11 := .close 25 0x806486926082605292a082a082a5a28586926592a082905292a1a25182a0a9809580218051a850a85183a081908140818031
private theorem box17503_9_gram641_checked : box17503_9_gram641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram640_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram641_run (by decide +kernel)

private def box17503_9_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram640_right.bind (run row17503Orientation.signs 8 0x2176619491a272a1a98064802180612082a5a285605282a0218050a8718387a184a140a1a0818031))).map Grid.toRows)
private def box17503_9_gram642_run0 : Option (Grid 11) := box17503_9_gram642_run0Rows.map Grid.ofRows
private theorem box17503_9_gram642_run0_eq : (box17503_9_gram640_right.bind (run row17503Orientation.signs 8 0x2176619491a272a1a98064802180612082a5a285605282a0218050a8718387a184a140a1a0818031)) = box17503_9_gram642_run0 := by decide +kernel

private def box17503_9_gram642_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram642_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1a98064802180612082a5a285605282a0))).map Grid.toRows)
private def box17503_9_gram642_run8 : Option (Grid 11) := box17503_9_gram642_run8Rows.map Grid.ofRows
private theorem box17503_9_gram642_run8_eq : (box17503_9_gram642_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1a98064802180612082a5a285605282a0)) = box17503_9_gram642_run8 := by decide +kernel

private def box17503_9_gram642_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram642_run8.bind (run row17503Orientation.signs 4 0x2176619491a272a1))).map Grid.toRows)
private def box17503_9_gram642_run16 : Option (Grid 11) := box17503_9_gram642_run16Rows.map Grid.ofRows
private theorem box17503_9_gram642_run16_eq : (box17503_9_gram642_run8.bind (run row17503Orientation.signs 4 0x2176619491a272a1)) = box17503_9_gram642_run16 := by decide +kernel

private theorem box17503_9_gram642_run : box17503_9_gram640_right.bind (run row17503Orientation.signs 20 0x2176619491a272a1a98064802180612082a5a285605282a0218050a8718387a184a140a1a0818031) = box17503_9_gram642_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x2176619491a272a1a98064802180612082a5a285605282a0218050a8718387a184a140a1a0818031 box17503_9_gram642_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x2176619491a272a1a98064802180612082a5a285605282a0 box17503_9_gram642_run8_eq (box17503_9_gram642_run16_eq))

def box17503_9_gram642 : Tree 11 := .close 20 0x2176619491a272a1a98064802180612082a5a285605282a0218050a8718387a184a140a1a0818031
private theorem box17503_9_gram642_checked : box17503_9_gram642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram640_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram642_run (by decide +kernel)

def box17503_9_gram640 : Tree 11 := .split 2 0x53a8a381 1 8 (113152862739230) box17503_9_gram641 box17503_9_gram642
private theorem box17503_9_gram640_checked : box17503_9_gram640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram636_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram640_run box17503_9_gram640_left_eq box17503_9_gram640_right_eq box17503_9_gram641_checked box17503_9_gram642_checked

def box17503_9_gram636 : Tree 11 := .split 7 0x908190a1a98191a4918484a1a081 8 10 (-160793880264100) box17503_9_gram637 box17503_9_gram640
private theorem box17503_9_gram636_checked : box17503_9_gram636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram628_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram636_run box17503_9_gram636_left_eq box17503_9_gram636_right_eq box17503_9_gram637_checked box17503_9_gram640_checked

def box17503_9_gram628 : Tree 11 := .split 4 0xa041904140818031 1 10 (110497207829156) box17503_9_gram629 box17503_9_gram636
private theorem box17503_9_gram628_checked : box17503_9_gram628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram627_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram628_run box17503_9_gram628_left_eq box17503_9_gram628_right_eq box17503_9_gram629_checked box17503_9_gram636_checked

private def box17503_9_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram627_right.bind (run row17503Orientation.signs 6 0x903191a893814381a0818031))).map Grid.toRows)
private def box17503_9_gram643_run0 : Option (Grid 11) := box17503_9_gram643_run0Rows.map Grid.ofRows
private theorem box17503_9_gram643_run0_eq : (box17503_9_gram627_right.bind (run row17503Orientation.signs 6 0x903191a893814381a0818031)) = box17503_9_gram643_run0 := by decide +kernel

private theorem box17503_9_gram643_run : box17503_9_gram627_right.bind (run row17503Orientation.signs 6 0x903191a893814381a0818031) = box17503_9_gram643_run0 :=
  box17503_9_gram643_run0_eq

private def box17503_9_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram643_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram643_left : Option (Grid 11) := box17503_9_gram643_leftRows.map Grid.ofRows
private theorem box17503_9_gram643_left_eq : splitChild? row17503Orientation.signs box17503_9_gram643_run0 0 0 1 10 (110497207829156) false = box17503_9_gram643_left := by decide +kernel

private def box17503_9_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram643_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram643_right : Option (Grid 11) := box17503_9_gram643_rightRows.map Grid.ofRows
private theorem box17503_9_gram643_right_eq : splitChild? row17503Orientation.signs box17503_9_gram643_run0 0 0 1 10 (110497207829156) true = box17503_9_gram643_right := by decide +kernel

private def box17503_9_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram643_left.bind (run row17503Orientation.signs 8 0xa38553a8a3854031748387a184a190a1a371a941))).map Grid.toRows)
private def box17503_9_gram644_run0 : Option (Grid 11) := box17503_9_gram644_run0Rows.map Grid.ofRows
private theorem box17503_9_gram644_run0_eq : (box17503_9_gram643_left.bind (run row17503Orientation.signs 8 0xa38553a8a3854031748387a184a190a1a371a941)) = box17503_9_gram644_run0 := by decide +kernel

private def box17503_9_gram644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram644_run0.bind (run row17503Orientation.signs 2 0xa38553a8))).map Grid.toRows)
private def box17503_9_gram644_run8 : Option (Grid 11) := box17503_9_gram644_run8Rows.map Grid.ofRows
private theorem box17503_9_gram644_run8_eq : (box17503_9_gram644_run0.bind (run row17503Orientation.signs 2 0xa38553a8)) = box17503_9_gram644_run8 := by decide +kernel

private theorem box17503_9_gram644_run : box17503_9_gram643_left.bind (run row17503Orientation.signs 10 0xa38553a8a3854031748387a184a190a1a371a941) = box17503_9_gram644_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa38553a8a3854031748387a184a190a1a371a941 box17503_9_gram644_run0_eq (box17503_9_gram644_run8_eq)

private def box17503_9_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram644_run8 0 0 8 10 (-160793880264100) false).map Grid.toRows)
private def box17503_9_gram644_left : Option (Grid 11) := box17503_9_gram644_leftRows.map Grid.ofRows
private theorem box17503_9_gram644_left_eq : splitChild? row17503Orientation.signs box17503_9_gram644_run8 0 0 8 10 (-160793880264100) false = box17503_9_gram644_left := by decide +kernel

private def box17503_9_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram644_run8 0 0 8 10 (-160793880264100) true).map Grid.toRows)
private def box17503_9_gram644_right : Option (Grid 11) := box17503_9_gram644_rightRows.map Grid.ofRows
private theorem box17503_9_gram644_right_eq : splitChild? row17503Orientation.signs box17503_9_gram644_run8 0 0 8 10 (-160793880264100) true = box17503_9_gram644_right := by decide +kernel

private def box17503_9_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram644_left.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571612061a9519895a350436052a671657161a953a8a385504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a192a19781938143819081a371a94195a875a853a891a851a8a385718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram645_run0 : Option (Grid 11) := box17503_9_gram645_run0Rows.map Grid.ofRows
private theorem box17503_9_gram645_run0_eq : (box17503_9_gram644_left.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571612061a9519895a350436052a671657161a953a8a385504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a192a19781938143819081a371a94195a875a853a891a851a8a385718387a184a140a1a381a081)) = box17503_9_gram645_run0 := by decide +kernel

private def box17503_9_gram645_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram645_run0.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571612061a9519895a350436052a671657161a953a8a385504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a192a19781938143819081a371a94195a875a853a891a8))).map Grid.toRows)
private def box17503_9_gram645_run8 : Option (Grid 11) := box17503_9_gram645_run8Rows.map Grid.ofRows
private theorem box17503_9_gram645_run8_eq : (box17503_9_gram645_run0.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571612061a9519895a350436052a671657161a953a8a385504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a192a19781938143819081a371a94195a875a853a891a8)) = box17503_9_gram645_run8 := by decide +kernel

private def box17503_9_gram645_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram645_run8.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571612061a9519895a350436052a671657161a953a8a385504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a192a197819381))).map Grid.toRows)
private def box17503_9_gram645_run16 : Option (Grid 11) := box17503_9_gram645_run16Rows.map Grid.ofRows
private theorem box17503_9_gram645_run16_eq : (box17503_9_gram645_run8.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571612061a9519895a350436052a671657161a953a8a385504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a192a197819381)) = box17503_9_gram645_run16 := by decide +kernel

private def box17503_9_gram645_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram645_run16.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571612061a9519895a350436052a671657161a953a8a385504375a154a1a67153a85198a385619495a3a041403161a953a8))).map Grid.toRows)
private def box17503_9_gram645_run24 : Option (Grid 11) := box17503_9_gram645_run24Rows.map Grid.ofRows
private theorem box17503_9_gram645_run24_eq : (box17503_9_gram645_run16.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571612061a9519895a350436052a671657161a953a8a385504375a154a1a67153a85198a385619495a3a041403161a953a8)) = box17503_9_gram645_run24 := by decide +kernel

private def box17503_9_gram645_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram645_run24.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571612061a9519895a350436052a671657161a953a8a385504375a154a1a67153a8))).map Grid.toRows)
private def box17503_9_gram645_run32 : Option (Grid 11) := box17503_9_gram645_run32Rows.map Grid.ofRows
private theorem box17503_9_gram645_run32_eq : (box17503_9_gram645_run24.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571612061a9519895a350436052a671657161a953a8a385504375a154a1a67153a8)) = box17503_9_gram645_run32 := by decide +kernel

private def box17503_9_gram645_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram645_run32.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571612061a9519895a350436052a6716571))).map Grid.toRows)
private def box17503_9_gram645_run40 : Option (Grid 11) := box17503_9_gram645_run40Rows.map Grid.ofRows
private theorem box17503_9_gram645_run40_eq : (box17503_9_gram645_run32.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571612061a9519895a350436052a6716571)) = box17503_9_gram645_run40 := by decide +kernel

private def box17503_9_gram645_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram645_run40.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571))).map Grid.toRows)
private def box17503_9_gram645_run48 : Option (Grid 11) := box17503_9_gram645_run48Rows.map Grid.ofRows
private theorem box17503_9_gram645_run48_eq : (box17503_9_gram645_run40.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571)) = box17503_9_gram645_run48 := by decide +kernel

private def box17503_9_gram645_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram645_run48.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a67165716120))).map Grid.toRows)
private def box17503_9_gram645_run56 : Option (Grid 11) := box17503_9_gram645_run56Rows.map Grid.ofRows
private theorem box17503_9_gram645_run56_eq : (box17503_9_gram645_run48.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a67165716120)) = box17503_9_gram645_run56 := by decide +kernel

private def box17503_9_gram645_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram645_run56.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a9))).map Grid.toRows)
private def box17503_9_gram645_run64 : Option (Grid 11) := box17503_9_gram645_run64Rows.map Grid.ofRows
private theorem box17503_9_gram645_run64_eq : (box17503_9_gram645_run56.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a9)) = box17503_9_gram645_run64 := by decide +kernel

private def box17503_9_gram645_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram645_run64.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062))).map Grid.toRows)
private def box17503_9_gram645_run72 : Option (Grid 11) := box17503_9_gram645_run72Rows.map Grid.ofRows
private theorem box17503_9_gram645_run72_eq : (box17503_9_gram645_run64.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062)) = box17503_9_gram645_run72 := by decide +kernel

private def box17503_9_gram645_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram645_run72.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310))).map Grid.toRows)
private def box17503_9_gram645_run80 : Option (Grid 11) := box17503_9_gram645_run80Rows.map Grid.ofRows
private theorem box17503_9_gram645_run80_eq : (box17503_9_gram645_run72.bind (run row17503Orientation.signs 8 0x7651652121a0618051608630613065206310)) = box17503_9_gram645_run80 := by decide +kernel

private def box17503_9_gram645_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram645_run80.bind (run row17503Orientation.signs 1 0x7651))).map Grid.toRows)
private def box17503_9_gram645_run88 : Option (Grid 11) := box17503_9_gram645_run88Rows.map Grid.ofRows
private theorem box17503_9_gram645_run88_eq : (box17503_9_gram645_run80.bind (run row17503Orientation.signs 1 0x7651)) = box17503_9_gram645_run88 := by decide +kernel

private theorem box17503_9_gram645_run : box17503_9_gram644_left.bind (run row17503Orientation.signs 89 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571612061a9519895a350436052a671657161a953a8a385504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a192a19781938143819081a371a94195a875a853a891a851a8a385718387a184a140a1a381a081) = box17503_9_gram645_run88 :=
  run_from_eq row17503Orientation.signs 8 81 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571612061a9519895a350436052a671657161a953a8a385504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a192a19781938143819081a371a94195a875a853a891a851a8a385718387a184a140a1a381a081 box17503_9_gram645_run0_eq (run_from_eq row17503Orientation.signs 8 73 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571612061a9519895a350436052a671657161a953a8a385504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a192a19781938143819081a371a94195a875a853a891a8 box17503_9_gram645_run8_eq (run_from_eq row17503Orientation.signs 8 65 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571612061a9519895a350436052a671657161a953a8a385504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a192a197819381 box17503_9_gram645_run16_eq (run_from_eq row17503Orientation.signs 8 57 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571612061a9519895a350436052a671657161a953a8a385504375a154a1a67153a85198a385619495a3a041403161a953a8 box17503_9_gram645_run24_eq (run_from_eq row17503Orientation.signs 8 49 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571612061a9519895a350436052a671657161a953a8a385504375a154a1a67153a8 box17503_9_gram645_run32_eq (run_from_eq row17503Orientation.signs 8 41 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571612061a9519895a350436052a6716571 box17503_9_gram645_run40_eq (run_from_eq row17503Orientation.signs 8 33 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571 box17503_9_gram645_run48_eq (run_from_eq row17503Orientation.signs 8 25 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a67165716120 box17503_9_gram645_run56_eq (run_from_eq row17503Orientation.signs 8 17 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a9 box17503_9_gram645_run64_eq (run_from_eq row17503Orientation.signs 8 9 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062 box17503_9_gram645_run72_eq (run_from_eq row17503Orientation.signs 8 1 0x7651652121a0618051608630613065206310 box17503_9_gram645_run80_eq (box17503_9_gram645_run88_eq)))))))))))

def box17503_9_gram645 : Tree 11 := .close 89 0x7651652121a0618051608630613065206310a21061a960a950a890a6a09690765062605270a160a1a6716571612061a960a950a8a0969062605260a1a6716571612061a95043605275a154a160a1a6716571612061a9519895a350436052a671657161a953a8a385504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a192a19781938143819081a371a94195a875a853a891a851a8a385718387a184a140a1a381a081
private theorem box17503_9_gram645_checked : box17503_9_gram645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram644_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram645_run (by decide +kernel)

private def box17503_9_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram644_right.bind (run row17503Orientation.signs 5 0x504354a153a851a882a5))).map Grid.toRows)
private def box17503_9_gram646_run0 : Option (Grid 11) := box17503_9_gram646_run0Rows.map Grid.ofRows
private theorem box17503_9_gram646_run0_eq : (box17503_9_gram644_right.bind (run row17503Orientation.signs 5 0x504354a153a851a882a5)) = box17503_9_gram646_run0 := by decide +kernel

private theorem box17503_9_gram646_run : box17503_9_gram644_right.bind (run row17503Orientation.signs 5 0x504354a153a851a882a5) = box17503_9_gram646_run0 :=
  box17503_9_gram646_run0_eq

private def box17503_9_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram646_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram646_left : Option (Grid 11) := box17503_9_gram646_leftRows.map Grid.ofRows
private theorem box17503_9_gram646_left_eq : splitChild? row17503Orientation.signs box17503_9_gram646_run0 0 0 1 8 (137542440410966) false = box17503_9_gram646_left := by decide +kernel

private def box17503_9_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram646_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram646_right : Option (Grid 11) := box17503_9_gram646_rightRows.map Grid.ofRows
private theorem box17503_9_gram646_right_eq : splitChild? row17503Orientation.signs box17503_9_gram646_run0 0 0 1 8 (137542440410966) true = box17503_9_gram646_right := by decide +kernel

private def box17503_9_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram646_left.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285875375a192a172a1a25182a0a9802180215051a850a8518397a1a081a03153a8718387a1a38190818031))).map Grid.toRows)
private def box17503_9_gram647_run0 : Option (Grid 11) := box17503_9_gram647_run0Rows.map Grid.ofRows
private theorem box17503_9_gram647_run0_eq : (box17503_9_gram646_left.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285875375a192a172a1a25182a0a9802180215051a850a8518397a1a081a03153a8718387a1a38190818031)) = box17503_9_gram647_run0 := by decide +kernel

private def box17503_9_gram647_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram647_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285875375a192a172a1a25182a0a9802180215051a850a8518397a1))).map Grid.toRows)
private def box17503_9_gram647_run8 : Option (Grid 11) := box17503_9_gram647_run8Rows.map Grid.ofRows
private theorem box17503_9_gram647_run8_eq : (box17503_9_gram647_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285875375a192a172a1a25182a0a9802180215051a850a8518397a1)) = box17503_9_gram647_run8 := by decide +kernel

private def box17503_9_gram647_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram647_run8.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285875375a192a172a1a251))).map Grid.toRows)
private def box17503_9_gram647_run16 : Option (Grid 11) := box17503_9_gram647_run16Rows.map Grid.ofRows
private theorem box17503_9_gram647_run16_eq : (box17503_9_gram647_run8.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285875375a192a172a1a251)) = box17503_9_gram647_run16 := by decide +kernel

private def box17503_9_gram647_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram647_run16.bind (run row17503Orientation.signs 4 0x219882a721a77296))).map Grid.toRows)
private def box17503_9_gram647_run24 : Option (Grid 11) := box17503_9_gram647_run24Rows.map Grid.ofRows
private theorem box17503_9_gram647_run24_eq : (box17503_9_gram647_run16.bind (run row17503Orientation.signs 4 0x219882a721a77296)) = box17503_9_gram647_run24 := by decide +kernel

private theorem box17503_9_gram647_run : box17503_9_gram646_left.bind (run row17503Orientation.signs 28 0x219882a721a77296927682a5a285875375a192a172a1a25182a0a9802180215051a850a8518397a1a081a03153a8718387a1a38190818031) = box17503_9_gram647_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x219882a721a77296927682a5a285875375a192a172a1a25182a0a9802180215051a850a8518397a1a081a03153a8718387a1a38190818031 box17503_9_gram647_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x219882a721a77296927682a5a285875375a192a172a1a25182a0a9802180215051a850a8518397a1 box17503_9_gram647_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x219882a721a77296927682a5a285875375a192a172a1a251 box17503_9_gram647_run16_eq (box17503_9_gram647_run24_eq)))

def box17503_9_gram647 : Tree 11 := .close 28 0x219882a721a77296927682a5a285875375a192a172a1a25182a0a9802180215051a850a8518397a1a081a03153a8718387a1a38190818031
private theorem box17503_9_gram647_checked : box17503_9_gram647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram646_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram647_run (by decide +kernel)

private def box17503_9_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram646_right.bind (run row17503Orientation.signs 8 0x806460526571869064809076619460528671657164806120605275a18671657150a851986194954375a154a1a041403161a9519864a7954397a174a154a1978193814381a941703153a891a851a8718387a184a1a381a08190818031))).map Grid.toRows)
private def box17503_9_gram648_run0 : Option (Grid 11) := box17503_9_gram648_run0Rows.map Grid.ofRows
private theorem box17503_9_gram648_run0_eq : (box17503_9_gram646_right.bind (run row17503Orientation.signs 8 0x806460526571869064809076619460528671657164806120605275a18671657150a851986194954375a154a1a041403161a9519864a7954397a174a154a1978193814381a941703153a891a851a8718387a184a1a381a08190818031)) = box17503_9_gram648_run0 := by decide +kernel

private def box17503_9_gram648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram648_run0.bind (run row17503Orientation.signs 8 0x806460526571869064809076619460528671657164806120605275a18671657150a851986194954375a154a1a041403161a9519864a7954397a174a154a1978193814381a941703153a891a8))).map Grid.toRows)
private def box17503_9_gram648_run8 : Option (Grid 11) := box17503_9_gram648_run8Rows.map Grid.ofRows
private theorem box17503_9_gram648_run8_eq : (box17503_9_gram648_run0.bind (run row17503Orientation.signs 8 0x806460526571869064809076619460528671657164806120605275a18671657150a851986194954375a154a1a041403161a9519864a7954397a174a154a1978193814381a941703153a891a8)) = box17503_9_gram648_run8 := by decide +kernel

private def box17503_9_gram648_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram648_run8.bind (run row17503Orientation.signs 8 0x806460526571869064809076619460528671657164806120605275a18671657150a851986194954375a154a1a041403161a9519864a7954397a174a1))).map Grid.toRows)
private def box17503_9_gram648_run16 : Option (Grid 11) := box17503_9_gram648_run16Rows.map Grid.ofRows
private theorem box17503_9_gram648_run16_eq : (box17503_9_gram648_run8.bind (run row17503Orientation.signs 8 0x806460526571869064809076619460528671657164806120605275a18671657150a851986194954375a154a1a041403161a9519864a7954397a174a1)) = box17503_9_gram648_run16 := by decide +kernel

private def box17503_9_gram648_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram648_run16.bind (run row17503Orientation.signs 8 0x806460526571869064809076619460528671657164806120605275a18671657150a851986194954375a154a1))).map Grid.toRows)
private def box17503_9_gram648_run24 : Option (Grid 11) := box17503_9_gram648_run24Rows.map Grid.ofRows
private theorem box17503_9_gram648_run24_eq : (box17503_9_gram648_run16.bind (run row17503Orientation.signs 8 0x806460526571869064809076619460528671657164806120605275a18671657150a851986194954375a154a1)) = box17503_9_gram648_run24 := by decide +kernel

private def box17503_9_gram648_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram648_run24.bind (run row17503Orientation.signs 8 0x806460526571869064809076619460528671657164806120605275a1))).map Grid.toRows)
private def box17503_9_gram648_run32 : Option (Grid 11) := box17503_9_gram648_run32Rows.map Grid.ofRows
private theorem box17503_9_gram648_run32_eq : (box17503_9_gram648_run24.bind (run row17503Orientation.signs 8 0x806460526571869064809076619460528671657164806120605275a1)) = box17503_9_gram648_run32 := by decide +kernel

private def box17503_9_gram648_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram648_run32.bind (run row17503Orientation.signs 6 0x806460526571869064809076))).map Grid.toRows)
private def box17503_9_gram648_run40 : Option (Grid 11) := box17503_9_gram648_run40Rows.map Grid.ofRows
private theorem box17503_9_gram648_run40_eq : (box17503_9_gram648_run32.bind (run row17503Orientation.signs 6 0x806460526571869064809076)) = box17503_9_gram648_run40 := by decide +kernel

private theorem box17503_9_gram648_run : box17503_9_gram646_right.bind (run row17503Orientation.signs 46 0x806460526571869064809076619460528671657164806120605275a18671657150a851986194954375a154a1a041403161a9519864a7954397a174a154a1978193814381a941703153a891a851a8718387a184a1a381a08190818031) = box17503_9_gram648_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x806460526571869064809076619460528671657164806120605275a18671657150a851986194954375a154a1a041403161a9519864a7954397a174a154a1978193814381a941703153a891a851a8718387a184a1a381a08190818031 box17503_9_gram648_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x806460526571869064809076619460528671657164806120605275a18671657150a851986194954375a154a1a041403161a9519864a7954397a174a154a1978193814381a941703153a891a8 box17503_9_gram648_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x806460526571869064809076619460528671657164806120605275a18671657150a851986194954375a154a1a041403161a9519864a7954397a174a1 box17503_9_gram648_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x806460526571869064809076619460528671657164806120605275a18671657150a851986194954375a154a1 box17503_9_gram648_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x806460526571869064809076619460528671657164806120605275a1 box17503_9_gram648_run32_eq (box17503_9_gram648_run40_eq)))))

def box17503_9_gram648 : Tree 11 := .close 46 0x806460526571869064809076619460528671657164806120605275a18671657150a851986194954375a154a1a041403161a9519864a7954397a174a154a1978193814381a941703153a891a851a8718387a184a1a381a08190818031
private theorem box17503_9_gram648_checked : box17503_9_gram648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram646_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram648_run (by decide +kernel)

def box17503_9_gram646 : Tree 11 := .split 5 0x504354a153a851a882a5 1 8 (137542440410966) box17503_9_gram647 box17503_9_gram648
private theorem box17503_9_gram646_checked : box17503_9_gram646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram644_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram646_run box17503_9_gram646_left_eq box17503_9_gram646_right_eq box17503_9_gram647_checked box17503_9_gram648_checked

def box17503_9_gram644 : Tree 11 := .split 10 0xa38553a8a3854031748387a184a190a1a371a941 8 10 (-160793880264100) box17503_9_gram645 box17503_9_gram646
private theorem box17503_9_gram644_checked : box17503_9_gram644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram643_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram644_run box17503_9_gram644_left_eq box17503_9_gram644_right_eq box17503_9_gram645_checked box17503_9_gram646_checked

private def box17503_9_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram643_right.bind (run row17503Orientation.signs 8 0x53a8a385619464a797a174a193819081a371a941903175a891a891a47483718387a184a1))).map Grid.toRows)
private def box17503_9_gram649_run0 : Option (Grid 11) := box17503_9_gram649_run0Rows.map Grid.ofRows
private theorem box17503_9_gram649_run0_eq : (box17503_9_gram643_right.bind (run row17503Orientation.signs 8 0x53a8a385619464a797a174a193819081a371a941903175a891a891a47483718387a184a1)) = box17503_9_gram649_run0 := by decide +kernel

private def box17503_9_gram649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram649_run0.bind (run row17503Orientation.signs 8 0x53a8a385619464a797a174a193819081a371a941))).map Grid.toRows)
private def box17503_9_gram649_run8 : Option (Grid 11) := box17503_9_gram649_run8Rows.map Grid.ofRows
private theorem box17503_9_gram649_run8_eq : (box17503_9_gram649_run0.bind (run row17503Orientation.signs 8 0x53a8a385619464a797a174a193819081a371a941)) = box17503_9_gram649_run8 := by decide +kernel

private def box17503_9_gram649_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram649_run8.bind (run row17503Orientation.signs 2 0x53a8a385))).map Grid.toRows)
private def box17503_9_gram649_run16 : Option (Grid 11) := box17503_9_gram649_run16Rows.map Grid.ofRows
private theorem box17503_9_gram649_run16_eq : (box17503_9_gram649_run8.bind (run row17503Orientation.signs 2 0x53a8a385)) = box17503_9_gram649_run16 := by decide +kernel

private theorem box17503_9_gram649_run : box17503_9_gram643_right.bind (run row17503Orientation.signs 18 0x53a8a385619464a797a174a193819081a371a941903175a891a891a47483718387a184a1) = box17503_9_gram649_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x53a8a385619464a797a174a193819081a371a941903175a891a891a47483718387a184a1 box17503_9_gram649_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x53a8a385619464a797a174a193819081a371a941 box17503_9_gram649_run8_eq (box17503_9_gram649_run16_eq))

private def box17503_9_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram649_run16 0 0 8 10 (-160793880264100) false).map Grid.toRows)
private def box17503_9_gram649_left : Option (Grid 11) := box17503_9_gram649_leftRows.map Grid.ofRows
private theorem box17503_9_gram649_left_eq : splitChild? row17503Orientation.signs box17503_9_gram649_run16 0 0 8 10 (-160793880264100) false = box17503_9_gram649_left := by decide +kernel

private def box17503_9_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram649_run16 0 0 8 10 (-160793880264100) true).map Grid.toRows)
private def box17503_9_gram649_right : Option (Grid 11) := box17503_9_gram649_rightRows.map Grid.ofRows
private theorem box17503_9_gram649_right_eq : splitChild? row17503Orientation.signs box17503_9_gram649_run16 0 0 8 10 (-160793880264100) true = box17503_9_gram649_right := by decide +kernel

private def box17503_9_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram649_left.bind (run row17503Orientation.signs 8 0x9085508490625062605254a192a160a1a6716571a271726161a995a85198a0987296508495a375a154a192a140a1a671a94121a061a995a891a851a85198a098a697978595a3718387a184a1a981a081))).map Grid.toRows)
private def box17503_9_gram650_run0 : Option (Grid 11) := box17503_9_gram650_run0Rows.map Grid.ofRows
private theorem box17503_9_gram650_run0_eq : (box17503_9_gram649_left.bind (run row17503Orientation.signs 8 0x9085508490625062605254a192a160a1a6716571a271726161a995a85198a0987296508495a375a154a192a140a1a671a94121a061a995a891a851a85198a098a697978595a3718387a184a1a981a081)) = box17503_9_gram650_run0 := by decide +kernel

private def box17503_9_gram650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram650_run0.bind (run row17503Orientation.signs 8 0x9085508490625062605254a192a160a1a6716571a271726161a995a85198a0987296508495a375a154a192a140a1a671a94121a061a995a891a851a85198a098))).map Grid.toRows)
private def box17503_9_gram650_run8 : Option (Grid 11) := box17503_9_gram650_run8Rows.map Grid.ofRows
private theorem box17503_9_gram650_run8_eq : (box17503_9_gram650_run0.bind (run row17503Orientation.signs 8 0x9085508490625062605254a192a160a1a6716571a271726161a995a85198a0987296508495a375a154a192a140a1a671a94121a061a995a891a851a85198a098)) = box17503_9_gram650_run8 := by decide +kernel

private def box17503_9_gram650_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram650_run8.bind (run row17503Orientation.signs 8 0x9085508490625062605254a192a160a1a6716571a271726161a995a85198a0987296508495a375a154a192a140a1a671))).map Grid.toRows)
private def box17503_9_gram650_run16 : Option (Grid 11) := box17503_9_gram650_run16Rows.map Grid.ofRows
private theorem box17503_9_gram650_run16_eq : (box17503_9_gram650_run8.bind (run row17503Orientation.signs 8 0x9085508490625062605254a192a160a1a6716571a271726161a995a85198a0987296508495a375a154a192a140a1a671)) = box17503_9_gram650_run16 := by decide +kernel

private def box17503_9_gram650_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram650_run16.bind (run row17503Orientation.signs 8 0x9085508490625062605254a192a160a1a6716571a271726161a995a85198a098))).map Grid.toRows)
private def box17503_9_gram650_run24 : Option (Grid 11) := box17503_9_gram650_run24Rows.map Grid.ofRows
private theorem box17503_9_gram650_run24_eq : (box17503_9_gram650_run16.bind (run row17503Orientation.signs 8 0x9085508490625062605254a192a160a1a6716571a271726161a995a85198a098)) = box17503_9_gram650_run24 := by decide +kernel

private def box17503_9_gram650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram650_run24.bind (run row17503Orientation.signs 8 0x9085508490625062605254a192a160a1))).map Grid.toRows)
private def box17503_9_gram650_run32 : Option (Grid 11) := box17503_9_gram650_run32Rows.map Grid.ofRows
private theorem box17503_9_gram650_run32_eq : (box17503_9_gram650_run24.bind (run row17503Orientation.signs 8 0x9085508490625062605254a192a160a1)) = box17503_9_gram650_run32 := by decide +kernel

private theorem box17503_9_gram650_run : box17503_9_gram649_left.bind (run row17503Orientation.signs 40 0x9085508490625062605254a192a160a1a6716571a271726161a995a85198a0987296508495a375a154a192a140a1a671a94121a061a995a891a851a85198a098a697978595a3718387a184a1a981a081) = box17503_9_gram650_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x9085508490625062605254a192a160a1a6716571a271726161a995a85198a0987296508495a375a154a192a140a1a671a94121a061a995a891a851a85198a098a697978595a3718387a184a1a981a081 box17503_9_gram650_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x9085508490625062605254a192a160a1a6716571a271726161a995a85198a0987296508495a375a154a192a140a1a671a94121a061a995a891a851a85198a098 box17503_9_gram650_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x9085508490625062605254a192a160a1a6716571a271726161a995a85198a0987296508495a375a154a192a140a1a671 box17503_9_gram650_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x9085508490625062605254a192a160a1a6716571a271726161a995a85198a098 box17503_9_gram650_run24_eq (box17503_9_gram650_run32_eq))))

def box17503_9_gram650 : Tree 11 := .close 40 0x9085508490625062605254a192a160a1a6716571a271726161a995a85198a0987296508495a375a154a192a140a1a671a94121a061a995a891a851a85198a098a697978595a3718387a184a1a981a081
private theorem box17503_9_gram650_checked : box17503_9_gram650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram649_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram650_run (by decide +kernel)

private def box17503_9_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram649_right.bind (run row17503Orientation.signs 6 0x75a154a153a8519895a351a8))).map Grid.toRows)
private def box17503_9_gram651_run0 : Option (Grid 11) := box17503_9_gram651_run0Rows.map Grid.ofRows
private theorem box17503_9_gram651_run0_eq : (box17503_9_gram649_right.bind (run row17503Orientation.signs 6 0x75a154a153a8519895a351a8)) = box17503_9_gram651_run0 := by decide +kernel

private theorem box17503_9_gram651_run : box17503_9_gram649_right.bind (run row17503Orientation.signs 6 0x75a154a153a8519895a351a8) = box17503_9_gram651_run0 :=
  box17503_9_gram651_run0_eq

private def box17503_9_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram651_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram651_left : Option (Grid 11) := box17503_9_gram651_leftRows.map Grid.ofRows
private theorem box17503_9_gram651_left_eq : splitChild? row17503Orientation.signs box17503_9_gram651_run0 0 0 1 8 (137542440410966) false = box17503_9_gram651_left := by decide +kernel

private def box17503_9_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram651_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram651_right : Option (Grid 11) := box17503_9_gram651_rightRows.map Grid.ofRows
private theorem box17503_9_gram651_right_eq : splitChild? row17503Orientation.signs box17503_9_gram651_run0 0 0 1 8 (137542440410966) true = box17503_9_gram651_right := by decide +kernel

private def box17503_9_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram651_left.bind (run row17503Orientation.signs 8 0x8064605265718690612090765084605275a154a16571612051989543605275a154a1703151a850a85198a0989543504384a1978193814381a0819081408186718031))).map Grid.toRows)
private def box17503_9_gram652_run0 : Option (Grid 11) := box17503_9_gram652_run0Rows.map Grid.ofRows
private theorem box17503_9_gram652_run0_eq : (box17503_9_gram651_left.bind (run row17503Orientation.signs 8 0x8064605265718690612090765084605275a154a16571612051989543605275a154a1703151a850a85198a0989543504384a1978193814381a0819081408186718031)) = box17503_9_gram652_run0 := by decide +kernel

private def box17503_9_gram652_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram652_run0.bind (run row17503Orientation.signs 8 0x8064605265718690612090765084605275a154a16571612051989543605275a154a1703151a850a85198a0989543504384a1))).map Grid.toRows)
private def box17503_9_gram652_run8 : Option (Grid 11) := box17503_9_gram652_run8Rows.map Grid.ofRows
private theorem box17503_9_gram652_run8_eq : (box17503_9_gram652_run0.bind (run row17503Orientation.signs 8 0x8064605265718690612090765084605275a154a16571612051989543605275a154a1703151a850a85198a0989543504384a1)) = box17503_9_gram652_run8 := by decide +kernel

private def box17503_9_gram652_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram652_run8.bind (run row17503Orientation.signs 8 0x8064605265718690612090765084605275a154a16571612051989543605275a154a1))).map Grid.toRows)
private def box17503_9_gram652_run16 : Option (Grid 11) := box17503_9_gram652_run16Rows.map Grid.ofRows
private theorem box17503_9_gram652_run16_eq : (box17503_9_gram652_run8.bind (run row17503Orientation.signs 8 0x8064605265718690612090765084605275a154a16571612051989543605275a154a1)) = box17503_9_gram652_run16 := by decide +kernel

private def box17503_9_gram652_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram652_run16.bind (run row17503Orientation.signs 8 0x8064605265718690612090765084605275a1))).map Grid.toRows)
private def box17503_9_gram652_run24 : Option (Grid 11) := box17503_9_gram652_run24Rows.map Grid.ofRows
private theorem box17503_9_gram652_run24_eq : (box17503_9_gram652_run16.bind (run row17503Orientation.signs 8 0x8064605265718690612090765084605275a1)) = box17503_9_gram652_run24 := by decide +kernel

private def box17503_9_gram652_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram652_run24.bind (run row17503Orientation.signs 1 0x8064))).map Grid.toRows)
private def box17503_9_gram652_run32 : Option (Grid 11) := box17503_9_gram652_run32Rows.map Grid.ofRows
private theorem box17503_9_gram652_run32_eq : (box17503_9_gram652_run24.bind (run row17503Orientation.signs 1 0x8064)) = box17503_9_gram652_run32 := by decide +kernel

private theorem box17503_9_gram652_run : box17503_9_gram651_left.bind (run row17503Orientation.signs 33 0x8064605265718690612090765084605275a154a16571612051989543605275a154a1703151a850a85198a0989543504384a1978193814381a0819081408186718031) = box17503_9_gram652_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8064605265718690612090765084605275a154a16571612051989543605275a154a1703151a850a85198a0989543504384a1978193814381a0819081408186718031 box17503_9_gram652_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8064605265718690612090765084605275a154a16571612051989543605275a154a1703151a850a85198a0989543504384a1 box17503_9_gram652_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8064605265718690612090765084605275a154a16571612051989543605275a154a1 box17503_9_gram652_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x8064605265718690612090765084605275a1 box17503_9_gram652_run24_eq (box17503_9_gram652_run32_eq))))

def box17503_9_gram652 : Tree 11 := .close 33 0x8064605265718690612090765084605275a154a16571612051989543605275a154a1703151a850a85198a0989543504384a1978193814381a0819081408186718031
private theorem box17503_9_gram652_checked : box17503_9_gram652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram651_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram652_run (by decide +kernel)

private def box17503_9_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram651_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a091a851a85198a09895a37183a3819381a08190818031))).map Grid.toRows)
private def box17503_9_gram653_run0 : Option (Grid 11) := box17503_9_gram653_run0Rows.map Grid.ofRows
private theorem box17503_9_gram653_run0_eq : (box17503_9_gram651_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a091a851a85198a09895a37183a3819381a08190818031)) = box17503_9_gram653_run0 := by decide +kernel

private def box17503_9_gram653_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram653_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a091a851a85198))).map Grid.toRows)
private def box17503_9_gram653_run8 : Option (Grid 11) := box17503_9_gram653_run8Rows.map Grid.ofRows
private theorem box17503_9_gram653_run8_eq : (box17503_9_gram653_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a091a851a85198)) = box17503_9_gram653_run8 := by decide +kernel

private def box17503_9_gram653_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram653_run8.bind (run row17503Orientation.signs 5 0x321032a921a9927697a1))).map Grid.toRows)
private def box17503_9_gram653_run16 : Option (Grid 11) := box17503_9_gram653_run16Rows.map Grid.ofRows
private theorem box17503_9_gram653_run16_eq : (box17503_9_gram653_run8.bind (run row17503Orientation.signs 5 0x321032a921a9927697a1)) = box17503_9_gram653_run16 := by decide +kernel

private theorem box17503_9_gram653_run : box17503_9_gram651_right.bind (run row17503Orientation.signs 21 0x321032a921a9927697a19381a2517251a94121a091a851a85198a09895a37183a3819381a08190818031) = box17503_9_gram653_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321032a921a9927697a19381a2517251a94121a091a851a85198a09895a37183a3819381a08190818031 box17503_9_gram653_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921a9927697a19381a2517251a94121a091a851a85198 box17503_9_gram653_run8_eq (box17503_9_gram653_run16_eq))

def box17503_9_gram653 : Tree 11 := .close 21 0x321032a921a9927697a19381a2517251a94121a091a851a85198a09895a37183a3819381a08190818031
private theorem box17503_9_gram653_checked : box17503_9_gram653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram651_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram653_run (by decide +kernel)

def box17503_9_gram651 : Tree 11 := .split 6 0x75a154a153a8519895a351a8 1 8 (137542440410966) box17503_9_gram652 box17503_9_gram653
private theorem box17503_9_gram651_checked : box17503_9_gram651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram649_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram651_run box17503_9_gram651_left_eq box17503_9_gram651_right_eq box17503_9_gram652_checked box17503_9_gram653_checked

def box17503_9_gram649 : Tree 11 := .split 18 0x53a8a385619464a797a174a193819081a371a941903175a891a891a47483718387a184a1 8 10 (-160793880264100) box17503_9_gram650 box17503_9_gram651
private theorem box17503_9_gram649_checked : box17503_9_gram649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram643_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram649_run box17503_9_gram649_left_eq box17503_9_gram649_right_eq box17503_9_gram650_checked box17503_9_gram651_checked

def box17503_9_gram643 : Tree 11 := .split 6 0x903191a893814381a0818031 1 10 (110497207829156) box17503_9_gram644 box17503_9_gram649
private theorem box17503_9_gram643_checked : box17503_9_gram643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram627_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram643_run box17503_9_gram643_left_eq box17503_9_gram643_right_eq box17503_9_gram644_checked box17503_9_gram649_checked

def box17503_9_gram627 : Tree 11 := .split 0 0x0 1 8 (125347651575098) box17503_9_gram628 box17503_9_gram643
private theorem box17503_9_gram627_checked : box17503_9_gram627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram621_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram627_run box17503_9_gram627_left_eq box17503_9_gram627_right_eq box17503_9_gram628_checked box17503_9_gram643_checked

def box17503_9_gram621 : Tree 11 := .split 1 0x84a1 8 10 (-173368048372835) box17503_9_gram622 box17503_9_gram627
theorem box17503_9_gram621_checked : box17503_9_gram621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram620_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram621_run box17503_9_gram621_left_eq box17503_9_gram621_right_eq box17503_9_gram622_checked box17503_9_gram627_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

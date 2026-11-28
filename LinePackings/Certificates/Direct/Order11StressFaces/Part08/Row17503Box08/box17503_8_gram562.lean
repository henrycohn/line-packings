module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram561_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_8_gram562_run0 : Option (Grid 11) := box17503_8_gram562_run0Rows.map Grid.ofRows
private theorem box17503_8_gram562_run0_eq : (box17503_8_gram561_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_8_gram562_run0 := by decide +kernel

private theorem box17503_8_gram562_run : box17503_8_gram561_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_8_gram562_run0 :=
  box17503_8_gram562_run0_eq

private def box17503_8_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram562_run0 0 0 1 10 (122349429750258) false).map Grid.toRows)
private def box17503_8_gram562_left : Option (Grid 11) := box17503_8_gram562_leftRows.map Grid.ofRows
private theorem box17503_8_gram562_left_eq : splitChild? row17503Orientation.signs box17503_8_gram562_run0 0 0 1 10 (122349429750258) false = box17503_8_gram562_left := by decide +kernel

private def box17503_8_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram562_run0 0 0 1 10 (122349429750258) true).map Grid.toRows)
private def box17503_8_gram562_right : Option (Grid 11) := box17503_8_gram562_rightRows.map Grid.ofRows
private theorem box17503_8_gram562_right_eq : splitChild? row17503Orientation.signs box17503_8_gram562_run0 0 0 1 10 (122349429750258) true = box17503_8_gram562_right := by decide +kernel

private def box17503_8_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram562_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_8_gram563_run0 : Option (Grid 11) := box17503_8_gram563_run0Rows.map Grid.ofRows
private theorem box17503_8_gram563_run0_eq : (box17503_8_gram562_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_8_gram563_run0 := by decide +kernel

private theorem box17503_8_gram563_run : box17503_8_gram562_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_8_gram563_run0 :=
  box17503_8_gram563_run0_eq

private def box17503_8_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram563_run0 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram563_left : Option (Grid 11) := box17503_8_gram563_leftRows.map Grid.ofRows
private theorem box17503_8_gram563_left_eq : splitChild? row17503Orientation.signs box17503_8_gram563_run0 0 0 8 10 (-172840822932960) false = box17503_8_gram563_left := by decide +kernel

private def box17503_8_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram563_run0 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram563_right : Option (Grid 11) := box17503_8_gram563_rightRows.map Grid.ofRows
private theorem box17503_8_gram563_right_eq : splitChild? row17503Orientation.signs box17503_8_gram563_run0 0 0 8 10 (-172840822932960) true = box17503_8_gram563_right := by decide +kernel

private def box17503_8_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram563_left.bind (run row17503Orientation.signs 8 0x90a1a031a38553a8a385a371a941903153a891a8a385718387a184a1a081))).map Grid.toRows)
private def box17503_8_gram564_run0 : Option (Grid 11) := box17503_8_gram564_run0Rows.map Grid.ofRows
private theorem box17503_8_gram564_run0_eq : (box17503_8_gram563_left.bind (run row17503Orientation.signs 8 0x90a1a031a38553a8a385a371a941903153a891a8a385718387a184a1a081)) = box17503_8_gram564_run0 := by decide +kernel

private def box17503_8_gram564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram564_run0.bind (run row17503Orientation.signs 7 0x90a1a031a38553a8a385a371a941))).map Grid.toRows)
private def box17503_8_gram564_run8 : Option (Grid 11) := box17503_8_gram564_run8Rows.map Grid.ofRows
private theorem box17503_8_gram564_run8_eq : (box17503_8_gram564_run0.bind (run row17503Orientation.signs 7 0x90a1a031a38553a8a385a371a941)) = box17503_8_gram564_run8 := by decide +kernel

private theorem box17503_8_gram564_run : box17503_8_gram563_left.bind (run row17503Orientation.signs 15 0x90a1a031a38553a8a385a371a941903153a891a8a385718387a184a1a081) = box17503_8_gram564_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90a1a031a38553a8a385a371a941903153a891a8a385718387a184a1a081 box17503_8_gram564_run0_eq (box17503_8_gram564_run8_eq)

private def box17503_8_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram564_run8 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram564_left : Option (Grid 11) := box17503_8_gram564_leftRows.map Grid.ofRows
private theorem box17503_8_gram564_left_eq : splitChild? row17503Orientation.signs box17503_8_gram564_run8 0 0 1 8 (124662301298082) false = box17503_8_gram564_left := by decide +kernel

private def box17503_8_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram564_run8 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram564_right : Option (Grid 11) := box17503_8_gram564_rightRows.map Grid.ofRows
private theorem box17503_8_gram564_right_eq : splitChild? row17503Orientation.signs box17503_8_gram564_run8 0 0 1 8 (124662301298082) true = box17503_8_gram564_right := by decide +kernel

private def box17503_8_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram564_left.bind (run row17503Orientation.signs 8 0x21766194648282316120321064a7a692869292a172a1823142802180429682a5a285428182314210321064a974a192a1a9802180748384a14381908140818031))).map Grid.toRows)
private def box17503_8_gram565_run0 : Option (Grid 11) := box17503_8_gram565_run0Rows.map Grid.ofRows
private theorem box17503_8_gram565_run0_eq : (box17503_8_gram564_left.bind (run row17503Orientation.signs 8 0x21766194648282316120321064a7a692869292a172a1823142802180429682a5a285428182314210321064a974a192a1a9802180748384a14381908140818031)) = box17503_8_gram565_run0 := by decide +kernel

private def box17503_8_gram565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram565_run0.bind (run row17503Orientation.signs 8 0x21766194648282316120321064a7a692869292a172a1823142802180429682a5a285428182314210321064a974a192a1))).map Grid.toRows)
private def box17503_8_gram565_run8 : Option (Grid 11) := box17503_8_gram565_run8Rows.map Grid.ofRows
private theorem box17503_8_gram565_run8_eq : (box17503_8_gram565_run0.bind (run row17503Orientation.signs 8 0x21766194648282316120321064a7a692869292a172a1823142802180429682a5a285428182314210321064a974a192a1)) = box17503_8_gram565_run8 := by decide +kernel

private def box17503_8_gram565_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram565_run8.bind (run row17503Orientation.signs 8 0x21766194648282316120321064a7a692869292a172a1823142802180429682a5))).map Grid.toRows)
private def box17503_8_gram565_run16 : Option (Grid 11) := box17503_8_gram565_run16Rows.map Grid.ofRows
private theorem box17503_8_gram565_run16_eq : (box17503_8_gram565_run8.bind (run row17503Orientation.signs 8 0x21766194648282316120321064a7a692869292a172a1823142802180429682a5)) = box17503_8_gram565_run16 := by decide +kernel

private def box17503_8_gram565_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram565_run16.bind (run row17503Orientation.signs 8 0x21766194648282316120321064a7a692))).map Grid.toRows)
private def box17503_8_gram565_run24 : Option (Grid 11) := box17503_8_gram565_run24Rows.map Grid.ofRows
private theorem box17503_8_gram565_run24_eq : (box17503_8_gram565_run16.bind (run row17503Orientation.signs 8 0x21766194648282316120321064a7a692)) = box17503_8_gram565_run24 := by decide +kernel

private theorem box17503_8_gram565_run : box17503_8_gram564_left.bind (run row17503Orientation.signs 32 0x21766194648282316120321064a7a692869292a172a1823142802180429682a5a285428182314210321064a974a192a1a9802180748384a14381908140818031) = box17503_8_gram565_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x21766194648282316120321064a7a692869292a172a1823142802180429682a5a285428182314210321064a974a192a1a9802180748384a14381908140818031 box17503_8_gram565_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x21766194648282316120321064a7a692869292a172a1823142802180429682a5a285428182314210321064a974a192a1 box17503_8_gram565_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x21766194648282316120321064a7a692869292a172a1823142802180429682a5 box17503_8_gram565_run16_eq (box17503_8_gram565_run24_eq)))

def box17503_8_gram565 : Tree 11 := .close 32 0x21766194648282316120321064a7a692869292a172a1823142802180429682a5a285428182314210321064a974a192a1a9802180748384a14381908140818031
private theorem box17503_8_gram565_checked : box17503_8_gram565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram564_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram565_run (by decide +kernel)

private def box17503_8_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram564_right.bind (run row17503Orientation.signs 8 0x7152726151a021a061306310a21063a961a960a990a8a09650626052a671657161a960a9504375a1a671619454a354a19031403164a961a953a8a3985198a098a69795a397a193814381a371a94175a891a851a8718387a184a190818031))).map Grid.toRows)
private def box17503_8_gram566_run0 : Option (Grid 11) := box17503_8_gram566_run0Rows.map Grid.ofRows
private theorem box17503_8_gram566_run0_eq : (box17503_8_gram564_right.bind (run row17503Orientation.signs 8 0x7152726151a021a061306310a21063a961a960a990a8a09650626052a671657161a960a9504375a1a671619454a354a19031403164a961a953a8a3985198a098a69795a397a193814381a371a94175a891a851a8718387a184a190818031)) = box17503_8_gram566_run0 := by decide +kernel

private def box17503_8_gram566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram566_run0.bind (run row17503Orientation.signs 8 0x7152726151a021a061306310a21063a961a960a990a8a09650626052a671657161a960a9504375a1a671619454a354a19031403164a961a953a8a3985198a098a69795a397a193814381a371a941))).map Grid.toRows)
private def box17503_8_gram566_run8 : Option (Grid 11) := box17503_8_gram566_run8Rows.map Grid.ofRows
private theorem box17503_8_gram566_run8_eq : (box17503_8_gram566_run0.bind (run row17503Orientation.signs 8 0x7152726151a021a061306310a21063a961a960a990a8a09650626052a671657161a960a9504375a1a671619454a354a19031403164a961a953a8a3985198a098a69795a397a193814381a371a941)) = box17503_8_gram566_run8 := by decide +kernel

private def box17503_8_gram566_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram566_run8.bind (run row17503Orientation.signs 8 0x7152726151a021a061306310a21063a961a960a990a8a09650626052a671657161a960a9504375a1a671619454a354a19031403164a961a953a8a3985198))).map Grid.toRows)
private def box17503_8_gram566_run16 : Option (Grid 11) := box17503_8_gram566_run16Rows.map Grid.ofRows
private theorem box17503_8_gram566_run16_eq : (box17503_8_gram566_run8.bind (run row17503Orientation.signs 8 0x7152726151a021a061306310a21063a961a960a990a8a09650626052a671657161a960a9504375a1a671619454a354a19031403164a961a953a8a3985198)) = box17503_8_gram566_run16 := by decide +kernel

private def box17503_8_gram566_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram566_run16.bind (run row17503Orientation.signs 8 0x7152726151a021a061306310a21063a961a960a990a8a09650626052a671657161a960a9504375a1a671619454a3))).map Grid.toRows)
private def box17503_8_gram566_run24 : Option (Grid 11) := box17503_8_gram566_run24Rows.map Grid.ofRows
private theorem box17503_8_gram566_run24_eq : (box17503_8_gram566_run16.bind (run row17503Orientation.signs 8 0x7152726151a021a061306310a21063a961a960a990a8a09650626052a671657161a960a9504375a1a671619454a3)) = box17503_8_gram566_run24 := by decide +kernel

private def box17503_8_gram566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram566_run24.bind (run row17503Orientation.signs 8 0x7152726151a021a061306310a21063a961a960a990a8a09650626052a671))).map Grid.toRows)
private def box17503_8_gram566_run32 : Option (Grid 11) := box17503_8_gram566_run32Rows.map Grid.ofRows
private theorem box17503_8_gram566_run32_eq : (box17503_8_gram566_run24.bind (run row17503Orientation.signs 8 0x7152726151a021a061306310a21063a961a960a990a8a09650626052a671)) = box17503_8_gram566_run32 := by decide +kernel

private def box17503_8_gram566_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram566_run32.bind (run row17503Orientation.signs 7 0x7152726151a021a061306310a210))).map Grid.toRows)
private def box17503_8_gram566_run40 : Option (Grid 11) := box17503_8_gram566_run40Rows.map Grid.ofRows
private theorem box17503_8_gram566_run40_eq : (box17503_8_gram566_run32.bind (run row17503Orientation.signs 7 0x7152726151a021a061306310a210)) = box17503_8_gram566_run40 := by decide +kernel

private theorem box17503_8_gram566_run : box17503_8_gram564_right.bind (run row17503Orientation.signs 47 0x7152726151a021a061306310a21063a961a960a990a8a09650626052a671657161a960a9504375a1a671619454a354a19031403164a961a953a8a3985198a098a69795a397a193814381a371a94175a891a851a8718387a184a190818031) = box17503_8_gram566_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x7152726151a021a061306310a21063a961a960a990a8a09650626052a671657161a960a9504375a1a671619454a354a19031403164a961a953a8a3985198a098a69795a397a193814381a371a94175a891a851a8718387a184a190818031 box17503_8_gram566_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x7152726151a021a061306310a21063a961a960a990a8a09650626052a671657161a960a9504375a1a671619454a354a19031403164a961a953a8a3985198a098a69795a397a193814381a371a941 box17503_8_gram566_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x7152726151a021a061306310a21063a961a960a990a8a09650626052a671657161a960a9504375a1a671619454a354a19031403164a961a953a8a3985198 box17503_8_gram566_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x7152726151a021a061306310a21063a961a960a990a8a09650626052a671657161a960a9504375a1a671619454a3 box17503_8_gram566_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x7152726151a021a061306310a21063a961a960a990a8a09650626052a671 box17503_8_gram566_run32_eq (box17503_8_gram566_run40_eq)))))

def box17503_8_gram566 : Tree 11 := .close 47 0x7152726151a021a061306310a21063a961a960a990a8a09650626052a671657161a960a9504375a1a671619454a354a19031403164a961a953a8a3985198a098a69795a397a193814381a371a94175a891a851a8718387a184a190818031
private theorem box17503_8_gram566_checked : box17503_8_gram566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram564_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram566_run (by decide +kernel)

def box17503_8_gram564 : Tree 11 := .split 15 0x90a1a031a38553a8a385a371a941903153a891a8a385718387a184a1a081 1 8 (124662301298082) box17503_8_gram565 box17503_8_gram566
private theorem box17503_8_gram564_checked : box17503_8_gram564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram563_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram564_run box17503_8_gram564_left_eq box17503_8_gram564_right_eq box17503_8_gram565_checked box17503_8_gram566_checked

private def box17503_8_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram563_right.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_8_gram567_run0 : Option (Grid 11) := box17503_8_gram567_run0Rows.map Grid.ofRows
private theorem box17503_8_gram567_run0_eq : (box17503_8_gram563_right.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_8_gram567_run0 := by decide +kernel

private theorem box17503_8_gram567_run : box17503_8_gram563_right.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_8_gram567_run0 :=
  box17503_8_gram567_run0_eq

private def box17503_8_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram567_run0 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram567_left : Option (Grid 11) := box17503_8_gram567_leftRows.map Grid.ofRows
private theorem box17503_8_gram567_left_eq : splitChild? row17503Orientation.signs box17503_8_gram567_run0 0 0 1 8 (124662301298082) false = box17503_8_gram567_left := by decide +kernel

private def box17503_8_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram567_run0 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram567_right : Option (Grid 11) := box17503_8_gram567_rightRows.map Grid.ofRows
private theorem box17503_8_gram567_right_eq : splitChild? row17503Orientation.signs box17503_8_gram567_run0 0 0 1 8 (124662301298082) true = box17503_8_gram567_right := by decide +kernel

private def box17503_8_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram567_left.bind (run row17503Orientation.signs 8 0x8210217682a5a2856194718391a272a18721648021806120729671838692607292a172a1a94182318721218032107296927682a5a28591a2976292a172a1a941823121803210a28591a2a94182312180321082a5a28591a282312180321082a5a2858231218082a5a28582313210218084a1a98140818031))).map Grid.toRows)
private def box17503_8_gram568_run0 : Option (Grid 11) := box17503_8_gram568_run0Rows.map Grid.ofRows
private theorem box17503_8_gram568_run0_eq : (box17503_8_gram567_left.bind (run row17503Orientation.signs 8 0x8210217682a5a2856194718391a272a18721648021806120729671838692607292a172a1a94182318721218032107296927682a5a28591a2976292a172a1a941823121803210a28591a2a94182312180321082a5a28591a282312180321082a5a2858231218082a5a28582313210218084a1a98140818031)) = box17503_8_gram568_run0 := by decide +kernel

private def box17503_8_gram568_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram568_run0.bind (run row17503Orientation.signs 8 0x8210217682a5a2856194718391a272a18721648021806120729671838692607292a172a1a94182318721218032107296927682a5a28591a2976292a172a1a941823121803210a28591a2a94182312180321082a5a28591a282312180321082a5a2858231218082a5))).map Grid.toRows)
private def box17503_8_gram568_run8 : Option (Grid 11) := box17503_8_gram568_run8Rows.map Grid.ofRows
private theorem box17503_8_gram568_run8_eq : (box17503_8_gram568_run0.bind (run row17503Orientation.signs 8 0x8210217682a5a2856194718391a272a18721648021806120729671838692607292a172a1a94182318721218032107296927682a5a28591a2976292a172a1a941823121803210a28591a2a94182312180321082a5a28591a282312180321082a5a2858231218082a5)) = box17503_8_gram568_run8 := by decide +kernel

private def box17503_8_gram568_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram568_run8.bind (run row17503Orientation.signs 8 0x8210217682a5a2856194718391a272a18721648021806120729671838692607292a172a1a94182318721218032107296927682a5a28591a2976292a172a1a941823121803210a28591a2a94182312180321082a5a28591a2))).map Grid.toRows)
private def box17503_8_gram568_run16 : Option (Grid 11) := box17503_8_gram568_run16Rows.map Grid.ofRows
private theorem box17503_8_gram568_run16_eq : (box17503_8_gram568_run8.bind (run row17503Orientation.signs 8 0x8210217682a5a2856194718391a272a18721648021806120729671838692607292a172a1a94182318721218032107296927682a5a28591a2976292a172a1a941823121803210a28591a2a94182312180321082a5a28591a2)) = box17503_8_gram568_run16 := by decide +kernel

private def box17503_8_gram568_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram568_run16.bind (run row17503Orientation.signs 8 0x8210217682a5a2856194718391a272a18721648021806120729671838692607292a172a1a94182318721218032107296927682a5a28591a2976292a172a1a941823121803210a285))).map Grid.toRows)
private def box17503_8_gram568_run24 : Option (Grid 11) := box17503_8_gram568_run24Rows.map Grid.ofRows
private theorem box17503_8_gram568_run24_eq : (box17503_8_gram568_run16.bind (run row17503Orientation.signs 8 0x8210217682a5a2856194718391a272a18721648021806120729671838692607292a172a1a94182318721218032107296927682a5a28591a2976292a172a1a941823121803210a285)) = box17503_8_gram568_run24 := by decide +kernel

private def box17503_8_gram568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram568_run24.bind (run row17503Orientation.signs 8 0x8210217682a5a2856194718391a272a18721648021806120729671838692607292a172a1a94182318721218032107296927682a5a28591a2))).map Grid.toRows)
private def box17503_8_gram568_run32 : Option (Grid 11) := box17503_8_gram568_run32Rows.map Grid.ofRows
private theorem box17503_8_gram568_run32_eq : (box17503_8_gram568_run24.bind (run row17503Orientation.signs 8 0x8210217682a5a2856194718391a272a18721648021806120729671838692607292a172a1a94182318721218032107296927682a5a28591a2)) = box17503_8_gram568_run32 := by decide +kernel

private def box17503_8_gram568_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram568_run32.bind (run row17503Orientation.signs 8 0x8210217682a5a2856194718391a272a18721648021806120729671838692607292a172a1a9418231))).map Grid.toRows)
private def box17503_8_gram568_run40 : Option (Grid 11) := box17503_8_gram568_run40Rows.map Grid.ofRows
private theorem box17503_8_gram568_run40_eq : (box17503_8_gram568_run32.bind (run row17503Orientation.signs 8 0x8210217682a5a2856194718391a272a18721648021806120729671838692607292a172a1a9418231)) = box17503_8_gram568_run40 := by decide +kernel

private def box17503_8_gram568_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram568_run40.bind (run row17503Orientation.signs 8 0x8210217682a5a2856194718391a272a18721648021806120))).map Grid.toRows)
private def box17503_8_gram568_run48 : Option (Grid 11) := box17503_8_gram568_run48Rows.map Grid.ofRows
private theorem box17503_8_gram568_run48_eq : (box17503_8_gram568_run40.bind (run row17503Orientation.signs 8 0x8210217682a5a2856194718391a272a18721648021806120)) = box17503_8_gram568_run48 := by decide +kernel

private def box17503_8_gram568_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram568_run48.bind (run row17503Orientation.signs 4 0x8210217682a5a285))).map Grid.toRows)
private def box17503_8_gram568_run56 : Option (Grid 11) := box17503_8_gram568_run56Rows.map Grid.ofRows
private theorem box17503_8_gram568_run56_eq : (box17503_8_gram568_run48.bind (run row17503Orientation.signs 4 0x8210217682a5a285)) = box17503_8_gram568_run56 := by decide +kernel

private theorem box17503_8_gram568_run : box17503_8_gram567_left.bind (run row17503Orientation.signs 60 0x8210217682a5a2856194718391a272a18721648021806120729671838692607292a172a1a94182318721218032107296927682a5a28591a2976292a172a1a941823121803210a28591a2a94182312180321082a5a28591a282312180321082a5a2858231218082a5a28582313210218084a1a98140818031) = box17503_8_gram568_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x8210217682a5a2856194718391a272a18721648021806120729671838692607292a172a1a94182318721218032107296927682a5a28591a2976292a172a1a941823121803210a28591a2a94182312180321082a5a28591a282312180321082a5a2858231218082a5a28582313210218084a1a98140818031 box17503_8_gram568_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x8210217682a5a2856194718391a272a18721648021806120729671838692607292a172a1a94182318721218032107296927682a5a28591a2976292a172a1a941823121803210a28591a2a94182312180321082a5a28591a282312180321082a5a2858231218082a5 box17503_8_gram568_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x8210217682a5a2856194718391a272a18721648021806120729671838692607292a172a1a94182318721218032107296927682a5a28591a2976292a172a1a941823121803210a28591a2a94182312180321082a5a28591a2 box17503_8_gram568_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x8210217682a5a2856194718391a272a18721648021806120729671838692607292a172a1a94182318721218032107296927682a5a28591a2976292a172a1a941823121803210a285 box17503_8_gram568_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x8210217682a5a2856194718391a272a18721648021806120729671838692607292a172a1a94182318721218032107296927682a5a28591a2 box17503_8_gram568_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x8210217682a5a2856194718391a272a18721648021806120729671838692607292a172a1a9418231 box17503_8_gram568_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x8210217682a5a2856194718391a272a18721648021806120 box17503_8_gram568_run48_eq (box17503_8_gram568_run56_eq)))))))

def box17503_8_gram568 : Tree 11 := .close 60 0x8210217682a5a2856194718391a272a18721648021806120729671838692607292a172a1a94182318721218032107296927682a5a28591a2976292a172a1a941823121803210a28591a2a94182312180321082a5a28591a282312180321082a5a2858231218082a5a28582313210218084a1a98140818031
private theorem box17503_8_gram568_checked : box17503_8_gram568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram567_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram568_run (by decide +kernel)

private def box17503_8_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram567_right.bind (run row17503Orientation.signs 6 0x90839381438191a8a0818031))).map Grid.toRows)
private def box17503_8_gram569_run0 : Option (Grid 11) := box17503_8_gram569_run0Rows.map Grid.ofRows
private theorem box17503_8_gram569_run0_eq : (box17503_8_gram567_right.bind (run row17503Orientation.signs 6 0x90839381438191a8a0818031)) = box17503_8_gram569_run0 := by decide +kernel

private theorem box17503_8_gram569_run : box17503_8_gram567_right.bind (run row17503Orientation.signs 6 0x90839381438191a8a0818031) = box17503_8_gram569_run0 :=
  box17503_8_gram569_run0_eq

private def box17503_8_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram569_run0 0 0 8 10 (-160217974637285) false).map Grid.toRows)
private def box17503_8_gram569_left : Option (Grid 11) := box17503_8_gram569_leftRows.map Grid.ofRows
private theorem box17503_8_gram569_left_eq : splitChild? row17503Orientation.signs box17503_8_gram569_run0 0 0 8 10 (-160217974637285) false = box17503_8_gram569_left := by decide +kernel

private def box17503_8_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram569_run0 0 0 8 10 (-160217974637285) true).map Grid.toRows)
private def box17503_8_gram569_right : Option (Grid 11) := box17503_8_gram569_rightRows.map Grid.ofRows
private theorem box17503_8_gram569_right_eq : splitChild? row17503Orientation.signs box17503_8_gram569_run0 0 0 8 10 (-160217974637285) true = box17503_8_gram569_right := by decide +kernel

private def box17503_8_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram569_left.bind (run row17503Orientation.signs 8 0xa38540319381438195a853a891a87483718387a184a1a381))).map Grid.toRows)
private def box17503_8_gram570_run0 : Option (Grid 11) := box17503_8_gram570_run0Rows.map Grid.ofRows
private theorem box17503_8_gram570_run0_eq : (box17503_8_gram569_left.bind (run row17503Orientation.signs 8 0xa38540319381438195a853a891a87483718387a184a1a381)) = box17503_8_gram570_run0 := by decide +kernel

private def box17503_8_gram570_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram570_run0.bind (run row17503Orientation.signs 4 0xa385403193814381))).map Grid.toRows)
private def box17503_8_gram570_run8 : Option (Grid 11) := box17503_8_gram570_run8Rows.map Grid.ofRows
private theorem box17503_8_gram570_run8_eq : (box17503_8_gram570_run0.bind (run row17503Orientation.signs 4 0xa385403193814381)) = box17503_8_gram570_run8 := by decide +kernel

private theorem box17503_8_gram570_run : box17503_8_gram569_left.bind (run row17503Orientation.signs 12 0xa38540319381438195a853a891a87483718387a184a1a381) = box17503_8_gram570_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa38540319381438195a853a891a87483718387a184a1a381 box17503_8_gram570_run0_eq (box17503_8_gram570_run8_eq)

private def box17503_8_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram570_run8 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram570_left : Option (Grid 11) := box17503_8_gram570_leftRows.map Grid.ofRows
private theorem box17503_8_gram570_left_eq : splitChild? row17503Orientation.signs box17503_8_gram570_run8 0 0 1 10 (109726581454583) false = box17503_8_gram570_left := by decide +kernel

private def box17503_8_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram570_run8 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram570_right : Option (Grid 11) := box17503_8_gram570_rightRows.map Grid.ofRows
private theorem box17503_8_gram570_right_eq : splitChild? row17503Orientation.signs box17503_8_gram570_run8 0 0 1 10 (109726581454583) true = box17503_8_gram570_right := by decide +kernel

private def box17503_8_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram570_left.bind (run row17503Orientation.signs 6 0x619497a153a864a774a1a941))).map Grid.toRows)
private def box17503_8_gram571_run0 : Option (Grid 11) := box17503_8_gram571_run0Rows.map Grid.ofRows
private theorem box17503_8_gram571_run0_eq : (box17503_8_gram570_left.bind (run row17503Orientation.signs 6 0x619497a153a864a774a1a941)) = box17503_8_gram571_run0 := by decide +kernel

private theorem box17503_8_gram571_run : box17503_8_gram570_left.bind (run row17503Orientation.signs 6 0x619497a153a864a774a1a941) = box17503_8_gram571_run0 :=
  box17503_8_gram571_run0_eq

private def box17503_8_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram571_run0 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram571_left : Option (Grid 11) := box17503_8_gram571_leftRows.map Grid.ofRows
private theorem box17503_8_gram571_left_eq : splitChild? row17503Orientation.signs box17503_8_gram571_run0 0 0 1 8 (136899671002453) false = box17503_8_gram571_left := by decide +kernel

private def box17503_8_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram571_run0 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram571_right : Option (Grid 11) := box17503_8_gram571_rightRows.map Grid.ofRows
private theorem box17503_8_gram571_right_eq : splitChild? row17503Orientation.signs box17503_8_gram571_run0 0 0 1 8 (136899671002453) true = box17503_8_gram571_right := by decide +kernel

private def box17503_8_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram571_left.bind (run row17503Orientation.signs 8 0x21a72187729687a582a5a28575a192a1a271a25182317521a9802180321051987296954354a192a1438121a051a8a098518384a19381a08190818031))).map Grid.toRows)
private def box17503_8_gram572_run0 : Option (Grid 11) := box17503_8_gram572_run0Rows.map Grid.ofRows
private theorem box17503_8_gram572_run0_eq : (box17503_8_gram571_left.bind (run row17503Orientation.signs 8 0x21a72187729687a582a5a28575a192a1a271a25182317521a9802180321051987296954354a192a1438121a051a8a098518384a19381a08190818031)) = box17503_8_gram572_run0 := by decide +kernel

private def box17503_8_gram572_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram572_run0.bind (run row17503Orientation.signs 8 0x21a72187729687a582a5a28575a192a1a271a25182317521a9802180321051987296954354a192a1438121a0))).map Grid.toRows)
private def box17503_8_gram572_run8 : Option (Grid 11) := box17503_8_gram572_run8Rows.map Grid.ofRows
private theorem box17503_8_gram572_run8_eq : (box17503_8_gram572_run0.bind (run row17503Orientation.signs 8 0x21a72187729687a582a5a28575a192a1a271a25182317521a9802180321051987296954354a192a1438121a0)) = box17503_8_gram572_run8 := by decide +kernel

private def box17503_8_gram572_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram572_run8.bind (run row17503Orientation.signs 8 0x21a72187729687a582a5a28575a192a1a271a25182317521a9802180))).map Grid.toRows)
private def box17503_8_gram572_run16 : Option (Grid 11) := box17503_8_gram572_run16Rows.map Grid.ofRows
private theorem box17503_8_gram572_run16_eq : (box17503_8_gram572_run8.bind (run row17503Orientation.signs 8 0x21a72187729687a582a5a28575a192a1a271a25182317521a9802180)) = box17503_8_gram572_run16 := by decide +kernel

private def box17503_8_gram572_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram572_run16.bind (run row17503Orientation.signs 6 0x21a72187729687a582a5a285))).map Grid.toRows)
private def box17503_8_gram572_run24 : Option (Grid 11) := box17503_8_gram572_run24Rows.map Grid.ofRows
private theorem box17503_8_gram572_run24_eq : (box17503_8_gram572_run16.bind (run row17503Orientation.signs 6 0x21a72187729687a582a5a285)) = box17503_8_gram572_run24 := by decide +kernel

private theorem box17503_8_gram572_run : box17503_8_gram571_left.bind (run row17503Orientation.signs 30 0x21a72187729687a582a5a28575a192a1a271a25182317521a9802180321051987296954354a192a1438121a051a8a098518384a19381a08190818031) = box17503_8_gram572_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21a72187729687a582a5a28575a192a1a271a25182317521a9802180321051987296954354a192a1438121a051a8a098518384a19381a08190818031 box17503_8_gram572_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21a72187729687a582a5a28575a192a1a271a25182317521a9802180321051987296954354a192a1438121a0 box17503_8_gram572_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21a72187729687a582a5a28575a192a1a271a25182317521a9802180 box17503_8_gram572_run16_eq (box17503_8_gram572_run24_eq)))

def box17503_8_gram572 : Tree 11 := .close 30 0x21a72187729687a582a5a28575a192a1a271a25182317521a9802180321051987296954354a192a1438121a051a8a098518384a19381a08190818031
private theorem box17503_8_gram572_checked : box17503_8_gram572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram571_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram572_run (by decide +kernel)

private def box17503_8_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram571_right.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a170a19781a671657161a975a891a851a850a8a098a697718387a1a08190818031))).map Grid.toRows)
private def box17503_8_gram573_run0 : Option (Grid 11) := box17503_8_gram573_run0Rows.map Grid.ofRows
private theorem box17503_8_gram573_run0_eq : (box17503_8_gram571_right.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a170a19781a671657161a975a891a851a850a8a098a697718387a1a08190818031)) = box17503_8_gram573_run0 := by decide +kernel

private def box17503_8_gram573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram573_run0.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a170a19781a671657161a975a891a851a8))).map Grid.toRows)
private def box17503_8_gram573_run8 : Option (Grid 11) := box17503_8_gram573_run8Rows.map Grid.ofRows
private theorem box17503_8_gram573_run8_eq : (box17503_8_gram573_run0.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a170a19781a671657161a975a891a851a8)) = box17503_8_gram573_run8 := by decide +kernel

private def box17503_8_gram573_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram573_run8.bind (run row17503Orientation.signs 6 0x10a7a09670969076605297a1))).map Grid.toRows)
private def box17503_8_gram573_run16 : Option (Grid 11) := box17503_8_gram573_run16Rows.map Grid.ofRows
private theorem box17503_8_gram573_run16_eq : (box17503_8_gram573_run8.bind (run row17503Orientation.signs 6 0x10a7a09670969076605297a1)) = box17503_8_gram573_run16 := by decide +kernel

private theorem box17503_8_gram573_run : box17503_8_gram571_right.bind (run row17503Orientation.signs 22 0x10a7a09670969076605297a170a19781a671657161a975a891a851a850a8a098a697718387a1a08190818031) = box17503_8_gram573_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x10a7a09670969076605297a170a19781a671657161a975a891a851a850a8a098a697718387a1a08190818031 box17503_8_gram573_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x10a7a09670969076605297a170a19781a671657161a975a891a851a8 box17503_8_gram573_run8_eq (box17503_8_gram573_run16_eq))

def box17503_8_gram573 : Tree 11 := .close 22 0x10a7a09670969076605297a170a19781a671657161a975a891a851a850a8a098a697718387a1a08190818031
private theorem box17503_8_gram573_checked : box17503_8_gram573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram571_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram573_run (by decide +kernel)

def box17503_8_gram571 : Tree 11 := .split 6 0x619497a153a864a774a1a941 1 8 (136899671002453) box17503_8_gram572 box17503_8_gram573
private theorem box17503_8_gram571_checked : box17503_8_gram571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram570_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram571_run box17503_8_gram571_left_eq box17503_8_gram571_right_eq box17503_8_gram572_checked box17503_8_gram573_checked

private def box17503_8_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram570_right.bind (run row17503Orientation.signs 8 0xa251a29021505120a21021a95098a096927690766084605292a1a67186716571725121a061a995a85198a098a6976194508495a354a397a175a154a1938143819081a371a941703153a891a851a8519864a791a495a3718387a184a174a1a081a371a941))).map Grid.toRows)
private def box17503_8_gram574_run0 : Option (Grid 11) := box17503_8_gram574_run0Rows.map Grid.ofRows
private theorem box17503_8_gram574_run0_eq : (box17503_8_gram570_right.bind (run row17503Orientation.signs 8 0xa251a29021505120a21021a95098a096927690766084605292a1a67186716571725121a061a995a85198a098a6976194508495a354a397a175a154a1938143819081a371a941703153a891a851a8519864a791a495a3718387a184a174a1a081a371a941)) = box17503_8_gram574_run0 := by decide +kernel

private def box17503_8_gram574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram574_run0.bind (run row17503Orientation.signs 8 0xa251a29021505120a21021a95098a096927690766084605292a1a67186716571725121a061a995a85198a098a6976194508495a354a397a175a154a1938143819081a371a941703153a891a851a8519864a791a4))).map Grid.toRows)
private def box17503_8_gram574_run8 : Option (Grid 11) := box17503_8_gram574_run8Rows.map Grid.ofRows
private theorem box17503_8_gram574_run8_eq : (box17503_8_gram574_run0.bind (run row17503Orientation.signs 8 0xa251a29021505120a21021a95098a096927690766084605292a1a67186716571725121a061a995a85198a098a6976194508495a354a397a175a154a1938143819081a371a941703153a891a851a8519864a791a4)) = box17503_8_gram574_run8 := by decide +kernel

private def box17503_8_gram574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram574_run8.bind (run row17503Orientation.signs 8 0xa251a29021505120a21021a95098a096927690766084605292a1a67186716571725121a061a995a85198a098a6976194508495a354a397a175a154a1938143819081a371))).map Grid.toRows)
private def box17503_8_gram574_run16 : Option (Grid 11) := box17503_8_gram574_run16Rows.map Grid.ofRows
private theorem box17503_8_gram574_run16_eq : (box17503_8_gram574_run8.bind (run row17503Orientation.signs 8 0xa251a29021505120a21021a95098a096927690766084605292a1a67186716571725121a061a995a85198a098a6976194508495a354a397a175a154a1938143819081a371)) = box17503_8_gram574_run16 := by decide +kernel

private def box17503_8_gram574_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram574_run16.bind (run row17503Orientation.signs 8 0xa251a29021505120a21021a95098a096927690766084605292a1a67186716571725121a061a995a85198a098a6976194508495a3))).map Grid.toRows)
private def box17503_8_gram574_run24 : Option (Grid 11) := box17503_8_gram574_run24Rows.map Grid.ofRows
private theorem box17503_8_gram574_run24_eq : (box17503_8_gram574_run16.bind (run row17503Orientation.signs 8 0xa251a29021505120a21021a95098a096927690766084605292a1a67186716571725121a061a995a85198a098a6976194508495a3)) = box17503_8_gram574_run24 := by decide +kernel

private def box17503_8_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram574_run24.bind (run row17503Orientation.signs 8 0xa251a29021505120a21021a95098a096927690766084605292a1a67186716571725121a0))).map Grid.toRows)
private def box17503_8_gram574_run32 : Option (Grid 11) := box17503_8_gram574_run32Rows.map Grid.ofRows
private theorem box17503_8_gram574_run32_eq : (box17503_8_gram574_run24.bind (run row17503Orientation.signs 8 0xa251a29021505120a21021a95098a096927690766084605292a1a67186716571725121a0)) = box17503_8_gram574_run32 := by decide +kernel

private def box17503_8_gram574_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram574_run32.bind (run row17503Orientation.signs 8 0xa251a29021505120a21021a95098a09692769076))).map Grid.toRows)
private def box17503_8_gram574_run40 : Option (Grid 11) := box17503_8_gram574_run40Rows.map Grid.ofRows
private theorem box17503_8_gram574_run40_eq : (box17503_8_gram574_run32.bind (run row17503Orientation.signs 8 0xa251a29021505120a21021a95098a09692769076)) = box17503_8_gram574_run40 := by decide +kernel

private def box17503_8_gram574_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram574_run40.bind (run row17503Orientation.signs 2 0xa251a290))).map Grid.toRows)
private def box17503_8_gram574_run48 : Option (Grid 11) := box17503_8_gram574_run48Rows.map Grid.ofRows
private theorem box17503_8_gram574_run48_eq : (box17503_8_gram574_run40.bind (run row17503Orientation.signs 2 0xa251a290)) = box17503_8_gram574_run48 := by decide +kernel

private theorem box17503_8_gram574_run : box17503_8_gram570_right.bind (run row17503Orientation.signs 50 0xa251a29021505120a21021a95098a096927690766084605292a1a67186716571725121a061a995a85198a098a6976194508495a354a397a175a154a1938143819081a371a941703153a891a851a8519864a791a495a3718387a184a174a1a081a371a941) = box17503_8_gram574_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0xa251a29021505120a21021a95098a096927690766084605292a1a67186716571725121a061a995a85198a098a6976194508495a354a397a175a154a1938143819081a371a941703153a891a851a8519864a791a495a3718387a184a174a1a081a371a941 box17503_8_gram574_run0_eq (run_from_eq row17503Orientation.signs 8 34 0xa251a29021505120a21021a95098a096927690766084605292a1a67186716571725121a061a995a85198a098a6976194508495a354a397a175a154a1938143819081a371a941703153a891a851a8519864a791a4 box17503_8_gram574_run8_eq (run_from_eq row17503Orientation.signs 8 26 0xa251a29021505120a21021a95098a096927690766084605292a1a67186716571725121a061a995a85198a098a6976194508495a354a397a175a154a1938143819081a371 box17503_8_gram574_run16_eq (run_from_eq row17503Orientation.signs 8 18 0xa251a29021505120a21021a95098a096927690766084605292a1a67186716571725121a061a995a85198a098a6976194508495a3 box17503_8_gram574_run24_eq (run_from_eq row17503Orientation.signs 8 10 0xa251a29021505120a21021a95098a096927690766084605292a1a67186716571725121a0 box17503_8_gram574_run32_eq (run_from_eq row17503Orientation.signs 8 2 0xa251a29021505120a21021a95098a09692769076 box17503_8_gram574_run40_eq (box17503_8_gram574_run48_eq))))))

def box17503_8_gram574 : Tree 11 := .close 50 0xa251a29021505120a21021a95098a096927690766084605292a1a67186716571725121a061a995a85198a098a6976194508495a354a397a175a154a1938143819081a371a941703153a891a851a8519864a791a495a3718387a184a174a1a081a371a941
private theorem box17503_8_gram574_checked : box17503_8_gram574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram570_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram574_run (by decide +kernel)

def box17503_8_gram570 : Tree 11 := .split 12 0xa38540319381438195a853a891a87483718387a184a1a381 1 10 (109726581454583) box17503_8_gram571 box17503_8_gram574
private theorem box17503_8_gram570_checked : box17503_8_gram570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram569_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram570_run box17503_8_gram570_left_eq box17503_8_gram570_right_eq box17503_8_gram571_checked box17503_8_gram574_checked

private theorem box17503_8_gram575_run : box17503_8_gram569_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram569_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram569_right

private def box17503_8_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram569_right 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram575_left : Option (Grid 11) := box17503_8_gram575_leftRows.map Grid.ofRows
private theorem box17503_8_gram575_left_eq : splitChild? row17503Orientation.signs box17503_8_gram569_right 0 0 1 10 (109726581454583) false = box17503_8_gram575_left := by decide +kernel

private def box17503_8_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram569_right 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram575_right : Option (Grid 11) := box17503_8_gram575_rightRows.map Grid.ofRows
private theorem box17503_8_gram575_right_eq : splitChild? row17503Orientation.signs box17503_8_gram569_right 0 0 1 10 (109726581454583) true = box17503_8_gram575_right := by decide +kernel

private def box17503_8_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram575_left.bind (run row17503Orientation.signs 8 0xa385504390a1a041403153a8748354a14381a37151a887a184a1a941))).map Grid.toRows)
private def box17503_8_gram576_run0 : Option (Grid 11) := box17503_8_gram576_run0Rows.map Grid.ofRows
private theorem box17503_8_gram576_run0_eq : (box17503_8_gram575_left.bind (run row17503Orientation.signs 8 0xa385504390a1a041403153a8748354a14381a37151a887a184a1a941)) = box17503_8_gram576_run0 := by decide +kernel

private def box17503_8_gram576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram576_run0.bind (run row17503Orientation.signs 6 0xa385504390a1a041403153a8))).map Grid.toRows)
private def box17503_8_gram576_run8 : Option (Grid 11) := box17503_8_gram576_run8Rows.map Grid.ofRows
private theorem box17503_8_gram576_run8_eq : (box17503_8_gram576_run0.bind (run row17503Orientation.signs 6 0xa385504390a1a041403153a8)) = box17503_8_gram576_run8 := by decide +kernel

private theorem box17503_8_gram576_run : box17503_8_gram575_left.bind (run row17503Orientation.signs 14 0xa385504390a1a041403153a8748354a14381a37151a887a184a1a941) = box17503_8_gram576_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa385504390a1a041403153a8748354a14381a37151a887a184a1a941 box17503_8_gram576_run0_eq (box17503_8_gram576_run8_eq)

private def box17503_8_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram576_run8 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram576_left : Option (Grid 11) := box17503_8_gram576_leftRows.map Grid.ofRows
private theorem box17503_8_gram576_left_eq : splitChild? row17503Orientation.signs box17503_8_gram576_run8 0 0 1 8 (136899671002453) false = box17503_8_gram576_left := by decide +kernel

private def box17503_8_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram576_run8 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram576_right : Option (Grid 11) := box17503_8_gram576_rightRows.map Grid.ofRows
private theorem box17503_8_gram576_right_eq : splitChild? row17503Orientation.signs box17503_8_gram576_run8 0 0 1 8 (136899671002453) true = box17503_8_gram576_right := by decide +kernel

private def box17503_8_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram576_left.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285875375a192a172a1a25182a02180215051a850a8518397a1a081a03153a8718387a1a3818031))).map Grid.toRows)
private def box17503_8_gram577_run0 : Option (Grid 11) := box17503_8_gram577_run0Rows.map Grid.ofRows
private theorem box17503_8_gram577_run0_eq : (box17503_8_gram576_left.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285875375a192a172a1a25182a02180215051a850a8518397a1a081a03153a8718387a1a3818031)) = box17503_8_gram577_run0 := by decide +kernel

private def box17503_8_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram577_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285875375a192a172a1a25182a02180215051a850a85183))).map Grid.toRows)
private def box17503_8_gram577_run8 : Option (Grid 11) := box17503_8_gram577_run8Rows.map Grid.ofRows
private theorem box17503_8_gram577_run8_eq : (box17503_8_gram577_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285875375a192a172a1a25182a02180215051a850a85183)) = box17503_8_gram577_run8 := by decide +kernel

private def box17503_8_gram577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram577_run8.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285875375a192a1))).map Grid.toRows)
private def box17503_8_gram577_run16 : Option (Grid 11) := box17503_8_gram577_run16Rows.map Grid.ofRows
private theorem box17503_8_gram577_run16_eq : (box17503_8_gram577_run8.bind (run row17503Orientation.signs 8 0x219882a721a77296927682a5a285875375a192a1)) = box17503_8_gram577_run16 := by decide +kernel

private def box17503_8_gram577_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram577_run16.bind (run row17503Orientation.signs 2 0x219882a7))).map Grid.toRows)
private def box17503_8_gram577_run24 : Option (Grid 11) := box17503_8_gram577_run24Rows.map Grid.ofRows
private theorem box17503_8_gram577_run24_eq : (box17503_8_gram577_run16.bind (run row17503Orientation.signs 2 0x219882a7)) = box17503_8_gram577_run24 := by decide +kernel

private theorem box17503_8_gram577_run : box17503_8_gram576_left.bind (run row17503Orientation.signs 26 0x219882a721a77296927682a5a285875375a192a172a1a25182a02180215051a850a8518397a1a081a03153a8718387a1a3818031) = box17503_8_gram577_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x219882a721a77296927682a5a285875375a192a172a1a25182a02180215051a850a8518397a1a081a03153a8718387a1a3818031 box17503_8_gram577_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x219882a721a77296927682a5a285875375a192a172a1a25182a02180215051a850a85183 box17503_8_gram577_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x219882a721a77296927682a5a285875375a192a1 box17503_8_gram577_run16_eq (box17503_8_gram577_run24_eq)))

def box17503_8_gram577 : Tree 11 := .close 26 0x219882a721a77296927682a5a285875375a192a172a1a25182a02180215051a850a8518397a1a081a03153a8718387a1a3818031
private theorem box17503_8_gram577_checked : box17503_8_gram577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram576_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram577_run (by decide +kernel)

private def box17503_8_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram576_right.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a165716480612051989543605275a154a16571612050a8519861949543605275a154a1a041403121a050a8519864a7954397a174a154a1978193814381a0417031403153a891a851a8718387a184a1a3814381a08190818031))).map Grid.toRows)
private def box17503_8_gram578_run0 : Option (Grid 11) := box17503_8_gram578_run0Rows.map Grid.ofRows
private theorem box17503_8_gram578_run0_eq : (box17503_8_gram576_right.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a165716480612051989543605275a154a16571612050a8519861949543605275a154a1a041403121a050a8519864a7954397a174a154a1978193814381a0417031403153a891a851a8718387a184a1a3814381a08190818031)) = box17503_8_gram578_run0 := by decide +kernel

private def box17503_8_gram578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram578_run0.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a165716480612051989543605275a154a16571612050a8519861949543605275a154a1a041403121a050a8519864a7954397a174a154a1978193814381a0417031403153a891a851a8))).map Grid.toRows)
private def box17503_8_gram578_run8 : Option (Grid 11) := box17503_8_gram578_run8Rows.map Grid.ofRows
private theorem box17503_8_gram578_run8_eq : (box17503_8_gram578_run0.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a165716480612051989543605275a154a16571612050a8519861949543605275a154a1a041403121a050a8519864a7954397a174a154a1978193814381a0417031403153a891a851a8)) = box17503_8_gram578_run8 := by decide +kernel

private def box17503_8_gram578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram578_run8.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a165716480612051989543605275a154a16571612050a8519861949543605275a154a1a041403121a050a8519864a7954397a174a154a19781))).map Grid.toRows)
private def box17503_8_gram578_run16 : Option (Grid 11) := box17503_8_gram578_run16Rows.map Grid.ofRows
private theorem box17503_8_gram578_run16_eq : (box17503_8_gram578_run8.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a165716480612051989543605275a154a16571612050a8519861949543605275a154a1a041403121a050a8519864a7954397a174a154a19781)) = box17503_8_gram578_run16 := by decide +kernel

private def box17503_8_gram578_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram578_run16.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a165716480612051989543605275a154a16571612050a8519861949543605275a154a1a041403121a0))).map Grid.toRows)
private def box17503_8_gram578_run24 : Option (Grid 11) := box17503_8_gram578_run24Rows.map Grid.ofRows
private theorem box17503_8_gram578_run24_eq : (box17503_8_gram578_run16.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a165716480612051989543605275a154a16571612050a8519861949543605275a154a1a041403121a0)) = box17503_8_gram578_run24 := by decide +kernel

private def box17503_8_gram578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram578_run24.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a165716480612051989543605275a154a16571612050a85198))).map Grid.toRows)
private def box17503_8_gram578_run32 : Option (Grid 11) := box17503_8_gram578_run32Rows.map Grid.ofRows
private theorem box17503_8_gram578_run32_eq : (box17503_8_gram578_run24.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a165716480612051989543605275a154a16571612050a85198)) = box17503_8_gram578_run32 := by decide +kernel

private def box17503_8_gram578_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram578_run32.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a16571648061205198))).map Grid.toRows)
private def box17503_8_gram578_run40 : Option (Grid 11) := box17503_8_gram578_run40Rows.map Grid.ofRows
private theorem box17503_8_gram578_run40_eq : (box17503_8_gram578_run32.bind (run row17503Orientation.signs 8 0x8064605265718690648090766194605275a16571648061205198)) = box17503_8_gram578_run40 := by decide +kernel

private def box17503_8_gram578_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram578_run40.bind (run row17503Orientation.signs 5 0x80646052657186906480))).map Grid.toRows)
private def box17503_8_gram578_run48 : Option (Grid 11) := box17503_8_gram578_run48Rows.map Grid.ofRows
private theorem box17503_8_gram578_run48_eq : (box17503_8_gram578_run40.bind (run row17503Orientation.signs 5 0x80646052657186906480)) = box17503_8_gram578_run48 := by decide +kernel

private theorem box17503_8_gram578_run : box17503_8_gram576_right.bind (run row17503Orientation.signs 53 0x8064605265718690648090766194605275a165716480612051989543605275a154a16571612050a8519861949543605275a154a1a041403121a050a8519864a7954397a174a154a1978193814381a0417031403153a891a851a8718387a184a1a3814381a08190818031) = box17503_8_gram578_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x8064605265718690648090766194605275a165716480612051989543605275a154a16571612050a8519861949543605275a154a1a041403121a050a8519864a7954397a174a154a1978193814381a0417031403153a891a851a8718387a184a1a3814381a08190818031 box17503_8_gram578_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x8064605265718690648090766194605275a165716480612051989543605275a154a16571612050a8519861949543605275a154a1a041403121a050a8519864a7954397a174a154a1978193814381a0417031403153a891a851a8 box17503_8_gram578_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x8064605265718690648090766194605275a165716480612051989543605275a154a16571612050a8519861949543605275a154a1a041403121a050a8519864a7954397a174a154a19781 box17503_8_gram578_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x8064605265718690648090766194605275a165716480612051989543605275a154a16571612050a8519861949543605275a154a1a041403121a0 box17503_8_gram578_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x8064605265718690648090766194605275a165716480612051989543605275a154a16571612050a85198 box17503_8_gram578_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x8064605265718690648090766194605275a16571648061205198 box17503_8_gram578_run40_eq (box17503_8_gram578_run48_eq))))))

def box17503_8_gram578 : Tree 11 := .close 53 0x8064605265718690648090766194605275a165716480612051989543605275a154a16571612050a8519861949543605275a154a1a041403121a050a8519864a7954397a174a154a1978193814381a0417031403153a891a851a8718387a184a1a3814381a08190818031
private theorem box17503_8_gram578_checked : box17503_8_gram578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram576_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram578_run (by decide +kernel)

def box17503_8_gram576 : Tree 11 := .split 14 0xa385504390a1a041403153a8748354a14381a37151a887a184a1a941 1 8 (136899671002453) box17503_8_gram577 box17503_8_gram578
private theorem box17503_8_gram576_checked : box17503_8_gram576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram575_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram576_run box17503_8_gram576_left_eq box17503_8_gram576_right_eq box17503_8_gram577_checked box17503_8_gram578_checked

private def box17503_8_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram575_right.bind (run row17503Orientation.signs 8 0x53a8a385619475a1519864a795a374a19381a371a941903175a853a891a891a47483718387a184a1a381))).map Grid.toRows)
private def box17503_8_gram579_run0 : Option (Grid 11) := box17503_8_gram579_run0Rows.map Grid.ofRows
private theorem box17503_8_gram579_run0_eq : (box17503_8_gram575_right.bind (run row17503Orientation.signs 8 0x53a8a385619475a1519864a795a374a19381a371a941903175a853a891a891a47483718387a184a1a381)) = box17503_8_gram579_run0 := by decide +kernel

private def box17503_8_gram579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram579_run0.bind (run row17503Orientation.signs 8 0x53a8a385619475a1519864a795a374a19381a371a941903175a8))).map Grid.toRows)
private def box17503_8_gram579_run8 : Option (Grid 11) := box17503_8_gram579_run8Rows.map Grid.ofRows
private theorem box17503_8_gram579_run8_eq : (box17503_8_gram579_run0.bind (run row17503Orientation.signs 8 0x53a8a385619475a1519864a795a374a19381a371a941903175a8)) = box17503_8_gram579_run8 := by decide +kernel

private def box17503_8_gram579_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram579_run8.bind (run row17503Orientation.signs 5 0x53a8a385619475a15198))).map Grid.toRows)
private def box17503_8_gram579_run16 : Option (Grid 11) := box17503_8_gram579_run16Rows.map Grid.ofRows
private theorem box17503_8_gram579_run16_eq : (box17503_8_gram579_run8.bind (run row17503Orientation.signs 5 0x53a8a385619475a15198)) = box17503_8_gram579_run16 := by decide +kernel

private theorem box17503_8_gram579_run : box17503_8_gram575_right.bind (run row17503Orientation.signs 21 0x53a8a385619475a1519864a795a374a19381a371a941903175a853a891a891a47483718387a184a1a381) = box17503_8_gram579_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x53a8a385619475a1519864a795a374a19381a371a941903175a853a891a891a47483718387a184a1a381 box17503_8_gram579_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x53a8a385619475a1519864a795a374a19381a371a941903175a8 box17503_8_gram579_run8_eq (box17503_8_gram579_run16_eq))

private def box17503_8_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram579_run16 0 0 1 8 (136899671002453) false).map Grid.toRows)
private def box17503_8_gram579_left : Option (Grid 11) := box17503_8_gram579_leftRows.map Grid.ofRows
private theorem box17503_8_gram579_left_eq : splitChild? row17503Orientation.signs box17503_8_gram579_run16 0 0 1 8 (136899671002453) false = box17503_8_gram579_left := by decide +kernel

private def box17503_8_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram579_run16 0 0 1 8 (136899671002453) true).map Grid.toRows)
private def box17503_8_gram579_right : Option (Grid 11) := box17503_8_gram579_rightRows.map Grid.ofRows
private theorem box17503_8_gram579_right_eq : splitChild? row17503Orientation.signs box17503_8_gram579_run16 0 0 1 8 (136899671002453) true = box17503_8_gram579_right := by decide +kernel

private def box17503_8_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram579_left.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021a9927661946152605265717251648061205198619450849543605275a154a1867165716120519864a79543605297a175a174a154a1438153a851a850a85198a09895a37183504387a184a1a38193814381a081908140818031))).map Grid.toRows)
private def box17503_8_gram580_run0 : Option (Grid 11) := box17503_8_gram580_run0Rows.map Grid.ofRows
private theorem box17503_8_gram580_run0_eq : (box17503_8_gram579_left.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021a9927661946152605265717251648061205198619450849543605275a154a1867165716120519864a79543605297a175a174a154a1438153a851a850a85198a09895a37183504387a184a1a38193814381a081908140818031)) = box17503_8_gram580_run0 := by decide +kernel

private def box17503_8_gram580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram580_run0.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021a9927661946152605265717251648061205198619450849543605275a154a1867165716120519864a79543605297a175a174a154a1438153a851a850a85198a09895a37183504387a1))).map Grid.toRows)
private def box17503_8_gram580_run8 : Option (Grid 11) := box17503_8_gram580_run8Rows.map Grid.ofRows
private theorem box17503_8_gram580_run8_eq : (box17503_8_gram580_run0.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021a9927661946152605265717251648061205198619450849543605275a154a1867165716120519864a79543605297a175a174a154a1438153a851a850a85198a09895a37183504387a1)) = box17503_8_gram580_run8 := by decide +kernel

private def box17503_8_gram580_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram580_run8.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021a9927661946152605265717251648061205198619450849543605275a154a1867165716120519864a79543605297a175a174a154a1438153a8))).map Grid.toRows)
private def box17503_8_gram580_run16 : Option (Grid 11) := box17503_8_gram580_run16Rows.map Grid.ofRows
private theorem box17503_8_gram580_run16_eq : (box17503_8_gram580_run8.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021a9927661946152605265717251648061205198619450849543605275a154a1867165716120519864a79543605297a175a174a154a1438153a8)) = box17503_8_gram580_run16 := by decide +kernel

private def box17503_8_gram580_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram580_run16.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021a9927661946152605265717251648061205198619450849543605275a154a1867165716120519864a7))).map Grid.toRows)
private def box17503_8_gram580_run24 : Option (Grid 11) := box17503_8_gram580_run24Rows.map Grid.ofRows
private theorem box17503_8_gram580_run24_eq : (box17503_8_gram580_run16.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021a9927661946152605265717251648061205198619450849543605275a154a1867165716120519864a7)) = box17503_8_gram580_run24 := by decide +kernel

private def box17503_8_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram580_run24.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021a9927661946152605265717251648061205198619450849543))).map Grid.toRows)
private def box17503_8_gram580_run32 : Option (Grid 11) := box17503_8_gram580_run32Rows.map Grid.ofRows
private theorem box17503_8_gram580_run32_eq : (box17503_8_gram580_run24.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021a9927661946152605265717251648061205198619450849543)) = box17503_8_gram580_run32 := by decide +kernel

private def box17503_8_gram580_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram580_run32.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021a99276619461526052))).map Grid.toRows)
private def box17503_8_gram580_run40 : Option (Grid 11) := box17503_8_gram580_run40Rows.map Grid.ofRows
private theorem box17503_8_gram580_run40_eq : (box17503_8_gram580_run32.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021a99276619461526052)) = box17503_8_gram580_run40 := by decide +kernel

private def box17503_8_gram580_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram580_run40.bind (run row17503Orientation.signs 4 0x6180864086306130))).map Grid.toRows)
private def box17503_8_gram580_run48 : Option (Grid 11) := box17503_8_gram580_run48Rows.map Grid.ofRows
private theorem box17503_8_gram580_run48_eq : (box17503_8_gram580_run40.bind (run row17503Orientation.signs 4 0x6180864086306130)) = box17503_8_gram580_run48 := by decide +kernel

private theorem box17503_8_gram580_run : box17503_8_gram579_left.bind (run row17503Orientation.signs 52 0x618086408630613063206310321021a9927661946152605265717251648061205198619450849543605275a154a1867165716120519864a79543605297a175a174a154a1438153a851a850a85198a09895a37183504387a184a1a38193814381a081908140818031) = box17503_8_gram580_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x618086408630613063206310321021a9927661946152605265717251648061205198619450849543605275a154a1867165716120519864a79543605297a175a174a154a1438153a851a850a85198a09895a37183504387a184a1a38193814381a081908140818031 box17503_8_gram580_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x618086408630613063206310321021a9927661946152605265717251648061205198619450849543605275a154a1867165716120519864a79543605297a175a174a154a1438153a851a850a85198a09895a37183504387a1 box17503_8_gram580_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x618086408630613063206310321021a9927661946152605265717251648061205198619450849543605275a154a1867165716120519864a79543605297a175a174a154a1438153a8 box17503_8_gram580_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x618086408630613063206310321021a9927661946152605265717251648061205198619450849543605275a154a1867165716120519864a7 box17503_8_gram580_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x618086408630613063206310321021a9927661946152605265717251648061205198619450849543 box17503_8_gram580_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x618086408630613063206310321021a99276619461526052 box17503_8_gram580_run40_eq (box17503_8_gram580_run48_eq))))))

def box17503_8_gram580 : Tree 11 := .close 52 0x618086408630613063206310321021a9927661946152605265717251648061205198619450849543605275a154a1867165716120519864a79543605297a175a174a154a1438153a851a850a85198a09895a37183504387a184a1a38193814381a081908140818031
private theorem box17503_8_gram580_checked : box17503_8_gram580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram579_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram580_run (by decide +kernel)

private def box17503_8_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram579_right.bind (run row17503Orientation.signs 8 0xa521a29021305120a210321032a921a95098927690769543605297a154a193816571a2517251a941703121a061a991a851a850a85198a09895a37183504387a1a981a38193814381a081908140818031))).map Grid.toRows)
private def box17503_8_gram581_run0 : Option (Grid 11) := box17503_8_gram581_run0Rows.map Grid.ofRows
private theorem box17503_8_gram581_run0_eq : (box17503_8_gram579_right.bind (run row17503Orientation.signs 8 0xa521a29021305120a210321032a921a95098927690769543605297a154a193816571a2517251a941703121a061a991a851a850a85198a09895a37183504387a1a981a38193814381a081908140818031)) = box17503_8_gram581_run0 := by decide +kernel

private def box17503_8_gram581_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram581_run0.bind (run row17503Orientation.signs 8 0xa521a29021305120a210321032a921a95098927690769543605297a154a193816571a2517251a941703121a061a991a851a850a85198a09895a37183504387a1))).map Grid.toRows)
private def box17503_8_gram581_run8 : Option (Grid 11) := box17503_8_gram581_run8Rows.map Grid.ofRows
private theorem box17503_8_gram581_run8_eq : (box17503_8_gram581_run0.bind (run row17503Orientation.signs 8 0xa521a29021305120a210321032a921a95098927690769543605297a154a193816571a2517251a941703121a061a991a851a850a85198a09895a37183504387a1)) = box17503_8_gram581_run8 := by decide +kernel

private def box17503_8_gram581_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram581_run8.bind (run row17503Orientation.signs 8 0xa521a29021305120a210321032a921a95098927690769543605297a154a193816571a2517251a941703121a061a991a8))).map Grid.toRows)
private def box17503_8_gram581_run16 : Option (Grid 11) := box17503_8_gram581_run16Rows.map Grid.ofRows
private theorem box17503_8_gram581_run16_eq : (box17503_8_gram581_run8.bind (run row17503Orientation.signs 8 0xa521a29021305120a210321032a921a95098927690769543605297a154a193816571a2517251a941703121a061a991a8)) = box17503_8_gram581_run16 := by decide +kernel

private def box17503_8_gram581_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram581_run16.bind (run row17503Orientation.signs 8 0xa521a29021305120a210321032a921a95098927690769543605297a154a19381))).map Grid.toRows)
private def box17503_8_gram581_run24 : Option (Grid 11) := box17503_8_gram581_run24Rows.map Grid.ofRows
private theorem box17503_8_gram581_run24_eq : (box17503_8_gram581_run16.bind (run row17503Orientation.signs 8 0xa521a29021305120a210321032a921a95098927690769543605297a154a19381)) = box17503_8_gram581_run24 := by decide +kernel

private def box17503_8_gram581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram581_run24.bind (run row17503Orientation.signs 8 0xa521a29021305120a210321032a921a9))).map Grid.toRows)
private def box17503_8_gram581_run32 : Option (Grid 11) := box17503_8_gram581_run32Rows.map Grid.ofRows
private theorem box17503_8_gram581_run32_eq : (box17503_8_gram581_run24.bind (run row17503Orientation.signs 8 0xa521a29021305120a210321032a921a9)) = box17503_8_gram581_run32 := by decide +kernel

private theorem box17503_8_gram581_run : box17503_8_gram579_right.bind (run row17503Orientation.signs 40 0xa521a29021305120a210321032a921a95098927690769543605297a154a193816571a2517251a941703121a061a991a851a850a85198a09895a37183504387a1a981a38193814381a081908140818031) = box17503_8_gram581_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa521a29021305120a210321032a921a95098927690769543605297a154a193816571a2517251a941703121a061a991a851a850a85198a09895a37183504387a1a981a38193814381a081908140818031 box17503_8_gram581_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa521a29021305120a210321032a921a95098927690769543605297a154a193816571a2517251a941703121a061a991a851a850a85198a09895a37183504387a1 box17503_8_gram581_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa521a29021305120a210321032a921a95098927690769543605297a154a193816571a2517251a941703121a061a991a8 box17503_8_gram581_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa521a29021305120a210321032a921a95098927690769543605297a154a19381 box17503_8_gram581_run24_eq (box17503_8_gram581_run32_eq))))

def box17503_8_gram581 : Tree 11 := .close 40 0xa521a29021305120a210321032a921a95098927690769543605297a154a193816571a2517251a941703121a061a991a851a850a85198a09895a37183504387a1a981a38193814381a081908140818031
private theorem box17503_8_gram581_checked : box17503_8_gram581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram579_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram581_run (by decide +kernel)

def box17503_8_gram579 : Tree 11 := .split 21 0x53a8a385619475a1519864a795a374a19381a371a941903175a853a891a891a47483718387a184a1a381 1 8 (136899671002453) box17503_8_gram580 box17503_8_gram581
private theorem box17503_8_gram579_checked : box17503_8_gram579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram575_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram579_run box17503_8_gram579_left_eq box17503_8_gram579_right_eq box17503_8_gram580_checked box17503_8_gram581_checked

def box17503_8_gram575 : Tree 11 := .split 0 0x0 1 10 (109726581454583) box17503_8_gram576 box17503_8_gram579
private theorem box17503_8_gram575_checked : box17503_8_gram575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram569_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram575_run box17503_8_gram575_left_eq box17503_8_gram575_right_eq box17503_8_gram576_checked box17503_8_gram579_checked

def box17503_8_gram569 : Tree 11 := .split 6 0x90839381438191a8a0818031 8 10 (-160217974637285) box17503_8_gram570 box17503_8_gram575
private theorem box17503_8_gram569_checked : box17503_8_gram569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram567_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram569_run box17503_8_gram569_left_eq box17503_8_gram569_right_eq box17503_8_gram570_checked box17503_8_gram575_checked

def box17503_8_gram567 : Tree 11 := .split 2 0x82a5a285 1 8 (124662301298082) box17503_8_gram568 box17503_8_gram569
private theorem box17503_8_gram567_checked : box17503_8_gram567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram563_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram567_run box17503_8_gram567_left_eq box17503_8_gram567_right_eq box17503_8_gram568_checked box17503_8_gram569_checked

def box17503_8_gram563 : Tree 11 := .split 1 0x84a1 8 10 (-172840822932960) box17503_8_gram564 box17503_8_gram567
private theorem box17503_8_gram563_checked : box17503_8_gram563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram562_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram563_run box17503_8_gram563_left_eq box17503_8_gram563_right_eq box17503_8_gram564_checked box17503_8_gram567_checked

private def box17503_8_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram562_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_8_gram582_run0 : Option (Grid 11) := box17503_8_gram582_run0Rows.map Grid.ofRows
private theorem box17503_8_gram582_run0_eq : (box17503_8_gram562_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_8_gram582_run0 := by decide +kernel

private theorem box17503_8_gram582_run : box17503_8_gram562_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_8_gram582_run0 :=
  box17503_8_gram582_run0_eq

private def box17503_8_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram582_run0 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram582_left : Option (Grid 11) := box17503_8_gram582_leftRows.map Grid.ofRows
private theorem box17503_8_gram582_left_eq : splitChild? row17503Orientation.signs box17503_8_gram582_run0 0 0 8 10 (-172840822932960) false = box17503_8_gram582_left := by decide +kernel

private def box17503_8_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram582_run0 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram582_right : Option (Grid 11) := box17503_8_gram582_rightRows.map Grid.ofRows
private theorem box17503_8_gram582_right_eq : splitChild? row17503Orientation.signs box17503_8_gram582_run0 0 0 8 10 (-172840822932960) true = box17503_8_gram582_right := by decide +kernel

private def box17503_8_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram582_left.bind (run row17503Orientation.signs 8 0xa852a27182717261218081a96194718387a1a941803121a064a981a9a098a194a0819081a9419031803181a991a8a981))).map Grid.toRows)
private def box17503_8_gram583_run0 : Option (Grid 11) := box17503_8_gram583_run0Rows.map Grid.ofRows
private theorem box17503_8_gram583_run0_eq : (box17503_8_gram582_left.bind (run row17503Orientation.signs 8 0xa852a27182717261218081a96194718387a1a941803121a064a981a9a098a194a0819081a9419031803181a991a8a981)) = box17503_8_gram583_run0 := by decide +kernel

private def box17503_8_gram583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram583_run0.bind (run row17503Orientation.signs 8 0xa852a27182717261218081a96194718387a1a941803121a064a981a9a098a194))).map Grid.toRows)
private def box17503_8_gram583_run8 : Option (Grid 11) := box17503_8_gram583_run8Rows.map Grid.ofRows
private theorem box17503_8_gram583_run8_eq : (box17503_8_gram583_run0.bind (run row17503Orientation.signs 8 0xa852a27182717261218081a96194718387a1a941803121a064a981a9a098a194)) = box17503_8_gram583_run8 := by decide +kernel

private def box17503_8_gram583_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram583_run8.bind (run row17503Orientation.signs 8 0xa852a27182717261218081a961947183))).map Grid.toRows)
private def box17503_8_gram583_run16 : Option (Grid 11) := box17503_8_gram583_run16Rows.map Grid.ofRows
private theorem box17503_8_gram583_run16_eq : (box17503_8_gram583_run8.bind (run row17503Orientation.signs 8 0xa852a27182717261218081a961947183)) = box17503_8_gram583_run16 := by decide +kernel

private theorem box17503_8_gram583_run : box17503_8_gram582_left.bind (run row17503Orientation.signs 24 0xa852a27182717261218081a96194718387a1a941803121a064a981a9a098a194a0819081a9419031803181a991a8a981) = box17503_8_gram583_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa852a27182717261218081a96194718387a1a941803121a064a981a9a098a194a0819081a9419031803181a991a8a981 box17503_8_gram583_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa852a27182717261218081a96194718387a1a941803121a064a981a9a098a194 box17503_8_gram583_run8_eq (box17503_8_gram583_run16_eq))

def box17503_8_gram583 : Tree 11 := .close 24 0xa852a27182717261218081a96194718387a1a941803121a064a981a9a098a194a0819081a9419031803181a991a8a981
private theorem box17503_8_gram583_checked : box17503_8_gram583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram582_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram583_run (by decide +kernel)

private def box17503_8_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram582_right.bind (run row17503Orientation.signs 4 0x9031a385938191a8))).map Grid.toRows)
private def box17503_8_gram584_run0 : Option (Grid 11) := box17503_8_gram584_run0Rows.map Grid.ofRows
private theorem box17503_8_gram584_run0_eq : (box17503_8_gram582_right.bind (run row17503Orientation.signs 4 0x9031a385938191a8)) = box17503_8_gram584_run0 := by decide +kernel

private theorem box17503_8_gram584_run : box17503_8_gram582_right.bind (run row17503Orientation.signs 4 0x9031a385938191a8) = box17503_8_gram584_run0 :=
  box17503_8_gram584_run0_eq

private def box17503_8_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram584_run0 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram584_left : Option (Grid 11) := box17503_8_gram584_leftRows.map Grid.ofRows
private theorem box17503_8_gram584_left_eq : splitChild? row17503Orientation.signs box17503_8_gram584_run0 0 0 1 8 (124662301298082) false = box17503_8_gram584_left := by decide +kernel

private def box17503_8_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram584_run0 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram584_right : Option (Grid 11) := box17503_8_gram584_rightRows.map Grid.ofRows
private theorem box17503_8_gram584_right_eq : splitChild? row17503Orientation.signs box17503_8_gram584_run0 0 0 1 8 (124662301298082) true = box17503_8_gram584_right := by decide +kernel

private def box17503_8_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram584_left.bind (run row17503Orientation.signs 8 0xa2717261a2856194718387a291a272a172618231872121806120321064a9729682a5a285619491a2a692a94182312180321064a9a28591a2a69292a18231218082a5a28582313210a9802180a08190818031))).map Grid.toRows)
private def box17503_8_gram585_run0 : Option (Grid 11) := box17503_8_gram585_run0Rows.map Grid.ofRows
private theorem box17503_8_gram585_run0_eq : (box17503_8_gram584_left.bind (run row17503Orientation.signs 8 0xa2717261a2856194718387a291a272a172618231872121806120321064a9729682a5a285619491a2a692a94182312180321064a9a28591a2a69292a18231218082a5a28582313210a9802180a08190818031)) = box17503_8_gram585_run0 := by decide +kernel

private def box17503_8_gram585_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram585_run0.bind (run row17503Orientation.signs 8 0xa2717261a2856194718387a291a272a172618231872121806120321064a9729682a5a285619491a2a692a94182312180321064a9a28591a2a69292a18231218082a5))).map Grid.toRows)
private def box17503_8_gram585_run8 : Option (Grid 11) := box17503_8_gram585_run8Rows.map Grid.ofRows
private theorem box17503_8_gram585_run8_eq : (box17503_8_gram585_run0.bind (run row17503Orientation.signs 8 0xa2717261a2856194718387a291a272a172618231872121806120321064a9729682a5a285619491a2a692a94182312180321064a9a28591a2a69292a18231218082a5)) = box17503_8_gram585_run8 := by decide +kernel

private def box17503_8_gram585_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram585_run8.bind (run row17503Orientation.signs 8 0xa2717261a2856194718387a291a272a172618231872121806120321064a9729682a5a285619491a2a692a941823121803210))).map Grid.toRows)
private def box17503_8_gram585_run16 : Option (Grid 11) := box17503_8_gram585_run16Rows.map Grid.ofRows
private theorem box17503_8_gram585_run16_eq : (box17503_8_gram585_run8.bind (run row17503Orientation.signs 8 0xa2717261a2856194718387a291a272a172618231872121806120321064a9729682a5a285619491a2a692a941823121803210)) = box17503_8_gram585_run16 := by decide +kernel

private def box17503_8_gram585_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram585_run16.bind (run row17503Orientation.signs 8 0xa2717261a2856194718387a291a272a172618231872121806120321064a9729682a5))).map Grid.toRows)
private def box17503_8_gram585_run24 : Option (Grid 11) := box17503_8_gram585_run24Rows.map Grid.ofRows
private theorem box17503_8_gram585_run24_eq : (box17503_8_gram585_run16.bind (run row17503Orientation.signs 8 0xa2717261a2856194718387a291a272a172618231872121806120321064a9729682a5)) = box17503_8_gram585_run24 := by decide +kernel

private def box17503_8_gram585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram585_run24.bind (run row17503Orientation.signs 8 0xa2717261a2856194718387a291a272a17261))).map Grid.toRows)
private def box17503_8_gram585_run32 : Option (Grid 11) := box17503_8_gram585_run32Rows.map Grid.ofRows
private theorem box17503_8_gram585_run32_eq : (box17503_8_gram585_run24.bind (run row17503Orientation.signs 8 0xa2717261a2856194718387a291a272a17261)) = box17503_8_gram585_run32 := by decide +kernel

private def box17503_8_gram585_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram585_run32.bind (run row17503Orientation.signs 1 0xa271))).map Grid.toRows)
private def box17503_8_gram585_run40 : Option (Grid 11) := box17503_8_gram585_run40Rows.map Grid.ofRows
private theorem box17503_8_gram585_run40_eq : (box17503_8_gram585_run32.bind (run row17503Orientation.signs 1 0xa271)) = box17503_8_gram585_run40 := by decide +kernel

private theorem box17503_8_gram585_run : box17503_8_gram584_left.bind (run row17503Orientation.signs 41 0xa2717261a2856194718387a291a272a172618231872121806120321064a9729682a5a285619491a2a692a94182312180321064a9a28591a2a69292a18231218082a5a28582313210a9802180a08190818031) = box17503_8_gram585_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa2717261a2856194718387a291a272a172618231872121806120321064a9729682a5a285619491a2a692a94182312180321064a9a28591a2a69292a18231218082a5a28582313210a9802180a08190818031 box17503_8_gram585_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa2717261a2856194718387a291a272a172618231872121806120321064a9729682a5a285619491a2a692a94182312180321064a9a28591a2a69292a18231218082a5 box17503_8_gram585_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa2717261a2856194718387a291a272a172618231872121806120321064a9729682a5a285619491a2a692a941823121803210 box17503_8_gram585_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa2717261a2856194718387a291a272a172618231872121806120321064a9729682a5 box17503_8_gram585_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa2717261a2856194718387a291a272a17261 box17503_8_gram585_run32_eq (box17503_8_gram585_run40_eq)))))

def box17503_8_gram585 : Tree 11 := .close 41 0xa2717261a2856194718387a291a272a172618231872121806120321064a9729682a5a285619491a2a692a94182312180321064a9a28591a2a69292a18231218082a5a28582313210a9802180a08190818031
private theorem box17503_8_gram585_checked : box17503_8_gram585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram584_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram585_run (by decide +kernel)

private def box17503_8_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram584_right.bind (run row17503Orientation.signs 8 0x9085906250626052608165718690613050986084906260528671657163716194648060845043605275a18671657153a85198a385619495a3504375a1403164a961a953a85198a38595a354a354a193814381a371a94175a853a891a851a8718387a184a192a1a981a38190818031))).map Grid.toRows)
private def box17503_8_gram586_run0 : Option (Grid 11) := box17503_8_gram586_run0Rows.map Grid.ofRows
private theorem box17503_8_gram586_run0_eq : (box17503_8_gram584_right.bind (run row17503Orientation.signs 8 0x9085906250626052608165718690613050986084906260528671657163716194648060845043605275a18671657153a85198a385619495a3504375a1403164a961a953a85198a38595a354a354a193814381a371a94175a853a891a851a8718387a184a192a1a981a38190818031)) = box17503_8_gram586_run0 := by decide +kernel

private def box17503_8_gram586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram586_run0.bind (run row17503Orientation.signs 8 0x9085906250626052608165718690613050986084906260528671657163716194648060845043605275a18671657153a85198a385619495a3504375a1403164a961a953a85198a38595a354a354a193814381a371a94175a853a891a851a8))).map Grid.toRows)
private def box17503_8_gram586_run8 : Option (Grid 11) := box17503_8_gram586_run8Rows.map Grid.ofRows
private theorem box17503_8_gram586_run8_eq : (box17503_8_gram586_run0.bind (run row17503Orientation.signs 8 0x9085906250626052608165718690613050986084906260528671657163716194648060845043605275a18671657153a85198a385619495a3504375a1403164a961a953a85198a38595a354a354a193814381a371a94175a853a891a851a8)) = box17503_8_gram586_run8 := by decide +kernel

private def box17503_8_gram586_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram586_run8.bind (run row17503Orientation.signs 8 0x9085906250626052608165718690613050986084906260528671657163716194648060845043605275a18671657153a85198a385619495a3504375a1403164a961a953a85198a38595a354a354a1))).map Grid.toRows)
private def box17503_8_gram586_run16 : Option (Grid 11) := box17503_8_gram586_run16Rows.map Grid.ofRows
private theorem box17503_8_gram586_run16_eq : (box17503_8_gram586_run8.bind (run row17503Orientation.signs 8 0x9085906250626052608165718690613050986084906260528671657163716194648060845043605275a18671657153a85198a385619495a3504375a1403164a961a953a85198a38595a354a354a1)) = box17503_8_gram586_run16 := by decide +kernel

private def box17503_8_gram586_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram586_run16.bind (run row17503Orientation.signs 8 0x9085906250626052608165718690613050986084906260528671657163716194648060845043605275a18671657153a85198a385619495a3504375a14031))).map Grid.toRows)
private def box17503_8_gram586_run24 : Option (Grid 11) := box17503_8_gram586_run24Rows.map Grid.ofRows
private theorem box17503_8_gram586_run24_eq : (box17503_8_gram586_run16.bind (run row17503Orientation.signs 8 0x9085906250626052608165718690613050986084906260528671657163716194648060845043605275a18671657153a85198a385619495a3504375a14031)) = box17503_8_gram586_run24 := by decide +kernel

private def box17503_8_gram586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram586_run24.bind (run row17503Orientation.signs 8 0x9085906250626052608165718690613050986084906260528671657163716194648060845043605275a186716571))).map Grid.toRows)
private def box17503_8_gram586_run32 : Option (Grid 11) := box17503_8_gram586_run32Rows.map Grid.ofRows
private theorem box17503_8_gram586_run32_eq : (box17503_8_gram586_run24.bind (run row17503Orientation.signs 8 0x9085906250626052608165718690613050986084906260528671657163716194648060845043605275a186716571)) = box17503_8_gram586_run32 := by decide +kernel

private def box17503_8_gram586_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram586_run32.bind (run row17503Orientation.signs 8 0x908590625062605260816571869061305098608490626052867165716371))).map Grid.toRows)
private def box17503_8_gram586_run40 : Option (Grid 11) := box17503_8_gram586_run40Rows.map Grid.ofRows
private theorem box17503_8_gram586_run40_eq : (box17503_8_gram586_run32.bind (run row17503Orientation.signs 8 0x908590625062605260816571869061305098608490626052867165716371)) = box17503_8_gram586_run40 := by decide +kernel

private def box17503_8_gram586_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram586_run40.bind (run row17503Orientation.signs 7 0x9085906250626052608165718690))).map Grid.toRows)
private def box17503_8_gram586_run48 : Option (Grid 11) := box17503_8_gram586_run48Rows.map Grid.ofRows
private theorem box17503_8_gram586_run48_eq : (box17503_8_gram586_run40.bind (run row17503Orientation.signs 7 0x9085906250626052608165718690)) = box17503_8_gram586_run48 := by decide +kernel

private theorem box17503_8_gram586_run : box17503_8_gram584_right.bind (run row17503Orientation.signs 55 0x9085906250626052608165718690613050986084906260528671657163716194648060845043605275a18671657153a85198a385619495a3504375a1403164a961a953a85198a38595a354a354a193814381a371a94175a853a891a851a8718387a184a192a1a981a38190818031) = box17503_8_gram586_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x9085906250626052608165718690613050986084906260528671657163716194648060845043605275a18671657153a85198a385619495a3504375a1403164a961a953a85198a38595a354a354a193814381a371a94175a853a891a851a8718387a184a192a1a981a38190818031 box17503_8_gram586_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x9085906250626052608165718690613050986084906260528671657163716194648060845043605275a18671657153a85198a385619495a3504375a1403164a961a953a85198a38595a354a354a193814381a371a94175a853a891a851a8 box17503_8_gram586_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x9085906250626052608165718690613050986084906260528671657163716194648060845043605275a18671657153a85198a385619495a3504375a1403164a961a953a85198a38595a354a354a1 box17503_8_gram586_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x9085906250626052608165718690613050986084906260528671657163716194648060845043605275a18671657153a85198a385619495a3504375a14031 box17503_8_gram586_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x9085906250626052608165718690613050986084906260528671657163716194648060845043605275a186716571 box17503_8_gram586_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x908590625062605260816571869061305098608490626052867165716371 box17503_8_gram586_run40_eq (box17503_8_gram586_run48_eq))))))

def box17503_8_gram586 : Tree 11 := .close 55 0x9085906250626052608165718690613050986084906260528671657163716194648060845043605275a18671657153a85198a385619495a3504375a1403164a961a953a85198a38595a354a354a193814381a371a94175a853a891a851a8718387a184a192a1a981a38190818031
private theorem box17503_8_gram586_checked : box17503_8_gram586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram584_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram586_run (by decide +kernel)

def box17503_8_gram584 : Tree 11 := .split 4 0x9031a385938191a8 1 8 (124662301298082) box17503_8_gram585 box17503_8_gram586
private theorem box17503_8_gram584_checked : box17503_8_gram584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram582_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram584_run box17503_8_gram584_left_eq box17503_8_gram584_right_eq box17503_8_gram585_checked box17503_8_gram586_checked

def box17503_8_gram582 : Tree 11 := .split 2 0x91a451a4 8 10 (-172840822932960) box17503_8_gram583 box17503_8_gram584
private theorem box17503_8_gram582_checked : box17503_8_gram582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram562_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram582_run box17503_8_gram582_left_eq box17503_8_gram582_right_eq box17503_8_gram583_checked box17503_8_gram584_checked

def box17503_8_gram562 : Tree 11 := .split 1 0x8031 1 10 (122349429750258) box17503_8_gram563 box17503_8_gram582
theorem box17503_8_gram562_checked : box17503_8_gram562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram561_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram562_run box17503_8_gram562_left_eq box17503_8_gram562_right_eq box17503_8_gram563_checked box17503_8_gram582_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

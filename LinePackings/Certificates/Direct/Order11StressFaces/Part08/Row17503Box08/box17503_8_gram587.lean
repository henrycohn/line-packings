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
private def box17503_8_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram561_right.bind (run row17503Orientation.signs 4 0x903191a8a0818431))).map Grid.toRows)
private def box17503_8_gram587_run0 : Option (Grid 11) := box17503_8_gram587_run0Rows.map Grid.ofRows
private theorem box17503_8_gram587_run0_eq : (box17503_8_gram561_right.bind (run row17503Orientation.signs 4 0x903191a8a0818431)) = box17503_8_gram587_run0 := by decide +kernel

private theorem box17503_8_gram587_run : box17503_8_gram561_right.bind (run row17503Orientation.signs 4 0x903191a8a0818431) = box17503_8_gram587_run0 :=
  box17503_8_gram587_run0_eq

private def box17503_8_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram587_run0 0 0 1 10 (122349429750258) false).map Grid.toRows)
private def box17503_8_gram587_left : Option (Grid 11) := box17503_8_gram587_leftRows.map Grid.ofRows
private theorem box17503_8_gram587_left_eq : splitChild? row17503Orientation.signs box17503_8_gram587_run0 0 0 1 10 (122349429750258) false = box17503_8_gram587_left := by decide +kernel

private def box17503_8_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram587_run0 0 0 1 10 (122349429750258) true).map Grid.toRows)
private def box17503_8_gram587_right : Option (Grid 11) := box17503_8_gram587_rightRows.map Grid.ofRows
private theorem box17503_8_gram587_right_eq : splitChild? row17503Orientation.signs box17503_8_gram587_run0 0 0 1 10 (122349429750258) true = box17503_8_gram587_right := by decide +kernel

private def box17503_8_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram587_left.bind (run row17503Orientation.signs 2 0x90a1a941))).map Grid.toRows)
private def box17503_8_gram588_run0 : Option (Grid 11) := box17503_8_gram588_run0Rows.map Grid.ofRows
private theorem box17503_8_gram588_run0_eq : (box17503_8_gram587_left.bind (run row17503Orientation.signs 2 0x90a1a941)) = box17503_8_gram588_run0 := by decide +kernel

private theorem box17503_8_gram588_run : box17503_8_gram587_left.bind (run row17503Orientation.signs 2 0x90a1a941) = box17503_8_gram588_run0 :=
  box17503_8_gram588_run0_eq

private def box17503_8_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram588_run0 0 0 8 10 (-172840822932960) false).map Grid.toRows)
private def box17503_8_gram588_left : Option (Grid 11) := box17503_8_gram588_leftRows.map Grid.ofRows
private theorem box17503_8_gram588_left_eq : splitChild? row17503Orientation.signs box17503_8_gram588_run0 0 0 8 10 (-172840822932960) false = box17503_8_gram588_left := by decide +kernel

private def box17503_8_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram588_run0 0 0 8 10 (-172840822932960) true).map Grid.toRows)
private def box17503_8_gram588_right : Option (Grid 11) := box17503_8_gram588_rightRows.map Grid.ofRows
private theorem box17503_8_gram588_right_eq : splitChild? row17503Orientation.signs box17503_8_gram588_run0 0 0 8 10 (-172840822932960) true = box17503_8_gram588_right := by decide +kernel

private def box17503_8_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram588_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_8_gram589_run0 : Option (Grid 11) := box17503_8_gram589_run0Rows.map Grid.ofRows
private theorem box17503_8_gram589_run0_eq : (box17503_8_gram588_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_8_gram589_run0 := by decide +kernel

private theorem box17503_8_gram589_run : box17503_8_gram588_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_8_gram589_run0 :=
  box17503_8_gram589_run0_eq

def box17503_8_gram589 : Tree 11 := .close 1 0xa081
private theorem box17503_8_gram589_checked : box17503_8_gram589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram588_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram589_run (by decide +kernel)

private theorem box17503_8_gram590_run : box17503_8_gram588_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram588_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram588_right

private def box17503_8_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram588_right 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram590_left : Option (Grid 11) := box17503_8_gram590_leftRows.map Grid.ofRows
private theorem box17503_8_gram590_left_eq : splitChild? row17503Orientation.signs box17503_8_gram588_right 0 0 1 8 (173611780115567) false = box17503_8_gram590_left := by decide +kernel

private def box17503_8_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram588_right 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram590_right : Option (Grid 11) := box17503_8_gram590_rightRows.map Grid.ofRows
private theorem box17503_8_gram590_right_eq : splitChild? row17503Orientation.signs box17503_8_gram588_right 0 0 1 8 (173611780115567) true = box17503_8_gram590_right := by decide +kernel

private def box17503_8_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram590_left.bind (run row17503Orientation.signs 8 0x40314381a371718387a184a19381a08190818031))).map Grid.toRows)
private def box17503_8_gram591_run0 : Option (Grid 11) := box17503_8_gram591_run0Rows.map Grid.ofRows
private theorem box17503_8_gram591_run0_eq : (box17503_8_gram590_left.bind (run row17503Orientation.signs 8 0x40314381a371718387a184a19381a08190818031)) = box17503_8_gram591_run0 := by decide +kernel

private def box17503_8_gram591_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram591_run0.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box17503_8_gram591_run8 : Option (Grid 11) := box17503_8_gram591_run8Rows.map Grid.ofRows
private theorem box17503_8_gram591_run8_eq : (box17503_8_gram591_run0.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_8_gram591_run8 := by decide +kernel

private theorem box17503_8_gram591_run : box17503_8_gram590_left.bind (run row17503Orientation.signs 10 0x40314381a371718387a184a19381a08190818031) = box17503_8_gram591_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x40314381a371718387a184a19381a08190818031 box17503_8_gram591_run0_eq (box17503_8_gram591_run8_eq)

private def box17503_8_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram591_run8 0 0 8 10 (-160217974637285) false).map Grid.toRows)
private def box17503_8_gram591_left : Option (Grid 11) := box17503_8_gram591_leftRows.map Grid.ofRows
private theorem box17503_8_gram591_left_eq : splitChild? row17503Orientation.signs box17503_8_gram591_run8 0 0 8 10 (-160217974637285) false = box17503_8_gram591_left := by decide +kernel

private def box17503_8_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram591_run8 0 0 8 10 (-160217974637285) true).map Grid.toRows)
private def box17503_8_gram591_right : Option (Grid 11) := box17503_8_gram591_rightRows.map Grid.ofRows
private theorem box17503_8_gram591_right_eq : splitChild? row17503Orientation.signs box17503_8_gram591_run8 0 0 8 10 (-160217974637285) true = box17503_8_gram591_right := by decide +kernel

private def box17503_8_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram591_left.bind (run row17503Orientation.signs 8 0xa210a0962176619460846052a67186716571725121a064805198a098509861946052867165719031503164a961a995a853a8a3985198a697619495a39381a941934164a975a853a891a851a887a1a981a381a081))).map Grid.toRows)
private def box17503_8_gram592_run0 : Option (Grid 11) := box17503_8_gram592_run0Rows.map Grid.ofRows
private theorem box17503_8_gram592_run0_eq : (box17503_8_gram591_left.bind (run row17503Orientation.signs 8 0xa210a0962176619460846052a67186716571725121a064805198a098509861946052867165719031503164a961a995a853a8a3985198a697619495a39381a941934164a975a853a891a851a887a1a981a381a081)) = box17503_8_gram592_run0 := by decide +kernel

private def box17503_8_gram592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram592_run0.bind (run row17503Orientation.signs 8 0xa210a0962176619460846052a67186716571725121a064805198a098509861946052867165719031503164a961a995a853a8a3985198a697619495a39381a941934164a9))).map Grid.toRows)
private def box17503_8_gram592_run8 : Option (Grid 11) := box17503_8_gram592_run8Rows.map Grid.ofRows
private theorem box17503_8_gram592_run8_eq : (box17503_8_gram592_run0.bind (run row17503Orientation.signs 8 0xa210a0962176619460846052a67186716571725121a064805198a098509861946052867165719031503164a961a995a853a8a3985198a697619495a39381a941934164a9)) = box17503_8_gram592_run8 := by decide +kernel

private def box17503_8_gram592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram592_run8.bind (run row17503Orientation.signs 8 0xa210a0962176619460846052a67186716571725121a064805198a098509861946052867165719031503164a961a995a853a8a398))).map Grid.toRows)
private def box17503_8_gram592_run16 : Option (Grid 11) := box17503_8_gram592_run16Rows.map Grid.ofRows
private theorem box17503_8_gram592_run16_eq : (box17503_8_gram592_run8.bind (run row17503Orientation.signs 8 0xa210a0962176619460846052a67186716571725121a064805198a098509861946052867165719031503164a961a995a853a8a398)) = box17503_8_gram592_run16 := by decide +kernel

private def box17503_8_gram592_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram592_run16.bind (run row17503Orientation.signs 8 0xa210a0962176619460846052a67186716571725121a064805198a0985098619460528671))).map Grid.toRows)
private def box17503_8_gram592_run24 : Option (Grid 11) := box17503_8_gram592_run24Rows.map Grid.ofRows
private theorem box17503_8_gram592_run24_eq : (box17503_8_gram592_run16.bind (run row17503Orientation.signs 8 0xa210a0962176619460846052a67186716571725121a064805198a0985098619460528671)) = box17503_8_gram592_run24 := by decide +kernel

private def box17503_8_gram592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram592_run24.bind (run row17503Orientation.signs 8 0xa210a0962176619460846052a671867165717251))).map Grid.toRows)
private def box17503_8_gram592_run32 : Option (Grid 11) := box17503_8_gram592_run32Rows.map Grid.ofRows
private theorem box17503_8_gram592_run32_eq : (box17503_8_gram592_run24.bind (run row17503Orientation.signs 8 0xa210a0962176619460846052a671867165717251)) = box17503_8_gram592_run32 := by decide +kernel

private def box17503_8_gram592_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram592_run32.bind (run row17503Orientation.signs 2 0xa210a096))).map Grid.toRows)
private def box17503_8_gram592_run40 : Option (Grid 11) := box17503_8_gram592_run40Rows.map Grid.ofRows
private theorem box17503_8_gram592_run40_eq : (box17503_8_gram592_run32.bind (run row17503Orientation.signs 2 0xa210a096)) = box17503_8_gram592_run40 := by decide +kernel

private theorem box17503_8_gram592_run : box17503_8_gram591_left.bind (run row17503Orientation.signs 42 0xa210a0962176619460846052a67186716571725121a064805198a098509861946052867165719031503164a961a995a853a8a3985198a697619495a39381a941934164a975a853a891a851a887a1a981a381a081) = box17503_8_gram592_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa210a0962176619460846052a67186716571725121a064805198a098509861946052867165719031503164a961a995a853a8a3985198a697619495a39381a941934164a975a853a891a851a887a1a981a381a081 box17503_8_gram592_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa210a0962176619460846052a67186716571725121a064805198a098509861946052867165719031503164a961a995a853a8a3985198a697619495a39381a941934164a9 box17503_8_gram592_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa210a0962176619460846052a67186716571725121a064805198a098509861946052867165719031503164a961a995a853a8a398 box17503_8_gram592_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa210a0962176619460846052a67186716571725121a064805198a0985098619460528671 box17503_8_gram592_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa210a0962176619460846052a671867165717251 box17503_8_gram592_run32_eq (box17503_8_gram592_run40_eq)))))

def box17503_8_gram592 : Tree 11 := .close 42 0xa210a0962176619460846052a67186716571725121a064805198a098509861946052867165719031503164a961a995a853a8a3985198a697619495a39381a941934164a975a853a891a851a887a1a981a381a081
private theorem box17503_8_gram592_checked : box17503_8_gram592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram591_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram592_run (by decide +kernel)

private def box17503_8_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram591_right.bind (run row17503Orientation.signs 4 0x53a8a38553a851a8))).map Grid.toRows)
private def box17503_8_gram593_run0 : Option (Grid 11) := box17503_8_gram593_run0Rows.map Grid.ofRows
private theorem box17503_8_gram593_run0_eq : (box17503_8_gram591_right.bind (run row17503Orientation.signs 4 0x53a8a38553a851a8)) = box17503_8_gram593_run0 := by decide +kernel

private theorem box17503_8_gram593_run : box17503_8_gram591_right.bind (run row17503Orientation.signs 4 0x53a8a38553a851a8) = box17503_8_gram593_run0 :=
  box17503_8_gram593_run0_eq

private def box17503_8_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram593_run0 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram593_left : Option (Grid 11) := box17503_8_gram593_leftRows.map Grid.ofRows
private theorem box17503_8_gram593_left_eq : splitChild? row17503Orientation.signs box17503_8_gram593_run0 0 0 1 10 (109726581454583) false = box17503_8_gram593_left := by decide +kernel

private def box17503_8_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram593_run0 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram593_right : Option (Grid 11) := box17503_8_gram593_rightRows.map Grid.ofRows
private theorem box17503_8_gram593_right_eq : splitChild? row17503Orientation.signs box17503_8_gram593_run0 0 0 1 10 (109726581454583) true = box17503_8_gram593_right := by decide +kernel

private def box17503_8_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram593_left.bind (run row17503Orientation.signs 8 0x6520651061a960a951985098907670a5a085954350435062605275a154a160a1a6716571612061a9519895435043605275a154a1a671657121a061a953a85198a3859543504375a154a1a671a041403151986194954354a1438164a961a953a851a85198a697954397a184a154a140a1a371a941))).map Grid.toRows)
private def box17503_8_gram594_run0 : Option (Grid 11) := box17503_8_gram594_run0Rows.map Grid.ofRows
private theorem box17503_8_gram594_run0_eq : (box17503_8_gram593_left.bind (run row17503Orientation.signs 8 0x6520651061a960a951985098907670a5a085954350435062605275a154a160a1a6716571612061a9519895435043605275a154a1a671657121a061a953a85198a3859543504375a154a1a671a041403151986194954354a1438164a961a953a851a85198a697954397a184a154a140a1a371a941)) = box17503_8_gram594_run0 := by decide +kernel

private def box17503_8_gram594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram594_run0.bind (run row17503Orientation.signs 8 0x6520651061a960a951985098907670a5a085954350435062605275a154a160a1a6716571612061a9519895435043605275a154a1a671657121a061a953a85198a3859543504375a154a1a671a041403151986194954354a1438164a961a953a851a85198))).map Grid.toRows)
private def box17503_8_gram594_run8 : Option (Grid 11) := box17503_8_gram594_run8Rows.map Grid.ofRows
private theorem box17503_8_gram594_run8_eq : (box17503_8_gram594_run0.bind (run row17503Orientation.signs 8 0x6520651061a960a951985098907670a5a085954350435062605275a154a160a1a6716571612061a9519895435043605275a154a1a671657121a061a953a85198a3859543504375a154a1a671a041403151986194954354a1438164a961a953a851a85198)) = box17503_8_gram594_run8 := by decide +kernel

private def box17503_8_gram594_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram594_run8.bind (run row17503Orientation.signs 8 0x6520651061a960a951985098907670a5a085954350435062605275a154a160a1a6716571612061a9519895435043605275a154a1a671657121a061a953a85198a3859543504375a154a1a671a041403151986194))).map Grid.toRows)
private def box17503_8_gram594_run16 : Option (Grid 11) := box17503_8_gram594_run16Rows.map Grid.ofRows
private theorem box17503_8_gram594_run16_eq : (box17503_8_gram594_run8.bind (run row17503Orientation.signs 8 0x6520651061a960a951985098907670a5a085954350435062605275a154a160a1a6716571612061a9519895435043605275a154a1a671657121a061a953a85198a3859543504375a154a1a671a041403151986194)) = box17503_8_gram594_run16 := by decide +kernel

private def box17503_8_gram594_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram594_run16.bind (run row17503Orientation.signs 8 0x6520651061a960a951985098907670a5a085954350435062605275a154a160a1a6716571612061a9519895435043605275a154a1a671657121a061a953a85198a3859543))).map Grid.toRows)
private def box17503_8_gram594_run24 : Option (Grid 11) := box17503_8_gram594_run24Rows.map Grid.ofRows
private theorem box17503_8_gram594_run24_eq : (box17503_8_gram594_run16.bind (run row17503Orientation.signs 8 0x6520651061a960a951985098907670a5a085954350435062605275a154a160a1a6716571612061a9519895435043605275a154a1a671657121a061a953a85198a3859543)) = box17503_8_gram594_run24 := by decide +kernel

private def box17503_8_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram594_run24.bind (run row17503Orientation.signs 8 0x6520651061a960a951985098907670a5a085954350435062605275a154a160a1a6716571612061a9519895435043605275a154a1))).map Grid.toRows)
private def box17503_8_gram594_run32 : Option (Grid 11) := box17503_8_gram594_run32Rows.map Grid.ofRows
private theorem box17503_8_gram594_run32_eq : (box17503_8_gram594_run24.bind (run row17503Orientation.signs 8 0x6520651061a960a951985098907670a5a085954350435062605275a154a160a1a6716571612061a9519895435043605275a154a1)) = box17503_8_gram594_run32 := by decide +kernel

private def box17503_8_gram594_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram594_run32.bind (run row17503Orientation.signs 8 0x6520651061a960a951985098907670a5a085954350435062605275a154a160a1a6716571))).map Grid.toRows)
private def box17503_8_gram594_run40 : Option (Grid 11) := box17503_8_gram594_run40Rows.map Grid.ofRows
private theorem box17503_8_gram594_run40_eq : (box17503_8_gram594_run32.bind (run row17503Orientation.signs 8 0x6520651061a960a951985098907670a5a085954350435062605275a154a160a1a6716571)) = box17503_8_gram594_run40 := by decide +kernel

private def box17503_8_gram594_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram594_run40.bind (run row17503Orientation.signs 8 0x6520651061a960a951985098907670a5a0859543))).map Grid.toRows)
private def box17503_8_gram594_run48 : Option (Grid 11) := box17503_8_gram594_run48Rows.map Grid.ofRows
private theorem box17503_8_gram594_run48_eq : (box17503_8_gram594_run40.bind (run row17503Orientation.signs 8 0x6520651061a960a951985098907670a5a0859543)) = box17503_8_gram594_run48 := by decide +kernel

private def box17503_8_gram594_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram594_run48.bind (run row17503Orientation.signs 2 0x65206510))).map Grid.toRows)
private def box17503_8_gram594_run56 : Option (Grid 11) := box17503_8_gram594_run56Rows.map Grid.ofRows
private theorem box17503_8_gram594_run56_eq : (box17503_8_gram594_run48.bind (run row17503Orientation.signs 2 0x65206510)) = box17503_8_gram594_run56 := by decide +kernel

private theorem box17503_8_gram594_run : box17503_8_gram593_left.bind (run row17503Orientation.signs 58 0x6520651061a960a951985098907670a5a085954350435062605275a154a160a1a6716571612061a9519895435043605275a154a1a671657121a061a953a85198a3859543504375a154a1a671a041403151986194954354a1438164a961a953a851a85198a697954397a184a154a140a1a371a941) = box17503_8_gram594_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x6520651061a960a951985098907670a5a085954350435062605275a154a160a1a6716571612061a9519895435043605275a154a1a671657121a061a953a85198a3859543504375a154a1a671a041403151986194954354a1438164a961a953a851a85198a697954397a184a154a140a1a371a941 box17503_8_gram594_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x6520651061a960a951985098907670a5a085954350435062605275a154a160a1a6716571612061a9519895435043605275a154a1a671657121a061a953a85198a3859543504375a154a1a671a041403151986194954354a1438164a961a953a851a85198 box17503_8_gram594_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x6520651061a960a951985098907670a5a085954350435062605275a154a160a1a6716571612061a9519895435043605275a154a1a671657121a061a953a85198a3859543504375a154a1a671a041403151986194 box17503_8_gram594_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x6520651061a960a951985098907670a5a085954350435062605275a154a160a1a6716571612061a9519895435043605275a154a1a671657121a061a953a85198a3859543 box17503_8_gram594_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x6520651061a960a951985098907670a5a085954350435062605275a154a160a1a6716571612061a9519895435043605275a154a1 box17503_8_gram594_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x6520651061a960a951985098907670a5a085954350435062605275a154a160a1a6716571 box17503_8_gram594_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x6520651061a960a951985098907670a5a0859543 box17503_8_gram594_run48_eq (box17503_8_gram594_run56_eq)))))))

def box17503_8_gram594 : Tree 11 := .close 58 0x6520651061a960a951985098907670a5a085954350435062605275a154a160a1a6716571612061a9519895435043605275a154a1a671657121a061a953a85198a3859543504375a154a1a671a041403151986194954354a1438164a961a953a851a85198a697954397a184a154a140a1a371a941
private theorem box17503_8_gram594_checked : box17503_8_gram594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram593_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram594_run (by decide +kernel)

private def box17503_8_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram593_right.bind (run row17503Orientation.signs 8 0xa910a096907660846052a671867165714031a6946194508497a175a154a14381a94164a961a991a851a8519891a495a387a184a170a140a1a381a081a941))).map Grid.toRows)
private def box17503_8_gram595_run0 : Option (Grid 11) := box17503_8_gram595_run0Rows.map Grid.ofRows
private theorem box17503_8_gram595_run0_eq : (box17503_8_gram593_right.bind (run row17503Orientation.signs 8 0xa910a096907660846052a671867165714031a6946194508497a175a154a14381a94164a961a991a851a8519891a495a387a184a170a140a1a381a081a941)) = box17503_8_gram595_run0 := by decide +kernel

private def box17503_8_gram595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram595_run0.bind (run row17503Orientation.signs 8 0xa910a096907660846052a671867165714031a6946194508497a175a154a14381a94164a961a991a851a8519891a4))).map Grid.toRows)
private def box17503_8_gram595_run8 : Option (Grid 11) := box17503_8_gram595_run8Rows.map Grid.ofRows
private theorem box17503_8_gram595_run8_eq : (box17503_8_gram595_run0.bind (run row17503Orientation.signs 8 0xa910a096907660846052a671867165714031a6946194508497a175a154a14381a94164a961a991a851a8519891a4)) = box17503_8_gram595_run8 := by decide +kernel

private def box17503_8_gram595_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram595_run8.bind (run row17503Orientation.signs 8 0xa910a096907660846052a671867165714031a6946194508497a175a154a1))).map Grid.toRows)
private def box17503_8_gram595_run16 : Option (Grid 11) := box17503_8_gram595_run16Rows.map Grid.ofRows
private theorem box17503_8_gram595_run16_eq : (box17503_8_gram595_run8.bind (run row17503Orientation.signs 8 0xa910a096907660846052a671867165714031a6946194508497a175a154a1)) = box17503_8_gram595_run16 := by decide +kernel

private def box17503_8_gram595_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram595_run16.bind (run row17503Orientation.signs 7 0xa910a096907660846052a6718671))).map Grid.toRows)
private def box17503_8_gram595_run24 : Option (Grid 11) := box17503_8_gram595_run24Rows.map Grid.ofRows
private theorem box17503_8_gram595_run24_eq : (box17503_8_gram595_run16.bind (run row17503Orientation.signs 7 0xa910a096907660846052a6718671)) = box17503_8_gram595_run24 := by decide +kernel

private theorem box17503_8_gram595_run : box17503_8_gram593_right.bind (run row17503Orientation.signs 31 0xa910a096907660846052a671867165714031a6946194508497a175a154a14381a94164a961a991a851a8519891a495a387a184a170a140a1a381a081a941) = box17503_8_gram595_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa910a096907660846052a671867165714031a6946194508497a175a154a14381a94164a961a991a851a8519891a495a387a184a170a140a1a381a081a941 box17503_8_gram595_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa910a096907660846052a671867165714031a6946194508497a175a154a14381a94164a961a991a851a8519891a4 box17503_8_gram595_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa910a096907660846052a671867165714031a6946194508497a175a154a1 box17503_8_gram595_run16_eq (box17503_8_gram595_run24_eq)))

def box17503_8_gram595 : Tree 11 := .close 31 0xa910a096907660846052a671867165714031a6946194508497a175a154a14381a94164a961a991a851a8519891a495a387a184a170a140a1a381a081a941
private theorem box17503_8_gram595_checked : box17503_8_gram595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram593_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram595_run (by decide +kernel)

def box17503_8_gram593 : Tree 11 := .split 4 0x53a8a38553a851a8 1 10 (109726581454583) box17503_8_gram594 box17503_8_gram595
private theorem box17503_8_gram593_checked : box17503_8_gram593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram591_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram593_run box17503_8_gram593_left_eq box17503_8_gram593_right_eq box17503_8_gram594_checked box17503_8_gram595_checked

def box17503_8_gram591 : Tree 11 := .split 10 0x40314381a371718387a184a19381a08190818031 8 10 (-160217974637285) box17503_8_gram592 box17503_8_gram593
private theorem box17503_8_gram591_checked : box17503_8_gram591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram590_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram591_run box17503_8_gram591_left_eq box17503_8_gram591_right_eq box17503_8_gram592_checked box17503_8_gram593_checked

private def box17503_8_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram590_right.bind (run row17503Orientation.signs 3 0xa18484a18431))).map Grid.toRows)
private def box17503_8_gram596_run0 : Option (Grid 11) := box17503_8_gram596_run0Rows.map Grid.ofRows
private theorem box17503_8_gram596_run0_eq : (box17503_8_gram590_right.bind (run row17503Orientation.signs 3 0xa18484a18431)) = box17503_8_gram596_run0 := by decide +kernel

private theorem box17503_8_gram596_run : box17503_8_gram590_right.bind (run row17503Orientation.signs 3 0xa18484a18431) = box17503_8_gram596_run0 :=
  box17503_8_gram596_run0_eq

def box17503_8_gram596 : Tree 11 := .close 3 0xa18484a18431
private theorem box17503_8_gram596_checked : box17503_8_gram596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram590_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram596_run (by decide +kernel)

def box17503_8_gram590 : Tree 11 := .split 0 0x0 1 8 (173611780115567) box17503_8_gram591 box17503_8_gram596
private theorem box17503_8_gram590_checked : box17503_8_gram590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram588_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram590_run box17503_8_gram590_left_eq box17503_8_gram590_right_eq box17503_8_gram591_checked box17503_8_gram596_checked

def box17503_8_gram588 : Tree 11 := .split 2 0x90a1a941 8 10 (-172840822932960) box17503_8_gram589 box17503_8_gram590
private theorem box17503_8_gram588_checked : box17503_8_gram588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram587_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram588_run box17503_8_gram588_left_eq box17503_8_gram588_right_eq box17503_8_gram589_checked box17503_8_gram590_checked

private def box17503_8_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram587_right.bind (run row17503Orientation.signs 2 0x91a891a4))).map Grid.toRows)
private def box17503_8_gram597_run0 : Option (Grid 11) := box17503_8_gram597_run0Rows.map Grid.ofRows
private theorem box17503_8_gram597_run0_eq : (box17503_8_gram587_right.bind (run row17503Orientation.signs 2 0x91a891a4)) = box17503_8_gram597_run0 := by decide +kernel

private theorem box17503_8_gram597_run : box17503_8_gram587_right.bind (run row17503Orientation.signs 2 0x91a891a4) = box17503_8_gram597_run0 :=
  box17503_8_gram597_run0_eq

def box17503_8_gram597 : Tree 11 := .close 2 0x91a891a4
private theorem box17503_8_gram597_checked : box17503_8_gram597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram587_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram597_run (by decide +kernel)

def box17503_8_gram587 : Tree 11 := .split 4 0x903191a8a0818431 1 10 (122349429750258) box17503_8_gram588 box17503_8_gram597
theorem box17503_8_gram587_checked : box17503_8_gram587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram561_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram587_run box17503_8_gram587_left_eq box17503_8_gram587_right_eq box17503_8_gram588_checked box17503_8_gram597_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

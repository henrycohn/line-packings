module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_2_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram385_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_2_gram415_run0 : Option (Grid 11) := box17503_2_gram415_run0Rows.map Grid.ofRows
private theorem box17503_2_gram415_run0_eq : (box17503_2_gram385_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_2_gram415_run0 := by decide +kernel

private theorem box17503_2_gram415_run : box17503_2_gram385_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_2_gram415_run0 :=
  box17503_2_gram415_run0_eq

private def box17503_2_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram415_run0 0 0 1 10 (118038431887946) false).map Grid.toRows)
private def box17503_2_gram415_left : Option (Grid 11) := box17503_2_gram415_leftRows.map Grid.ofRows
private theorem box17503_2_gram415_left_eq : splitChild? row17503Orientation.signs box17503_2_gram415_run0 0 0 1 10 (118038431887946) false = box17503_2_gram415_left := by decide +kernel

private def box17503_2_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram415_run0 0 0 1 10 (118038431887946) true).map Grid.toRows)
private def box17503_2_gram415_right : Option (Grid 11) := box17503_2_gram415_rightRows.map Grid.ofRows
private theorem box17503_2_gram415_right_eq : splitChild? row17503Orientation.signs box17503_2_gram415_run0 0 0 1 10 (118038431887946) true = box17503_2_gram415_right := by decide +kernel

private theorem box17503_2_gram416_run : box17503_2_gram415_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram415_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram415_left

private def box17503_2_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram415_left 0 0 8 10 (-169684363381541) false).map Grid.toRows)
private def box17503_2_gram416_left : Option (Grid 11) := box17503_2_gram416_leftRows.map Grid.ofRows
private theorem box17503_2_gram416_left_eq : splitChild? row17503Orientation.signs box17503_2_gram415_left 0 0 8 10 (-169684363381541) false = box17503_2_gram416_left := by decide +kernel

private def box17503_2_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram415_left 0 0 8 10 (-169684363381541) true).map Grid.toRows)
private def box17503_2_gram416_right : Option (Grid 11) := box17503_2_gram416_rightRows.map Grid.ofRows
private theorem box17503_2_gram416_right_eq : splitChild? row17503Orientation.signs box17503_2_gram415_left 0 0 8 10 (-169684363381541) true = box17503_2_gram416_right := by decide +kernel

private def box17503_2_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram416_left.bind (run row17503Orientation.signs 8 0x8064605284a164a1a671867165718731403161a975a851a85098619495a371834391a381938187319031803164a981a953a8a38571a4a194748387a184a143919381a941934153a891a8))).map Grid.toRows)
private def box17503_2_gram417_run0 : Option (Grid 11) := box17503_2_gram417_run0Rows.map Grid.ofRows
private theorem box17503_2_gram417_run0_eq : (box17503_2_gram416_left.bind (run row17503Orientation.signs 8 0x8064605284a164a1a671867165718731403161a975a851a85098619495a371834391a381938187319031803164a981a953a8a38571a4a194748387a184a143919381a941934153a891a8)) = box17503_2_gram417_run0 := by decide +kernel

private def box17503_2_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram417_run0.bind (run row17503Orientation.signs 8 0x8064605284a164a1a671867165718731403161a975a851a85098619495a371834391a381938187319031803164a981a953a8a38571a4a1947483))).map Grid.toRows)
private def box17503_2_gram417_run8 : Option (Grid 11) := box17503_2_gram417_run8Rows.map Grid.ofRows
private theorem box17503_2_gram417_run8_eq : (box17503_2_gram417_run0.bind (run row17503Orientation.signs 8 0x8064605284a164a1a671867165718731403161a975a851a85098619495a371834391a381938187319031803164a981a953a8a38571a4a1947483)) = box17503_2_gram417_run8 := by decide +kernel

private def box17503_2_gram417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram417_run8.bind (run row17503Orientation.signs 8 0x8064605284a164a1a671867165718731403161a975a851a85098619495a371834391a381938187319031))).map Grid.toRows)
private def box17503_2_gram417_run16 : Option (Grid 11) := box17503_2_gram417_run16Rows.map Grid.ofRows
private theorem box17503_2_gram417_run16_eq : (box17503_2_gram417_run8.bind (run row17503Orientation.signs 8 0x8064605284a164a1a671867165718731403161a975a851a85098619495a371834391a381938187319031)) = box17503_2_gram417_run16 := by decide +kernel

private def box17503_2_gram417_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram417_run16.bind (run row17503Orientation.signs 8 0x8064605284a164a1a671867165718731403161a975a851a85098))).map Grid.toRows)
private def box17503_2_gram417_run24 : Option (Grid 11) := box17503_2_gram417_run24Rows.map Grid.ofRows
private theorem box17503_2_gram417_run24_eq : (box17503_2_gram417_run16.bind (run row17503Orientation.signs 8 0x8064605284a164a1a671867165718731403161a975a851a85098)) = box17503_2_gram417_run24 := by decide +kernel

private def box17503_2_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram417_run24.bind (run row17503Orientation.signs 5 0x8064605284a164a1a671))).map Grid.toRows)
private def box17503_2_gram417_run32 : Option (Grid 11) := box17503_2_gram417_run32Rows.map Grid.ofRows
private theorem box17503_2_gram417_run32_eq : (box17503_2_gram417_run24.bind (run row17503Orientation.signs 5 0x8064605284a164a1a671)) = box17503_2_gram417_run32 := by decide +kernel

private theorem box17503_2_gram417_run : box17503_2_gram416_left.bind (run row17503Orientation.signs 37 0x8064605284a164a1a671867165718731403161a975a851a85098619495a371834391a381938187319031803164a981a953a8a38571a4a194748387a184a143919381a941934153a891a8) = box17503_2_gram417_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x8064605284a164a1a671867165718731403161a975a851a85098619495a371834391a381938187319031803164a981a953a8a38571a4a194748387a184a143919381a941934153a891a8 box17503_2_gram417_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x8064605284a164a1a671867165718731403161a975a851a85098619495a371834391a381938187319031803164a981a953a8a38571a4a1947483 box17503_2_gram417_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x8064605284a164a1a671867165718731403161a975a851a85098619495a371834391a381938187319031 box17503_2_gram417_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x8064605284a164a1a671867165718731403161a975a851a85098 box17503_2_gram417_run24_eq (box17503_2_gram417_run32_eq))))

def box17503_2_gram417 : Tree 11 := .close 37 0x8064605284a164a1a671867165718731403161a975a851a85098619495a371834391a381938187319031803164a981a953a8a38571a4a194748387a184a143919381a941934153a891a8
private theorem box17503_2_gram417_checked : box17503_2_gram417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram416_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram417_run (by decide +kernel)

private def box17503_2_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram416_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_2_gram418_run0 : Option (Grid 11) := box17503_2_gram418_run0Rows.map Grid.ofRows
private theorem box17503_2_gram418_run0_eq : (box17503_2_gram416_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_2_gram418_run0 := by decide +kernel

private theorem box17503_2_gram418_run : box17503_2_gram416_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_2_gram418_run0 :=
  box17503_2_gram418_run0_eq

private def box17503_2_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram418_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram418_left : Option (Grid 11) := box17503_2_gram418_leftRows.map Grid.ofRows
private theorem box17503_2_gram418_left_eq : splitChild? row17503Orientation.signs box17503_2_gram418_run0 0 0 1 8 (170531361739392) false = box17503_2_gram418_left := by decide +kernel

private def box17503_2_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram418_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram418_right : Option (Grid 11) := box17503_2_gram418_rightRows.map Grid.ofRows
private theorem box17503_2_gram418_right_eq : splitChild? row17503Orientation.signs box17503_2_gram418_run0 0 0 1 8 (170531361739392) true = box17503_2_gram418_right := by decide +kernel

private def box17503_2_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram418_left.bind (run row17503Orientation.signs 8 0x53a874834381718387a184a19381a0818031))).map Grid.toRows)
private def box17503_2_gram419_run0 : Option (Grid 11) := box17503_2_gram419_run0Rows.map Grid.ofRows
private theorem box17503_2_gram419_run0_eq : (box17503_2_gram418_left.bind (run row17503Orientation.signs 8 0x53a874834381718387a184a19381a0818031)) = box17503_2_gram419_run0 := by decide +kernel

private def box17503_2_gram419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram419_run0.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_2_gram419_run8 : Option (Grid 11) := box17503_2_gram419_run8Rows.map Grid.ofRows
private theorem box17503_2_gram419_run8_eq : (box17503_2_gram419_run0.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_2_gram419_run8 := by decide +kernel

private theorem box17503_2_gram419_run : box17503_2_gram418_left.bind (run row17503Orientation.signs 9 0x53a874834381718387a184a19381a0818031) = box17503_2_gram419_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x53a874834381718387a184a19381a0818031 box17503_2_gram419_run0_eq (box17503_2_gram419_run8_eq)

private def box17503_2_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram419_run8 0 0 8 10 (-156772880508143) false).map Grid.toRows)
private def box17503_2_gram419_left : Option (Grid 11) := box17503_2_gram419_leftRows.map Grid.ofRows
private theorem box17503_2_gram419_left_eq : splitChild? row17503Orientation.signs box17503_2_gram419_run8 0 0 8 10 (-156772880508143) false = box17503_2_gram419_left := by decide +kernel

private def box17503_2_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram419_run8 0 0 8 10 (-156772880508143) true).map Grid.toRows)
private def box17503_2_gram419_right : Option (Grid 11) := box17503_2_gram419_rightRows.map Grid.ofRows
private theorem box17503_2_gram419_right_eq : splitChild? row17503Orientation.signs box17503_2_gram419_run8 0 0 8 10 (-156772880508143) true = box17503_2_gram419_right := by decide +kernel

private def box17503_2_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram419_left.bind (run row17503Orientation.signs 8 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a67495435043605275a154a16480519895435043605254a18671657153a85198a38561949543504397a174a154a1a371403164a961a975a853a85198a38595a3718387a1938143819081a371a941903153a891a851a8a38571a47483718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_2_gram420_run0 : Option (Grid 11) := box17503_2_gram420_run0Rows.map Grid.ofRows
private theorem box17503_2_gram420_run0_eq : (box17503_2_gram419_left.bind (run row17503Orientation.signs 8 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a67495435043605275a154a16480519895435043605254a18671657153a85198a38561949543504397a174a154a1a371403164a961a975a853a85198a38595a3718387a1938143819081a371a941903153a891a851a8a38571a47483718387a184a140a1a381a081)) = box17503_2_gram420_run0 := by decide +kernel

private def box17503_2_gram420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram420_run0.bind (run row17503Orientation.signs 8 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a67495435043605275a154a16480519895435043605254a18671657153a85198a38561949543504397a174a154a1a371403164a961a975a853a85198a38595a3718387a1938143819081a371a941903153a891a851a8a385))).map Grid.toRows)
private def box17503_2_gram420_run8 : Option (Grid 11) := box17503_2_gram420_run8Rows.map Grid.ofRows
private theorem box17503_2_gram420_run8_eq : (box17503_2_gram420_run0.bind (run row17503Orientation.signs 8 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a67495435043605275a154a16480519895435043605254a18671657153a85198a38561949543504397a174a154a1a371403164a961a975a853a85198a38595a3718387a1938143819081a371a941903153a891a851a8a385)) = box17503_2_gram420_run8 := by decide +kernel

private def box17503_2_gram420_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram420_run8.bind (run row17503Orientation.signs 8 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a67495435043605275a154a16480519895435043605254a18671657153a85198a38561949543504397a174a154a1a371403164a961a975a853a85198a38595a3718387a193814381))).map Grid.toRows)
private def box17503_2_gram420_run16 : Option (Grid 11) := box17503_2_gram420_run16Rows.map Grid.ofRows
private theorem box17503_2_gram420_run16_eq : (box17503_2_gram420_run8.bind (run row17503Orientation.signs 8 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a67495435043605275a154a16480519895435043605254a18671657153a85198a38561949543504397a174a154a1a371403164a961a975a853a85198a38595a3718387a193814381)) = box17503_2_gram420_run16 := by decide +kernel

private def box17503_2_gram420_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram420_run16.bind (run row17503Orientation.signs 8 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a67495435043605275a154a16480519895435043605254a18671657153a85198a38561949543504397a174a154a1a371403164a961a975a8))).map Grid.toRows)
private def box17503_2_gram420_run24 : Option (Grid 11) := box17503_2_gram420_run24Rows.map Grid.ofRows
private theorem box17503_2_gram420_run24_eq : (box17503_2_gram420_run16.bind (run row17503Orientation.signs 8 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a67495435043605275a154a16480519895435043605254a18671657153a85198a38561949543504397a174a154a1a371403164a961a975a8)) = box17503_2_gram420_run24 := by decide +kernel

private def box17503_2_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram420_run24.bind (run row17503Orientation.signs 8 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a67495435043605275a154a16480519895435043605254a18671657153a85198a385619495435043))).map Grid.toRows)
private def box17503_2_gram420_run32 : Option (Grid 11) := box17503_2_gram420_run32Rows.map Grid.ofRows
private theorem box17503_2_gram420_run32_eq : (box17503_2_gram420_run24.bind (run row17503Orientation.signs 8 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a67495435043605275a154a16480519895435043605254a18671657153a85198a385619495435043)) = box17503_2_gram420_run32 := by decide +kernel

private def box17503_2_gram420_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram420_run32.bind (run row17503Orientation.signs 8 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a67495435043605275a154a16480519895435043605254a1))).map Grid.toRows)
private def box17503_2_gram420_run40 : Option (Grid 11) := box17503_2_gram420_run40Rows.map Grid.ofRows
private theorem box17503_2_gram420_run40_eq : (box17503_2_gram420_run32.bind (run row17503Orientation.signs 8 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a67495435043605275a154a16480519895435043605254a1)) = box17503_2_gram420_run40 := by decide +kernel

private def box17503_2_gram420_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram420_run40.bind (run row17503Orientation.signs 8 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a674954350436052))).map Grid.toRows)
private def box17503_2_gram420_run48 : Option (Grid 11) := box17503_2_gram420_run48Rows.map Grid.ofRows
private theorem box17503_2_gram420_run48_eq : (box17503_2_gram420_run40.bind (run row17503Orientation.signs 8 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a674954350436052)) = box17503_2_gram420_run48 := by decide +kernel

private def box17503_2_gram420_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram420_run48.bind (run row17503Orientation.signs 8 0x907670a5a0859085954350435062605275a154a160a1a6716571))).map Grid.toRows)
private def box17503_2_gram420_run56 : Option (Grid 11) := box17503_2_gram420_run56Rows.map Grid.ofRows
private theorem box17503_2_gram420_run56_eq : (box17503_2_gram420_run48.bind (run row17503Orientation.signs 8 0x907670a5a0859085954350435062605275a154a160a1a6716571)) = box17503_2_gram420_run56 := by decide +kernel

private def box17503_2_gram420_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram420_run56.bind (run row17503Orientation.signs 5 0x907670a5a08590859543))).map Grid.toRows)
private def box17503_2_gram420_run64 : Option (Grid 11) := box17503_2_gram420_run64Rows.map Grid.ofRows
private theorem box17503_2_gram420_run64_eq : (box17503_2_gram420_run56.bind (run row17503Orientation.signs 5 0x907670a5a08590859543)) = box17503_2_gram420_run64 := by decide +kernel

private theorem box17503_2_gram420_run : box17503_2_gram419_left.bind (run row17503Orientation.signs 69 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a67495435043605275a154a16480519895435043605254a18671657153a85198a38561949543504397a174a154a1a371403164a961a975a853a85198a38595a3718387a1938143819081a371a941903153a891a851a8a38571a47483718387a184a140a1a381a081) = box17503_2_gram420_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a67495435043605275a154a16480519895435043605254a18671657153a85198a38561949543504397a174a154a1a371403164a961a975a853a85198a38595a3718387a1938143819081a371a941903153a891a851a8a38571a47483718387a184a140a1a381a081 box17503_2_gram420_run0_eq (run_from_eq row17503Orientation.signs 8 53 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a67495435043605275a154a16480519895435043605254a18671657153a85198a38561949543504397a174a154a1a371403164a961a975a853a85198a38595a3718387a1938143819081a371a941903153a891a851a8a385 box17503_2_gram420_run8_eq (run_from_eq row17503Orientation.signs 8 45 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a67495435043605275a154a16480519895435043605254a18671657153a85198a38561949543504397a174a154a1a371403164a961a975a853a85198a38595a3718387a193814381 box17503_2_gram420_run16_eq (run_from_eq row17503Orientation.signs 8 37 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a67495435043605275a154a16480519895435043605254a18671657153a85198a38561949543504397a174a154a1a371403164a961a975a8 box17503_2_gram420_run24_eq (run_from_eq row17503Orientation.signs 8 29 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a67495435043605275a154a16480519895435043605254a18671657153a85198a385619495435043 box17503_2_gram420_run32_eq (run_from_eq row17503Orientation.signs 8 21 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a67495435043605275a154a16480519895435043605254a1 box17503_2_gram420_run40_eq (run_from_eq row17503Orientation.signs 8 13 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a674954350436052 box17503_2_gram420_run48_eq (run_from_eq row17503Orientation.signs 8 5 0x907670a5a0859085954350435062605275a154a160a1a6716571 box17503_2_gram420_run56_eq (box17503_2_gram420_run64_eq))))))))

def box17503_2_gram420 : Tree 11 := .close 69 0x907670a5a0859085954350435062605275a154a160a1a67165716120519897a66194a67495435043605275a154a16480519895435043605254a18671657153a85198a38561949543504397a174a154a1a371403164a961a975a853a85198a38595a3718387a1938143819081a371a941903153a891a851a8a38571a47483718387a184a140a1a381a081
private theorem box17503_2_gram420_checked : box17503_2_gram420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram419_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram420_run (by decide +kernel)

private def box17503_2_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram419_right.bind (run row17503Orientation.signs 6 0x53a8a38553a891a851a8a381))).map Grid.toRows)
private def box17503_2_gram421_run0 : Option (Grid 11) := box17503_2_gram421_run0Rows.map Grid.ofRows
private theorem box17503_2_gram421_run0_eq : (box17503_2_gram419_right.bind (run row17503Orientation.signs 6 0x53a8a38553a891a851a8a381)) = box17503_2_gram421_run0 := by decide +kernel

private theorem box17503_2_gram421_run : box17503_2_gram419_right.bind (run row17503Orientation.signs 6 0x53a8a38553a891a851a8a381) = box17503_2_gram421_run0 :=
  box17503_2_gram421_run0_eq

private def box17503_2_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram421_run0 0 0 1 10 (105126949014548) false).map Grid.toRows)
private def box17503_2_gram421_left : Option (Grid 11) := box17503_2_gram421_leftRows.map Grid.ofRows
private theorem box17503_2_gram421_left_eq : splitChild? row17503Orientation.signs box17503_2_gram421_run0 0 0 1 10 (105126949014548) false = box17503_2_gram421_left := by decide +kernel

private def box17503_2_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram421_run0 0 0 1 10 (105126949014548) true).map Grid.toRows)
private def box17503_2_gram421_right : Option (Grid 11) := box17503_2_gram421_rightRows.map Grid.ofRows
private theorem box17503_2_gram421_right_eq : splitChild? row17503Orientation.signs box17503_2_gram421_run0 0 0 1 10 (105126949014548) true = box17503_2_gram421_right := by decide +kernel

private def box17503_2_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram421_left.bind (run row17503Orientation.signs 8 0x715275a172612130612032a8519882a561949543605254a16571a27150a8519864a772966194954397a175a174a154a1a371a041403153a8519864a77183954387a174a154a14381a37151a8519871a49543504384a174a154a192a140a1a941))).map Grid.toRows)
private def box17503_2_gram422_run0 : Option (Grid 11) := box17503_2_gram422_run0Rows.map Grid.ofRows
private theorem box17503_2_gram422_run0_eq : (box17503_2_gram421_left.bind (run row17503Orientation.signs 8 0x715275a172612130612032a8519882a561949543605254a16571a27150a8519864a772966194954397a175a174a154a1a371a041403153a8519864a77183954387a174a154a14381a37151a8519871a49543504384a174a154a192a140a1a941)) = box17503_2_gram422_run0 := by decide +kernel

private def box17503_2_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram422_run0.bind (run row17503Orientation.signs 8 0x715275a172612130612032a8519882a561949543605254a16571a27150a8519864a772966194954397a175a174a154a1a371a041403153a8519864a77183954387a174a154a14381a37151a8519871a4))).map Grid.toRows)
private def box17503_2_gram422_run8 : Option (Grid 11) := box17503_2_gram422_run8Rows.map Grid.ofRows
private theorem box17503_2_gram422_run8_eq : (box17503_2_gram422_run0.bind (run row17503Orientation.signs 8 0x715275a172612130612032a8519882a561949543605254a16571a27150a8519864a772966194954397a175a174a154a1a371a041403153a8519864a77183954387a174a154a14381a37151a8519871a4)) = box17503_2_gram422_run8 := by decide +kernel

private def box17503_2_gram422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram422_run8.bind (run row17503Orientation.signs 8 0x715275a172612130612032a8519882a561949543605254a16571a27150a8519864a772966194954397a175a174a154a1a371a041403153a8519864a771839543))).map Grid.toRows)
private def box17503_2_gram422_run16 : Option (Grid 11) := box17503_2_gram422_run16Rows.map Grid.ofRows
private theorem box17503_2_gram422_run16_eq : (box17503_2_gram422_run8.bind (run row17503Orientation.signs 8 0x715275a172612130612032a8519882a561949543605254a16571a27150a8519864a772966194954397a175a174a154a1a371a041403153a8519864a771839543)) = box17503_2_gram422_run16 := by decide +kernel

private def box17503_2_gram422_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram422_run16.bind (run row17503Orientation.signs 8 0x715275a172612130612032a8519882a561949543605254a16571a27150a8519864a772966194954397a175a174a154a1))).map Grid.toRows)
private def box17503_2_gram422_run24 : Option (Grid 11) := box17503_2_gram422_run24Rows.map Grid.ofRows
private theorem box17503_2_gram422_run24_eq : (box17503_2_gram422_run16.bind (run row17503Orientation.signs 8 0x715275a172612130612032a8519882a561949543605254a16571a27150a8519864a772966194954397a175a174a154a1)) = box17503_2_gram422_run24 := by decide +kernel

private def box17503_2_gram422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram422_run24.bind (run row17503Orientation.signs 8 0x715275a172612130612032a8519882a561949543605254a16571a27150a85198))).map Grid.toRows)
private def box17503_2_gram422_run32 : Option (Grid 11) := box17503_2_gram422_run32Rows.map Grid.ofRows
private theorem box17503_2_gram422_run32_eq : (box17503_2_gram422_run24.bind (run row17503Orientation.signs 8 0x715275a172612130612032a8519882a561949543605254a16571a27150a85198)) = box17503_2_gram422_run32 := by decide +kernel

private def box17503_2_gram422_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram422_run32.bind (run row17503Orientation.signs 8 0x715275a172612130612032a8519882a5))).map Grid.toRows)
private def box17503_2_gram422_run40 : Option (Grid 11) := box17503_2_gram422_run40Rows.map Grid.ofRows
private theorem box17503_2_gram422_run40_eq : (box17503_2_gram422_run32.bind (run row17503Orientation.signs 8 0x715275a172612130612032a8519882a5)) = box17503_2_gram422_run40 := by decide +kernel

private theorem box17503_2_gram422_run : box17503_2_gram421_left.bind (run row17503Orientation.signs 48 0x715275a172612130612032a8519882a561949543605254a16571a27150a8519864a772966194954397a175a174a154a1a371a041403153a8519864a77183954387a174a154a14381a37151a8519871a49543504384a174a154a192a140a1a941) = box17503_2_gram422_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x715275a172612130612032a8519882a561949543605254a16571a27150a8519864a772966194954397a175a174a154a1a371a041403153a8519864a77183954387a174a154a14381a37151a8519871a49543504384a174a154a192a140a1a941 box17503_2_gram422_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x715275a172612130612032a8519882a561949543605254a16571a27150a8519864a772966194954397a175a174a154a1a371a041403153a8519864a77183954387a174a154a14381a37151a8519871a4 box17503_2_gram422_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x715275a172612130612032a8519882a561949543605254a16571a27150a8519864a772966194954397a175a174a154a1a371a041403153a8519864a771839543 box17503_2_gram422_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x715275a172612130612032a8519882a561949543605254a16571a27150a8519864a772966194954397a175a174a154a1 box17503_2_gram422_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x715275a172612130612032a8519882a561949543605254a16571a27150a85198 box17503_2_gram422_run32_eq (box17503_2_gram422_run40_eq)))))

def box17503_2_gram422 : Tree 11 := .close 48 0x715275a172612130612032a8519882a561949543605254a16571a27150a8519864a772966194954397a175a174a154a1a371a041403153a8519864a77183954387a174a154a14381a37151a8519871a49543504384a174a154a192a140a1a941
private theorem box17503_2_gram422_checked : box17503_2_gram422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram421_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram422_run (by decide +kernel)

private def box17503_2_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram421_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a38597a1a371a271725153a8519872967183954397a187a175a154a192a193814381a371a94153a891a851a891a471a451a4718387a184a174a1a381))).map Grid.toRows)
private def box17503_2_gram423_run0 : Option (Grid 11) := box17503_2_gram423_run0Rows.map Grid.ofRows
private theorem box17503_2_gram423_run0_eq : (box17503_2_gram421_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a38597a1a371a271725153a8519872967183954397a187a175a154a192a193814381a371a94153a891a851a891a471a451a4718387a184a174a1a381)) = box17503_2_gram423_run0 := by decide +kernel

private def box17503_2_gram423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram423_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a38597a1a371a271725153a8519872967183954397a187a175a154a192a193814381a371a94153a891a851a8))).map Grid.toRows)
private def box17503_2_gram423_run8 : Option (Grid 11) := box17503_2_gram423_run8Rows.map Grid.ofRows
private theorem box17503_2_gram423_run8_eq : (box17503_2_gram423_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a38597a1a371a271725153a8519872967183954397a187a175a154a192a193814381a371a94153a891a851a8)) = box17503_2_gram423_run8 := by decide +kernel

private def box17503_2_gram423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram423_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a38597a1a371a271725153a8519872967183954397a187a175a154a1))).map Grid.toRows)
private def box17503_2_gram423_run16 : Option (Grid 11) := box17503_2_gram423_run16Rows.map Grid.ofRows
private theorem box17503_2_gram423_run16_eq : (box17503_2_gram423_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a38597a1a371a271725153a8519872967183954397a187a175a154a1)) = box17503_2_gram423_run16 := by decide +kernel

private def box17503_2_gram423_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram423_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a38597a1a371a271725153a8))).map Grid.toRows)
private def box17503_2_gram423_run24 : Option (Grid 11) := box17503_2_gram423_run24Rows.map Grid.ofRows
private theorem box17503_2_gram423_run24_eq : (box17503_2_gram423_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a38597a1a371a271725153a8)) = box17503_2_gram423_run24 := by decide +kernel

private def box17503_2_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram423_run24.bind (run row17503Orientation.signs 3 0x321021a932a8))).map Grid.toRows)
private def box17503_2_gram423_run32 : Option (Grid 11) := box17503_2_gram423_run32Rows.map Grid.ofRows
private theorem box17503_2_gram423_run32_eq : (box17503_2_gram423_run24.bind (run row17503Orientation.signs 3 0x321021a932a8)) = box17503_2_gram423_run32 := by decide +kernel

private theorem box17503_2_gram423_run : box17503_2_gram421_right.bind (run row17503Orientation.signs 35 0x321021a932a8927682a5a38597a1a371a271725153a8519872967183954397a187a175a154a192a193814381a371a94153a891a851a891a471a451a4718387a184a174a1a381) = box17503_2_gram423_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x321021a932a8927682a5a38597a1a371a271725153a8519872967183954397a187a175a154a192a193814381a371a94153a891a851a891a471a451a4718387a184a174a1a381 box17503_2_gram423_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x321021a932a8927682a5a38597a1a371a271725153a8519872967183954397a187a175a154a192a193814381a371a94153a891a851a8 box17503_2_gram423_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x321021a932a8927682a5a38597a1a371a271725153a8519872967183954397a187a175a154a1 box17503_2_gram423_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x321021a932a8927682a5a38597a1a371a271725153a8 box17503_2_gram423_run24_eq (box17503_2_gram423_run32_eq))))

def box17503_2_gram423 : Tree 11 := .close 35 0x321021a932a8927682a5a38597a1a371a271725153a8519872967183954397a187a175a154a192a193814381a371a94153a891a851a891a471a451a4718387a184a174a1a381
private theorem box17503_2_gram423_checked : box17503_2_gram423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram421_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram423_run (by decide +kernel)

def box17503_2_gram421 : Tree 11 := .split 6 0x53a8a38553a891a851a8a381 1 10 (105126949014548) box17503_2_gram422 box17503_2_gram423
private theorem box17503_2_gram421_checked : box17503_2_gram421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram419_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram421_run box17503_2_gram421_left_eq box17503_2_gram421_right_eq box17503_2_gram422_checked box17503_2_gram423_checked

def box17503_2_gram419 : Tree 11 := .split 9 0x53a874834381718387a184a19381a0818031 8 10 (-156772880508143) box17503_2_gram420 box17503_2_gram421
private theorem box17503_2_gram419_checked : box17503_2_gram419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram418_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram419_run box17503_2_gram419_left_eq box17503_2_gram419_right_eq box17503_2_gram420_checked box17503_2_gram421_checked

private def box17503_2_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram418_right.bind (run row17503Orientation.signs 8 0x81323281823132802180321082a521a0a210a0818031))).map Grid.toRows)
private def box17503_2_gram424_run0 : Option (Grid 11) := box17503_2_gram424_run0Rows.map Grid.ofRows
private theorem box17503_2_gram424_run0_eq : (box17503_2_gram418_right.bind (run row17503Orientation.signs 8 0x81323281823132802180321082a521a0a210a0818031)) = box17503_2_gram424_run0 := by decide +kernel

private def box17503_2_gram424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram424_run0.bind (run row17503Orientation.signs 3 0x813232818231))).map Grid.toRows)
private def box17503_2_gram424_run8 : Option (Grid 11) := box17503_2_gram424_run8Rows.map Grid.ofRows
private theorem box17503_2_gram424_run8_eq : (box17503_2_gram424_run0.bind (run row17503Orientation.signs 3 0x813232818231)) = box17503_2_gram424_run8 := by decide +kernel

private theorem box17503_2_gram424_run : box17503_2_gram418_right.bind (run row17503Orientation.signs 11 0x81323281823132802180321082a521a0a210a0818031) = box17503_2_gram424_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x81323281823132802180321082a521a0a210a0818031 box17503_2_gram424_run0_eq (box17503_2_gram424_run8_eq)

def box17503_2_gram424 : Tree 11 := .close 11 0x81323281823132802180321082a521a0a210a0818031
private theorem box17503_2_gram424_checked : box17503_2_gram424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram418_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram424_run (by decide +kernel)

def box17503_2_gram418 : Tree 11 := .split 1 0x91a8 1 8 (170531361739392) box17503_2_gram419 box17503_2_gram424
private theorem box17503_2_gram418_checked : box17503_2_gram418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram416_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram418_run box17503_2_gram418_left_eq box17503_2_gram418_right_eq box17503_2_gram419_checked box17503_2_gram424_checked

def box17503_2_gram416 : Tree 11 := .split 0 0x0 8 10 (-169684363381541) box17503_2_gram417 box17503_2_gram418
private theorem box17503_2_gram416_checked : box17503_2_gram416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram415_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram416_run box17503_2_gram416_left_eq box17503_2_gram416_right_eq box17503_2_gram417_checked box17503_2_gram418_checked

private def box17503_2_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram415_right.bind (run row17503Orientation.signs 8 0x21a7a285827372617251213032a975a85198619495a3718387a1938164a981a961a953a8a385a941a31091a891a4a081))).map Grid.toRows)
private def box17503_2_gram425_run0 : Option (Grid 11) := box17503_2_gram425_run0Rows.map Grid.ofRows
private theorem box17503_2_gram425_run0_eq : (box17503_2_gram415_right.bind (run row17503Orientation.signs 8 0x21a7a285827372617251213032a975a85198619495a3718387a1938164a981a961a953a8a385a941a31091a891a4a081)) = box17503_2_gram425_run0 := by decide +kernel

private def box17503_2_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram425_run0.bind (run row17503Orientation.signs 8 0x21a7a285827372617251213032a975a85198619495a3718387a1938164a981a9))).map Grid.toRows)
private def box17503_2_gram425_run8 : Option (Grid 11) := box17503_2_gram425_run8Rows.map Grid.ofRows
private theorem box17503_2_gram425_run8_eq : (box17503_2_gram425_run0.bind (run row17503Orientation.signs 8 0x21a7a285827372617251213032a975a85198619495a3718387a1938164a981a9)) = box17503_2_gram425_run8 := by decide +kernel

private def box17503_2_gram425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram425_run8.bind (run row17503Orientation.signs 8 0x21a7a285827372617251213032a975a8))).map Grid.toRows)
private def box17503_2_gram425_run16 : Option (Grid 11) := box17503_2_gram425_run16Rows.map Grid.ofRows
private theorem box17503_2_gram425_run16_eq : (box17503_2_gram425_run8.bind (run row17503Orientation.signs 8 0x21a7a285827372617251213032a975a8)) = box17503_2_gram425_run16 := by decide +kernel

private theorem box17503_2_gram425_run : box17503_2_gram415_right.bind (run row17503Orientation.signs 24 0x21a7a285827372617251213032a975a85198619495a3718387a1938164a981a961a953a8a385a941a31091a891a4a081) = box17503_2_gram425_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a7a285827372617251213032a975a85198619495a3718387a1938164a981a961a953a8a385a941a31091a891a4a081 box17503_2_gram425_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7a285827372617251213032a975a85198619495a3718387a1938164a981a9 box17503_2_gram425_run8_eq (box17503_2_gram425_run16_eq))

def box17503_2_gram425 : Tree 11 := .close 24 0x21a7a285827372617251213032a975a85198619495a3718387a1938164a981a961a953a8a385a941a31091a891a4a081
private theorem box17503_2_gram425_checked : box17503_2_gram425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram415_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram425_run (by decide +kernel)

def box17503_2_gram415 : Tree 11 := .split 1 0x8431 1 10 (118038431887946) box17503_2_gram416 box17503_2_gram425
theorem box17503_2_gram415_checked : box17503_2_gram415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram385_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram415_run box17503_2_gram415_left_eq box17503_2_gram415_right_eq box17503_2_gram416_checked box17503_2_gram425_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

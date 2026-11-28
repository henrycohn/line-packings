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
private def box17503_9_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram620_right.bind (run row17503Orientation.signs 8 0x53a8a38590819031938191a891a451a484a1a081a371))).map Grid.toRows)
private def box17503_9_gram654_run0 : Option (Grid 11) := box17503_9_gram654_run0Rows.map Grid.ofRows
private theorem box17503_9_gram654_run0_eq : (box17503_9_gram620_right.bind (run row17503Orientation.signs 8 0x53a8a38590819031938191a891a451a484a1a081a371)) = box17503_9_gram654_run0 := by decide +kernel

private def box17503_9_gram654_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram654_run0.bind (run row17503Orientation.signs 3 0x53a8a3859081))).map Grid.toRows)
private def box17503_9_gram654_run8 : Option (Grid 11) := box17503_9_gram654_run8Rows.map Grid.ofRows
private theorem box17503_9_gram654_run8_eq : (box17503_9_gram654_run0.bind (run row17503Orientation.signs 3 0x53a8a3859081)) = box17503_9_gram654_run8 := by decide +kernel

private theorem box17503_9_gram654_run : box17503_9_gram620_right.bind (run row17503Orientation.signs 11 0x53a8a38590819031938191a891a451a484a1a081a371) = box17503_9_gram654_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x53a8a38590819031938191a891a451a484a1a081a371 box17503_9_gram654_run0_eq (box17503_9_gram654_run8_eq)

private def box17503_9_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram654_run8 0 0 8 10 (-173368048372835) false).map Grid.toRows)
private def box17503_9_gram654_left : Option (Grid 11) := box17503_9_gram654_leftRows.map Grid.ofRows
private theorem box17503_9_gram654_left_eq : splitChild? row17503Orientation.signs box17503_9_gram654_run8 0 0 8 10 (-173368048372835) false = box17503_9_gram654_left := by decide +kernel

private def box17503_9_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram654_run8 0 0 8 10 (-173368048372835) true).map Grid.toRows)
private def box17503_9_gram654_right : Option (Grid 11) := box17503_9_gram654_rightRows.map Grid.ofRows
private theorem box17503_9_gram654_right_eq : splitChild? row17503Orientation.signs box17503_9_gram654_run8 0 0 8 10 (-173368048372835) true = box17503_9_gram654_right := by decide +kernel

private def box17503_9_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram654_left.bind (run row17503Orientation.signs 8 0x9410409660949062605290816081408186716571803192a064a981a961a975a85198a0986194508495a354a3718387a154a18491a39143919381a08190814081a9419031803164a981a953a891a851a8a38592a1a980))).map Grid.toRows)
private def box17503_9_gram655_run0 : Option (Grid 11) := box17503_9_gram655_run0Rows.map Grid.ofRows
private theorem box17503_9_gram655_run0_eq : (box17503_9_gram654_left.bind (run row17503Orientation.signs 8 0x9410409660949062605290816081408186716571803192a064a981a961a975a85198a0986194508495a354a3718387a154a18491a39143919381a08190814081a9419031803164a981a953a891a851a8a38592a1a980)) = box17503_9_gram655_run0 := by decide +kernel

private def box17503_9_gram655_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram655_run0.bind (run row17503Orientation.signs 8 0x9410409660949062605290816081408186716571803192a064a981a961a975a85198a0986194508495a354a3718387a154a18491a39143919381a08190814081a94190318031))).map Grid.toRows)
private def box17503_9_gram655_run8 : Option (Grid 11) := box17503_9_gram655_run8Rows.map Grid.ofRows
private theorem box17503_9_gram655_run8_eq : (box17503_9_gram655_run0.bind (run row17503Orientation.signs 8 0x9410409660949062605290816081408186716571803192a064a981a961a975a85198a0986194508495a354a3718387a154a18491a39143919381a08190814081a94190318031)) = box17503_9_gram655_run8 := by decide +kernel

private def box17503_9_gram655_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram655_run8.bind (run row17503Orientation.signs 8 0x9410409660949062605290816081408186716571803192a064a981a961a975a85198a0986194508495a354a3718387a154a18491a391))).map Grid.toRows)
private def box17503_9_gram655_run16 : Option (Grid 11) := box17503_9_gram655_run16Rows.map Grid.ofRows
private theorem box17503_9_gram655_run16_eq : (box17503_9_gram655_run8.bind (run row17503Orientation.signs 8 0x9410409660949062605290816081408186716571803192a064a981a961a975a85198a0986194508495a354a3718387a154a18491a391)) = box17503_9_gram655_run16 := by decide +kernel

private def box17503_9_gram655_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram655_run16.bind (run row17503Orientation.signs 8 0x9410409660949062605290816081408186716571803192a064a981a961a975a85198a0986194))).map Grid.toRows)
private def box17503_9_gram655_run24 : Option (Grid 11) := box17503_9_gram655_run24Rows.map Grid.ofRows
private theorem box17503_9_gram655_run24_eq : (box17503_9_gram655_run16.bind (run row17503Orientation.signs 8 0x9410409660949062605290816081408186716571803192a064a981a961a975a85198a0986194)) = box17503_9_gram655_run24 := by decide +kernel

private def box17503_9_gram655_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram655_run24.bind (run row17503Orientation.signs 8 0x94104096609490626052908160814081867165718031))).map Grid.toRows)
private def box17503_9_gram655_run32 : Option (Grid 11) := box17503_9_gram655_run32Rows.map Grid.ofRows
private theorem box17503_9_gram655_run32_eq : (box17503_9_gram655_run24.bind (run row17503Orientation.signs 8 0x94104096609490626052908160814081867165718031)) = box17503_9_gram655_run32 := by decide +kernel

private def box17503_9_gram655_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram655_run32.bind (run row17503Orientation.signs 3 0x941040966094))).map Grid.toRows)
private def box17503_9_gram655_run40 : Option (Grid 11) := box17503_9_gram655_run40Rows.map Grid.ofRows
private theorem box17503_9_gram655_run40_eq : (box17503_9_gram655_run32.bind (run row17503Orientation.signs 3 0x941040966094)) = box17503_9_gram655_run40 := by decide +kernel

private theorem box17503_9_gram655_run : box17503_9_gram654_left.bind (run row17503Orientation.signs 43 0x9410409660949062605290816081408186716571803192a064a981a961a975a85198a0986194508495a354a3718387a154a18491a39143919381a08190814081a9419031803164a981a953a891a851a8a38592a1a980) = box17503_9_gram655_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x9410409660949062605290816081408186716571803192a064a981a961a975a85198a0986194508495a354a3718387a154a18491a39143919381a08190814081a9419031803164a981a953a891a851a8a38592a1a980 box17503_9_gram655_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x9410409660949062605290816081408186716571803192a064a981a961a975a85198a0986194508495a354a3718387a154a18491a39143919381a08190814081a94190318031 box17503_9_gram655_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x9410409660949062605290816081408186716571803192a064a981a961a975a85198a0986194508495a354a3718387a154a18491a391 box17503_9_gram655_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x9410409660949062605290816081408186716571803192a064a981a961a975a85198a0986194 box17503_9_gram655_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x94104096609490626052908160814081867165718031 box17503_9_gram655_run32_eq (box17503_9_gram655_run40_eq)))))

def box17503_9_gram655 : Tree 11 := .close 43 0x9410409660949062605290816081408186716571803192a064a981a961a975a85198a0986194508495a354a3718387a154a18491a39143919381a08190814081a9419031803164a981a953a891a851a8a38592a1a980
private theorem box17503_9_gram655_checked : box17503_9_gram655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram654_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram655_run (by decide +kernel)

private theorem box17503_9_gram656_run : box17503_9_gram654_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram654_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram654_right

private def box17503_9_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram654_right 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram656_left : Option (Grid 11) := box17503_9_gram656_leftRows.map Grid.ofRows
private theorem box17503_9_gram656_left_eq : splitChild? row17503Orientation.signs box17503_9_gram654_right 0 0 1 8 (125347651575098) false = box17503_9_gram656_left := by decide +kernel

private def box17503_9_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram654_right 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram656_right : Option (Grid 11) := box17503_9_gram656_rightRows.map Grid.ofRows
private theorem box17503_9_gram656_right_eq : splitChild? row17503Orientation.signs box17503_9_gram654_right 0 0 1 8 (125347651575098) true = box17503_9_gram656_right := by decide +kernel

private def box17503_9_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram656_left.bind (run row17503Orientation.signs 3 0x908140818031))).map Grid.toRows)
private def box17503_9_gram657_run0 : Option (Grid 11) := box17503_9_gram657_run0Rows.map Grid.ofRows
private theorem box17503_9_gram657_run0_eq : (box17503_9_gram656_left.bind (run row17503Orientation.signs 3 0x908140818031)) = box17503_9_gram657_run0 := by decide +kernel

private theorem box17503_9_gram657_run : box17503_9_gram656_left.bind (run row17503Orientation.signs 3 0x908140818031) = box17503_9_gram657_run0 :=
  box17503_9_gram657_run0_eq

private def box17503_9_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram657_run0 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram657_left : Option (Grid 11) := box17503_9_gram657_leftRows.map Grid.ofRows
private theorem box17503_9_gram657_left_eq : splitChild? row17503Orientation.signs box17503_9_gram657_run0 0 0 1 10 (135645544046627) false = box17503_9_gram657_left := by decide +kernel

private def box17503_9_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram657_run0 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram657_right : Option (Grid 11) := box17503_9_gram657_rightRows.map Grid.ofRows
private theorem box17503_9_gram657_right_eq : splitChild? row17503Orientation.signs box17503_9_gram657_run0 0 0 1 10 (135645544046627) true = box17503_9_gram657_right := by decide +kernel

private def box17503_9_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram657_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_9_gram658_run0 : Option (Grid 11) := box17503_9_gram658_run0Rows.map Grid.ofRows
private theorem box17503_9_gram658_run0_eq : (box17503_9_gram657_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_9_gram658_run0 := by decide +kernel

private theorem box17503_9_gram658_run : box17503_9_gram657_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_9_gram658_run0 :=
  box17503_9_gram658_run0_eq

private def box17503_9_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram658_run0 0 0 8 10 (-160793880264100) false).map Grid.toRows)
private def box17503_9_gram658_left : Option (Grid 11) := box17503_9_gram658_leftRows.map Grid.ofRows
private theorem box17503_9_gram658_left_eq : splitChild? row17503Orientation.signs box17503_9_gram658_run0 0 0 8 10 (-160793880264100) false = box17503_9_gram658_left := by decide +kernel

private def box17503_9_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram658_run0 0 0 8 10 (-160793880264100) true).map Grid.toRows)
private def box17503_9_gram658_right : Option (Grid 11) := box17503_9_gram658_rightRows.map Grid.ofRows
private theorem box17503_9_gram658_right_eq : splitChild? row17503Orientation.signs box17503_9_gram658_run0 0 0 8 10 (-160793880264100) true = box17503_9_gram658_right := by decide +kernel

private def box17503_9_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram658_left.bind (run row17503Orientation.signs 8 0xa852a27182717261a2512180824061205198429682a5619495a392a1218064a960529381a371a94142a021a095a853a891a851a850a8a098718387a184a1a081))).map Grid.toRows)
private def box17503_9_gram659_run0 : Option (Grid 11) := box17503_9_gram659_run0Rows.map Grid.ofRows
private theorem box17503_9_gram659_run0_eq : (box17503_9_gram658_left.bind (run row17503Orientation.signs 8 0xa852a27182717261a2512180824061205198429682a5619495a392a1218064a960529381a371a94142a021a095a853a891a851a850a8a098718387a184a1a081)) = box17503_9_gram659_run0 := by decide +kernel

private def box17503_9_gram659_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram659_run0.bind (run row17503Orientation.signs 8 0xa852a27182717261a2512180824061205198429682a5619495a392a1218064a960529381a371a94142a021a095a853a8))).map Grid.toRows)
private def box17503_9_gram659_run8 : Option (Grid 11) := box17503_9_gram659_run8Rows.map Grid.ofRows
private theorem box17503_9_gram659_run8_eq : (box17503_9_gram659_run0.bind (run row17503Orientation.signs 8 0xa852a27182717261a2512180824061205198429682a5619495a392a1218064a960529381a371a94142a021a095a853a8)) = box17503_9_gram659_run8 := by decide +kernel

private def box17503_9_gram659_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram659_run8.bind (run row17503Orientation.signs 8 0xa852a27182717261a2512180824061205198429682a5619495a392a1218064a9))).map Grid.toRows)
private def box17503_9_gram659_run16 : Option (Grid 11) := box17503_9_gram659_run16Rows.map Grid.ofRows
private theorem box17503_9_gram659_run16_eq : (box17503_9_gram659_run8.bind (run row17503Orientation.signs 8 0xa852a27182717261a2512180824061205198429682a5619495a392a1218064a9)) = box17503_9_gram659_run16 := by decide +kernel

private def box17503_9_gram659_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram659_run16.bind (run row17503Orientation.signs 8 0xa852a27182717261a251218082406120))).map Grid.toRows)
private def box17503_9_gram659_run24 : Option (Grid 11) := box17503_9_gram659_run24Rows.map Grid.ofRows
private theorem box17503_9_gram659_run24_eq : (box17503_9_gram659_run16.bind (run row17503Orientation.signs 8 0xa852a27182717261a251218082406120)) = box17503_9_gram659_run24 := by decide +kernel

private theorem box17503_9_gram659_run : box17503_9_gram658_left.bind (run row17503Orientation.signs 32 0xa852a27182717261a2512180824061205198429682a5619495a392a1218064a960529381a371a94142a021a095a853a891a851a850a8a098718387a184a1a081) = box17503_9_gram659_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa852a27182717261a2512180824061205198429682a5619495a392a1218064a960529381a371a94142a021a095a853a891a851a850a8a098718387a184a1a081 box17503_9_gram659_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa852a27182717261a2512180824061205198429682a5619495a392a1218064a960529381a371a94142a021a095a853a8 box17503_9_gram659_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa852a27182717261a2512180824061205198429682a5619495a392a1218064a9 box17503_9_gram659_run16_eq (box17503_9_gram659_run24_eq)))

def box17503_9_gram659 : Tree 11 := .close 32 0xa852a27182717261a2512180824061205198429682a5619495a392a1218064a960529381a371a94142a021a095a853a891a851a850a8a098718387a184a1a081
private theorem box17503_9_gram659_checked : box17503_9_gram659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram658_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram659_run (by decide +kernel)

private def box17503_9_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram658_right.bind (run row17503Orientation.signs 2 0x53a8a385))).map Grid.toRows)
private def box17503_9_gram660_run0 : Option (Grid 11) := box17503_9_gram660_run0Rows.map Grid.ofRows
private theorem box17503_9_gram660_run0_eq : (box17503_9_gram658_right.bind (run row17503Orientation.signs 2 0x53a8a385)) = box17503_9_gram660_run0 := by decide +kernel

private theorem box17503_9_gram660_run : box17503_9_gram658_right.bind (run row17503Orientation.signs 2 0x53a8a385) = box17503_9_gram660_run0 :=
  box17503_9_gram660_run0_eq

private def box17503_9_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram660_run0 0 0 1 8 (113152862739230) false).map Grid.toRows)
private def box17503_9_gram660_left : Option (Grid 11) := box17503_9_gram660_leftRows.map Grid.ofRows
private theorem box17503_9_gram660_left_eq : splitChild? row17503Orientation.signs box17503_9_gram660_run0 0 0 1 8 (113152862739230) false = box17503_9_gram660_left := by decide +kernel

private def box17503_9_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram660_run0 0 0 1 8 (113152862739230) true).map Grid.toRows)
private def box17503_9_gram660_right : Option (Grid 11) := box17503_9_gram660_rightRows.map Grid.ofRows
private theorem box17503_9_gram660_right_eq : splitChild? row17503Orientation.signs box17503_9_gram660_run0 0 0 1 8 (113152862739230) true = box17503_9_gram660_right := by decide +kernel

private def box17503_9_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram660_left.bind (run row17503Orientation.signs 8 0x2176619491a2615272a16480218064a982a5a285605282a0a98051a850a8a08140818031))).map Grid.toRows)
private def box17503_9_gram661_run0 : Option (Grid 11) := box17503_9_gram661_run0Rows.map Grid.ofRows
private theorem box17503_9_gram661_run0_eq : (box17503_9_gram660_left.bind (run row17503Orientation.signs 8 0x2176619491a2615272a16480218064a982a5a285605282a0a98051a850a8a08140818031)) = box17503_9_gram661_run0 := by decide +kernel

private def box17503_9_gram661_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram661_run0.bind (run row17503Orientation.signs 8 0x2176619491a2615272a16480218064a982a5a285))).map Grid.toRows)
private def box17503_9_gram661_run8 : Option (Grid 11) := box17503_9_gram661_run8Rows.map Grid.ofRows
private theorem box17503_9_gram661_run8_eq : (box17503_9_gram661_run0.bind (run row17503Orientation.signs 8 0x2176619491a2615272a16480218064a982a5a285)) = box17503_9_gram661_run8 := by decide +kernel

private def box17503_9_gram661_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram661_run8.bind (run row17503Orientation.signs 2 0x21766194))).map Grid.toRows)
private def box17503_9_gram661_run16 : Option (Grid 11) := box17503_9_gram661_run16Rows.map Grid.ofRows
private theorem box17503_9_gram661_run16_eq : (box17503_9_gram661_run8.bind (run row17503Orientation.signs 2 0x21766194)) = box17503_9_gram661_run16 := by decide +kernel

private theorem box17503_9_gram661_run : box17503_9_gram660_left.bind (run row17503Orientation.signs 18 0x2176619491a2615272a16480218064a982a5a285605282a0a98051a850a8a08140818031) = box17503_9_gram661_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x2176619491a2615272a16480218064a982a5a285605282a0a98051a850a8a08140818031 box17503_9_gram661_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x2176619491a2615272a16480218064a982a5a285 box17503_9_gram661_run8_eq (box17503_9_gram661_run16_eq))

def box17503_9_gram661 : Tree 11 := .close 18 0x2176619491a2615272a16480218064a982a5a285605282a0a98051a850a8a08140818031
private theorem box17503_9_gram661_checked : box17503_9_gram661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram660_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram661_run (by decide +kernel)

private def box17503_9_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram660_right.bind (run row17503Orientation.signs 8 0x51a2517275a1a271a251218051987296927682a5954397a154a192a1978193814381a2517251218075a853a891a851a8519895a3718387a184a1a981a38193818031))).map Grid.toRows)
private def box17503_9_gram662_run0 : Option (Grid 11) := box17503_9_gram662_run0Rows.map Grid.ofRows
private theorem box17503_9_gram662_run0_eq : (box17503_9_gram660_right.bind (run row17503Orientation.signs 8 0x51a2517275a1a271a251218051987296927682a5954397a154a192a1978193814381a2517251218075a853a891a851a8519895a3718387a184a1a981a38193818031)) = box17503_9_gram662_run0 := by decide +kernel

private def box17503_9_gram662_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram662_run0.bind (run row17503Orientation.signs 8 0x51a2517275a1a271a251218051987296927682a5954397a154a192a1978193814381a2517251218075a853a891a851a85198))).map Grid.toRows)
private def box17503_9_gram662_run8 : Option (Grid 11) := box17503_9_gram662_run8Rows.map Grid.ofRows
private theorem box17503_9_gram662_run8_eq : (box17503_9_gram662_run0.bind (run row17503Orientation.signs 8 0x51a2517275a1a271a251218051987296927682a5954397a154a192a1978193814381a2517251218075a853a891a851a85198)) = box17503_9_gram662_run8 := by decide +kernel

private def box17503_9_gram662_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram662_run8.bind (run row17503Orientation.signs 8 0x51a2517275a1a271a251218051987296927682a5954397a154a192a1978193814381))).map Grid.toRows)
private def box17503_9_gram662_run16 : Option (Grid 11) := box17503_9_gram662_run16Rows.map Grid.ofRows
private theorem box17503_9_gram662_run16_eq : (box17503_9_gram662_run8.bind (run row17503Orientation.signs 8 0x51a2517275a1a271a251218051987296927682a5954397a154a192a1978193814381)) = box17503_9_gram662_run16 := by decide +kernel

private def box17503_9_gram662_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram662_run16.bind (run row17503Orientation.signs 8 0x51a2517275a1a271a2512180519872969276))).map Grid.toRows)
private def box17503_9_gram662_run24 : Option (Grid 11) := box17503_9_gram662_run24Rows.map Grid.ofRows
private theorem box17503_9_gram662_run24_eq : (box17503_9_gram662_run16.bind (run row17503Orientation.signs 8 0x51a2517275a1a271a2512180519872969276)) = box17503_9_gram662_run24 := by decide +kernel

private def box17503_9_gram662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram662_run24.bind (run row17503Orientation.signs 1 0x51a2))).map Grid.toRows)
private def box17503_9_gram662_run32 : Option (Grid 11) := box17503_9_gram662_run32Rows.map Grid.ofRows
private theorem box17503_9_gram662_run32_eq : (box17503_9_gram662_run24.bind (run row17503Orientation.signs 1 0x51a2)) = box17503_9_gram662_run32 := by decide +kernel

private theorem box17503_9_gram662_run : box17503_9_gram660_right.bind (run row17503Orientation.signs 33 0x51a2517275a1a271a251218051987296927682a5954397a154a192a1978193814381a2517251218075a853a891a851a8519895a3718387a184a1a981a38193818031) = box17503_9_gram662_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x51a2517275a1a271a251218051987296927682a5954397a154a192a1978193814381a2517251218075a853a891a851a8519895a3718387a184a1a981a38193818031 box17503_9_gram662_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x51a2517275a1a271a251218051987296927682a5954397a154a192a1978193814381a2517251218075a853a891a851a85198 box17503_9_gram662_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x51a2517275a1a271a251218051987296927682a5954397a154a192a1978193814381 box17503_9_gram662_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x51a2517275a1a271a2512180519872969276 box17503_9_gram662_run24_eq (box17503_9_gram662_run32_eq))))

def box17503_9_gram662 : Tree 11 := .close 33 0x51a2517275a1a271a251218051987296927682a5954397a154a192a1978193814381a2517251218075a853a891a851a8519895a3718387a184a1a981a38193818031
private theorem box17503_9_gram662_checked : box17503_9_gram662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram660_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram662_run (by decide +kernel)

def box17503_9_gram660 : Tree 11 := .split 2 0x53a8a385 1 8 (113152862739230) box17503_9_gram661 box17503_9_gram662
private theorem box17503_9_gram660_checked : box17503_9_gram660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram658_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram660_run box17503_9_gram660_left_eq box17503_9_gram660_right_eq box17503_9_gram661_checked box17503_9_gram662_checked

def box17503_9_gram658 : Tree 11 := .split 1 0xa041 8 10 (-160793880264100) box17503_9_gram659 box17503_9_gram660
private theorem box17503_9_gram658_checked : box17503_9_gram658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram657_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram658_run box17503_9_gram658_left_eq box17503_9_gram658_right_eq box17503_9_gram659_checked box17503_9_gram660_checked

private def box17503_9_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram657_right.bind (run row17503Orientation.signs 8 0x8671619464a961a95198a09895a393819081a371a94153a891a891a4718387a184a1a381a081))).map Grid.toRows)
private def box17503_9_gram663_run0 : Option (Grid 11) := box17503_9_gram663_run0Rows.map Grid.ofRows
private theorem box17503_9_gram663_run0_eq : (box17503_9_gram657_right.bind (run row17503Orientation.signs 8 0x8671619464a961a95198a09895a393819081a371a94153a891a891a4718387a184a1a381a081)) = box17503_9_gram663_run0 := by decide +kernel

private def box17503_9_gram663_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram663_run0.bind (run row17503Orientation.signs 8 0x8671619464a961a95198a09895a393819081a371a941))).map Grid.toRows)
private def box17503_9_gram663_run8 : Option (Grid 11) := box17503_9_gram663_run8Rows.map Grid.ofRows
private theorem box17503_9_gram663_run8_eq : (box17503_9_gram663_run0.bind (run row17503Orientation.signs 8 0x8671619464a961a95198a09895a393819081a371a941)) = box17503_9_gram663_run8 := by decide +kernel

private def box17503_9_gram663_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram663_run8.bind (run row17503Orientation.signs 3 0x8671619464a9))).map Grid.toRows)
private def box17503_9_gram663_run16 : Option (Grid 11) := box17503_9_gram663_run16Rows.map Grid.ofRows
private theorem box17503_9_gram663_run16_eq : (box17503_9_gram663_run8.bind (run row17503Orientation.signs 3 0x8671619464a9)) = box17503_9_gram663_run16 := by decide +kernel

private theorem box17503_9_gram663_run : box17503_9_gram657_right.bind (run row17503Orientation.signs 19 0x8671619464a961a95198a09895a393819081a371a94153a891a891a4718387a184a1a381a081) = box17503_9_gram663_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8671619464a961a95198a09895a393819081a371a94153a891a891a4718387a184a1a381a081 box17503_9_gram663_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8671619464a961a95198a09895a393819081a371a941 box17503_9_gram663_run8_eq (box17503_9_gram663_run16_eq))

private def box17503_9_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram663_run16 0 0 8 10 (-160793880264100) false).map Grid.toRows)
private def box17503_9_gram663_left : Option (Grid 11) := box17503_9_gram663_leftRows.map Grid.ofRows
private theorem box17503_9_gram663_left_eq : splitChild? row17503Orientation.signs box17503_9_gram663_run16 0 0 8 10 (-160793880264100) false = box17503_9_gram663_left := by decide +kernel

private def box17503_9_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram663_run16 0 0 8 10 (-160793880264100) true).map Grid.toRows)
private def box17503_9_gram663_right : Option (Grid 11) := box17503_9_gram663_rightRows.map Grid.ofRows
private theorem box17503_9_gram663_right_eq : splitChild? row17503Orientation.signs box17503_9_gram663_run16 0 0 8 10 (-160793880264100) true = box17503_9_gram663_right := by decide +kernel

private def box17503_9_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram663_left.bind (run row17503Orientation.signs 8 0x6052608186716571652061a975a891a851a850a8a098619460847183605287a184a150a1a981a0816480))).map Grid.toRows)
private def box17503_9_gram664_run0 : Option (Grid 11) := box17503_9_gram664_run0Rows.map Grid.ofRows
private theorem box17503_9_gram664_run0_eq : (box17503_9_gram663_left.bind (run row17503Orientation.signs 8 0x6052608186716571652061a975a891a851a850a8a098619460847183605287a184a150a1a981a0816480)) = box17503_9_gram664_run0 := by decide +kernel

private def box17503_9_gram664_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram664_run0.bind (run row17503Orientation.signs 8 0x6052608186716571652061a975a891a851a850a8a09861946084))).map Grid.toRows)
private def box17503_9_gram664_run8 : Option (Grid 11) := box17503_9_gram664_run8Rows.map Grid.ofRows
private theorem box17503_9_gram664_run8_eq : (box17503_9_gram664_run0.bind (run row17503Orientation.signs 8 0x6052608186716571652061a975a891a851a850a8a09861946084)) = box17503_9_gram664_run8 := by decide +kernel

private def box17503_9_gram664_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram664_run8.bind (run row17503Orientation.signs 5 0x60526081867165716520))).map Grid.toRows)
private def box17503_9_gram664_run16 : Option (Grid 11) := box17503_9_gram664_run16Rows.map Grid.ofRows
private theorem box17503_9_gram664_run16_eq : (box17503_9_gram664_run8.bind (run row17503Orientation.signs 5 0x60526081867165716520)) = box17503_9_gram664_run16 := by decide +kernel

private theorem box17503_9_gram664_run : box17503_9_gram663_left.bind (run row17503Orientation.signs 21 0x6052608186716571652061a975a891a851a850a8a098619460847183605287a184a150a1a981a0816480) = box17503_9_gram664_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x6052608186716571652061a975a891a851a850a8a098619460847183605287a184a150a1a981a0816480 box17503_9_gram664_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x6052608186716571652061a975a891a851a850a8a09861946084 box17503_9_gram664_run8_eq (box17503_9_gram664_run16_eq))

def box17503_9_gram664 : Tree 11 := .close 21 0x6052608186716571652061a975a891a851a850a8a098619460847183605287a184a150a1a981a0816480
private theorem box17503_9_gram664_checked : box17503_9_gram664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram663_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram664_run (by decide +kernel)

private def box17503_9_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram663_right.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692a142516480605254a1867151a850a861946480))).map Grid.toRows)
private def box17503_9_gram665_run0 : Option (Grid 11) := box17503_9_gram665_run0Rows.map Grid.ofRows
private theorem box17503_9_gram665_run0_eq : (box17503_9_gram663_right.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692a142516480605254a1867151a850a861946480)) = box17503_9_gram665_run0 := by decide +kernel

private def box17503_9_gram665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram665_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692a14251))).map Grid.toRows)
private def box17503_9_gram665_run8 : Option (Grid 11) := box17503_9_gram665_run8Rows.map Grid.ofRows
private theorem box17503_9_gram665_run8_eq : (box17503_9_gram665_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692a14251)) = box17503_9_gram665_run8 := by decide +kernel

private theorem box17503_9_gram665_run : box17503_9_gram663_right.bind (run row17503Orientation.signs 16 0x312032a921a9a2858240429692a142516480605254a1867151a850a861946480) = box17503_9_gram665_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x312032a921a9a2858240429692a142516480605254a1867151a850a861946480 box17503_9_gram665_run0_eq (box17503_9_gram665_run8_eq)

def box17503_9_gram665 : Tree 11 := .close 16 0x312032a921a9a2858240429692a142516480605254a1867151a850a861946480
private theorem box17503_9_gram665_checked : box17503_9_gram665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram663_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram665_run (by decide +kernel)

def box17503_9_gram663 : Tree 11 := .split 19 0x8671619464a961a95198a09895a393819081a371a94153a891a891a4718387a184a1a381a081 8 10 (-160793880264100) box17503_9_gram664 box17503_9_gram665
private theorem box17503_9_gram663_checked : box17503_9_gram663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram657_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram663_run box17503_9_gram663_left_eq box17503_9_gram663_right_eq box17503_9_gram664_checked box17503_9_gram665_checked

def box17503_9_gram657 : Tree 11 := .split 3 0x908140818031 1 10 (135645544046627) box17503_9_gram658 box17503_9_gram663
private theorem box17503_9_gram657_checked : box17503_9_gram657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram656_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram657_run box17503_9_gram657_left_eq box17503_9_gram657_right_eq box17503_9_gram658_checked box17503_9_gram663_checked

private def box17503_9_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram656_right.bind (run row17503Orientation.signs 8 0x60526081657186906130509860849062605265716371869061949062605264806084508454a36052867165715198a3856194508495a354a375a1403164a961a953a8519895a354a193814381a371a94175a853a891a87183518387a184a192a1a98190818031))).map Grid.toRows)
private def box17503_9_gram666_run0 : Option (Grid 11) := box17503_9_gram666_run0Rows.map Grid.ofRows
private theorem box17503_9_gram666_run0_eq : (box17503_9_gram656_right.bind (run row17503Orientation.signs 8 0x60526081657186906130509860849062605265716371869061949062605264806084508454a36052867165715198a3856194508495a354a375a1403164a961a953a8519895a354a193814381a371a94175a853a891a87183518387a184a192a1a98190818031)) = box17503_9_gram666_run0 := by decide +kernel

private def box17503_9_gram666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram666_run0.bind (run row17503Orientation.signs 8 0x60526081657186906130509860849062605265716371869061949062605264806084508454a36052867165715198a3856194508495a354a375a1403164a961a953a8519895a354a193814381a371a94175a853a891a8))).map Grid.toRows)
private def box17503_9_gram666_run8 : Option (Grid 11) := box17503_9_gram666_run8Rows.map Grid.ofRows
private theorem box17503_9_gram666_run8_eq : (box17503_9_gram666_run0.bind (run row17503Orientation.signs 8 0x60526081657186906130509860849062605265716371869061949062605264806084508454a36052867165715198a3856194508495a354a375a1403164a961a953a8519895a354a193814381a371a94175a853a891a8)) = box17503_9_gram666_run8 := by decide +kernel

private def box17503_9_gram666_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram666_run8.bind (run row17503Orientation.signs 8 0x60526081657186906130509860849062605265716371869061949062605264806084508454a36052867165715198a3856194508495a354a375a1403164a961a953a8519895a3))).map Grid.toRows)
private def box17503_9_gram666_run16 : Option (Grid 11) := box17503_9_gram666_run16Rows.map Grid.ofRows
private theorem box17503_9_gram666_run16_eq : (box17503_9_gram666_run8.bind (run row17503Orientation.signs 8 0x60526081657186906130509860849062605265716371869061949062605264806084508454a36052867165715198a3856194508495a354a375a1403164a961a953a8519895a3)) = box17503_9_gram666_run16 := by decide +kernel

private def box17503_9_gram666_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram666_run16.bind (run row17503Orientation.signs 8 0x60526081657186906130509860849062605265716371869061949062605264806084508454a36052867165715198a3856194508495a3))).map Grid.toRows)
private def box17503_9_gram666_run24 : Option (Grid 11) := box17503_9_gram666_run24Rows.map Grid.ofRows
private theorem box17503_9_gram666_run24_eq : (box17503_9_gram666_run16.bind (run row17503Orientation.signs 8 0x60526081657186906130509860849062605265716371869061949062605264806084508454a36052867165715198a3856194508495a3)) = box17503_9_gram666_run24 := by decide +kernel

private def box17503_9_gram666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram666_run24.bind (run row17503Orientation.signs 8 0x60526081657186906130509860849062605265716371869061949062605264806084508454a3))).map Grid.toRows)
private def box17503_9_gram666_run32 : Option (Grid 11) := box17503_9_gram666_run32Rows.map Grid.ofRows
private theorem box17503_9_gram666_run32_eq : (box17503_9_gram666_run24.bind (run row17503Orientation.signs 8 0x60526081657186906130509860849062605265716371869061949062605264806084508454a3)) = box17503_9_gram666_run32 := by decide +kernel

private def box17503_9_gram666_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram666_run32.bind (run row17503Orientation.signs 8 0x60526081657186906130509860849062605265716371))).map Grid.toRows)
private def box17503_9_gram666_run40 : Option (Grid 11) := box17503_9_gram666_run40Rows.map Grid.ofRows
private theorem box17503_9_gram666_run40_eq : (box17503_9_gram666_run32.bind (run row17503Orientation.signs 8 0x60526081657186906130509860849062605265716371)) = box17503_9_gram666_run40 := by decide +kernel

private def box17503_9_gram666_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram666_run40.bind (run row17503Orientation.signs 3 0x605260816571))).map Grid.toRows)
private def box17503_9_gram666_run48 : Option (Grid 11) := box17503_9_gram666_run48Rows.map Grid.ofRows
private theorem box17503_9_gram666_run48_eq : (box17503_9_gram666_run40.bind (run row17503Orientation.signs 3 0x605260816571)) = box17503_9_gram666_run48 := by decide +kernel

private theorem box17503_9_gram666_run : box17503_9_gram656_right.bind (run row17503Orientation.signs 51 0x60526081657186906130509860849062605265716371869061949062605264806084508454a36052867165715198a3856194508495a354a375a1403164a961a953a8519895a354a193814381a371a94175a853a891a87183518387a184a192a1a98190818031) = box17503_9_gram666_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x60526081657186906130509860849062605265716371869061949062605264806084508454a36052867165715198a3856194508495a354a375a1403164a961a953a8519895a354a193814381a371a94175a853a891a87183518387a184a192a1a98190818031 box17503_9_gram666_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x60526081657186906130509860849062605265716371869061949062605264806084508454a36052867165715198a3856194508495a354a375a1403164a961a953a8519895a354a193814381a371a94175a853a891a8 box17503_9_gram666_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x60526081657186906130509860849062605265716371869061949062605264806084508454a36052867165715198a3856194508495a354a375a1403164a961a953a8519895a3 box17503_9_gram666_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x60526081657186906130509860849062605265716371869061949062605264806084508454a36052867165715198a3856194508495a3 box17503_9_gram666_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x60526081657186906130509860849062605265716371869061949062605264806084508454a3 box17503_9_gram666_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x60526081657186906130509860849062605265716371 box17503_9_gram666_run40_eq (box17503_9_gram666_run48_eq))))))

def box17503_9_gram666 : Tree 11 := .close 51 0x60526081657186906130509860849062605265716371869061949062605264806084508454a36052867165715198a3856194508495a354a375a1403164a961a953a8519895a354a193814381a371a94175a853a891a87183518387a184a192a1a98190818031
private theorem box17503_9_gram666_checked : box17503_9_gram666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram656_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram666_run (by decide +kernel)

def box17503_9_gram656 : Tree 11 := .split 0 0x0 1 8 (125347651575098) box17503_9_gram657 box17503_9_gram666
private theorem box17503_9_gram656_checked : box17503_9_gram656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram654_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram656_run box17503_9_gram656_left_eq box17503_9_gram656_right_eq box17503_9_gram657_checked box17503_9_gram666_checked

def box17503_9_gram654 : Tree 11 := .split 11 0x53a8a38590819031938191a891a451a484a1a081a371 8 10 (-173368048372835) box17503_9_gram655 box17503_9_gram656
theorem box17503_9_gram654_checked : box17503_9_gram654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram620_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram654_run box17503_9_gram654_left_eq box17503_9_gram654_right_eq box17503_9_gram655_checked box17503_9_gram656_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

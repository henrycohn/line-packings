module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram268_run : box17503_6_gram236_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram236_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram236_right

private def box17503_6_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram236_right 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram268_left : Option (Grid 11) := box17503_6_gram268_leftRows.map Grid.ofRows
private theorem box17503_6_gram268_left_eq : splitChild? row17503Orientation.signs box17503_6_gram236_right 0 0 1 8 (172583114980650) false = box17503_6_gram268_left := by decide +kernel

private def box17503_6_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram236_right 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram268_right : Option (Grid 11) := box17503_6_gram268_rightRows.map Grid.ofRows
private theorem box17503_6_gram268_right_eq : splitChild? row17503Orientation.signs box17503_6_gram236_right 0 0 1 8 (172583114980650) true = box17503_6_gram268_right := by decide +kernel

private def box17503_6_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram268_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram269_run0 : Option (Grid 11) := box17503_6_gram269_run0Rows.map Grid.ofRows
private theorem box17503_6_gram269_run0_eq : (box17503_6_gram268_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram269_run0 := by decide +kernel

private theorem box17503_6_gram269_run : box17503_6_gram268_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram269_run0 :=
  box17503_6_gram269_run0_eq

private def box17503_6_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram269_run0 0 0 1 10 (82749342637072) false).map Grid.toRows)
private def box17503_6_gram269_left : Option (Grid 11) := box17503_6_gram269_leftRows.map Grid.ofRows
private theorem box17503_6_gram269_left_eq : splitChild? row17503Orientation.signs box17503_6_gram269_run0 0 0 1 10 (82749342637072) false = box17503_6_gram269_left := by decide +kernel

private def box17503_6_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram269_run0 0 0 1 10 (82749342637072) true).map Grid.toRows)
private def box17503_6_gram269_right : Option (Grid 11) := box17503_6_gram269_rightRows.map Grid.ofRows
private theorem box17503_6_gram269_right_eq : splitChild? row17503Orientation.signs box17503_6_gram269_run0 0 0 1 10 (82749342637072) true = box17503_6_gram269_right := by decide +kernel

private def box17503_6_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram269_left.bind (run row17503Orientation.signs 8 0x918393844381a03175a887a384a1a381a371))).map Grid.toRows)
private def box17503_6_gram270_run0 : Option (Grid 11) := box17503_6_gram270_run0Rows.map Grid.ofRows
private theorem box17503_6_gram270_run0_eq : (box17503_6_gram269_left.bind (run row17503Orientation.signs 8 0x918393844381a03175a887a384a1a381a371)) = box17503_6_gram270_run0 := by decide +kernel

private def box17503_6_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram270_run0.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_6_gram270_run8 : Option (Grid 11) := box17503_6_gram270_run8Rows.map Grid.ofRows
private theorem box17503_6_gram270_run8_eq : (box17503_6_gram270_run0.bind (run row17503Orientation.signs 1 0x9183)) = box17503_6_gram270_run8 := by decide +kernel

private theorem box17503_6_gram270_run : box17503_6_gram269_left.bind (run row17503Orientation.signs 9 0x918393844381a03175a887a384a1a381a371) = box17503_6_gram270_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x918393844381a03175a887a384a1a381a371 box17503_6_gram270_run0_eq (box17503_6_gram270_run8_eq)

private def box17503_6_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram270_run8 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram270_left : Option (Grid 11) := box17503_6_gram270_leftRows.map Grid.ofRows
private theorem box17503_6_gram270_left_eq : splitChild? row17503Orientation.signs box17503_6_gram270_run8 0 0 8 10 (-108188775249351) false = box17503_6_gram270_left := by decide +kernel

private def box17503_6_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram270_run8 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram270_right : Option (Grid 11) := box17503_6_gram270_rightRows.map Grid.ofRows
private theorem box17503_6_gram270_right_eq : splitChild? row17503Orientation.signs box17503_6_gram270_run8 0 0 8 10 (-108188775249351) true = box17503_6_gram270_right := by decide +kernel

private def box17503_6_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram270_left.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194918395439243934292a142a182a021a053a842989276a28597a4a97474a17251425182a082a597a471a4938475a174a154a174814381a25151a85187918487a184a1a081))).map Grid.toRows)
private def box17503_6_gram271_run0 : Option (Grid 11) := box17503_6_gram271_run0Rows.map Grid.ofRows
private theorem box17503_6_gram271_run0_eq : (box17503_6_gram270_left.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194918395439243934292a142a182a021a053a842989276a28597a4a97474a17251425182a082a597a471a4938475a174a154a174814381a25151a85187918487a184a1a081)) = box17503_6_gram271_run0 := by decide +kernel

private def box17503_6_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram271_run0.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194918395439243934292a142a182a021a053a842989276a28597a4a97474a17251425182a082a597a471a4938475a174a154a17481))).map Grid.toRows)
private def box17503_6_gram271_run8 : Option (Grid 11) := box17503_6_gram271_run8Rows.map Grid.ofRows
private theorem box17503_6_gram271_run8_eq : (box17503_6_gram271_run0.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194918395439243934292a142a182a021a053a842989276a28597a4a97474a17251425182a082a597a471a4938475a174a154a17481)) = box17503_6_gram271_run8 := by decide +kernel

private def box17503_6_gram271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram271_run8.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194918395439243934292a142a182a021a053a842989276a28597a4a97474a17251425182a0))).map Grid.toRows)
private def box17503_6_gram271_run16 : Option (Grid 11) := box17503_6_gram271_run16Rows.map Grid.ofRows
private theorem box17503_6_gram271_run16_eq : (box17503_6_gram271_run8.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194918395439243934292a142a182a021a053a842989276a28597a4a97474a17251425182a0)) = box17503_6_gram271_run16 := by decide +kernel

private def box17503_6_gram271_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram271_run16.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194918395439243934292a142a182a021a053a84298))).map Grid.toRows)
private def box17503_6_gram271_run24 : Option (Grid 11) := box17503_6_gram271_run24Rows.map Grid.ofRows
private theorem box17503_6_gram271_run24_eq : (box17503_6_gram271_run16.bind (run row17503Orientation.signs 8 0x21a77296a285928582942194918395439243934292a142a182a021a053a84298)) = box17503_6_gram271_run24 := by decide +kernel

private def box17503_6_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram271_run24.bind (run row17503Orientation.signs 8 0x21a77296a28592858294219491839543))).map Grid.toRows)
private def box17503_6_gram271_run32 : Option (Grid 11) := box17503_6_gram271_run32Rows.map Grid.ofRows
private theorem box17503_6_gram271_run32_eq : (box17503_6_gram271_run24.bind (run row17503Orientation.signs 8 0x21a77296a28592858294219491839543)) = box17503_6_gram271_run32 := by decide +kernel

private theorem box17503_6_gram271_run : box17503_6_gram270_left.bind (run row17503Orientation.signs 40 0x21a77296a285928582942194918395439243934292a142a182a021a053a842989276a28597a4a97474a17251425182a082a597a471a4938475a174a154a174814381a25151a85187918487a184a1a081) = box17503_6_gram271_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x21a77296a285928582942194918395439243934292a142a182a021a053a842989276a28597a4a97474a17251425182a082a597a471a4938475a174a154a174814381a25151a85187918487a184a1a081 box17503_6_gram271_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x21a77296a285928582942194918395439243934292a142a182a021a053a842989276a28597a4a97474a17251425182a082a597a471a4938475a174a154a17481 box17503_6_gram271_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x21a77296a285928582942194918395439243934292a142a182a021a053a842989276a28597a4a97474a17251425182a0 box17503_6_gram271_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x21a77296a285928582942194918395439243934292a142a182a021a053a84298 box17503_6_gram271_run24_eq (box17503_6_gram271_run32_eq))))

def box17503_6_gram271 : Tree 11 := .close 40 0x21a77296a285928582942194918395439243934292a142a182a021a053a842989276a28597a4a97474a17251425182a082a597a471a4938475a174a154a174814381a25151a85187918487a184a1a081
private theorem box17503_6_gram271_checked : box17503_6_gram271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram270_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram271_run (by decide +kernel)

private def box17503_6_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram270_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a19781a251725182a021a05187927671a4a974918374a197817481a251725175a851a85187a0879384918487a184a1a081))).map Grid.toRows)
private def box17503_6_gram272_run0 : Option (Grid 11) := box17503_6_gram272_run0Rows.map Grid.ofRows
private theorem box17503_6_gram272_run0_eq : (box17503_6_gram270_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a19781a251725182a021a05187927671a4a974918374a197817481a251725175a851a85187a0879384918487a184a1a081)) = box17503_6_gram272_run0 := by decide +kernel

private def box17503_6_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram272_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a19781a251725182a021a05187927671a4a974918374a197817481a251725175a8))).map Grid.toRows)
private def box17503_6_gram272_run8 : Option (Grid 11) := box17503_6_gram272_run8Rows.map Grid.ofRows
private theorem box17503_6_gram272_run8_eq : (box17503_6_gram272_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a19781a251725182a021a05187927671a4a974918374a197817481a251725175a8)) = box17503_6_gram272_run8 := by decide +kernel

private def box17503_6_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram272_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a19781a251725182a021a05187927671a4))).map Grid.toRows)
private def box17503_6_gram272_run16 : Option (Grid 11) := box17503_6_gram272_run16Rows.map Grid.ofRows
private theorem box17503_6_gram272_run16_eq : (box17503_6_gram272_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a19781a251725182a021a05187927671a4)) = box17503_6_gram272_run16 := by decide +kernel

private def box17503_6_gram272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram272_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1))).map Grid.toRows)
private def box17503_6_gram272_run24 : Option (Grid 11) := box17503_6_gram272_run24Rows.map Grid.ofRows
private theorem box17503_6_gram272_run24_eq : (box17503_6_gram272_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a1)) = box17503_6_gram272_run24 := by decide +kernel

private theorem box17503_6_gram272_run : box17503_6_gram270_right.bind (run row17503Orientation.signs 32 0x21a7219772969276a285976297a192a19781a251725182a021a05187927671a4a974918374a197817481a251725175a851a85187a0879384918487a184a1a081) = box17503_6_gram272_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x21a7219772969276a285976297a192a19781a251725182a021a05187927671a4a974918374a197817481a251725175a851a85187a0879384918487a184a1a081 box17503_6_gram272_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x21a7219772969276a285976297a192a19781a251725182a021a05187927671a4a974918374a197817481a251725175a8 box17503_6_gram272_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276a285976297a192a19781a251725182a021a05187927671a4 box17503_6_gram272_run16_eq (box17503_6_gram272_run24_eq)))

def box17503_6_gram272 : Tree 11 := .close 32 0x21a7219772969276a285976297a192a19781a251725182a021a05187927671a4a974918374a197817481a251725175a851a85187a0879384918487a184a1a081
private theorem box17503_6_gram272_checked : box17503_6_gram272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram270_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram272_run (by decide +kernel)

def box17503_6_gram270 : Tree 11 := .split 9 0x918393844381a03175a887a384a1a381a371 8 10 (-108188775249351) box17503_6_gram271 box17503_6_gram272
private theorem box17503_6_gram270_checked : box17503_6_gram270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram269_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram270_run box17503_6_gram270_left_eq box17503_6_gram270_right_eq box17503_6_gram271_checked box17503_6_gram272_checked

private def box17503_6_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram269_right.bind (run row17503Orientation.signs 5 0xa041408151a484a1a371))).map Grid.toRows)
private def box17503_6_gram273_run0 : Option (Grid 11) := box17503_6_gram273_run0Rows.map Grid.ofRows
private theorem box17503_6_gram273_run0_eq : (box17503_6_gram269_right.bind (run row17503Orientation.signs 5 0xa041408151a484a1a371)) = box17503_6_gram273_run0 := by decide +kernel

private theorem box17503_6_gram273_run : box17503_6_gram269_right.bind (run row17503Orientation.signs 5 0xa041408151a484a1a371) = box17503_6_gram273_run0 :=
  box17503_6_gram273_run0_eq

private def box17503_6_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram273_run0 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram273_left : Option (Grid 11) := box17503_6_gram273_leftRows.map Grid.ofRows
private theorem box17503_6_gram273_left_eq : splitChild? row17503Orientation.signs box17503_6_gram273_run0 0 0 8 10 (-108188775249351) false = box17503_6_gram273_left := by decide +kernel

private def box17503_6_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram273_run0 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram273_right : Option (Grid 11) := box17503_6_gram273_rightRows.map Grid.ofRows
private theorem box17503_6_gram273_right_eq : splitChild? row17503Orientation.signs box17503_6_gram273_run0 0 0 8 10 (-108188775249351) true = box17503_6_gram273_right := by decide +kernel

private def box17503_6_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram273_left.bind (run row17503Orientation.signs 8 0x927672a5a285928582949543934297a192a142a19381a94121a042989276a28591a2725182a021a09276a28597a475a174a17251425182a021a0a28571a4745182a082a5a985954375a154a1a25151a893845183438153a8918484a1a381a081))).map Grid.toRows)
private def box17503_6_gram274_run0 : Option (Grid 11) := box17503_6_gram274_run0Rows.map Grid.ofRows
private theorem box17503_6_gram274_run0_eq : (box17503_6_gram273_left.bind (run row17503Orientation.signs 8 0x927672a5a285928582949543934297a192a142a19381a94121a042989276a28591a2725182a021a09276a28597a475a174a17251425182a021a0a28571a4745182a082a5a985954375a154a1a25151a893845183438153a8918484a1a381a081)) = box17503_6_gram274_run0 := by decide +kernel

private def box17503_6_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram274_run0.bind (run row17503Orientation.signs 8 0x927672a5a285928582949543934297a192a142a19381a94121a042989276a28591a2725182a021a09276a28597a475a174a17251425182a021a0a28571a4745182a082a5a985954375a154a1a25151a8))).map Grid.toRows)
private def box17503_6_gram274_run8 : Option (Grid 11) := box17503_6_gram274_run8Rows.map Grid.ofRows
private theorem box17503_6_gram274_run8_eq : (box17503_6_gram274_run0.bind (run row17503Orientation.signs 8 0x927672a5a285928582949543934297a192a142a19381a94121a042989276a28591a2725182a021a09276a28597a475a174a17251425182a021a0a28571a4745182a082a5a985954375a154a1a25151a8)) = box17503_6_gram274_run8 := by decide +kernel

private def box17503_6_gram274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram274_run8.bind (run row17503Orientation.signs 8 0x927672a5a285928582949543934297a192a142a19381a94121a042989276a28591a2725182a021a09276a28597a475a174a17251425182a021a0a28571a47451))).map Grid.toRows)
private def box17503_6_gram274_run16 : Option (Grid 11) := box17503_6_gram274_run16Rows.map Grid.ofRows
private theorem box17503_6_gram274_run16_eq : (box17503_6_gram274_run8.bind (run row17503Orientation.signs 8 0x927672a5a285928582949543934297a192a142a19381a94121a042989276a28591a2725182a021a09276a28597a475a174a17251425182a021a0a28571a47451)) = box17503_6_gram274_run16 := by decide +kernel

private def box17503_6_gram274_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram274_run16.bind (run row17503Orientation.signs 8 0x927672a5a285928582949543934297a192a142a19381a94121a042989276a28591a2725182a021a09276a28597a475a1))).map Grid.toRows)
private def box17503_6_gram274_run24 : Option (Grid 11) := box17503_6_gram274_run24Rows.map Grid.ofRows
private theorem box17503_6_gram274_run24_eq : (box17503_6_gram274_run16.bind (run row17503Orientation.signs 8 0x927672a5a285928582949543934297a192a142a19381a94121a042989276a28591a2725182a021a09276a28597a475a1)) = box17503_6_gram274_run24 := by decide +kernel

private def box17503_6_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram274_run24.bind (run row17503Orientation.signs 8 0x927672a5a285928582949543934297a192a142a19381a94121a042989276a285))).map Grid.toRows)
private def box17503_6_gram274_run32 : Option (Grid 11) := box17503_6_gram274_run32Rows.map Grid.ofRows
private theorem box17503_6_gram274_run32_eq : (box17503_6_gram274_run24.bind (run row17503Orientation.signs 8 0x927672a5a285928582949543934297a192a142a19381a94121a042989276a285)) = box17503_6_gram274_run32 := by decide +kernel

private def box17503_6_gram274_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram274_run32.bind (run row17503Orientation.signs 8 0x927672a5a285928582949543934297a1))).map Grid.toRows)
private def box17503_6_gram274_run40 : Option (Grid 11) := box17503_6_gram274_run40Rows.map Grid.ofRows
private theorem box17503_6_gram274_run40_eq : (box17503_6_gram274_run32.bind (run row17503Orientation.signs 8 0x927672a5a285928582949543934297a1)) = box17503_6_gram274_run40 := by decide +kernel

private theorem box17503_6_gram274_run : box17503_6_gram273_left.bind (run row17503Orientation.signs 48 0x927672a5a285928582949543934297a192a142a19381a94121a042989276a28591a2725182a021a09276a28597a475a174a17251425182a021a0a28571a4745182a082a5a985954375a154a1a25151a893845183438153a8918484a1a381a081) = box17503_6_gram274_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x927672a5a285928582949543934297a192a142a19381a94121a042989276a28591a2725182a021a09276a28597a475a174a17251425182a021a0a28571a4745182a082a5a985954375a154a1a25151a893845183438153a8918484a1a381a081 box17503_6_gram274_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x927672a5a285928582949543934297a192a142a19381a94121a042989276a28591a2725182a021a09276a28597a475a174a17251425182a021a0a28571a4745182a082a5a985954375a154a1a25151a8 box17503_6_gram274_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x927672a5a285928582949543934297a192a142a19381a94121a042989276a28591a2725182a021a09276a28597a475a174a17251425182a021a0a28571a47451 box17503_6_gram274_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x927672a5a285928582949543934297a192a142a19381a94121a042989276a28591a2725182a021a09276a28597a475a1 box17503_6_gram274_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x927672a5a285928582949543934297a192a142a19381a94121a042989276a285 box17503_6_gram274_run32_eq (box17503_6_gram274_run40_eq)))))

def box17503_6_gram274 : Tree 11 := .close 48 0x927672a5a285928582949543934297a192a142a19381a94121a042989276a28591a2725182a021a09276a28597a475a174a17251425182a021a0a28571a4745182a082a5a985954375a154a1a25151a893845183438153a8918484a1a381a081
private theorem box17503_6_gram274_checked : box17503_6_gram274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram273_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram274_run (by decide +kernel)

private def box17503_6_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram273_right.bind (run row17503Orientation.signs 8 0x918484939183934242a121a0324042989276a285928597a474a17251425182a021a0a28571a49543745182a0938475a154a143814081a25153a851a884a1a081))).map Grid.toRows)
private def box17503_6_gram275_run0 : Option (Grid 11) := box17503_6_gram275_run0Rows.map Grid.ofRows
private theorem box17503_6_gram275_run0_eq : (box17503_6_gram273_right.bind (run row17503Orientation.signs 8 0x918484939183934242a121a0324042989276a285928597a474a17251425182a021a0a28571a49543745182a0938475a154a143814081a25153a851a884a1a081)) = box17503_6_gram275_run0 := by decide +kernel

private def box17503_6_gram275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram275_run0.bind (run row17503Orientation.signs 8 0x918484939183934242a121a0324042989276a285928597a474a17251425182a021a0a28571a49543745182a0938475a1))).map Grid.toRows)
private def box17503_6_gram275_run8 : Option (Grid 11) := box17503_6_gram275_run8Rows.map Grid.ofRows
private theorem box17503_6_gram275_run8_eq : (box17503_6_gram275_run0.bind (run row17503Orientation.signs 8 0x918484939183934242a121a0324042989276a285928597a474a17251425182a021a0a28571a49543745182a0938475a1)) = box17503_6_gram275_run8 := by decide +kernel

private def box17503_6_gram275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram275_run8.bind (run row17503Orientation.signs 8 0x918484939183934242a121a0324042989276a285928597a474a17251425182a0))).map Grid.toRows)
private def box17503_6_gram275_run16 : Option (Grid 11) := box17503_6_gram275_run16Rows.map Grid.ofRows
private theorem box17503_6_gram275_run16_eq : (box17503_6_gram275_run8.bind (run row17503Orientation.signs 8 0x918484939183934242a121a0324042989276a285928597a474a17251425182a0)) = box17503_6_gram275_run16 := by decide +kernel

private def box17503_6_gram275_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram275_run16.bind (run row17503Orientation.signs 8 0x918484939183934242a121a032404298))).map Grid.toRows)
private def box17503_6_gram275_run24 : Option (Grid 11) := box17503_6_gram275_run24Rows.map Grid.ofRows
private theorem box17503_6_gram275_run24_eq : (box17503_6_gram275_run16.bind (run row17503Orientation.signs 8 0x918484939183934242a121a032404298)) = box17503_6_gram275_run24 := by decide +kernel

private theorem box17503_6_gram275_run : box17503_6_gram273_right.bind (run row17503Orientation.signs 32 0x918484939183934242a121a0324042989276a285928597a474a17251425182a021a0a28571a49543745182a0938475a154a143814081a25153a851a884a1a081) = box17503_6_gram275_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x918484939183934242a121a0324042989276a285928597a474a17251425182a021a0a28571a49543745182a0938475a154a143814081a25153a851a884a1a081 box17503_6_gram275_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x918484939183934242a121a0324042989276a285928597a474a17251425182a021a0a28571a49543745182a0938475a1 box17503_6_gram275_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x918484939183934242a121a0324042989276a285928597a474a17251425182a0 box17503_6_gram275_run16_eq (box17503_6_gram275_run24_eq)))

def box17503_6_gram275 : Tree 11 := .close 32 0x918484939183934242a121a0324042989276a285928597a474a17251425182a021a0a28571a49543745182a0938475a154a143814081a25153a851a884a1a081
private theorem box17503_6_gram275_checked : box17503_6_gram275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram273_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram275_run (by decide +kernel)

def box17503_6_gram273 : Tree 11 := .split 5 0xa041408151a484a1a371 8 10 (-108188775249351) box17503_6_gram274 box17503_6_gram275
private theorem box17503_6_gram273_checked : box17503_6_gram273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram269_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram273_run box17503_6_gram273_left_eq box17503_6_gram273_right_eq box17503_6_gram274_checked box17503_6_gram275_checked

def box17503_6_gram269 : Tree 11 := .split 1 0x8031 1 10 (82749342637072) box17503_6_gram270 box17503_6_gram273
private theorem box17503_6_gram269_checked : box17503_6_gram269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram268_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram269_run box17503_6_gram269_left_eq box17503_6_gram269_right_eq box17503_6_gram270_checked box17503_6_gram273_checked

private def box17503_6_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram268_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_6_gram276_run0 : Option (Grid 11) := box17503_6_gram276_run0Rows.map Grid.ofRows
private theorem box17503_6_gram276_run0_eq : (box17503_6_gram268_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_6_gram276_run0 := by decide +kernel

private theorem box17503_6_gram276_run : box17503_6_gram268_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_6_gram276_run0 :=
  box17503_6_gram276_run0_eq

private def box17503_6_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram276_run0 0 0 1 10 (82749342637072) false).map Grid.toRows)
private def box17503_6_gram276_left : Option (Grid 11) := box17503_6_gram276_leftRows.map Grid.ofRows
private theorem box17503_6_gram276_left_eq : splitChild? row17503Orientation.signs box17503_6_gram276_run0 0 0 1 10 (82749342637072) false = box17503_6_gram276_left := by decide +kernel

private def box17503_6_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram276_run0 0 0 1 10 (82749342637072) true).map Grid.toRows)
private def box17503_6_gram276_right : Option (Grid 11) := box17503_6_gram276_rightRows.map Grid.ofRows
private theorem box17503_6_gram276_right_eq : splitChild? row17503Orientation.signs box17503_6_gram276_run0 0 0 1 10 (82749342637072) true = box17503_6_gram276_right := by decide +kernel

private theorem box17503_6_gram277_run : box17503_6_gram276_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram276_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram276_left

private def box17503_6_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram276_left 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram277_left : Option (Grid 11) := box17503_6_gram277_leftRows.map Grid.ofRows
private theorem box17503_6_gram277_left_eq : splitChild? row17503Orientation.signs box17503_6_gram276_left 0 0 8 10 (-108188775249351) false = box17503_6_gram277_left := by decide +kernel

private def box17503_6_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram276_left 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram277_right : Option (Grid 11) := box17503_6_gram277_rightRows.map Grid.ofRows
private theorem box17503_6_gram277_right_eq : splitChild? row17503Orientation.signs box17503_6_gram276_left 0 0 8 10 (-108188775249351) true = box17503_6_gram277_right := by decide +kernel

private def box17503_6_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram277_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_6_gram278_run0 : Option (Grid 11) := box17503_6_gram278_run0Rows.map Grid.ofRows
private theorem box17503_6_gram278_run0_eq : (box17503_6_gram277_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_6_gram278_run0 := by decide +kernel

private theorem box17503_6_gram278_run : box17503_6_gram277_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_6_gram278_run0 :=
  box17503_6_gram278_run0_eq

private def box17503_6_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram278_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram278_left : Option (Grid 11) := box17503_6_gram278_leftRows.map Grid.ofRows
private theorem box17503_6_gram278_left_eq : splitChild? row17503Orientation.signs box17503_6_gram278_run0 0 0 1 8 (184904952186484) false = box17503_6_gram278_left := by decide +kernel

private def box17503_6_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram278_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram278_right : Option (Grid 11) := box17503_6_gram278_rightRows.map Grid.ofRows
private theorem box17503_6_gram278_right_eq : splitChild? row17503Orientation.signs box17503_6_gram278_run0 0 0 1 8 (184904952186484) true = box17503_6_gram278_right := by decide +kernel

private def box17503_6_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram278_left.bind (run row17503Orientation.signs 8 0x8051512021a9927697a1a2517251a98075a851a871a4908487a190a17481a9419041512050a8918487a384a140a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram279_run0 : Option (Grid 11) := box17503_6_gram279_run0Rows.map Grid.ofRows
private theorem box17503_6_gram279_run0_eq : (box17503_6_gram278_left.bind (run row17503Orientation.signs 8 0x8051512021a9927697a1a2517251a98075a851a871a4908487a190a17481a9419041512050a8918487a384a140a1a381a0818031)) = box17503_6_gram279_run0 := by decide +kernel

private def box17503_6_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram279_run0.bind (run row17503Orientation.signs 8 0x8051512021a9927697a1a2517251a98075a851a871a4908487a190a17481a94190415120))).map Grid.toRows)
private def box17503_6_gram279_run8 : Option (Grid 11) := box17503_6_gram279_run8Rows.map Grid.ofRows
private theorem box17503_6_gram279_run8_eq : (box17503_6_gram279_run0.bind (run row17503Orientation.signs 8 0x8051512021a9927697a1a2517251a98075a851a871a4908487a190a17481a94190415120)) = box17503_6_gram279_run8 := by decide +kernel

private def box17503_6_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram279_run8.bind (run row17503Orientation.signs 8 0x8051512021a9927697a1a2517251a98075a851a8))).map Grid.toRows)
private def box17503_6_gram279_run16 : Option (Grid 11) := box17503_6_gram279_run16Rows.map Grid.ofRows
private theorem box17503_6_gram279_run16_eq : (box17503_6_gram279_run8.bind (run row17503Orientation.signs 8 0x8051512021a9927697a1a2517251a98075a851a8)) = box17503_6_gram279_run16 := by decide +kernel

private def box17503_6_gram279_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram279_run16.bind (run row17503Orientation.signs 2 0x80515120))).map Grid.toRows)
private def box17503_6_gram279_run24 : Option (Grid 11) := box17503_6_gram279_run24Rows.map Grid.ofRows
private theorem box17503_6_gram279_run24_eq : (box17503_6_gram279_run16.bind (run row17503Orientation.signs 2 0x80515120)) = box17503_6_gram279_run24 := by decide +kernel

private theorem box17503_6_gram279_run : box17503_6_gram278_left.bind (run row17503Orientation.signs 26 0x8051512021a9927697a1a2517251a98075a851a871a4908487a190a17481a9419041512050a8918487a384a140a1a381a0818031) = box17503_6_gram279_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8051512021a9927697a1a2517251a98075a851a871a4908487a190a17481a9419041512050a8918487a384a140a1a381a0818031 box17503_6_gram279_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8051512021a9927697a1a2517251a98075a851a871a4908487a190a17481a94190415120 box17503_6_gram279_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8051512021a9927697a1a2517251a98075a851a8 box17503_6_gram279_run16_eq (box17503_6_gram279_run24_eq)))

def box17503_6_gram279 : Tree 11 := .close 26 0x8051512021a9927697a1a2517251a98075a851a871a4908487a190a17481a9419041512050a8918487a384a140a1a381a0818031
private theorem box17503_6_gram279_checked : box17503_6_gram279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram278_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram279_run (by decide +kernel)

private def box17503_6_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram278_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a94121a075a1a25151a8512091a850a8a0818031))).map Grid.toRows)
private def box17503_6_gram280_run0 : Option (Grid 11) := box17503_6_gram280_run0Rows.map Grid.ofRows
private theorem box17503_6_gram280_run0_eq : (box17503_6_gram278_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a94121a075a1a25151a8512091a850a8a0818031)) = box17503_6_gram280_run0 := by decide +kernel

private def box17503_6_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram280_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a94121a0))).map Grid.toRows)
private def box17503_6_gram280_run8 : Option (Grid 11) := box17503_6_gram280_run8Rows.map Grid.ofRows
private theorem box17503_6_gram280_run8_eq : (box17503_6_gram280_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a94121a0)) = box17503_6_gram280_run8 := by decide +kernel

private theorem box17503_6_gram280_run : box17503_6_gram278_right.bind (run row17503Orientation.signs 16 0xa21021a9927697a1a2517251a94121a075a1a25151a8512091a850a8a0818031) = box17503_6_gram280_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa21021a9927697a1a2517251a94121a075a1a25151a8512091a850a8a0818031 box17503_6_gram280_run0_eq (box17503_6_gram280_run8_eq)

def box17503_6_gram280 : Tree 11 := .close 16 0xa21021a9927697a1a2517251a94121a075a1a25151a8512091a850a8a0818031
private theorem box17503_6_gram280_checked : box17503_6_gram280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram278_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram280_run (by decide +kernel)

def box17503_6_gram278 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (184904952186484) box17503_6_gram279 box17503_6_gram280
private theorem box17503_6_gram278_checked : box17503_6_gram278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram277_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram278_run box17503_6_gram278_left_eq box17503_6_gram278_right_eq box17503_6_gram279_checked box17503_6_gram280_checked

private def box17503_6_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram277_right.bind (run row17503Orientation.signs 3 0xa04140314381))).map Grid.toRows)
private def box17503_6_gram281_run0 : Option (Grid 11) := box17503_6_gram281_run0Rows.map Grid.ofRows
private theorem box17503_6_gram281_run0_eq : (box17503_6_gram277_right.bind (run row17503Orientation.signs 3 0xa04140314381)) = box17503_6_gram281_run0 := by decide +kernel

private theorem box17503_6_gram281_run : box17503_6_gram277_right.bind (run row17503Orientation.signs 3 0xa04140314381) = box17503_6_gram281_run0 :=
  box17503_6_gram281_run0_eq

private def box17503_6_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram281_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram281_left : Option (Grid 11) := box17503_6_gram281_leftRows.map Grid.ofRows
private theorem box17503_6_gram281_left_eq : splitChild? row17503Orientation.signs box17503_6_gram281_run0 0 0 1 8 (184904952186484) false = box17503_6_gram281_left := by decide +kernel

private def box17503_6_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram281_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram281_right : Option (Grid 11) := box17503_6_gram281_rightRows.map Grid.ofRows
private theorem box17503_6_gram281_right_eq : splitChild? row17503Orientation.signs box17503_6_gram281_run0 0 0 1 8 (184904952186484) true = box17503_6_gram281_right := by decide +kernel

private def box17503_6_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram281_left.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a981a25151a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_6_gram282_run0 : Option (Grid 11) := box17503_6_gram282_run0Rows.map Grid.ofRows
private theorem box17503_6_gram282_run0_eq : (box17503_6_gram281_left.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a981a25151a850a8918484a1a0818031)) = box17503_6_gram282_run0 := by decide +kernel

private def box17503_6_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram282_run0.bind (run row17503Orientation.signs 5 0x512021a9927697a172a1))).map Grid.toRows)
private def box17503_6_gram282_run8 : Option (Grid 11) := box17503_6_gram282_run8Rows.map Grid.ofRows
private theorem box17503_6_gram282_run8_eq : (box17503_6_gram282_run0.bind (run row17503Orientation.signs 5 0x512021a9927697a172a1)) = box17503_6_gram282_run8 := by decide +kernel

private theorem box17503_6_gram282_run : box17503_6_gram281_left.bind (run row17503Orientation.signs 13 0x512021a9927697a172a1a981a25151a850a8918484a1a0818031) = box17503_6_gram282_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x512021a9927697a172a1a981a25151a850a8918484a1a0818031 box17503_6_gram282_run0_eq (box17503_6_gram282_run8_eq)

def box17503_6_gram282 : Tree 11 := .close 13 0x512021a9927697a172a1a981a25151a850a8918484a1a0818031
private theorem box17503_6_gram282_checked : box17503_6_gram282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram281_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram282_run (by decide +kernel)

private def box17503_6_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram281_right.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a09276954354a1a251725175a851a871a4938497a187a174a174814381a94190412150512053a891a851a850a8918487a384a140a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram283_run0 : Option (Grid 11) := box17503_6_gram283_run0Rows.map Grid.ofRows
private theorem box17503_6_gram283_run0_eq : (box17503_6_gram281_right.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a09276954354a1a251725175a851a871a4938497a187a174a174814381a94190412150512053a891a851a850a8918487a384a140a1a381a0818031)) = box17503_6_gram283_run0 := by decide +kernel

private def box17503_6_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram283_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a09276954354a1a251725175a851a871a4938497a187a174a174814381a94190412150512053a891a851a8))).map Grid.toRows)
private def box17503_6_gram283_run8 : Option (Grid 11) := box17503_6_gram283_run8Rows.map Grid.ofRows
private theorem box17503_6_gram283_run8_eq : (box17503_6_gram283_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a09276954354a1a251725175a851a871a4938497a187a174a174814381a94190412150512053a891a851a8)) = box17503_6_gram283_run8 := by decide +kernel

private def box17503_6_gram283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram283_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a09276954354a1a251725175a851a871a4938497a187a174a17481))).map Grid.toRows)
private def box17503_6_gram283_run16 : Option (Grid 11) := box17503_6_gram283_run16Rows.map Grid.ofRows
private theorem box17503_6_gram283_run16_eq : (box17503_6_gram283_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a09276954354a1a251725175a851a871a4938497a187a174a17481)) = box17503_6_gram283_run16 := by decide +kernel

private def box17503_6_gram283_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram283_run16.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a09276954354a1a2517251))).map Grid.toRows)
private def box17503_6_gram283_run24 : Option (Grid 11) := box17503_6_gram283_run24Rows.map Grid.ofRows
private theorem box17503_6_gram283_run24_eq : (box17503_6_gram283_run16.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a09276954354a1a2517251)) = box17503_6_gram283_run24 := by decide +kernel

private def box17503_6_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram283_run24.bind (run row17503Orientation.signs 4 0x8094409390a29052))).map Grid.toRows)
private def box17503_6_gram283_run32 : Option (Grid 11) := box17503_6_gram283_run32Rows.map Grid.ofRows
private theorem box17503_6_gram283_run32_eq : (box17503_6_gram283_run24.bind (run row17503Orientation.signs 4 0x8094409390a29052)) = box17503_6_gram283_run32 := by decide +kernel

private theorem box17503_6_gram283_run : box17503_6_gram281_right.bind (run row17503Orientation.signs 36 0x8094409390a2905292a1a25121a09276954354a1a251725175a851a871a4938497a187a174a174814381a94190412150512053a891a851a850a8918487a384a140a1a381a0818031) = box17503_6_gram283_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x8094409390a2905292a1a25121a09276954354a1a251725175a851a871a4938497a187a174a174814381a94190412150512053a891a851a850a8918487a384a140a1a381a0818031 box17503_6_gram283_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x8094409390a2905292a1a25121a09276954354a1a251725175a851a871a4938497a187a174a174814381a94190412150512053a891a851a8 box17503_6_gram283_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x8094409390a2905292a1a25121a09276954354a1a251725175a851a871a4938497a187a174a17481 box17503_6_gram283_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x8094409390a2905292a1a25121a09276954354a1a2517251 box17503_6_gram283_run24_eq (box17503_6_gram283_run32_eq))))

def box17503_6_gram283 : Tree 11 := .close 36 0x8094409390a2905292a1a25121a09276954354a1a251725175a851a871a4938497a187a174a174814381a94190412150512053a891a851a850a8918487a384a140a1a381a0818031
private theorem box17503_6_gram283_checked : box17503_6_gram283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram281_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram283_run (by decide +kernel)

def box17503_6_gram281 : Tree 11 := .split 3 0xa04140314381 1 8 (184904952186484) box17503_6_gram282 box17503_6_gram283
private theorem box17503_6_gram281_checked : box17503_6_gram281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram277_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram281_run box17503_6_gram281_left_eq box17503_6_gram281_right_eq box17503_6_gram282_checked box17503_6_gram283_checked

def box17503_6_gram277 : Tree 11 := .split 0 0x0 8 10 (-108188775249351) box17503_6_gram278 box17503_6_gram281
private theorem box17503_6_gram277_checked : box17503_6_gram277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram276_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram277_run box17503_6_gram277_left_eq box17503_6_gram277_right_eq box17503_6_gram278_checked box17503_6_gram281_checked

private def box17503_6_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram276_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_6_gram284_run0 : Option (Grid 11) := box17503_6_gram284_run0Rows.map Grid.ofRows
private theorem box17503_6_gram284_run0_eq : (box17503_6_gram276_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_6_gram284_run0 := by decide +kernel

private theorem box17503_6_gram284_run : box17503_6_gram276_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_6_gram284_run0 :=
  box17503_6_gram284_run0_eq

private def box17503_6_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram284_run0 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram284_left : Option (Grid 11) := box17503_6_gram284_leftRows.map Grid.ofRows
private theorem box17503_6_gram284_left_eq : splitChild? row17503Orientation.signs box17503_6_gram284_run0 0 0 8 10 (-108188775249351) false = box17503_6_gram284_left := by decide +kernel

private def box17503_6_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram284_run0 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram284_right : Option (Grid 11) := box17503_6_gram284_rightRows.map Grid.ofRows
private theorem box17503_6_gram284_right_eq : splitChild? row17503Orientation.signs box17503_6_gram284_run0 0 0 8 10 (-108188775249351) true = box17503_6_gram284_right := by decide +kernel

private def box17503_6_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram284_left.bind (run row17503Orientation.signs 6 0xa0414031438191a8a28584a1))).map Grid.toRows)
private def box17503_6_gram285_run0 : Option (Grid 11) := box17503_6_gram285_run0Rows.map Grid.ofRows
private theorem box17503_6_gram285_run0_eq : (box17503_6_gram284_left.bind (run row17503Orientation.signs 6 0xa0414031438191a8a28584a1)) = box17503_6_gram285_run0 := by decide +kernel

private theorem box17503_6_gram285_run : box17503_6_gram284_left.bind (run row17503Orientation.signs 6 0xa0414031438191a8a28584a1) = box17503_6_gram285_run0 :=
  box17503_6_gram285_run0_eq

private def box17503_6_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram285_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram285_left : Option (Grid 11) := box17503_6_gram285_leftRows.map Grid.ofRows
private theorem box17503_6_gram285_left_eq : splitChild? row17503Orientation.signs box17503_6_gram285_run0 0 0 1 8 (184904952186484) false = box17503_6_gram285_left := by decide +kernel

private def box17503_6_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram285_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram285_right : Option (Grid 11) := box17503_6_gram285_rightRows.map Grid.ofRows
private theorem box17503_6_gram285_right_eq : splitChild? row17503Orientation.signs box17503_6_gram285_run0 0 0 1 8 (184904952186484) true = box17503_6_gram285_right := by decide +kernel

private def box17503_6_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram285_left.bind (run row17503Orientation.signs 8 0xa21021a9927691a497a192a1a2517251a94121a091a8a985954375a154a1a25151a8512053a850a8a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram286_run0 : Option (Grid 11) := box17503_6_gram286_run0Rows.map Grid.ofRows
private theorem box17503_6_gram286_run0_eq : (box17503_6_gram285_left.bind (run row17503Orientation.signs 8 0xa21021a9927691a497a192a1a2517251a94121a091a8a985954375a154a1a25151a8512053a850a8a38193814381a0818031)) = box17503_6_gram286_run0 := by decide +kernel

private def box17503_6_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram286_run0.bind (run row17503Orientation.signs 8 0xa21021a9927691a497a192a1a2517251a94121a091a8a985954375a154a1a25151a8))).map Grid.toRows)
private def box17503_6_gram286_run8 : Option (Grid 11) := box17503_6_gram286_run8Rows.map Grid.ofRows
private theorem box17503_6_gram286_run8_eq : (box17503_6_gram286_run0.bind (run row17503Orientation.signs 8 0xa21021a9927691a497a192a1a2517251a94121a091a8a985954375a154a1a25151a8)) = box17503_6_gram286_run8 := by decide +kernel

private def box17503_6_gram286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram286_run8.bind (run row17503Orientation.signs 8 0xa21021a9927691a497a192a1a2517251a941))).map Grid.toRows)
private def box17503_6_gram286_run16 : Option (Grid 11) := box17503_6_gram286_run16Rows.map Grid.ofRows
private theorem box17503_6_gram286_run16_eq : (box17503_6_gram286_run8.bind (run row17503Orientation.signs 8 0xa21021a9927691a497a192a1a2517251a941)) = box17503_6_gram286_run16 := by decide +kernel

private def box17503_6_gram286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram286_run16.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_6_gram286_run24 : Option (Grid 11) := box17503_6_gram286_run24Rows.map Grid.ofRows
private theorem box17503_6_gram286_run24_eq : (box17503_6_gram286_run16.bind (run row17503Orientation.signs 1 0xa210)) = box17503_6_gram286_run24 := by decide +kernel

private theorem box17503_6_gram286_run : box17503_6_gram285_left.bind (run row17503Orientation.signs 25 0xa21021a9927691a497a192a1a2517251a94121a091a8a985954375a154a1a25151a8512053a850a8a38193814381a0818031) = box17503_6_gram286_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa21021a9927691a497a192a1a2517251a94121a091a8a985954375a154a1a25151a8512053a850a8a38193814381a0818031 box17503_6_gram286_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a9927691a497a192a1a2517251a94121a091a8a985954375a154a1a25151a8 box17503_6_gram286_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a9927691a497a192a1a2517251a941 box17503_6_gram286_run16_eq (box17503_6_gram286_run24_eq)))

def box17503_6_gram286 : Tree 11 := .close 25 0xa21021a9927691a497a192a1a2517251a94121a091a8a985954375a154a1a25151a8512053a850a8a38193814381a0818031
private theorem box17503_6_gram286_checked : box17503_6_gram286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram285_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram286_run (by decide +kernel)

private def box17503_6_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram285_right.bind (run row17503Orientation.signs 8 0x321032a921a9a29772969276976297a192a19381a2517251a94121a05198729691a497a175a192a1a251a94121a091a85198a98571a47451a251a041403121a095a85198954375a154a193814381a941a041403153a891a851a884a1a3814381a0818431))).map Grid.toRows)
private def box17503_6_gram287_run0 : Option (Grid 11) := box17503_6_gram287_run0Rows.map Grid.ofRows
private theorem box17503_6_gram287_run0_eq : (box17503_6_gram285_right.bind (run row17503Orientation.signs 8 0x321032a921a9a29772969276976297a192a19381a2517251a94121a05198729691a497a175a192a1a251a94121a091a85198a98571a47451a251a041403121a095a85198954375a154a193814381a941a041403153a891a851a884a1a3814381a0818431)) = box17503_6_gram287_run0 := by decide +kernel

private def box17503_6_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram287_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a29772969276976297a192a19381a2517251a94121a05198729691a497a175a192a1a251a94121a091a85198a98571a47451a251a041403121a095a85198954375a154a193814381a941a0414031))).map Grid.toRows)
private def box17503_6_gram287_run8 : Option (Grid 11) := box17503_6_gram287_run8Rows.map Grid.ofRows
private theorem box17503_6_gram287_run8_eq : (box17503_6_gram287_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a29772969276976297a192a19381a2517251a94121a05198729691a497a175a192a1a251a94121a091a85198a98571a47451a251a041403121a095a85198954375a154a193814381a941a0414031)) = box17503_6_gram287_run8 := by decide +kernel

private def box17503_6_gram287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram287_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a29772969276976297a192a19381a2517251a94121a05198729691a497a175a192a1a251a94121a091a85198a98571a47451a251a041403121a095a85198))).map Grid.toRows)
private def box17503_6_gram287_run16 : Option (Grid 11) := box17503_6_gram287_run16Rows.map Grid.ofRows
private theorem box17503_6_gram287_run16_eq : (box17503_6_gram287_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a29772969276976297a192a19381a2517251a94121a05198729691a497a175a192a1a251a94121a091a85198a98571a47451a251a041403121a095a85198)) = box17503_6_gram287_run16 := by decide +kernel

private def box17503_6_gram287_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram287_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a29772969276976297a192a19381a2517251a94121a05198729691a497a175a192a1a251a94121a091a85198a985))).map Grid.toRows)
private def box17503_6_gram287_run24 : Option (Grid 11) := box17503_6_gram287_run24Rows.map Grid.ofRows
private theorem box17503_6_gram287_run24_eq : (box17503_6_gram287_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a29772969276976297a192a19381a2517251a94121a05198729691a497a175a192a1a251a94121a091a85198a985)) = box17503_6_gram287_run24 := by decide +kernel

private def box17503_6_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram287_run24.bind (run row17503Orientation.signs 8 0x321032a921a9a29772969276976297a192a19381a2517251a94121a05198729691a497a1))).map Grid.toRows)
private def box17503_6_gram287_run32 : Option (Grid 11) := box17503_6_gram287_run32Rows.map Grid.ofRows
private theorem box17503_6_gram287_run32_eq : (box17503_6_gram287_run24.bind (run row17503Orientation.signs 8 0x321032a921a9a29772969276976297a192a19381a2517251a94121a05198729691a497a1)) = box17503_6_gram287_run32 := by decide +kernel

private def box17503_6_gram287_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram287_run32.bind (run row17503Orientation.signs 8 0x321032a921a9a29772969276976297a192a19381))).map Grid.toRows)
private def box17503_6_gram287_run40 : Option (Grid 11) := box17503_6_gram287_run40Rows.map Grid.ofRows
private theorem box17503_6_gram287_run40_eq : (box17503_6_gram287_run32.bind (run row17503Orientation.signs 8 0x321032a921a9a29772969276976297a192a19381)) = box17503_6_gram287_run40 := by decide +kernel

private def box17503_6_gram287_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram287_run40.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_6_gram287_run48 : Option (Grid 11) := box17503_6_gram287_run48Rows.map Grid.ofRows
private theorem box17503_6_gram287_run48_eq : (box17503_6_gram287_run40.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_6_gram287_run48 := by decide +kernel

private theorem box17503_6_gram287_run : box17503_6_gram285_right.bind (run row17503Orientation.signs 50 0x321032a921a9a29772969276976297a192a19381a2517251a94121a05198729691a497a175a192a1a251a94121a091a85198a98571a47451a251a041403121a095a85198954375a154a193814381a941a041403153a891a851a884a1a3814381a0818431) = box17503_6_gram287_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x321032a921a9a29772969276976297a192a19381a2517251a94121a05198729691a497a175a192a1a251a94121a091a85198a98571a47451a251a041403121a095a85198954375a154a193814381a941a041403153a891a851a884a1a3814381a0818431 box17503_6_gram287_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x321032a921a9a29772969276976297a192a19381a2517251a94121a05198729691a497a175a192a1a251a94121a091a85198a98571a47451a251a041403121a095a85198954375a154a193814381a941a0414031 box17503_6_gram287_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x321032a921a9a29772969276976297a192a19381a2517251a94121a05198729691a497a175a192a1a251a94121a091a85198a98571a47451a251a041403121a095a85198 box17503_6_gram287_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a921a9a29772969276976297a192a19381a2517251a94121a05198729691a497a175a192a1a251a94121a091a85198a985 box17503_6_gram287_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a9a29772969276976297a192a19381a2517251a94121a05198729691a497a1 box17503_6_gram287_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a9a29772969276976297a192a19381 box17503_6_gram287_run40_eq (box17503_6_gram287_run48_eq))))))

def box17503_6_gram287 : Tree 11 := .close 50 0x321032a921a9a29772969276976297a192a19381a2517251a94121a05198729691a497a175a192a1a251a94121a091a85198a98571a47451a251a041403121a095a85198954375a154a193814381a941a041403153a891a851a884a1a3814381a0818431
private theorem box17503_6_gram287_checked : box17503_6_gram287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram285_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram287_run (by decide +kernel)

def box17503_6_gram285 : Tree 11 := .split 6 0xa0414031438191a8a28584a1 1 8 (184904952186484) box17503_6_gram286 box17503_6_gram287
private theorem box17503_6_gram285_checked : box17503_6_gram285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram284_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram285_run box17503_6_gram285_left_eq box17503_6_gram285_right_eq box17503_6_gram286_checked box17503_6_gram287_checked

private def box17503_6_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram284_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_6_gram288_run0 : Option (Grid 11) := box17503_6_gram288_run0Rows.map Grid.ofRows
private theorem box17503_6_gram288_run0_eq : (box17503_6_gram284_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_6_gram288_run0 := by decide +kernel

private theorem box17503_6_gram288_run : box17503_6_gram284_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_6_gram288_run0 :=
  box17503_6_gram288_run0_eq

private def box17503_6_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram288_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram288_left : Option (Grid 11) := box17503_6_gram288_leftRows.map Grid.ofRows
private theorem box17503_6_gram288_left_eq : splitChild? row17503Orientation.signs box17503_6_gram288_run0 0 0 1 8 (184904952186484) false = box17503_6_gram288_left := by decide +kernel

private def box17503_6_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram288_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram288_right : Option (Grid 11) := box17503_6_gram288_rightRows.map Grid.ofRows
private theorem box17503_6_gram288_right_eq : splitChild? row17503Orientation.signs box17503_6_gram288_run0 0 0 1 8 (184904952186484) true = box17503_6_gram288_right := by decide +kernel

private def box17503_6_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram288_left.bind (run row17503Orientation.signs 8 0x72969285954397a17251a94182a021a091a8a9859384954375a154a193814381a251215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram289_run0 : Option (Grid 11) := box17503_6_gram289_run0Rows.map Grid.ofRows
private theorem box17503_6_gram289_run0_eq : (box17503_6_gram288_left.bind (run row17503Orientation.signs 8 0x72969285954397a17251a94182a021a091a8a9859384954375a154a193814381a251215053a851a850a8918484a1a381a0818031)) = box17503_6_gram289_run0 := by decide +kernel

private def box17503_6_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram289_run0.bind (run row17503Orientation.signs 8 0x72969285954397a17251a94182a021a091a8a9859384954375a154a193814381a2512150))).map Grid.toRows)
private def box17503_6_gram289_run8 : Option (Grid 11) := box17503_6_gram289_run8Rows.map Grid.ofRows
private theorem box17503_6_gram289_run8_eq : (box17503_6_gram289_run0.bind (run row17503Orientation.signs 8 0x72969285954397a17251a94182a021a091a8a9859384954375a154a193814381a2512150)) = box17503_6_gram289_run8 := by decide +kernel

private def box17503_6_gram289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram289_run8.bind (run row17503Orientation.signs 8 0x72969285954397a17251a94182a021a091a8a985))).map Grid.toRows)
private def box17503_6_gram289_run16 : Option (Grid 11) := box17503_6_gram289_run16Rows.map Grid.ofRows
private theorem box17503_6_gram289_run16_eq : (box17503_6_gram289_run8.bind (run row17503Orientation.signs 8 0x72969285954397a17251a94182a021a091a8a985)) = box17503_6_gram289_run16 := by decide +kernel

private def box17503_6_gram289_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram289_run16.bind (run row17503Orientation.signs 2 0x72969285))).map Grid.toRows)
private def box17503_6_gram289_run24 : Option (Grid 11) := box17503_6_gram289_run24Rows.map Grid.ofRows
private theorem box17503_6_gram289_run24_eq : (box17503_6_gram289_run16.bind (run row17503Orientation.signs 2 0x72969285)) = box17503_6_gram289_run24 := by decide +kernel

private theorem box17503_6_gram289_run : box17503_6_gram288_left.bind (run row17503Orientation.signs 26 0x72969285954397a17251a94182a021a091a8a9859384954375a154a193814381a251215053a851a850a8918484a1a381a0818031) = box17503_6_gram289_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x72969285954397a17251a94182a021a091a8a9859384954375a154a193814381a251215053a851a850a8918484a1a381a0818031 box17503_6_gram289_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x72969285954397a17251a94182a021a091a8a9859384954375a154a193814381a2512150 box17503_6_gram289_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x72969285954397a17251a94182a021a091a8a985 box17503_6_gram289_run16_eq (box17503_6_gram289_run24_eq)))

def box17503_6_gram289 : Tree 11 := .close 26 0x72969285954397a17251a94182a021a091a8a9859384954375a154a193814381a251215053a851a850a8918484a1a381a0818031
private theorem box17503_6_gram289_checked : box17503_6_gram289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram288_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram289_run (by decide +kernel)

private def box17503_6_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram288_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a2517251a94121a0a985954375a154a17451a25151a854a193814381512053a891a851a850a8a381a0818031))).map Grid.toRows)
private def box17503_6_gram290_run0 : Option (Grid 11) := box17503_6_gram290_run0Rows.map Grid.ofRows
private theorem box17503_6_gram290_run0_eq : (box17503_6_gram288_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a2517251a94121a0a985954375a154a17451a25151a854a193814381512053a891a851a850a8a381a0818031)) = box17503_6_gram290_run0 := by decide +kernel

private def box17503_6_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram290_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a2517251a94121a0a985954375a154a17451a25151a854a193814381))).map Grid.toRows)
private def box17503_6_gram290_run8 : Option (Grid 11) := box17503_6_gram290_run8Rows.map Grid.ofRows
private theorem box17503_6_gram290_run8_eq : (box17503_6_gram290_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a2517251a94121a0a985954375a154a17451a25151a854a193814381)) = box17503_6_gram290_run8 := by decide +kernel

private def box17503_6_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram290_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a2517251a94121a0a9859543))).map Grid.toRows)
private def box17503_6_gram290_run16 : Option (Grid 11) := box17503_6_gram290_run16Rows.map Grid.ofRows
private theorem box17503_6_gram290_run16_eq : (box17503_6_gram290_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a474a1a2517251a94121a0a9859543)) = box17503_6_gram290_run16 := by decide +kernel

private def box17503_6_gram290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram290_run16.bind (run row17503Orientation.signs 4 0xa21021a9927697a4))).map Grid.toRows)
private def box17503_6_gram290_run24 : Option (Grid 11) := box17503_6_gram290_run24Rows.map Grid.ofRows
private theorem box17503_6_gram290_run24_eq : (box17503_6_gram290_run16.bind (run row17503Orientation.signs 4 0xa21021a9927697a4)) = box17503_6_gram290_run24 := by decide +kernel

private theorem box17503_6_gram290_run : box17503_6_gram288_right.bind (run row17503Orientation.signs 28 0xa21021a9927697a491a474a1a2517251a94121a0a985954375a154a17451a25151a854a193814381512053a891a851a850a8a381a0818031) = box17503_6_gram290_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa21021a9927697a491a474a1a2517251a94121a0a985954375a154a17451a25151a854a193814381512053a891a851a850a8a381a0818031 box17503_6_gram290_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa21021a9927697a491a474a1a2517251a94121a0a985954375a154a17451a25151a854a193814381 box17503_6_gram290_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa21021a9927697a491a474a1a2517251a94121a0a9859543 box17503_6_gram290_run16_eq (box17503_6_gram290_run24_eq)))

def box17503_6_gram290 : Tree 11 := .close 28 0xa21021a9927697a491a474a1a2517251a94121a0a985954375a154a17451a25151a854a193814381512053a891a851a850a8a381a0818031
private theorem box17503_6_gram290_checked : box17503_6_gram290.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram288_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram290_run (by decide +kernel)

def box17503_6_gram288 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (184904952186484) box17503_6_gram289 box17503_6_gram290
private theorem box17503_6_gram288_checked : box17503_6_gram288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram284_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram288_run box17503_6_gram288_left_eq box17503_6_gram288_right_eq box17503_6_gram289_checked box17503_6_gram290_checked

def box17503_6_gram284 : Tree 11 := .split 2 0x91a451a4 8 10 (-108188775249351) box17503_6_gram285 box17503_6_gram288
private theorem box17503_6_gram284_checked : box17503_6_gram284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram276_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram284_run box17503_6_gram284_left_eq box17503_6_gram284_right_eq box17503_6_gram285_checked box17503_6_gram288_checked

def box17503_6_gram276 : Tree 11 := .split 1 0x8431 1 10 (82749342637072) box17503_6_gram277 box17503_6_gram284
private theorem box17503_6_gram276_checked : box17503_6_gram276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram268_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram276_run box17503_6_gram276_left_eq box17503_6_gram276_right_eq box17503_6_gram277_checked box17503_6_gram284_checked

def box17503_6_gram268 : Tree 11 := .split 0 0x0 1 8 (172583114980650) box17503_6_gram269 box17503_6_gram276
theorem box17503_6_gram268_checked : box17503_6_gram268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram236_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram268_run box17503_6_gram268_left_eq box17503_6_gram268_right_eq box17503_6_gram269_checked box17503_6_gram276_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

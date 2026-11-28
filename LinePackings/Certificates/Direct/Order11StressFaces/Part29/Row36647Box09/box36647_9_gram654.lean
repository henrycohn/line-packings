module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_9_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram626_right.bind (run row36647Orientation.signs 1 0xa964))).map Grid.toRows)
private def box36647_9_gram654_run0 : Option (Grid 11) := box36647_9_gram654_run0Rows.map Grid.ofRows
private theorem box36647_9_gram654_run0_eq : (box36647_9_gram626_right.bind (run row36647Orientation.signs 1 0xa964)) = box36647_9_gram654_run0 := by decide +kernel

private theorem box36647_9_gram654_run : box36647_9_gram626_right.bind (run row36647Orientation.signs 1 0xa964) = box36647_9_gram654_run0 :=
  box36647_9_gram654_run0_eq

private def box36647_9_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram654_run0 0 0 5 6 (47626367285479) false).map Grid.toRows)
private def box36647_9_gram654_left : Option (Grid 11) := box36647_9_gram654_leftRows.map Grid.ofRows
private theorem box36647_9_gram654_left_eq : splitChild? row36647Orientation.signs box36647_9_gram654_run0 0 0 5 6 (47626367285479) false = box36647_9_gram654_left := by decide +kernel

private def box36647_9_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram654_run0 0 0 5 6 (47626367285479) true).map Grid.toRows)
private def box36647_9_gram654_right : Option (Grid 11) := box36647_9_gram654_rightRows.map Grid.ofRows
private theorem box36647_9_gram654_right_eq : splitChild? row36647Orientation.signs box36647_9_gram654_run0 0 0 5 6 (47626367285479) true = box36647_9_gram654_right := by decide +kernel

private def box36647_9_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram654_left.bind (run row36647Orientation.signs 4 0xa26565a261a5a265))).map Grid.toRows)
private def box36647_9_gram655_run0 : Option (Grid 11) := box36647_9_gram655_run0Rows.map Grid.ofRows
private theorem box36647_9_gram655_run0_eq : (box36647_9_gram654_left.bind (run row36647Orientation.signs 4 0xa26565a261a5a265)) = box36647_9_gram655_run0 := by decide +kernel

private theorem box36647_9_gram655_run : box36647_9_gram654_left.bind (run row36647Orientation.signs 4 0xa26565a261a5a265) = box36647_9_gram655_run0 :=
  box36647_9_gram655_run0_eq

private def box36647_9_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram655_run0 0 0 4 5 (173368048372834) false).map Grid.toRows)
private def box36647_9_gram655_left : Option (Grid 11) := box36647_9_gram655_leftRows.map Grid.ofRows
private theorem box36647_9_gram655_left_eq : splitChild? row36647Orientation.signs box36647_9_gram655_run0 0 0 4 5 (173368048372834) false = box36647_9_gram655_left := by decide +kernel

private def box36647_9_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram655_run0 0 0 4 5 (173368048372834) true).map Grid.toRows)
private def box36647_9_gram655_right : Option (Grid 11) := box36647_9_gram655_rightRows.map Grid.ofRows
private theorem box36647_9_gram655_right_eq : splitChild? row36647Orientation.signs box36647_9_gram655_run0 0 0 4 5 (173368048372834) true = box36647_9_gram655_right := by decide +kernel

private def box36647_9_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram655_left.bind (run row36647Orientation.signs 5 0x615464516194915465a2))).map Grid.toRows)
private def box36647_9_gram656_run0 : Option (Grid 11) := box36647_9_gram656_run0Rows.map Grid.ofRows
private theorem box36647_9_gram656_run0_eq : (box36647_9_gram655_left.bind (run row36647Orientation.signs 5 0x615464516194915465a2)) = box36647_9_gram656_run0 := by decide +kernel

private theorem box36647_9_gram656_run : box36647_9_gram655_left.bind (run row36647Orientation.signs 5 0x615464516194915465a2) = box36647_9_gram656_run0 :=
  box36647_9_gram656_run0_eq

def box36647_9_gram656 : Tree 11 := .close 5 0x615464516194915465a2
private theorem box36647_9_gram656_checked : box36647_9_gram656.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram655_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram656_run (by decide +kernel)

private def box36647_9_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram655_right.bind (run row36647Orientation.signs 8 0x51646154645161a4619491a4a964a451))).map Grid.toRows)
private def box36647_9_gram657_run0 : Option (Grid 11) := box36647_9_gram657_run0Rows.map Grid.ofRows
private theorem box36647_9_gram657_run0_eq : (box36647_9_gram655_right.bind (run row36647Orientation.signs 8 0x51646154645161a4619491a4a964a451)) = box36647_9_gram657_run0 := by decide +kernel

private theorem box36647_9_gram657_run : box36647_9_gram655_right.bind (run row36647Orientation.signs 8 0x51646154645161a4619491a4a964a451) = box36647_9_gram657_run0 :=
  box36647_9_gram657_run0_eq

def box36647_9_gram657 : Tree 11 := .close 8 0x51646154645161a4619491a4a964a451
private theorem box36647_9_gram657_checked : box36647_9_gram657.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram655_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram657_run (by decide +kernel)

def box36647_9_gram655 : Tree 11 := .split 4 0xa26565a261a5a265 4 5 (173368048372834) box36647_9_gram656 box36647_9_gram657
private theorem box36647_9_gram655_checked : box36647_9_gram655.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram654_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram655_run box36647_9_gram655_left_eq box36647_9_gram655_right_eq box36647_9_gram656_checked box36647_9_gram657_checked

private def box36647_9_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram654_right.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_9_gram658_run0 : Option (Grid 11) := box36647_9_gram658_run0Rows.map Grid.ofRows
private theorem box36647_9_gram658_run0_eq : (box36647_9_gram654_right.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_9_gram658_run0 := by decide +kernel

private theorem box36647_9_gram658_run : box36647_9_gram654_right.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_9_gram658_run0 :=
  box36647_9_gram658_run0_eq

private def box36647_9_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram658_run0 0 0 4 5 (173368048372834) false).map Grid.toRows)
private def box36647_9_gram658_left : Option (Grid 11) := box36647_9_gram658_leftRows.map Grid.ofRows
private theorem box36647_9_gram658_left_eq : splitChild? row36647Orientation.signs box36647_9_gram658_run0 0 0 4 5 (173368048372834) false = box36647_9_gram658_left := by decide +kernel

private def box36647_9_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram658_run0 0 0 4 5 (173368048372834) true).map Grid.toRows)
private def box36647_9_gram658_right : Option (Grid 11) := box36647_9_gram658_rightRows.map Grid.ofRows
private theorem box36647_9_gram658_right_eq : splitChild? row36647Orientation.signs box36647_9_gram658_run0 0 0 4 5 (173368048372834) true = box36647_9_gram658_right := by decide +kernel

private def box36647_9_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram658_left.bind (run row36647Orientation.signs 8 0x6152a961425121a67694619491a471546152a961745121a691a461949154))).map Grid.toRows)
private def box36647_9_gram659_run0 : Option (Grid 11) := box36647_9_gram659_run0Rows.map Grid.ofRows
private theorem box36647_9_gram659_run0_eq : (box36647_9_gram658_left.bind (run row36647Orientation.signs 8 0x6152a961425121a67694619491a471546152a961745121a691a461949154)) = box36647_9_gram659_run0 := by decide +kernel

private def box36647_9_gram659_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram659_run0.bind (run row36647Orientation.signs 7 0x6152a961425121a67694619491a4))).map Grid.toRows)
private def box36647_9_gram659_run8 : Option (Grid 11) := box36647_9_gram659_run8Rows.map Grid.ofRows
private theorem box36647_9_gram659_run8_eq : (box36647_9_gram659_run0.bind (run row36647Orientation.signs 7 0x6152a961425121a67694619491a4)) = box36647_9_gram659_run8 := by decide +kernel

private theorem box36647_9_gram659_run : box36647_9_gram658_left.bind (run row36647Orientation.signs 15 0x6152a961425121a67694619491a471546152a961745121a691a461949154) = box36647_9_gram659_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x6152a961425121a67694619491a471546152a961745121a691a461949154 box36647_9_gram659_run0_eq (box36647_9_gram659_run8_eq)

private def box36647_9_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram659_run8 0 0 4 6 (-123071375937893) false).map Grid.toRows)
private def box36647_9_gram659_left : Option (Grid 11) := box36647_9_gram659_leftRows.map Grid.ofRows
private theorem box36647_9_gram659_left_eq : splitChild? row36647Orientation.signs box36647_9_gram659_run8 0 0 4 6 (-123071375937893) false = box36647_9_gram659_left := by decide +kernel

private def box36647_9_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram659_run8 0 0 4 6 (-123071375937893) true).map Grid.toRows)
private def box36647_9_gram659_right : Option (Grid 11) := box36647_9_gram659_rightRows.map Grid.ofRows
private theorem box36647_9_gram659_right_eq : splitChild? row36647Orientation.signs box36647_9_gram659_run8 0 0 4 6 (-123071375937893) true = box36647_9_gram659_right := by decide +kernel

private def box36647_9_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram659_left.bind (run row36647Orientation.signs 8 0x20a4a264a0434382a462a042a3914251824140213240312082a6a29642962196927691a461a4926481648254437274627691a46142514051864121a642969276716586a492a491a461a450427691a961a461425121a6618481a998649164))).map Grid.toRows)
private def box36647_9_gram660_run0 : Option (Grid 11) := box36647_9_gram660_run0Rows.map Grid.ofRows
private theorem box36647_9_gram660_run0_eq : (box36647_9_gram659_left.bind (run row36647Orientation.signs 8 0x20a4a264a0434382a462a042a3914251824140213240312082a6a29642962196927691a461a4926481648254437274627691a46142514051864121a642969276716586a492a491a461a450427691a961a461425121a6618481a998649164)) = box36647_9_gram660_run0 := by decide +kernel

private def box36647_9_gram660_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram660_run0.bind (run row36647Orientation.signs 8 0x20a4a264a0434382a462a042a3914251824140213240312082a6a29642962196927691a461a4926481648254437274627691a46142514051864121a642969276716586a492a491a461a450427691))).map Grid.toRows)
private def box36647_9_gram660_run8 : Option (Grid 11) := box36647_9_gram660_run8Rows.map Grid.ofRows
private theorem box36647_9_gram660_run8_eq : (box36647_9_gram660_run0.bind (run row36647Orientation.signs 8 0x20a4a264a0434382a462a042a3914251824140213240312082a6a29642962196927691a461a4926481648254437274627691a46142514051864121a642969276716586a492a491a461a450427691)) = box36647_9_gram660_run8 := by decide +kernel

private def box36647_9_gram660_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram660_run8.bind (run row36647Orientation.signs 8 0x20a4a264a0434382a462a042a3914251824140213240312082a6a29642962196927691a461a4926481648254437274627691a46142514051864121a64296))).map Grid.toRows)
private def box36647_9_gram660_run16 : Option (Grid 11) := box36647_9_gram660_run16Rows.map Grid.ofRows
private theorem box36647_9_gram660_run16_eq : (box36647_9_gram660_run8.bind (run row36647Orientation.signs 8 0x20a4a264a0434382a462a042a3914251824140213240312082a6a29642962196927691a461a4926481648254437274627691a46142514051864121a64296)) = box36647_9_gram660_run16 := by decide +kernel

private def box36647_9_gram660_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram660_run16.bind (run row36647Orientation.signs 8 0x20a4a264a0434382a462a042a3914251824140213240312082a6a29642962196927691a461a49264816482544372))).map Grid.toRows)
private def box36647_9_gram660_run24 : Option (Grid 11) := box36647_9_gram660_run24Rows.map Grid.ofRows
private theorem box36647_9_gram660_run24_eq : (box36647_9_gram660_run16.bind (run row36647Orientation.signs 8 0x20a4a264a0434382a462a042a3914251824140213240312082a6a29642962196927691a461a49264816482544372)) = box36647_9_gram660_run24 := by decide +kernel

private def box36647_9_gram660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram660_run24.bind (run row36647Orientation.signs 8 0x20a4a264a0434382a462a042a3914251824140213240312082a6a2964296))).map Grid.toRows)
private def box36647_9_gram660_run32 : Option (Grid 11) := box36647_9_gram660_run32Rows.map Grid.ofRows
private theorem box36647_9_gram660_run32_eq : (box36647_9_gram660_run24.bind (run row36647Orientation.signs 8 0x20a4a264a0434382a462a042a3914251824140213240312082a6a2964296)) = box36647_9_gram660_run32 := by decide +kernel

private def box36647_9_gram660_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram660_run32.bind (run row36647Orientation.signs 7 0x20a4a264a0434382a462a042a391))).map Grid.toRows)
private def box36647_9_gram660_run40 : Option (Grid 11) := box36647_9_gram660_run40Rows.map Grid.ofRows
private theorem box36647_9_gram660_run40_eq : (box36647_9_gram660_run32.bind (run row36647Orientation.signs 7 0x20a4a264a0434382a462a042a391)) = box36647_9_gram660_run40 := by decide +kernel

private theorem box36647_9_gram660_run : box36647_9_gram659_left.bind (run row36647Orientation.signs 47 0x20a4a264a0434382a462a042a3914251824140213240312082a6a29642962196927691a461a4926481648254437274627691a46142514051864121a642969276716586a492a491a461a450427691a961a461425121a6618481a998649164) = box36647_9_gram660_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x20a4a264a0434382a462a042a3914251824140213240312082a6a29642962196927691a461a4926481648254437274627691a46142514051864121a642969276716586a492a491a461a450427691a961a461425121a6618481a998649164 box36647_9_gram660_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x20a4a264a0434382a462a042a3914251824140213240312082a6a29642962196927691a461a4926481648254437274627691a46142514051864121a642969276716586a492a491a461a450427691 box36647_9_gram660_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x20a4a264a0434382a462a042a3914251824140213240312082a6a29642962196927691a461a4926481648254437274627691a46142514051864121a64296 box36647_9_gram660_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x20a4a264a0434382a462a042a3914251824140213240312082a6a29642962196927691a461a49264816482544372 box36647_9_gram660_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x20a4a264a0434382a462a042a3914251824140213240312082a6a2964296 box36647_9_gram660_run32_eq (box36647_9_gram660_run40_eq)))))

def box36647_9_gram660 : Tree 11 := .close 47 0x20a4a264a0434382a462a042a3914251824140213240312082a6a29642962196927691a461a4926481648254437274627691a46142514051864121a642969276716586a492a491a461a450427691a961a461425121a6618481a998649164
private theorem box36647_9_gram660_checked : box36647_9_gram660.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram659_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram660_run (by decide +kernel)

private def box36647_9_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram659_right.bind (run row36647Orientation.signs 2 0xa264a462))).map Grid.toRows)
private def box36647_9_gram661_run0 : Option (Grid 11) := box36647_9_gram661_run0Rows.map Grid.ofRows
private theorem box36647_9_gram661_run0_eq : (box36647_9_gram659_right.bind (run row36647Orientation.signs 2 0xa264a462)) = box36647_9_gram661_run0 := by decide +kernel

private theorem box36647_9_gram661_run : box36647_9_gram659_right.bind (run row36647Orientation.signs 2 0xa264a462) = box36647_9_gram661_run0 :=
  box36647_9_gram661_run0_eq

def box36647_9_gram661 : Tree 11 := .close 2 0xa264a462
private theorem box36647_9_gram661_checked : box36647_9_gram661.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram659_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram661_run (by decide +kernel)

def box36647_9_gram659 : Tree 11 := .split 15 0x6152a961425121a67694619491a471546152a961745121a691a461949154 4 6 (-123071375937893) box36647_9_gram660 box36647_9_gram661
private theorem box36647_9_gram659_checked : box36647_9_gram659.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram658_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram659_run box36647_9_gram659_left_eq box36647_9_gram659_right_eq box36647_9_gram660_checked box36647_9_gram661_checked

private def box36647_9_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram658_right.bind (run row36647Orientation.signs 8 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391a961425186413120321063a8539781a62176716598a486a491a461a493a17691a391a961a461716591a461a461527691a961a4619541312021a691a461a4619471546152a961745121a9927691a476946194a964915481547154a45174519541))).map Grid.toRows)
private def box36647_9_gram662_run0 : Option (Grid 11) := box36647_9_gram662_run0Rows.map Grid.ofRows
private theorem box36647_9_gram662_run0_eq : (box36647_9_gram658_right.bind (run row36647Orientation.signs 8 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391a961425186413120321063a8539781a62176716598a486a491a461a493a17691a391a961a461716591a461a461527691a961a4619541312021a691a461a4619471546152a961745121a9927691a476946194a964915481547154a45174519541)) = box36647_9_gram662_run0 := by decide +kernel

private def box36647_9_gram662_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram662_run0.bind (run row36647Orientation.signs 8 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391a961425186413120321063a8539781a62176716598a486a491a461a493a17691a391a961a461716591a461a461527691a961a4619541312021a691a461a4619471546152a961745121a9927691a47694))).map Grid.toRows)
private def box36647_9_gram662_run8 : Option (Grid 11) := box36647_9_gram662_run8Rows.map Grid.ofRows
private theorem box36647_9_gram662_run8_eq : (box36647_9_gram662_run0.bind (run row36647Orientation.signs 8 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391a961425186413120321063a8539781a62176716598a486a491a461a493a17691a391a961a461716591a461a461527691a961a4619541312021a691a461a4619471546152a961745121a9927691a47694)) = box36647_9_gram662_run8 := by decide +kernel

private def box36647_9_gram662_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram662_run8.bind (run row36647Orientation.signs 8 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391a961425186413120321063a8539781a62176716598a486a491a461a493a17691a391a961a461716591a461a461527691a961a4619541312021a691a461a46194))).map Grid.toRows)
private def box36647_9_gram662_run16 : Option (Grid 11) := box36647_9_gram662_run16Rows.map Grid.ofRows
private theorem box36647_9_gram662_run16_eq : (box36647_9_gram662_run8.bind (run row36647Orientation.signs 8 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391a961425186413120321063a8539781a62176716598a486a491a461a493a17691a391a961a461716591a461a461527691a961a4619541312021a691a461a46194)) = box36647_9_gram662_run16 := by decide +kernel

private def box36647_9_gram662_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram662_run16.bind (run row36647Orientation.signs 8 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391a961425186413120321063a8539781a62176716598a486a491a461a493a17691a391a961a461716591a461a461527691))).map Grid.toRows)
private def box36647_9_gram662_run24 : Option (Grid 11) := box36647_9_gram662_run24Rows.map Grid.ofRows
private theorem box36647_9_gram662_run24_eq : (box36647_9_gram662_run16.bind (run row36647Orientation.signs 8 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391a961425186413120321063a8539781a62176716598a486a491a461a493a17691a391a961a461716591a461a461527691)) = box36647_9_gram662_run24 := by decide +kernel

private def box36647_9_gram662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram662_run24.bind (run row36647Orientation.signs 8 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391a961425186413120321063a8539781a62176716598a486a491a461a493a17691))).map Grid.toRows)
private def box36647_9_gram662_run32 : Option (Grid 11) := box36647_9_gram662_run32Rows.map Grid.ofRows
private theorem box36647_9_gram662_run32_eq : (box36647_9_gram662_run24.bind (run row36647Orientation.signs 8 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391a961425186413120321063a8539781a62176716598a486a491a461a493a17691)) = box36647_9_gram662_run32 := by decide +kernel

private def box36647_9_gram662_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram662_run32.bind (run row36647Orientation.signs 8 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391a961425186413120321063a8539781a6))).map Grid.toRows)
private def box36647_9_gram662_run40 : Option (Grid 11) := box36647_9_gram662_run40Rows.map Grid.ofRows
private theorem box36647_9_gram662_run40_eq : (box36647_9_gram662_run32.bind (run row36647Orientation.signs 8 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391a961425186413120321063a8539781a6)) = box36647_9_gram662_run40 := by decide +kernel

private def box36647_9_gram662_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram662_run40.bind (run row36647Orientation.signs 8 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391))).map Grid.toRows)
private def box36647_9_gram662_run48 : Option (Grid 11) := box36647_9_gram662_run48Rows.map Grid.ofRows
private theorem box36647_9_gram662_run48_eq : (box36647_9_gram662_run40.bind (run row36647Orientation.signs 8 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391)) = box36647_9_gram662_run48 := by decide +kernel

private def box36647_9_gram662_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram662_run48.bind (run row36647Orientation.signs 8 0x827672858275826372638253637287327691321063a882a653763176))).map Grid.toRows)
private def box36647_9_gram662_run56 : Option (Grid 11) := box36647_9_gram662_run56Rows.map Grid.ofRows
private theorem box36647_9_gram662_run56_eq : (box36647_9_gram662_run48.bind (run row36647Orientation.signs 8 0x827672858275826372638253637287327691321063a882a653763176)) = box36647_9_gram662_run56 := by decide +kernel

private def box36647_9_gram662_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram662_run56.bind (run row36647Orientation.signs 6 0x827672858275826372638253))).map Grid.toRows)
private def box36647_9_gram662_run64 : Option (Grid 11) := box36647_9_gram662_run64Rows.map Grid.ofRows
private theorem box36647_9_gram662_run64_eq : (box36647_9_gram662_run56.bind (run row36647Orientation.signs 6 0x827672858275826372638253)) = box36647_9_gram662_run64 := by decide +kernel

private theorem box36647_9_gram662_run : box36647_9_gram658_right.bind (run row36647Orientation.signs 70 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391a961425186413120321063a8539781a62176716598a486a491a461a493a17691a391a961a461716591a461a461527691a961a4619541312021a691a461a4619471546152a961745121a9927691a476946194a964915481547154a45174519541) = box36647_9_gram662_run64 :=
  run_from_eq row36647Orientation.signs 8 62 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391a961425186413120321063a8539781a62176716598a486a491a461a493a17691a391a961a461716591a461a461527691a961a4619541312021a691a461a4619471546152a961745121a9927691a476946194a964915481547154a45174519541 box36647_9_gram662_run0_eq (run_from_eq row36647Orientation.signs 8 54 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391a961425186413120321063a8539781a62176716598a486a491a461a493a17691a391a961a461716591a461a461527691a961a4619541312021a691a461a4619471546152a961745121a9927691a47694 box36647_9_gram662_run8_eq (run_from_eq row36647Orientation.signs 8 46 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391a961425186413120321063a8539781a62176716598a486a491a461a493a17691a391a961a461716591a461a461527691a961a4619541312021a691a461a46194 box36647_9_gram662_run16_eq (run_from_eq row36647Orientation.signs 8 38 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391a961425186413120321063a8539781a62176716598a486a491a461a493a17691a391a961a461716591a461a461527691 box36647_9_gram662_run24_eq (run_from_eq row36647Orientation.signs 8 30 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391a961425186413120321063a8539781a62176716598a486a491a461a493a17691 box36647_9_gram662_run32_eq (run_from_eq row36647Orientation.signs 8 22 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391a961425186413120321063a8539781a6 box36647_9_gram662_run40_eq (run_from_eq row36647Orientation.signs 8 14 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391 box36647_9_gram662_run48_eq (run_from_eq row36647Orientation.signs 8 6 0x827672858275826372638253637287327691321063a882a653763176 box36647_9_gram662_run56_eq (box36647_9_gram662_run64_eq))))))))

def box36647_9_gram662 : Tree 11 := .close 70 0x827672858275826372638253637287327691321063a882a6537631768765716585948254637295a17691a391a961425186413120321063a8539781a62176716598a486a491a461a493a17691a391a961a461716591a461a461527691a961a4619541312021a691a461a4619471546152a961745121a9927691a476946194a964915481547154a45174519541
private theorem box36647_9_gram662_checked : box36647_9_gram662.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram658_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram662_run (by decide +kernel)

def box36647_9_gram658 : Tree 11 := .split 3 0x42a6a2656152 4 5 (173368048372834) box36647_9_gram659 box36647_9_gram662
private theorem box36647_9_gram658_checked : box36647_9_gram658.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram654_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram658_run box36647_9_gram658_left_eq box36647_9_gram658_right_eq box36647_9_gram659_checked box36647_9_gram662_checked

def box36647_9_gram654 : Tree 11 := .split 1 0xa964 5 6 (47626367285479) box36647_9_gram655 box36647_9_gram658
theorem box36647_9_gram654_checked : box36647_9_gram654.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram626_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram654_run box36647_9_gram654_left_eq box36647_9_gram654_right_eq box36647_9_gram655_checked box36647_9_gram658_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

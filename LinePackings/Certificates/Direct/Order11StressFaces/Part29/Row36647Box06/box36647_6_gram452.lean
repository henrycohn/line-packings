module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

/-! # Gram checks for row 36647 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_6_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram430_right.bind (run row36647Orientation.signs 2 0x6194a964))).map Grid.toRows)
private def box36647_6_gram452_run0 : Option (Grid 11) := box36647_6_gram452_run0Rows.map Grid.ofRows
private theorem box36647_6_gram452_run0_eq : (box36647_6_gram430_right.bind (run row36647Orientation.signs 2 0x6194a964)) = box36647_6_gram452_run0 := by decide +kernel

private theorem box36647_6_gram452_run : box36647_6_gram430_right.bind (run row36647Orientation.signs 2 0x6194a964) = box36647_6_gram452_run0 :=
  box36647_6_gram452_run0_eq

private def box36647_6_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram452_run0 0 0 5 6 (44590193718657) false).map Grid.toRows)
private def box36647_6_gram452_left : Option (Grid 11) := box36647_6_gram452_leftRows.map Grid.ofRows
private theorem box36647_6_gram452_left_eq : splitChild? row36647Orientation.signs box36647_6_gram452_run0 0 0 5 6 (44590193718657) false = box36647_6_gram452_left := by decide +kernel

private def box36647_6_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram452_run0 0 0 5 6 (44590193718657) true).map Grid.toRows)
private def box36647_6_gram452_right : Option (Grid 11) := box36647_6_gram452_rightRows.map Grid.ofRows
private theorem box36647_6_gram452_right_eq : splitChild? row36647Orientation.signs box36647_6_gram452_run0 0 0 5 6 (44590193718657) true = box36647_6_gram452_right := by decide +kernel

private def box36647_6_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram452_left.bind (run row36647Orientation.signs 3 0x65a2a26561a5))).map Grid.toRows)
private def box36647_6_gram453_run0 : Option (Grid 11) := box36647_6_gram453_run0Rows.map Grid.ofRows
private theorem box36647_6_gram453_run0_eq : (box36647_6_gram452_left.bind (run row36647Orientation.signs 3 0x65a2a26561a5)) = box36647_6_gram453_run0 := by decide +kernel

private theorem box36647_6_gram453_run : box36647_6_gram452_left.bind (run row36647Orientation.signs 3 0x65a2a26561a5) = box36647_6_gram453_run0 :=
  box36647_6_gram453_run0_eq

private def box36647_6_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram453_run0 0 0 4 5 (171787356780042) false).map Grid.toRows)
private def box36647_6_gram453_left : Option (Grid 11) := box36647_6_gram453_leftRows.map Grid.ofRows
private theorem box36647_6_gram453_left_eq : splitChild? row36647Orientation.signs box36647_6_gram453_run0 0 0 4 5 (171787356780042) false = box36647_6_gram453_left := by decide +kernel

private def box36647_6_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram453_run0 0 0 4 5 (171787356780042) true).map Grid.toRows)
private def box36647_6_gram453_right : Option (Grid 11) := box36647_6_gram453_rightRows.map Grid.ofRows
private theorem box36647_6_gram453_right_eq : splitChild? row36647Orientation.signs box36647_6_gram453_run0 0 0 4 5 (171787356780042) true = box36647_6_gram453_right := by decide +kernel

private def box36647_6_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram453_left.bind (run row36647Orientation.signs 3 0x619491646154))).map Grid.toRows)
private def box36647_6_gram454_run0 : Option (Grid 11) := box36647_6_gram454_run0Rows.map Grid.ofRows
private theorem box36647_6_gram454_run0_eq : (box36647_6_gram453_left.bind (run row36647Orientation.signs 3 0x619491646154)) = box36647_6_gram454_run0 := by decide +kernel

private theorem box36647_6_gram454_run : box36647_6_gram453_left.bind (run row36647Orientation.signs 3 0x619491646154) = box36647_6_gram454_run0 :=
  box36647_6_gram454_run0_eq

def box36647_6_gram454 : Tree 11 := .close 3 0x619491646154
private theorem box36647_6_gram454_checked : box36647_6_gram454.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram453_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram454_run (by decide +kernel)

private def box36647_6_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram453_right.bind (run row36647Orientation.signs 7 0x61545461645161a4619491a4a451))).map Grid.toRows)
private def box36647_6_gram455_run0 : Option (Grid 11) := box36647_6_gram455_run0Rows.map Grid.ofRows
private theorem box36647_6_gram455_run0_eq : (box36647_6_gram453_right.bind (run row36647Orientation.signs 7 0x61545461645161a4619491a4a451)) = box36647_6_gram455_run0 := by decide +kernel

private theorem box36647_6_gram455_run : box36647_6_gram453_right.bind (run row36647Orientation.signs 7 0x61545461645161a4619491a4a451) = box36647_6_gram455_run0 :=
  box36647_6_gram455_run0_eq

def box36647_6_gram455 : Tree 11 := .close 7 0x61545461645161a4619491a4a451
private theorem box36647_6_gram455_checked : box36647_6_gram455.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram453_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram455_run (by decide +kernel)

def box36647_6_gram453 : Tree 11 := .split 3 0x65a2a26561a5 4 5 (171787356780042) box36647_6_gram454 box36647_6_gram455
private theorem box36647_6_gram453_checked : box36647_6_gram453.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram452_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram453_run box36647_6_gram453_left_eq box36647_6_gram453_right_eq box36647_6_gram454_checked box36647_6_gram455_checked

private def box36647_6_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram452_right.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_6_gram456_run0 : Option (Grid 11) := box36647_6_gram456_run0Rows.map Grid.ofRows
private theorem box36647_6_gram456_run0_eq : (box36647_6_gram452_right.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_6_gram456_run0 := by decide +kernel

private theorem box36647_6_gram456_run : box36647_6_gram452_right.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_6_gram456_run0 :=
  box36647_6_gram456_run0_eq

private def box36647_6_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram456_run0 0 0 4 5 (171787356780042) false).map Grid.toRows)
private def box36647_6_gram456_left : Option (Grid 11) := box36647_6_gram456_leftRows.map Grid.ofRows
private theorem box36647_6_gram456_left_eq : splitChild? row36647Orientation.signs box36647_6_gram456_run0 0 0 4 5 (171787356780042) false = box36647_6_gram456_left := by decide +kernel

private def box36647_6_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram456_run0 0 0 4 5 (171787356780042) true).map Grid.toRows)
private def box36647_6_gram456_right : Option (Grid 11) := box36647_6_gram456_rightRows.map Grid.ofRows
private theorem box36647_6_gram456_right_eq : splitChild? row36647Orientation.signs box36647_6_gram456_run0 0 0 4 5 (171787356780042) true = box36647_6_gram456_right := by decide +kernel

private def box36647_6_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram456_left.bind (run row36647Orientation.signs 8 0x3270704240515042a96142516194715421546152425121a6927691a46194a96191a4619491547451))).map Grid.toRows)
private def box36647_6_gram457_run0 : Option (Grid 11) := box36647_6_gram457_run0Rows.map Grid.ofRows
private theorem box36647_6_gram457_run0_eq : (box36647_6_gram456_left.bind (run row36647Orientation.signs 8 0x3270704240515042a96142516194715421546152425121a6927691a46194a96191a4619491547451)) = box36647_6_gram457_run0 := by decide +kernel

private def box36647_6_gram457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram457_run0.bind (run row36647Orientation.signs 8 0x3270704240515042a96142516194715421546152425121a6))).map Grid.toRows)
private def box36647_6_gram457_run8 : Option (Grid 11) := box36647_6_gram457_run8Rows.map Grid.ofRows
private theorem box36647_6_gram457_run8_eq : (box36647_6_gram457_run0.bind (run row36647Orientation.signs 8 0x3270704240515042a96142516194715421546152425121a6)) = box36647_6_gram457_run8 := by decide +kernel

private def box36647_6_gram457_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram457_run8.bind (run row36647Orientation.signs 4 0x3270704240515042))).map Grid.toRows)
private def box36647_6_gram457_run16 : Option (Grid 11) := box36647_6_gram457_run16Rows.map Grid.ofRows
private theorem box36647_6_gram457_run16_eq : (box36647_6_gram457_run8.bind (run row36647Orientation.signs 4 0x3270704240515042)) = box36647_6_gram457_run16 := by decide +kernel

private theorem box36647_6_gram457_run : box36647_6_gram456_left.bind (run row36647Orientation.signs 20 0x3270704240515042a96142516194715421546152425121a6927691a46194a96191a4619491547451) = box36647_6_gram457_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x3270704240515042a96142516194715421546152425121a6927691a46194a96191a4619491547451 box36647_6_gram457_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x3270704240515042a96142516194715421546152425121a6 box36647_6_gram457_run8_eq (box36647_6_gram457_run16_eq))

private def box36647_6_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram457_run16 0 0 4 6 (-120908491555489) false).map Grid.toRows)
private def box36647_6_gram457_left : Option (Grid 11) := box36647_6_gram457_leftRows.map Grid.ofRows
private theorem box36647_6_gram457_left_eq : splitChild? row36647Orientation.signs box36647_6_gram457_run16 0 0 4 6 (-120908491555489) false = box36647_6_gram457_left := by decide +kernel

private def box36647_6_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram457_run16 0 0 4 6 (-120908491555489) true).map Grid.toRows)
private def box36647_6_gram457_right : Option (Grid 11) := box36647_6_gram457_rightRows.map Grid.ofRows
private theorem box36647_6_gram457_right_eq : splitChild? row36647Orientation.signs box36647_6_gram457_run16 0 0 4 6 (-120908491555489) true = box36647_6_gram457_right := by decide +kernel

private def box36647_6_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram457_left.bind (run row36647Orientation.signs 8 0x321032973197927672a5a765a265716561a4a794a264a1646152654293a17691a961a46142516541312021a6429692a491a461a4a462))).map Grid.toRows)
private def box36647_6_gram458_run0 : Option (Grid 11) := box36647_6_gram458_run0Rows.map Grid.ofRows
private theorem box36647_6_gram458_run0_eq : (box36647_6_gram457_left.bind (run row36647Orientation.signs 8 0x321032973197927672a5a765a265716561a4a794a264a1646152654293a17691a961a46142516541312021a6429692a491a461a4a462)) = box36647_6_gram458_run0 := by decide +kernel

private def box36647_6_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram458_run0.bind (run row36647Orientation.signs 8 0x321032973197927672a5a765a265716561a4a794a264a1646152654293a17691a961a4614251))).map Grid.toRows)
private def box36647_6_gram458_run8 : Option (Grid 11) := box36647_6_gram458_run8Rows.map Grid.ofRows
private theorem box36647_6_gram458_run8_eq : (box36647_6_gram458_run0.bind (run row36647Orientation.signs 8 0x321032973197927672a5a765a265716561a4a794a264a1646152654293a17691a961a4614251)) = box36647_6_gram458_run8 := by decide +kernel

private def box36647_6_gram458_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram458_run8.bind (run row36647Orientation.signs 8 0x321032973197927672a5a765a265716561a4a794a264))).map Grid.toRows)
private def box36647_6_gram458_run16 : Option (Grid 11) := box36647_6_gram458_run16Rows.map Grid.ofRows
private theorem box36647_6_gram458_run16_eq : (box36647_6_gram458_run8.bind (run row36647Orientation.signs 8 0x321032973197927672a5a765a265716561a4a794a264)) = box36647_6_gram458_run16 := by decide +kernel

private def box36647_6_gram458_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram458_run16.bind (run row36647Orientation.signs 3 0x321032973197))).map Grid.toRows)
private def box36647_6_gram458_run24 : Option (Grid 11) := box36647_6_gram458_run24Rows.map Grid.ofRows
private theorem box36647_6_gram458_run24_eq : (box36647_6_gram458_run16.bind (run row36647Orientation.signs 3 0x321032973197)) = box36647_6_gram458_run24 := by decide +kernel

private theorem box36647_6_gram458_run : box36647_6_gram457_left.bind (run row36647Orientation.signs 27 0x321032973197927672a5a765a265716561a4a794a264a1646152654293a17691a961a46142516541312021a6429692a491a461a4a462) = box36647_6_gram458_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x321032973197927672a5a765a265716561a4a794a264a1646152654293a17691a961a46142516541312021a6429692a491a461a4a462 box36647_6_gram458_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x321032973197927672a5a765a265716561a4a794a264a1646152654293a17691a961a4614251 box36647_6_gram458_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x321032973197927672a5a765a265716561a4a794a264 box36647_6_gram458_run16_eq (box36647_6_gram458_run24_eq)))

def box36647_6_gram458 : Tree 11 := .close 27 0x321032973197927672a5a765a265716561a4a794a264a1646152654293a17691a961a46142516541312021a6429692a491a461a4a462
private theorem box36647_6_gram458_checked : box36647_6_gram458.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram457_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram458_run (by decide +kernel)

private def box36647_6_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram457_right.bind (run row36647Orientation.signs 5 0x61545462645265426541))).map Grid.toRows)
private def box36647_6_gram459_run0 : Option (Grid 11) := box36647_6_gram459_run0Rows.map Grid.ofRows
private theorem box36647_6_gram459_run0_eq : (box36647_6_gram457_right.bind (run row36647Orientation.signs 5 0x61545462645265426541)) = box36647_6_gram459_run0 := by decide +kernel

private theorem box36647_6_gram459_run : box36647_6_gram457_right.bind (run row36647Orientation.signs 5 0x61545462645265426541) = box36647_6_gram459_run0 :=
  box36647_6_gram459_run0_eq

def box36647_6_gram459 : Tree 11 := .close 5 0x61545462645265426541
private theorem box36647_6_gram459_checked : box36647_6_gram459.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram457_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram459_run (by decide +kernel)

def box36647_6_gram457 : Tree 11 := .split 20 0x3270704240515042a96142516194715421546152425121a6927691a46194a96191a4619491547451 4 6 (-120908491555489) box36647_6_gram458 box36647_6_gram459
private theorem box36647_6_gram457_checked : box36647_6_gram457.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram456_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram457_run box36647_6_gram457_left_eq box36647_6_gram457_right_eq box36647_6_gram458_checked box36647_6_gram459_checked

private def box36647_6_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram456_right.bind (run row36647Orientation.signs 8 0x763276916391321063a83197716591a461a493a17691a391a961a46186413120321081a621a6716586a491a461a461527691a961a461312021a661a46194615221a691a47694619491547154a45174519541))).map Grid.toRows)
private def box36647_6_gram460_run0 : Option (Grid 11) := box36647_6_gram460_run0Rows.map Grid.ofRows
private theorem box36647_6_gram460_run0_eq : (box36647_6_gram456_right.bind (run row36647Orientation.signs 8 0x763276916391321063a83197716591a461a493a17691a391a961a46186413120321081a621a6716586a491a461a461527691a961a461312021a661a46194615221a691a47694619491547154a45174519541)) = box36647_6_gram460_run0 := by decide +kernel

private def box36647_6_gram460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram460_run0.bind (run row36647Orientation.signs 8 0x763276916391321063a83197716591a461a493a17691a391a961a46186413120321081a621a6716586a491a461a461527691a961a461312021a661a46194615221a6))).map Grid.toRows)
private def box36647_6_gram460_run8 : Option (Grid 11) := box36647_6_gram460_run8Rows.map Grid.ofRows
private theorem box36647_6_gram460_run8_eq : (box36647_6_gram460_run0.bind (run row36647Orientation.signs 8 0x763276916391321063a83197716591a461a493a17691a391a961a46186413120321081a621a6716586a491a461a461527691a961a461312021a661a46194615221a6)) = box36647_6_gram460_run8 := by decide +kernel

private def box36647_6_gram460_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram460_run8.bind (run row36647Orientation.signs 8 0x763276916391321063a83197716591a461a493a17691a391a961a46186413120321081a621a6716586a491a461a461527691))).map Grid.toRows)
private def box36647_6_gram460_run16 : Option (Grid 11) := box36647_6_gram460_run16Rows.map Grid.ofRows
private theorem box36647_6_gram460_run16_eq : (box36647_6_gram460_run8.bind (run row36647Orientation.signs 8 0x763276916391321063a83197716591a461a493a17691a391a961a46186413120321081a621a6716586a491a461a461527691)) = box36647_6_gram460_run16 := by decide +kernel

private def box36647_6_gram460_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram460_run16.bind (run row36647Orientation.signs 8 0x763276916391321063a83197716591a461a493a17691a391a961a461864131203210))).map Grid.toRows)
private def box36647_6_gram460_run24 : Option (Grid 11) := box36647_6_gram460_run24Rows.map Grid.ofRows
private theorem box36647_6_gram460_run24_eq : (box36647_6_gram460_run16.bind (run row36647Orientation.signs 8 0x763276916391321063a83197716591a461a493a17691a391a961a461864131203210)) = box36647_6_gram460_run24 := by decide +kernel

private def box36647_6_gram460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram460_run24.bind (run row36647Orientation.signs 8 0x763276916391321063a83197716591a461a4))).map Grid.toRows)
private def box36647_6_gram460_run32 : Option (Grid 11) := box36647_6_gram460_run32Rows.map Grid.ofRows
private theorem box36647_6_gram460_run32_eq : (box36647_6_gram460_run24.bind (run row36647Orientation.signs 8 0x763276916391321063a83197716591a461a4)) = box36647_6_gram460_run32 := by decide +kernel

private def box36647_6_gram460_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram460_run32.bind (run row36647Orientation.signs 1 0x7632))).map Grid.toRows)
private def box36647_6_gram460_run40 : Option (Grid 11) := box36647_6_gram460_run40Rows.map Grid.ofRows
private theorem box36647_6_gram460_run40_eq : (box36647_6_gram460_run32.bind (run row36647Orientation.signs 1 0x7632)) = box36647_6_gram460_run40 := by decide +kernel

private theorem box36647_6_gram460_run : box36647_6_gram456_right.bind (run row36647Orientation.signs 41 0x763276916391321063a83197716591a461a493a17691a391a961a46186413120321081a621a6716586a491a461a461527691a961a461312021a661a46194615221a691a47694619491547154a45174519541) = box36647_6_gram460_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x763276916391321063a83197716591a461a493a17691a391a961a46186413120321081a621a6716586a491a461a461527691a961a461312021a661a46194615221a691a47694619491547154a45174519541 box36647_6_gram460_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x763276916391321063a83197716591a461a493a17691a391a961a46186413120321081a621a6716586a491a461a461527691a961a461312021a661a46194615221a6 box36647_6_gram460_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x763276916391321063a83197716591a461a493a17691a391a961a46186413120321081a621a6716586a491a461a461527691 box36647_6_gram460_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x763276916391321063a83197716591a461a493a17691a391a961a461864131203210 box36647_6_gram460_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x763276916391321063a83197716591a461a4 box36647_6_gram460_run32_eq (box36647_6_gram460_run40_eq)))))

def box36647_6_gram460 : Tree 11 := .close 41 0x763276916391321063a83197716591a461a493a17691a391a961a46186413120321081a621a6716586a491a461a461527691a961a461312021a661a46194615221a691a47694619491547154a45174519541
private theorem box36647_6_gram460_checked : box36647_6_gram460.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram456_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram460_run (by decide +kernel)

def box36647_6_gram456 : Tree 11 := .split 3 0x42a6a2656152 4 5 (171787356780042) box36647_6_gram457 box36647_6_gram460
private theorem box36647_6_gram456_checked : box36647_6_gram456.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram452_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram456_run box36647_6_gram456_left_eq box36647_6_gram456_right_eq box36647_6_gram457_checked box36647_6_gram460_checked

def box36647_6_gram452 : Tree 11 := .split 2 0x6194a964 5 6 (44590193718657) box36647_6_gram453 box36647_6_gram456
theorem box36647_6_gram452_checked : box36647_6_gram452.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram430_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram452_run box36647_6_gram452_left_eq box36647_6_gram452_right_eq box36647_6_gram453_checked box36647_6_gram456_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

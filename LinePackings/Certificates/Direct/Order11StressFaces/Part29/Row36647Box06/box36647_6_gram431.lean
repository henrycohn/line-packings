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
private def box36647_6_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram430_left.bind (run row36647Orientation.signs 2 0xa49686a4))).map Grid.toRows)
private def box36647_6_gram431_run0 : Option (Grid 11) := box36647_6_gram431_run0Rows.map Grid.ofRows
private theorem box36647_6_gram431_run0_eq : (box36647_6_gram430_left.bind (run row36647Orientation.signs 2 0xa49686a4)) = box36647_6_gram431_run0 := by decide +kernel

private theorem box36647_6_gram431_run : box36647_6_gram430_left.bind (run row36647Orientation.signs 2 0xa49686a4) = box36647_6_gram431_run0 :=
  box36647_6_gram431_run0_eq

private def box36647_6_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram431_run0 0 0 5 6 (44590193718657) false).map Grid.toRows)
private def box36647_6_gram431_left : Option (Grid 11) := box36647_6_gram431_leftRows.map Grid.ofRows
private theorem box36647_6_gram431_left_eq : splitChild? row36647Orientation.signs box36647_6_gram431_run0 0 0 5 6 (44590193718657) false = box36647_6_gram431_left := by decide +kernel

private def box36647_6_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram431_run0 0 0 5 6 (44590193718657) true).map Grid.toRows)
private def box36647_6_gram431_right : Option (Grid 11) := box36647_6_gram431_rightRows.map Grid.ofRows
private theorem box36647_6_gram431_right_eq : splitChild? row36647Orientation.signs box36647_6_gram431_run0 0 0 5 6 (44590193718657) true = box36647_6_gram431_right := by decide +kernel

private def box36647_6_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram431_left.bind (run row36647Orientation.signs 8 0x40a165a2a26565a2a0626052a26565a261a5a265))).map Grid.toRows)
private def box36647_6_gram432_run0 : Option (Grid 11) := box36647_6_gram432_run0Rows.map Grid.ofRows
private theorem box36647_6_gram432_run0_eq : (box36647_6_gram431_left.bind (run row36647Orientation.signs 8 0x40a165a2a26565a2a0626052a26565a261a5a265)) = box36647_6_gram432_run0 := by decide +kernel

private def box36647_6_gram432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram432_run0.bind (run row36647Orientation.signs 2 0x40a165a2))).map Grid.toRows)
private def box36647_6_gram432_run8 : Option (Grid 11) := box36647_6_gram432_run8Rows.map Grid.ofRows
private theorem box36647_6_gram432_run8_eq : (box36647_6_gram432_run0.bind (run row36647Orientation.signs 2 0x40a165a2)) = box36647_6_gram432_run8 := by decide +kernel

private theorem box36647_6_gram432_run : box36647_6_gram431_left.bind (run row36647Orientation.signs 10 0x40a165a2a26565a2a0626052a26565a261a5a265) = box36647_6_gram432_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x40a165a2a26565a2a0626052a26565a261a5a265 box36647_6_gram432_run0_eq (box36647_6_gram432_run8_eq)

private def box36647_6_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram432_run8 0 0 4 5 (171787356780042) false).map Grid.toRows)
private def box36647_6_gram432_left : Option (Grid 11) := box36647_6_gram432_leftRows.map Grid.ofRows
private theorem box36647_6_gram432_left_eq : splitChild? row36647Orientation.signs box36647_6_gram432_run8 0 0 4 5 (171787356780042) false = box36647_6_gram432_left := by decide +kernel

private def box36647_6_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram432_run8 0 0 4 5 (171787356780042) true).map Grid.toRows)
private def box36647_6_gram432_right : Option (Grid 11) := box36647_6_gram432_rightRows.map Grid.ofRows
private theorem box36647_6_gram432_right_eq : splitChild? row36647Orientation.signs box36647_6_gram432_run8 0 0 4 5 (171787356780042) true = box36647_6_gram432_right := by decide +kernel

private def box36647_6_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram432_left.bind (run row36647Orientation.signs 5 0x74519041915471547451))).map Grid.toRows)
private def box36647_6_gram433_run0 : Option (Grid 11) := box36647_6_gram433_run0Rows.map Grid.ofRows
private theorem box36647_6_gram433_run0_eq : (box36647_6_gram432_left.bind (run row36647Orientation.signs 5 0x74519041915471547451)) = box36647_6_gram433_run0 := by decide +kernel

private theorem box36647_6_gram433_run : box36647_6_gram432_left.bind (run row36647Orientation.signs 5 0x74519041915471547451) = box36647_6_gram433_run0 :=
  box36647_6_gram433_run0_eq

private def box36647_6_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram433_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram433_left : Option (Grid 11) := box36647_6_gram433_leftRows.map Grid.ofRows
private theorem box36647_6_gram433_left_eq : splitChild? row36647Orientation.signs box36647_6_gram433_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram433_left := by decide +kernel

private def box36647_6_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram433_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram433_right : Option (Grid 11) := box36647_6_gram433_rightRows.map Grid.ofRows
private theorem box36647_6_gram433_right_eq : splitChild? row36647Orientation.signs box36647_6_gram433_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram433_right := by decide +kernel

private def box36647_6_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram433_left.bind (run row36647Orientation.signs 8 0x8732321082a9319792a687657165617474927691a961425185419320312081a992a671652165618490a17691a961327081a921a992a6716591a461a46184a964704240a181a942a6a496a46591a47694a96498648654))).map Grid.toRows)
private def box36647_6_gram434_run0 : Option (Grid 11) := box36647_6_gram434_run0Rows.map Grid.ofRows
private theorem box36647_6_gram434_run0_eq : (box36647_6_gram433_left.bind (run row36647Orientation.signs 8 0x8732321082a9319792a687657165617474927691a961425185419320312081a992a671652165618490a17691a961327081a921a992a6716591a461a46184a964704240a181a942a6a496a46591a47694a96498648654)) = box36647_6_gram434_run0 := by decide +kernel

private def box36647_6_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram434_run0.bind (run row36647Orientation.signs 8 0x8732321082a9319792a687657165617474927691a961425185419320312081a992a671652165618490a17691a961327081a921a992a6716591a461a46184a964704240a181a9))).map Grid.toRows)
private def box36647_6_gram434_run8 : Option (Grid 11) := box36647_6_gram434_run8Rows.map Grid.ofRows
private theorem box36647_6_gram434_run8_eq : (box36647_6_gram434_run0.bind (run row36647Orientation.signs 8 0x8732321082a9319792a687657165617474927691a961425185419320312081a992a671652165618490a17691a961327081a921a992a6716591a461a46184a964704240a181a9)) = box36647_6_gram434_run8 := by decide +kernel

private def box36647_6_gram434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram434_run8.bind (run row36647Orientation.signs 8 0x8732321082a9319792a687657165617474927691a961425185419320312081a992a671652165618490a17691a961327081a921a992a6))).map Grid.toRows)
private def box36647_6_gram434_run16 : Option (Grid 11) := box36647_6_gram434_run16Rows.map Grid.ofRows
private theorem box36647_6_gram434_run16_eq : (box36647_6_gram434_run8.bind (run row36647Orientation.signs 8 0x8732321082a9319792a687657165617474927691a961425185419320312081a992a671652165618490a17691a961327081a921a992a6)) = box36647_6_gram434_run16 := by decide +kernel

private def box36647_6_gram434_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram434_run16.bind (run row36647Orientation.signs 8 0x8732321082a9319792a687657165617474927691a961425185419320312081a992a671652165))).map Grid.toRows)
private def box36647_6_gram434_run24 : Option (Grid 11) := box36647_6_gram434_run24Rows.map Grid.ofRows
private theorem box36647_6_gram434_run24_eq : (box36647_6_gram434_run16.bind (run row36647Orientation.signs 8 0x8732321082a9319792a687657165617474927691a961425185419320312081a992a671652165)) = box36647_6_gram434_run24 := by decide +kernel

private def box36647_6_gram434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram434_run24.bind (run row36647Orientation.signs 8 0x8732321082a9319792a687657165617474927691a961))).map Grid.toRows)
private def box36647_6_gram434_run32 : Option (Grid 11) := box36647_6_gram434_run32Rows.map Grid.ofRows
private theorem box36647_6_gram434_run32_eq : (box36647_6_gram434_run24.bind (run row36647Orientation.signs 8 0x8732321082a9319792a687657165617474927691a961)) = box36647_6_gram434_run32 := by decide +kernel

private def box36647_6_gram434_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram434_run32.bind (run row36647Orientation.signs 3 0x8732321082a9))).map Grid.toRows)
private def box36647_6_gram434_run40 : Option (Grid 11) := box36647_6_gram434_run40Rows.map Grid.ofRows
private theorem box36647_6_gram434_run40_eq : (box36647_6_gram434_run32.bind (run row36647Orientation.signs 3 0x8732321082a9)) = box36647_6_gram434_run40 := by decide +kernel

private theorem box36647_6_gram434_run : box36647_6_gram433_left.bind (run row36647Orientation.signs 43 0x8732321082a9319792a687657165617474927691a961425185419320312081a992a671652165618490a17691a961327081a921a992a6716591a461a46184a964704240a181a942a6a496a46591a47694a96498648654) = box36647_6_gram434_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x8732321082a9319792a687657165617474927691a961425185419320312081a992a671652165618490a17691a961327081a921a992a6716591a461a46184a964704240a181a942a6a496a46591a47694a96498648654 box36647_6_gram434_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x8732321082a9319792a687657165617474927691a961425185419320312081a992a671652165618490a17691a961327081a921a992a6716591a461a46184a964704240a181a9 box36647_6_gram434_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x8732321082a9319792a687657165617474927691a961425185419320312081a992a671652165618490a17691a961327081a921a992a6 box36647_6_gram434_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x8732321082a9319792a687657165617474927691a961425185419320312081a992a671652165 box36647_6_gram434_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x8732321082a9319792a687657165617474927691a961 box36647_6_gram434_run32_eq (box36647_6_gram434_run40_eq)))))

def box36647_6_gram434 : Tree 11 := .close 43 0x8732321082a9319792a687657165617474927691a961425185419320312081a992a671652165618490a17691a961327081a921a992a6716591a461a46184a964704240a181a942a6a496a46591a47694a96498648654
private theorem box36647_6_gram434_checked : box36647_6_gram434.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram433_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram434_run (by decide +kernel)

private def box36647_6_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram433_right.bind (run row36647Orientation.signs 8 0x516461546451618481a991a4a9649864))).map Grid.toRows)
private def box36647_6_gram435_run0 : Option (Grid 11) := box36647_6_gram435_run0Rows.map Grid.ofRows
private theorem box36647_6_gram435_run0_eq : (box36647_6_gram433_right.bind (run row36647Orientation.signs 8 0x516461546451618481a991a4a9649864)) = box36647_6_gram435_run0 := by decide +kernel

private theorem box36647_6_gram435_run : box36647_6_gram433_right.bind (run row36647Orientation.signs 8 0x516461546451618481a991a4a9649864) = box36647_6_gram435_run0 :=
  box36647_6_gram435_run0_eq

def box36647_6_gram435 : Tree 11 := .close 8 0x516461546451618481a991a4a9649864
private theorem box36647_6_gram435_checked : box36647_6_gram435.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram433_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram435_run (by decide +kernel)

def box36647_6_gram433 : Tree 11 := .split 5 0x74519041915471547451 4 6 (-171787356780043) box36647_6_gram434 box36647_6_gram435
private theorem box36647_6_gram433_checked : box36647_6_gram433.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram432_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram433_run box36647_6_gram433_left_eq box36647_6_gram433_right_eq box36647_6_gram434_checked box36647_6_gram435_checked

private def box36647_6_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram432_right.bind (run row36647Orientation.signs 8 0x319693769176768563858675716563728732769185413120321081a921a9539795a692a682a6716586a491a4618498643192937276919271a96193203120321064a981a921a992a691a490a461847154a9617451314081a991a46184715440a1a961745181a991a46194a964986486549154a0626052a451954190415041))).map Grid.toRows)
private def box36647_6_gram436_run0 : Option (Grid 11) := box36647_6_gram436_run0Rows.map Grid.ofRows
private theorem box36647_6_gram436_run0_eq : (box36647_6_gram432_right.bind (run row36647Orientation.signs 8 0x319693769176768563858675716563728732769185413120321081a921a9539795a692a682a6716586a491a4618498643192937276919271a96193203120321064a981a921a992a691a490a461847154a9617451314081a991a46184715440a1a961745181a991a46194a964986486549154a0626052a451954190415041)) = box36647_6_gram436_run0 := by decide +kernel

private def box36647_6_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram436_run0.bind (run row36647Orientation.signs 8 0x319693769176768563858675716563728732769185413120321081a921a9539795a692a682a6716586a491a4618498643192937276919271a96193203120321064a981a921a992a691a490a461847154a9617451314081a991a46184715440a1a961745181a991a46194a9649864))).map Grid.toRows)
private def box36647_6_gram436_run8 : Option (Grid 11) := box36647_6_gram436_run8Rows.map Grid.ofRows
private theorem box36647_6_gram436_run8_eq : (box36647_6_gram436_run0.bind (run row36647Orientation.signs 8 0x319693769176768563858675716563728732769185413120321081a921a9539795a692a682a6716586a491a4618498643192937276919271a96193203120321064a981a921a992a691a490a461847154a9617451314081a991a46184715440a1a961745181a991a46194a9649864)) = box36647_6_gram436_run8 := by decide +kernel

private def box36647_6_gram436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram436_run8.bind (run row36647Orientation.signs 8 0x319693769176768563858675716563728732769185413120321081a921a9539795a692a682a6716586a491a4618498643192937276919271a96193203120321064a981a921a992a691a490a461847154a9617451314081a991a461847154))).map Grid.toRows)
private def box36647_6_gram436_run16 : Option (Grid 11) := box36647_6_gram436_run16Rows.map Grid.ofRows
private theorem box36647_6_gram436_run16_eq : (box36647_6_gram436_run8.bind (run row36647Orientation.signs 8 0x319693769176768563858675716563728732769185413120321081a921a9539795a692a682a6716586a491a4618498643192937276919271a96193203120321064a981a921a992a691a490a461847154a9617451314081a991a461847154)) = box36647_6_gram436_run16 := by decide +kernel

private def box36647_6_gram436_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram436_run16.bind (run row36647Orientation.signs 8 0x319693769176768563858675716563728732769185413120321081a921a9539795a692a682a6716586a491a4618498643192937276919271a96193203120321064a981a921a992a691a490a46184))).map Grid.toRows)
private def box36647_6_gram436_run24 : Option (Grid 11) := box36647_6_gram436_run24Rows.map Grid.ofRows
private theorem box36647_6_gram436_run24_eq : (box36647_6_gram436_run16.bind (run row36647Orientation.signs 8 0x319693769176768563858675716563728732769185413120321081a921a9539795a692a682a6716586a491a4618498643192937276919271a96193203120321064a981a921a992a691a490a46184)) = box36647_6_gram436_run24 := by decide +kernel

private def box36647_6_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram436_run24.bind (run row36647Orientation.signs 8 0x319693769176768563858675716563728732769185413120321081a921a9539795a692a682a6716586a491a4618498643192937276919271a96193203120))).map Grid.toRows)
private def box36647_6_gram436_run32 : Option (Grid 11) := box36647_6_gram436_run32Rows.map Grid.ofRows
private theorem box36647_6_gram436_run32_eq : (box36647_6_gram436_run24.bind (run row36647Orientation.signs 8 0x319693769176768563858675716563728732769185413120321081a921a9539795a692a682a6716586a491a4618498643192937276919271a96193203120)) = box36647_6_gram436_run32 := by decide +kernel

private def box36647_6_gram436_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram436_run32.bind (run row36647Orientation.signs 8 0x319693769176768563858675716563728732769185413120321081a921a9539795a692a682a6716586a491a46184))).map Grid.toRows)
private def box36647_6_gram436_run40 : Option (Grid 11) := box36647_6_gram436_run40Rows.map Grid.ofRows
private theorem box36647_6_gram436_run40_eq : (box36647_6_gram436_run32.bind (run row36647Orientation.signs 8 0x319693769176768563858675716563728732769185413120321081a921a9539795a692a682a6716586a491a46184)) = box36647_6_gram436_run40 := by decide +kernel

private def box36647_6_gram436_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram436_run40.bind (run row36647Orientation.signs 8 0x319693769176768563858675716563728732769185413120321081a921a9))).map Grid.toRows)
private def box36647_6_gram436_run48 : Option (Grid 11) := box36647_6_gram436_run48Rows.map Grid.ofRows
private theorem box36647_6_gram436_run48_eq : (box36647_6_gram436_run40.bind (run row36647Orientation.signs 8 0x319693769176768563858675716563728732769185413120321081a921a9)) = box36647_6_gram436_run48 := by decide +kernel

private def box36647_6_gram436_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram436_run48.bind (run row36647Orientation.signs 7 0x3196937691767685638586757165))).map Grid.toRows)
private def box36647_6_gram436_run56 : Option (Grid 11) := box36647_6_gram436_run56Rows.map Grid.ofRows
private theorem box36647_6_gram436_run56_eq : (box36647_6_gram436_run48.bind (run row36647Orientation.signs 7 0x3196937691767685638586757165)) = box36647_6_gram436_run56 := by decide +kernel

private theorem box36647_6_gram436_run : box36647_6_gram432_right.bind (run row36647Orientation.signs 63 0x319693769176768563858675716563728732769185413120321081a921a9539795a692a682a6716586a491a4618498643192937276919271a96193203120321064a981a921a992a691a490a461847154a9617451314081a991a46184715440a1a961745181a991a46194a964986486549154a0626052a451954190415041) = box36647_6_gram436_run56 :=
  run_from_eq row36647Orientation.signs 8 55 0x319693769176768563858675716563728732769185413120321081a921a9539795a692a682a6716586a491a4618498643192937276919271a96193203120321064a981a921a992a691a490a461847154a9617451314081a991a46184715440a1a961745181a991a46194a964986486549154a0626052a451954190415041 box36647_6_gram436_run0_eq (run_from_eq row36647Orientation.signs 8 47 0x319693769176768563858675716563728732769185413120321081a921a9539795a692a682a6716586a491a4618498643192937276919271a96193203120321064a981a921a992a691a490a461847154a9617451314081a991a46184715440a1a961745181a991a46194a9649864 box36647_6_gram436_run8_eq (run_from_eq row36647Orientation.signs 8 39 0x319693769176768563858675716563728732769185413120321081a921a9539795a692a682a6716586a491a4618498643192937276919271a96193203120321064a981a921a992a691a490a461847154a9617451314081a991a461847154 box36647_6_gram436_run16_eq (run_from_eq row36647Orientation.signs 8 31 0x319693769176768563858675716563728732769185413120321081a921a9539795a692a682a6716586a491a4618498643192937276919271a96193203120321064a981a921a992a691a490a46184 box36647_6_gram436_run24_eq (run_from_eq row36647Orientation.signs 8 23 0x319693769176768563858675716563728732769185413120321081a921a9539795a692a682a6716586a491a4618498643192937276919271a96193203120 box36647_6_gram436_run32_eq (run_from_eq row36647Orientation.signs 8 15 0x319693769176768563858675716563728732769185413120321081a921a9539795a692a682a6716586a491a46184 box36647_6_gram436_run40_eq (run_from_eq row36647Orientation.signs 8 7 0x319693769176768563858675716563728732769185413120321081a921a9 box36647_6_gram436_run48_eq (box36647_6_gram436_run56_eq)))))))

def box36647_6_gram436 : Tree 11 := .close 63 0x319693769176768563858675716563728732769185413120321081a921a9539795a692a682a6716586a491a4618498643192937276919271a96193203120321064a981a921a992a691a490a461847154a9617451314081a991a46184715440a1a961745181a991a46194a964986486549154a0626052a451954190415041
private theorem box36647_6_gram436_checked : box36647_6_gram436.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram432_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram436_run (by decide +kernel)

def box36647_6_gram432 : Tree 11 := .split 10 0x40a165a2a26565a2a0626052a26565a261a5a265 4 5 (171787356780042) box36647_6_gram433 box36647_6_gram436
private theorem box36647_6_gram432_checked : box36647_6_gram432.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram431_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram432_run box36647_6_gram432_left_eq box36647_6_gram432_right_eq box36647_6_gram433_checked box36647_6_gram436_checked

private def box36647_6_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram431_right.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_6_gram437_run0 : Option (Grid 11) := box36647_6_gram437_run0Rows.map Grid.ofRows
private theorem box36647_6_gram437_run0_eq : (box36647_6_gram431_right.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_6_gram437_run0 := by decide +kernel

private theorem box36647_6_gram437_run : box36647_6_gram431_right.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_6_gram437_run0 :=
  box36647_6_gram437_run0_eq

private def box36647_6_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram437_run0 0 0 4 5 (171787356780042) false).map Grid.toRows)
private def box36647_6_gram437_left : Option (Grid 11) := box36647_6_gram437_leftRows.map Grid.ofRows
private theorem box36647_6_gram437_left_eq : splitChild? row36647Orientation.signs box36647_6_gram437_run0 0 0 4 5 (171787356780042) false = box36647_6_gram437_left := by decide +kernel

private def box36647_6_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram437_run0 0 0 4 5 (171787356780042) true).map Grid.toRows)
private def box36647_6_gram437_right : Option (Grid 11) := box36647_6_gram437_rightRows.map Grid.ofRows
private theorem box36647_6_gram437_right_eq : splitChild? row36647Orientation.signs box36647_6_gram437_run0 0 0 4 5 (171787356780042) true = box36647_6_gram437_right := by decide +kernel

private def box36647_6_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram437_left.bind (run row36647Orientation.signs 3 0x915471547451))).map Grid.toRows)
private def box36647_6_gram438_run0 : Option (Grid 11) := box36647_6_gram438_run0Rows.map Grid.ofRows
private theorem box36647_6_gram438_run0_eq : (box36647_6_gram437_left.bind (run row36647Orientation.signs 3 0x915471547451)) = box36647_6_gram438_run0 := by decide +kernel

private theorem box36647_6_gram438_run : box36647_6_gram437_left.bind (run row36647Orientation.signs 3 0x915471547451) = box36647_6_gram438_run0 :=
  box36647_6_gram438_run0_eq

private def box36647_6_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram438_run0 0 0 5 6 (70029626330934) false).map Grid.toRows)
private def box36647_6_gram438_left : Option (Grid 11) := box36647_6_gram438_leftRows.map Grid.ofRows
private theorem box36647_6_gram438_left_eq : splitChild? row36647Orientation.signs box36647_6_gram438_run0 0 0 5 6 (70029626330934) false = box36647_6_gram438_left := by decide +kernel

private def box36647_6_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram438_run0 0 0 5 6 (70029626330934) true).map Grid.toRows)
private def box36647_6_gram438_right : Option (Grid 11) := box36647_6_gram438_rightRows.map Grid.ofRows
private theorem box36647_6_gram438_right_eq : splitChild? row36647Orientation.signs box36647_6_gram438_run0 0 0 5 6 (70029626330934) true = box36647_6_gram438_right := by decide +kernel

private def box36647_6_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram438_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_6_gram439_run0 : Option (Grid 11) := box36647_6_gram439_run0Rows.map Grid.ofRows
private theorem box36647_6_gram439_run0_eq : (box36647_6_gram438_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_6_gram439_run0 := by decide +kernel

private theorem box36647_6_gram439_run : box36647_6_gram438_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_6_gram439_run0 :=
  box36647_6_gram439_run0_eq

private def box36647_6_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram439_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram439_left : Option (Grid 11) := box36647_6_gram439_leftRows.map Grid.ofRows
private theorem box36647_6_gram439_left_eq : splitChild? row36647Orientation.signs box36647_6_gram439_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram439_left := by decide +kernel

private def box36647_6_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram439_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram439_right : Option (Grid 11) := box36647_6_gram439_rightRows.map Grid.ofRows
private theorem box36647_6_gram439_right_eq : splitChild? row36647Orientation.signs box36647_6_gram439_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram439_right := by decide +kernel

private def box36647_6_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram439_left.bind (run row36647Orientation.signs 8 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451a475716591a476917451a475716591a47691745142a6a47571657691745191a4715474927496a475a7657691745192a67165a7917691a9614251312021656184615281a921a691a46184a964904181a982a642a6a49691a47694a96498648654))).map Grid.toRows)
private def box36647_6_gram440_run0 : Option (Grid 11) := box36647_6_gram440_run0Rows.map Grid.ofRows
private theorem box36647_6_gram440_run0_eq : (box36647_6_gram439_left.bind (run row36647Orientation.signs 8 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451a475716591a476917451a475716591a47691745142a6a47571657691745191a4715474927496a475a7657691745192a67165a7917691a9614251312021656184615281a921a691a46184a964904181a982a642a6a49691a47694a96498648654)) = box36647_6_gram440_run0 := by decide +kernel

private def box36647_6_gram440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram440_run0.bind (run row36647Orientation.signs 8 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451a475716591a476917451a475716591a47691745142a6a47571657691745191a4715474927496a475a7657691745192a67165a7917691a9614251312021656184615281a921a691a46184a964904181a9))).map Grid.toRows)
private def box36647_6_gram440_run8 : Option (Grid 11) := box36647_6_gram440_run8Rows.map Grid.ofRows
private theorem box36647_6_gram440_run8_eq : (box36647_6_gram440_run0.bind (run row36647Orientation.signs 8 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451a475716591a476917451a475716591a47691745142a6a47571657691745191a4715474927496a475a7657691745192a67165a7917691a9614251312021656184615281a921a691a46184a964904181a9)) = box36647_6_gram440_run8 := by decide +kernel

private def box36647_6_gram440_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram440_run8.bind (run row36647Orientation.signs 8 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451a475716591a476917451a475716591a47691745142a6a47571657691745191a4715474927496a475a7657691745192a67165a7917691a9614251312021656184))).map Grid.toRows)
private def box36647_6_gram440_run16 : Option (Grid 11) := box36647_6_gram440_run16Rows.map Grid.ofRows
private theorem box36647_6_gram440_run16_eq : (box36647_6_gram440_run8.bind (run row36647Orientation.signs 8 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451a475716591a476917451a475716591a47691745142a6a47571657691745191a4715474927496a475a7657691745192a67165a7917691a9614251312021656184)) = box36647_6_gram440_run16 := by decide +kernel

private def box36647_6_gram440_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram440_run16.bind (run row36647Orientation.signs 8 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451a475716591a476917451a475716591a47691745142a6a47571657691745191a4715474927496a475a7657691745192a6))).map Grid.toRows)
private def box36647_6_gram440_run24 : Option (Grid 11) := box36647_6_gram440_run24Rows.map Grid.ofRows
private theorem box36647_6_gram440_run24_eq : (box36647_6_gram440_run16.bind (run row36647Orientation.signs 8 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451a475716591a476917451a475716591a47691745142a6a47571657691745191a4715474927496a475a7657691745192a6)) = box36647_6_gram440_run24 := by decide +kernel

private def box36647_6_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram440_run24.bind (run row36647Orientation.signs 8 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451a475716591a476917451a475716591a47691745142a6a47571657691745191a4))).map Grid.toRows)
private def box36647_6_gram440_run32 : Option (Grid 11) := box36647_6_gram440_run32Rows.map Grid.ofRows
private theorem box36647_6_gram440_run32_eq : (box36647_6_gram440_run24.bind (run row36647Orientation.signs 8 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451a475716591a476917451a475716591a47691745142a6a47571657691745191a4)) = box36647_6_gram440_run32 := by decide +kernel

private def box36647_6_gram440_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram440_run32.bind (run row36647Orientation.signs 8 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451a475716591a476917451a475716591a4))).map Grid.toRows)
private def box36647_6_gram440_run40 : Option (Grid 11) := box36647_6_gram440_run40Rows.map Grid.ofRows
private theorem box36647_6_gram440_run40_eq : (box36647_6_gram440_run32.bind (run row36647Orientation.signs 8 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451a475716591a476917451a475716591a4)) = box36647_6_gram440_run40 := by decide +kernel

private def box36647_6_gram440_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram440_run40.bind (run row36647Orientation.signs 8 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451))).map Grid.toRows)
private def box36647_6_gram440_run48 : Option (Grid 11) := box36647_6_gram440_run48Rows.map Grid.ofRows
private theorem box36647_6_gram440_run48_eq : (box36647_6_gram440_run40.bind (run row36647Orientation.signs 8 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451)) = box36647_6_gram440_run48 := by decide +kernel

private def box36647_6_gram440_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram440_run48.bind (run row36647Orientation.signs 8 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a476917451))).map Grid.toRows)
private def box36647_6_gram440_run56 : Option (Grid 11) := box36647_6_gram440_run56Rows.map Grid.ofRows
private theorem box36647_6_gram440_run56_eq : (box36647_6_gram440_run48.bind (run row36647Orientation.signs 8 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a476917451)) = box36647_6_gram440_run56 := by decide +kernel

private def box36647_6_gram440_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram440_run56.bind (run row36647Orientation.signs 8 0x81a9538795a6749672a5a7658765716591a4))).map Grid.toRows)
private def box36647_6_gram440_run64 : Option (Grid 11) := box36647_6_gram440_run64Rows.map Grid.ofRows
private theorem box36647_6_gram440_run64_eq : (box36647_6_gram440_run56.bind (run row36647Orientation.signs 8 0x81a9538795a6749672a5a7658765716591a4)) = box36647_6_gram440_run64 := by decide +kernel

private def box36647_6_gram440_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram440_run64.bind (run row36647Orientation.signs 1 0x81a9))).map Grid.toRows)
private def box36647_6_gram440_run72 : Option (Grid 11) := box36647_6_gram440_run72Rows.map Grid.ofRows
private theorem box36647_6_gram440_run72_eq : (box36647_6_gram440_run64.bind (run row36647Orientation.signs 1 0x81a9)) = box36647_6_gram440_run72 := by decide +kernel

private theorem box36647_6_gram440_run : box36647_6_gram439_left.bind (run row36647Orientation.signs 73 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451a475716591a476917451a475716591a47691745142a6a47571657691745191a4715474927496a475a7657691745192a67165a7917691a9614251312021656184615281a921a691a46184a964904181a982a642a6a49691a47694a96498648654) = box36647_6_gram440_run72 :=
  run_from_eq row36647Orientation.signs 8 65 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451a475716591a476917451a475716591a47691745142a6a47571657691745191a4715474927496a475a7657691745192a67165a7917691a9614251312021656184615281a921a691a46184a964904181a982a642a6a49691a47694a96498648654 box36647_6_gram440_run0_eq (run_from_eq row36647Orientation.signs 8 57 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451a475716591a476917451a475716591a47691745142a6a47571657691745191a4715474927496a475a7657691745192a67165a7917691a9614251312021656184615281a921a691a46184a964904181a9 box36647_6_gram440_run8_eq (run_from_eq row36647Orientation.signs 8 49 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451a475716591a476917451a475716591a47691745142a6a47571657691745191a4715474927496a475a7657691745192a67165a7917691a9614251312021656184 box36647_6_gram440_run16_eq (run_from_eq row36647Orientation.signs 8 41 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451a475716591a476917451a475716591a47691745142a6a47571657691745191a4715474927496a475a7657691745192a6 box36647_6_gram440_run24_eq (run_from_eq row36647Orientation.signs 8 33 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451a475716591a476917451a475716591a47691745142a6a47571657691745191a4 box36647_6_gram440_run32_eq (run_from_eq row36647Orientation.signs 8 25 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451a475716591a476917451a475716591a4 box36647_6_gram440_run40_eq (run_from_eq row36647Orientation.signs 8 17 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451 box36647_6_gram440_run48_eq (run_from_eq row36647Orientation.signs 8 9 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a476917451 box36647_6_gram440_run56_eq (run_from_eq row36647Orientation.signs 8 1 0x81a9538795a6749672a5a7658765716591a4 box36647_6_gram440_run64_eq (box36647_6_gram440_run72_eq)))))))))

private def box36647_6_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram440_run72 0 0 4 5 (159067640473903) false).map Grid.toRows)
private def box36647_6_gram440_left : Option (Grid 11) := box36647_6_gram440_leftRows.map Grid.ofRows
private theorem box36647_6_gram440_left_eq : splitChild? row36647Orientation.signs box36647_6_gram440_run72 0 0 4 5 (159067640473903) false = box36647_6_gram440_left := by decide +kernel

private def box36647_6_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram440_run72 0 0 4 5 (159067640473903) true).map Grid.toRows)
private def box36647_6_gram440_right : Option (Grid 11) := box36647_6_gram440_rightRows.map Grid.ofRows
private theorem box36647_6_gram440_right_eq : splitChild? row36647Orientation.signs box36647_6_gram440_run72 0 0 4 5 (159067640473903) true = box36647_6_gram440_right := by decide +kernel

private def box36647_6_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram440_left.bind (run row36647Orientation.signs 8 0x8073807287427042873242804270824072403240431040a8708380737492a0428042704240a180a992a642a6a475a7658765a084807374928742a04270427691a9614051504192a682a642a6a47586548254915471547492a0626052504295a1745142514051))).map Grid.toRows)
private def box36647_6_gram441_run0 : Option (Grid 11) := box36647_6_gram441_run0Rows.map Grid.ofRows
private theorem box36647_6_gram441_run0_eq : (box36647_6_gram440_left.bind (run row36647Orientation.signs 8 0x8073807287427042873242804270824072403240431040a8708380737492a0428042704240a180a992a642a6a475a7658765a084807374928742a04270427691a9614051504192a682a642a6a47586548254915471547492a0626052504295a1745142514051)) = box36647_6_gram441_run0 := by decide +kernel

private def box36647_6_gram441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram441_run0.bind (run row36647Orientation.signs 8 0x8073807287427042873242804270824072403240431040a8708380737492a0428042704240a180a992a642a6a475a7658765a084807374928742a04270427691a9614051504192a682a642a6a4758654825491547154))).map Grid.toRows)
private def box36647_6_gram441_run8 : Option (Grid 11) := box36647_6_gram441_run8Rows.map Grid.ofRows
private theorem box36647_6_gram441_run8_eq : (box36647_6_gram441_run0.bind (run row36647Orientation.signs 8 0x8073807287427042873242804270824072403240431040a8708380737492a0428042704240a180a992a642a6a475a7658765a084807374928742a04270427691a9614051504192a682a642a6a4758654825491547154)) = box36647_6_gram441_run8 := by decide +kernel

private def box36647_6_gram441_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram441_run8.bind (run row36647Orientation.signs 8 0x8073807287427042873242804270824072403240431040a8708380737492a0428042704240a180a992a642a6a475a7658765a084807374928742a04270427691a96140515041))).map Grid.toRows)
private def box36647_6_gram441_run16 : Option (Grid 11) := box36647_6_gram441_run16Rows.map Grid.ofRows
private theorem box36647_6_gram441_run16_eq : (box36647_6_gram441_run8.bind (run row36647Orientation.signs 8 0x8073807287427042873242804270824072403240431040a8708380737492a0428042704240a180a992a642a6a475a7658765a084807374928742a04270427691a96140515041)) = box36647_6_gram441_run16 := by decide +kernel

private def box36647_6_gram441_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram441_run16.bind (run row36647Orientation.signs 8 0x8073807287427042873242804270824072403240431040a8708380737492a0428042704240a180a992a642a6a475a7658765a0848073))).map Grid.toRows)
private def box36647_6_gram441_run24 : Option (Grid 11) := box36647_6_gram441_run24Rows.map Grid.ofRows
private theorem box36647_6_gram441_run24_eq : (box36647_6_gram441_run16.bind (run row36647Orientation.signs 8 0x8073807287427042873242804270824072403240431040a8708380737492a0428042704240a180a992a642a6a475a7658765a0848073)) = box36647_6_gram441_run24 := by decide +kernel

private def box36647_6_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram441_run24.bind (run row36647Orientation.signs 8 0x8073807287427042873242804270824072403240431040a8708380737492a0428042704240a1))).map Grid.toRows)
private def box36647_6_gram441_run32 : Option (Grid 11) := box36647_6_gram441_run32Rows.map Grid.ofRows
private theorem box36647_6_gram441_run32_eq : (box36647_6_gram441_run24.bind (run row36647Orientation.signs 8 0x8073807287427042873242804270824072403240431040a8708380737492a0428042704240a1)) = box36647_6_gram441_run32 := by decide +kernel

private def box36647_6_gram441_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram441_run32.bind (run row36647Orientation.signs 8 0x80738072874270428732428042708240724032404310))).map Grid.toRows)
private def box36647_6_gram441_run40 : Option (Grid 11) := box36647_6_gram441_run40Rows.map Grid.ofRows
private theorem box36647_6_gram441_run40_eq : (box36647_6_gram441_run32.bind (run row36647Orientation.signs 8 0x80738072874270428732428042708240724032404310)) = box36647_6_gram441_run40 := by decide +kernel

private def box36647_6_gram441_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram441_run40.bind (run row36647Orientation.signs 3 0x807380728742))).map Grid.toRows)
private def box36647_6_gram441_run48 : Option (Grid 11) := box36647_6_gram441_run48Rows.map Grid.ofRows
private theorem box36647_6_gram441_run48_eq : (box36647_6_gram441_run40.bind (run row36647Orientation.signs 3 0x807380728742)) = box36647_6_gram441_run48 := by decide +kernel

private theorem box36647_6_gram441_run : box36647_6_gram440_left.bind (run row36647Orientation.signs 51 0x8073807287427042873242804270824072403240431040a8708380737492a0428042704240a180a992a642a6a475a7658765a084807374928742a04270427691a9614051504192a682a642a6a47586548254915471547492a0626052504295a1745142514051) = box36647_6_gram441_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x8073807287427042873242804270824072403240431040a8708380737492a0428042704240a180a992a642a6a475a7658765a084807374928742a04270427691a9614051504192a682a642a6a47586548254915471547492a0626052504295a1745142514051 box36647_6_gram441_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x8073807287427042873242804270824072403240431040a8708380737492a0428042704240a180a992a642a6a475a7658765a084807374928742a04270427691a9614051504192a682a642a6a4758654825491547154 box36647_6_gram441_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x8073807287427042873242804270824072403240431040a8708380737492a0428042704240a180a992a642a6a475a7658765a084807374928742a04270427691a96140515041 box36647_6_gram441_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x8073807287427042873242804270824072403240431040a8708380737492a0428042704240a180a992a642a6a475a7658765a0848073 box36647_6_gram441_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x8073807287427042873242804270824072403240431040a8708380737492a0428042704240a1 box36647_6_gram441_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x80738072874270428732428042708240724032404310 box36647_6_gram441_run40_eq (box36647_6_gram441_run48_eq))))))

def box36647_6_gram441 : Tree 11 := .close 51 0x8073807287427042873242804270824072403240431040a8708380737492a0428042704240a180a992a642a6a475a7658765a084807374928742a04270427691a9614051504192a682a642a6a47586548254915471547492a0626052504295a1745142514051
private theorem box36647_6_gram441_checked : box36647_6_gram441.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram440_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram441_run (by decide +kernel)

private def box36647_6_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram440_right.bind (run row36647Orientation.signs 8 0x829392839873827392439382438293728732321092a631768765716598a463727691a961327063a882a672a5a385a475a76591a48654825471547691a451745185417021))).map Grid.toRows)
private def box36647_6_gram442_run0 : Option (Grid 11) := box36647_6_gram442_run0Rows.map Grid.ofRows
private theorem box36647_6_gram442_run0_eq : (box36647_6_gram440_right.bind (run row36647Orientation.signs 8 0x829392839873827392439382438293728732321092a631768765716598a463727691a961327063a882a672a5a385a475a76591a48654825471547691a451745185417021)) = box36647_6_gram442_run0 := by decide +kernel

private def box36647_6_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram442_run0.bind (run row36647Orientation.signs 8 0x829392839873827392439382438293728732321092a631768765716598a463727691a961327063a882a672a5a385a475a76591a4))).map Grid.toRows)
private def box36647_6_gram442_run8 : Option (Grid 11) := box36647_6_gram442_run8Rows.map Grid.ofRows
private theorem box36647_6_gram442_run8_eq : (box36647_6_gram442_run0.bind (run row36647Orientation.signs 8 0x829392839873827392439382438293728732321092a631768765716598a463727691a961327063a882a672a5a385a475a76591a4)) = box36647_6_gram442_run8 := by decide +kernel

private def box36647_6_gram442_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram442_run8.bind (run row36647Orientation.signs 8 0x829392839873827392439382438293728732321092a631768765716598a463727691a961))).map Grid.toRows)
private def box36647_6_gram442_run16 : Option (Grid 11) := box36647_6_gram442_run16Rows.map Grid.ofRows
private theorem box36647_6_gram442_run16_eq : (box36647_6_gram442_run8.bind (run row36647Orientation.signs 8 0x829392839873827392439382438293728732321092a631768765716598a463727691a961)) = box36647_6_gram442_run16 := by decide +kernel

private def box36647_6_gram442_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram442_run16.bind (run row36647Orientation.signs 8 0x8293928398738273924393824382937287323210))).map Grid.toRows)
private def box36647_6_gram442_run24 : Option (Grid 11) := box36647_6_gram442_run24Rows.map Grid.ofRows
private theorem box36647_6_gram442_run24_eq : (box36647_6_gram442_run16.bind (run row36647Orientation.signs 8 0x8293928398738273924393824382937287323210)) = box36647_6_gram442_run24 := by decide +kernel

private def box36647_6_gram442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram442_run24.bind (run row36647Orientation.signs 2 0x82939283))).map Grid.toRows)
private def box36647_6_gram442_run32 : Option (Grid 11) := box36647_6_gram442_run32Rows.map Grid.ofRows
private theorem box36647_6_gram442_run32_eq : (box36647_6_gram442_run24.bind (run row36647Orientation.signs 2 0x82939283)) = box36647_6_gram442_run32 := by decide +kernel

private theorem box36647_6_gram442_run : box36647_6_gram440_right.bind (run row36647Orientation.signs 34 0x829392839873827392439382438293728732321092a631768765716598a463727691a961327063a882a672a5a385a475a76591a48654825471547691a451745185417021) = box36647_6_gram442_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x829392839873827392439382438293728732321092a631768765716598a463727691a961327063a882a672a5a385a475a76591a48654825471547691a451745185417021 box36647_6_gram442_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x829392839873827392439382438293728732321092a631768765716598a463727691a961327063a882a672a5a385a475a76591a4 box36647_6_gram442_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x829392839873827392439382438293728732321092a631768765716598a463727691a961 box36647_6_gram442_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x8293928398738273924393824382937287323210 box36647_6_gram442_run24_eq (box36647_6_gram442_run32_eq))))

def box36647_6_gram442 : Tree 11 := .close 34 0x829392839873827392439382438293728732321092a631768765716598a463727691a961327063a882a672a5a385a475a76591a48654825471547691a451745185417021
private theorem box36647_6_gram442_checked : box36647_6_gram442.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram440_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram442_run (by decide +kernel)

def box36647_6_gram440 : Tree 11 := .split 73 0x81a9538795a6749672a5a7658765716591a47691a9618541a475716591a47691745181a9a475716591a487427691a9617451a475716591a476917451a475716591a47691745142a6a47571657691745191a4715474927496a475a7657691745192a67165a7917691a9614251312021656184615281a921a691a46184a964904181a982a642a6a49691a47694a96498648654 4 5 (159067640473903) box36647_6_gram441 box36647_6_gram442
private theorem box36647_6_gram440_checked : box36647_6_gram440.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram439_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram440_run box36647_6_gram440_left_eq box36647_6_gram440_right_eq box36647_6_gram441_checked box36647_6_gram442_checked

private def box36647_6_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram439_right.bind (run row36647Orientation.signs 8 0x3176638571656384618481434392438293726372769142518541312032105397319795a692a682a642a6716593a186917691a9613120321081a971652165916461527691a961312021a66184615281a921a992a691a47694a9649864))).map Grid.toRows)
private def box36647_6_gram443_run0 : Option (Grid 11) := box36647_6_gram443_run0Rows.map Grid.ofRows
private theorem box36647_6_gram443_run0_eq : (box36647_6_gram439_right.bind (run row36647Orientation.signs 8 0x3176638571656384618481434392438293726372769142518541312032105397319795a692a682a642a6716593a186917691a9613120321081a971652165916461527691a961312021a66184615281a921a992a691a47694a9649864)) = box36647_6_gram443_run0 := by decide +kernel

private def box36647_6_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram443_run0.bind (run row36647Orientation.signs 8 0x3176638571656384618481434392438293726372769142518541312032105397319795a692a682a642a6716593a186917691a9613120321081a971652165916461527691a961312021a66184))).map Grid.toRows)
private def box36647_6_gram443_run8 : Option (Grid 11) := box36647_6_gram443_run8Rows.map Grid.ofRows
private theorem box36647_6_gram443_run8_eq : (box36647_6_gram443_run0.bind (run row36647Orientation.signs 8 0x3176638571656384618481434392438293726372769142518541312032105397319795a692a682a642a6716593a186917691a9613120321081a971652165916461527691a961312021a66184)) = box36647_6_gram443_run8 := by decide +kernel

private def box36647_6_gram443_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram443_run8.bind (run row36647Orientation.signs 8 0x3176638571656384618481434392438293726372769142518541312032105397319795a692a682a642a6716593a186917691a9613120321081a97165))).map Grid.toRows)
private def box36647_6_gram443_run16 : Option (Grid 11) := box36647_6_gram443_run16Rows.map Grid.ofRows
private theorem box36647_6_gram443_run16_eq : (box36647_6_gram443_run8.bind (run row36647Orientation.signs 8 0x3176638571656384618481434392438293726372769142518541312032105397319795a692a682a642a6716593a186917691a9613120321081a97165)) = box36647_6_gram443_run16 := by decide +kernel

private def box36647_6_gram443_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram443_run16.bind (run row36647Orientation.signs 8 0x3176638571656384618481434392438293726372769142518541312032105397319795a692a682a642a67165))).map Grid.toRows)
private def box36647_6_gram443_run24 : Option (Grid 11) := box36647_6_gram443_run24Rows.map Grid.ofRows
private theorem box36647_6_gram443_run24_eq : (box36647_6_gram443_run16.bind (run row36647Orientation.signs 8 0x3176638571656384618481434392438293726372769142518541312032105397319795a692a682a642a67165)) = box36647_6_gram443_run24 := by decide +kernel

private def box36647_6_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram443_run24.bind (run row36647Orientation.signs 8 0x31766385716563846184814343924382937263727691425185413120))).map Grid.toRows)
private def box36647_6_gram443_run32 : Option (Grid 11) := box36647_6_gram443_run32Rows.map Grid.ofRows
private theorem box36647_6_gram443_run32_eq : (box36647_6_gram443_run24.bind (run row36647Orientation.signs 8 0x31766385716563846184814343924382937263727691425185413120)) = box36647_6_gram443_run32 := by decide +kernel

private def box36647_6_gram443_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram443_run32.bind (run row36647Orientation.signs 6 0x317663857165638461848143))).map Grid.toRows)
private def box36647_6_gram443_run40 : Option (Grid 11) := box36647_6_gram443_run40Rows.map Grid.ofRows
private theorem box36647_6_gram443_run40_eq : (box36647_6_gram443_run32.bind (run row36647Orientation.signs 6 0x317663857165638461848143)) = box36647_6_gram443_run40 := by decide +kernel

private theorem box36647_6_gram443_run : box36647_6_gram439_right.bind (run row36647Orientation.signs 46 0x3176638571656384618481434392438293726372769142518541312032105397319795a692a682a642a6716593a186917691a9613120321081a971652165916461527691a961312021a66184615281a921a992a691a47694a9649864) = box36647_6_gram443_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x3176638571656384618481434392438293726372769142518541312032105397319795a692a682a642a6716593a186917691a9613120321081a971652165916461527691a961312021a66184615281a921a992a691a47694a9649864 box36647_6_gram443_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x3176638571656384618481434392438293726372769142518541312032105397319795a692a682a642a6716593a186917691a9613120321081a971652165916461527691a961312021a66184 box36647_6_gram443_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x3176638571656384618481434392438293726372769142518541312032105397319795a692a682a642a6716593a186917691a9613120321081a97165 box36647_6_gram443_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x3176638571656384618481434392438293726372769142518541312032105397319795a692a682a642a67165 box36647_6_gram443_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x31766385716563846184814343924382937263727691425185413120 box36647_6_gram443_run32_eq (box36647_6_gram443_run40_eq)))))

def box36647_6_gram443 : Tree 11 := .close 46 0x3176638571656384618481434392438293726372769142518541312032105397319795a692a682a642a6716593a186917691a9613120321081a971652165916461527691a961312021a66184615281a921a992a691a47694a9649864
private theorem box36647_6_gram443_checked : box36647_6_gram443.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram439_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram443_run (by decide +kernel)

def box36647_6_gram439 : Tree 11 := .split 1 0xa265 4 6 (-171787356780043) box36647_6_gram440 box36647_6_gram443
private theorem box36647_6_gram439_checked : box36647_6_gram439.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram438_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram439_run box36647_6_gram439_left_eq box36647_6_gram439_right_eq box36647_6_gram440_checked box36647_6_gram443_checked

private def box36647_6_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram438_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_6_gram444_run0 : Option (Grid 11) := box36647_6_gram444_run0Rows.map Grid.ofRows
private theorem box36647_6_gram444_run0_eq : (box36647_6_gram438_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_6_gram444_run0 := by decide +kernel

private theorem box36647_6_gram444_run : box36647_6_gram438_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_6_gram444_run0 :=
  box36647_6_gram444_run0_eq

private def box36647_6_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram444_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram444_left : Option (Grid 11) := box36647_6_gram444_leftRows.map Grid.ofRows
private theorem box36647_6_gram444_left_eq : splitChild? row36647Orientation.signs box36647_6_gram444_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram444_left := by decide +kernel

private def box36647_6_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram444_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram444_right : Option (Grid 11) := box36647_6_gram444_rightRows.map Grid.ofRows
private theorem box36647_6_gram444_right_eq : splitChild? row36647Orientation.signs box36647_6_gram444_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram444_right := by decide +kernel

private def box36647_6_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram444_left.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a97496428598a4715450427691a9614051854181a97496428591a4715450427691854181a9749672a542a5a475a76582547154a7917691a9614251312074962165769461847154615281a921a6749691a476946184a96481a982a6a4967465a96498648654))).map Grid.toRows)
private def box36647_6_gram445_run0 : Option (Grid 11) := box36647_6_gram445_run0Rows.map Grid.ofRows
private theorem box36647_6_gram445_run0_eq : (box36647_6_gram444_left.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a97496428598a4715450427691a9614051854181a97496428591a4715450427691854181a9749672a542a5a475a76582547154a7917691a9614251312074962165769461847154615281a921a6749691a476946184a96481a982a6a4967465a96498648654)) = box36647_6_gram445_run0 := by decide +kernel

private def box36647_6_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram445_run0.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a97496428598a4715450427691a9614051854181a97496428591a4715450427691854181a9749672a542a5a475a76582547154a7917691a9614251312074962165769461847154615281a921a6749691a476946184))).map Grid.toRows)
private def box36647_6_gram445_run8 : Option (Grid 11) := box36647_6_gram445_run8Rows.map Grid.ofRows
private theorem box36647_6_gram445_run8_eq : (box36647_6_gram445_run0.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a97496428598a4715450427691a9614051854181a97496428591a4715450427691854181a9749672a542a5a475a76582547154a7917691a9614251312074962165769461847154615281a921a6749691a476946184)) = box36647_6_gram445_run8 := by decide +kernel

private def box36647_6_gram445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram445_run8.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a97496428598a4715450427691a9614051854181a97496428591a4715450427691854181a9749672a542a5a475a76582547154a7917691a961425131207496216576946184))).map Grid.toRows)
private def box36647_6_gram445_run16 : Option (Grid 11) := box36647_6_gram445_run16Rows.map Grid.ofRows
private theorem box36647_6_gram445_run16_eq : (box36647_6_gram445_run8.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a97496428598a4715450427691a9614051854181a97496428591a4715450427691854181a9749672a542a5a475a76582547154a7917691a961425131207496216576946184)) = box36647_6_gram445_run16 := by decide +kernel

private def box36647_6_gram445_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram445_run16.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a97496428598a4715450427691a9614051854181a97496428591a4715450427691854181a9749672a542a5a475a76582547154a791))).map Grid.toRows)
private def box36647_6_gram445_run24 : Option (Grid 11) := box36647_6_gram445_run24Rows.map Grid.ofRows
private theorem box36647_6_gram445_run24_eq : (box36647_6_gram445_run16.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a97496428598a4715450427691a9614051854181a97496428591a4715450427691854181a9749672a542a5a475a76582547154a791)) = box36647_6_gram445_run24 := by decide +kernel

private def box36647_6_gram445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram445_run24.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a97496428598a4715450427691a9614051854181a97496428591a4715450427691854181a9))).map Grid.toRows)
private def box36647_6_gram445_run32 : Option (Grid 11) := box36647_6_gram445_run32Rows.map Grid.ofRows
private theorem box36647_6_gram445_run32_eq : (box36647_6_gram445_run24.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a97496428598a4715450427691a9614051854181a97496428591a4715450427691854181a9)) = box36647_6_gram445_run32 := by decide +kernel

private def box36647_6_gram445_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram445_run32.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a97496428598a4715450427691a9614051854181a9))).map Grid.toRows)
private def box36647_6_gram445_run40 : Option (Grid 11) := box36647_6_gram445_run40Rows.map Grid.ofRows
private theorem box36647_6_gram445_run40_eq : (box36647_6_gram445_run32.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a97496428598a4715450427691a9614051854181a9)) = box36647_6_gram445_run40 := by decide +kernel

private def box36647_6_gram445_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram445_run40.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a974964285))).map Grid.toRows)
private def box36647_6_gram445_run48 : Option (Grid 11) := box36647_6_gram445_run48Rows.map Grid.ofRows
private theorem box36647_6_gram445_run48_eq : (box36647_6_gram445_run40.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a974964285)) = box36647_6_gram445_run48 := by decide +kernel

private def box36647_6_gram445_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram445_run48.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a38571546372769140513270538774964285715487427042))).map Grid.toRows)
private def box36647_6_gram445_run56 : Option (Grid 11) := box36647_6_gram445_run56Rows.map Grid.ofRows
private theorem box36647_6_gram445_run56_eq : (box36647_6_gram445_run48.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a38571546372769140513270538774964285715487427042)) = box36647_6_gram445_run56 := by decide +kernel

private def box36647_6_gram445_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram445_run56.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691))).map Grid.toRows)
private def box36647_6_gram445_run64 : Option (Grid 11) := box36647_6_gram445_run64Rows.map Grid.ofRows
private theorem box36647_6_gram445_run64_eq : (box36647_6_gram445_run56.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691)) = box36647_6_gram445_run64 := by decide +kernel

private def box36647_6_gram445_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram445_run64.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176715463727691327063a8749671547042))).map Grid.toRows)
private def box36647_6_gram445_run72 : Option (Grid 11) := box36647_6_gram445_run72Rows.map Grid.ofRows
private theorem box36647_6_gram445_run72_eq : (box36647_6_gram445_run64.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176715463727691327063a8749671547042)) = box36647_6_gram445_run72 := by decide +kernel

private def box36647_6_gram445_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram445_run72.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176))).map Grid.toRows)
private def box36647_6_gram445_run80 : Option (Grid 11) := box36647_6_gram445_run80Rows.map Grid.ofRows
private theorem box36647_6_gram445_run80_eq : (box36647_6_gram445_run72.bind (run row36647Orientation.signs 8 0x8276769472848274428382737482437287428732321074963176)) = box36647_6_gram445_run80 := by decide +kernel

private def box36647_6_gram445_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram445_run80.bind (run row36647Orientation.signs 5 0x82767694728482744283))).map Grid.toRows)
private def box36647_6_gram445_run88 : Option (Grid 11) := box36647_6_gram445_run88Rows.map Grid.ofRows
private theorem box36647_6_gram445_run88_eq : (box36647_6_gram445_run80.bind (run row36647Orientation.signs 5 0x82767694728482744283)) = box36647_6_gram445_run88 := by decide +kernel

private theorem box36647_6_gram445_run : box36647_6_gram444_left.bind (run row36647Orientation.signs 93 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a97496428598a4715450427691a9614051854181a97496428591a4715450427691854181a9749672a542a5a475a76582547154a7917691a9614251312074962165769461847154615281a921a6749691a476946184a96481a982a6a4967465a96498648654) = box36647_6_gram445_run88 :=
  run_from_eq row36647Orientation.signs 8 85 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a97496428598a4715450427691a9614051854181a97496428591a4715450427691854181a9749672a542a5a475a76582547154a7917691a9614251312074962165769461847154615281a921a6749691a476946184a96481a982a6a4967465a96498648654 box36647_6_gram445_run0_eq (run_from_eq row36647Orientation.signs 8 77 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a97496428598a4715450427691a9614051854181a97496428591a4715450427691854181a9749672a542a5a475a76582547154a7917691a9614251312074962165769461847154615281a921a6749691a476946184 box36647_6_gram445_run8_eq (run_from_eq row36647Orientation.signs 8 69 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a97496428598a4715450427691a9614051854181a97496428591a4715450427691854181a9749672a542a5a475a76582547154a7917691a961425131207496216576946184 box36647_6_gram445_run16_eq (run_from_eq row36647Orientation.signs 8 61 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a97496428598a4715450427691a9614051854181a97496428591a4715450427691854181a9749672a542a5a475a76582547154a791 box36647_6_gram445_run24_eq (run_from_eq row36647Orientation.signs 8 53 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a97496428598a4715450427691a9614051854181a97496428591a4715450427691854181a9 box36647_6_gram445_run32_eq (run_from_eq row36647Orientation.signs 8 45 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a97496428598a4715450427691a9614051854181a9 box36647_6_gram445_run40_eq (run_from_eq row36647Orientation.signs 8 37 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a974964285 box36647_6_gram445_run48_eq (run_from_eq row36647Orientation.signs 8 29 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a38571546372769140513270538774964285715487427042 box36647_6_gram445_run56_eq (run_from_eq row36647Orientation.signs 8 21 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691 box36647_6_gram445_run64_eq (run_from_eq row36647Orientation.signs 8 13 0x8276769472848274428382737482437287428732321074963176715463727691327063a8749671547042 box36647_6_gram445_run72_eq (run_from_eq row36647Orientation.signs 8 5 0x8276769472848274428382737482437287428732321074963176 box36647_6_gram445_run80_eq (box36647_6_gram445_run88_eq)))))))))))

def box36647_6_gram445 : Tree 11 := .close 93 0x8276769472848274428382737482437287428732321074963176715463727691327063a87496715470427691a36163a87496a385715463727691405132705387749642857154874270425042769140518541504181a97496428598a4715450427691a9614051854181a97496428591a4715450427691854181a9749672a542a5a475a76582547154a7917691a9614251312074962165769461847154615281a921a6749691a476946184a96481a982a6a4967465a96498648654
private theorem box36647_6_gram445_checked : box36647_6_gram445.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram444_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram445_run (by decide +kernel)

private def box36647_6_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram444_right.bind (run row36647Orientation.signs 8 0x96434382937263724372321063a831767154749263727691a39193613120321063a882a6749642969276716592a491a43184816482549372637274527691a391a961a461425186413120321081a972a5a76586a491a46152a7917691a961a461312021656184615281a921a942a6927691a47694a9649864))).map Grid.toRows)
private def box36647_6_gram446_run0 : Option (Grid 11) := box36647_6_gram446_run0Rows.map Grid.ofRows
private theorem box36647_6_gram446_run0_eq : (box36647_6_gram444_right.bind (run row36647Orientation.signs 8 0x96434382937263724372321063a831767154749263727691a39193613120321063a882a6749642969276716592a491a43184816482549372637274527691a391a961a461425186413120321081a972a5a76586a491a46152a7917691a961a461312021656184615281a921a942a6927691a47694a9649864)) = box36647_6_gram446_run0 := by decide +kernel

private def box36647_6_gram446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram446_run0.bind (run row36647Orientation.signs 8 0x96434382937263724372321063a831767154749263727691a39193613120321063a882a6749642969276716592a491a43184816482549372637274527691a391a961a461425186413120321081a972a5a76586a491a46152a7917691a961a4613120216561846152))).map Grid.toRows)
private def box36647_6_gram446_run8 : Option (Grid 11) := box36647_6_gram446_run8Rows.map Grid.ofRows
private theorem box36647_6_gram446_run8_eq : (box36647_6_gram446_run0.bind (run row36647Orientation.signs 8 0x96434382937263724372321063a831767154749263727691a39193613120321063a882a6749642969276716592a491a43184816482549372637274527691a391a961a461425186413120321081a972a5a76586a491a46152a7917691a961a4613120216561846152)) = box36647_6_gram446_run8 := by decide +kernel

private def box36647_6_gram446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram446_run8.bind (run row36647Orientation.signs 8 0x96434382937263724372321063a831767154749263727691a39193613120321063a882a6749642969276716592a491a43184816482549372637274527691a391a961a461425186413120321081a972a5a76586a491a46152))).map Grid.toRows)
private def box36647_6_gram446_run16 : Option (Grid 11) := box36647_6_gram446_run16Rows.map Grid.ofRows
private theorem box36647_6_gram446_run16_eq : (box36647_6_gram446_run8.bind (run row36647Orientation.signs 8 0x96434382937263724372321063a831767154749263727691a39193613120321063a882a6749642969276716592a491a43184816482549372637274527691a391a961a461425186413120321081a972a5a76586a491a46152)) = box36647_6_gram446_run16 := by decide +kernel

private def box36647_6_gram446_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram446_run16.bind (run row36647Orientation.signs 8 0x96434382937263724372321063a831767154749263727691a39193613120321063a882a6749642969276716592a491a43184816482549372637274527691a391a961a46142518641))).map Grid.toRows)
private def box36647_6_gram446_run24 : Option (Grid 11) := box36647_6_gram446_run24Rows.map Grid.ofRows
private theorem box36647_6_gram446_run24_eq : (box36647_6_gram446_run16.bind (run row36647Orientation.signs 8 0x96434382937263724372321063a831767154749263727691a39193613120321063a882a6749642969276716592a491a43184816482549372637274527691a391a961a46142518641)) = box36647_6_gram446_run24 := by decide +kernel

private def box36647_6_gram446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram446_run24.bind (run row36647Orientation.signs 8 0x96434382937263724372321063a831767154749263727691a39193613120321063a882a6749642969276716592a491a43184816482549372))).map Grid.toRows)
private def box36647_6_gram446_run32 : Option (Grid 11) := box36647_6_gram446_run32Rows.map Grid.ofRows
private theorem box36647_6_gram446_run32_eq : (box36647_6_gram446_run24.bind (run row36647Orientation.signs 8 0x96434382937263724372321063a831767154749263727691a39193613120321063a882a6749642969276716592a491a43184816482549372)) = box36647_6_gram446_run32 := by decide +kernel

private def box36647_6_gram446_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram446_run32.bind (run row36647Orientation.signs 8 0x96434382937263724372321063a831767154749263727691a39193613120321063a882a674964296))).map Grid.toRows)
private def box36647_6_gram446_run40 : Option (Grid 11) := box36647_6_gram446_run40Rows.map Grid.ofRows
private theorem box36647_6_gram446_run40_eq : (box36647_6_gram446_run32.bind (run row36647Orientation.signs 8 0x96434382937263724372321063a831767154749263727691a39193613120321063a882a674964296)) = box36647_6_gram446_run40 := by decide +kernel

private def box36647_6_gram446_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram446_run40.bind (run row36647Orientation.signs 8 0x96434382937263724372321063a831767154749263727691))).map Grid.toRows)
private def box36647_6_gram446_run48 : Option (Grid 11) := box36647_6_gram446_run48Rows.map Grid.ofRows
private theorem box36647_6_gram446_run48_eq : (box36647_6_gram446_run40.bind (run row36647Orientation.signs 8 0x96434382937263724372321063a831767154749263727691)) = box36647_6_gram446_run48 := by decide +kernel

private def box36647_6_gram446_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram446_run48.bind (run row36647Orientation.signs 4 0x9643438293726372))).map Grid.toRows)
private def box36647_6_gram446_run56 : Option (Grid 11) := box36647_6_gram446_run56Rows.map Grid.ofRows
private theorem box36647_6_gram446_run56_eq : (box36647_6_gram446_run48.bind (run row36647Orientation.signs 4 0x9643438293726372)) = box36647_6_gram446_run56 := by decide +kernel

private theorem box36647_6_gram446_run : box36647_6_gram444_right.bind (run row36647Orientation.signs 60 0x96434382937263724372321063a831767154749263727691a39193613120321063a882a6749642969276716592a491a43184816482549372637274527691a391a961a461425186413120321081a972a5a76586a491a46152a7917691a961a461312021656184615281a921a942a6927691a47694a9649864) = box36647_6_gram446_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0x96434382937263724372321063a831767154749263727691a39193613120321063a882a6749642969276716592a491a43184816482549372637274527691a391a961a461425186413120321081a972a5a76586a491a46152a7917691a961a461312021656184615281a921a942a6927691a47694a9649864 box36647_6_gram446_run0_eq (run_from_eq row36647Orientation.signs 8 44 0x96434382937263724372321063a831767154749263727691a39193613120321063a882a6749642969276716592a491a43184816482549372637274527691a391a961a461425186413120321081a972a5a76586a491a46152a7917691a961a4613120216561846152 box36647_6_gram446_run8_eq (run_from_eq row36647Orientation.signs 8 36 0x96434382937263724372321063a831767154749263727691a39193613120321063a882a6749642969276716592a491a43184816482549372637274527691a391a961a461425186413120321081a972a5a76586a491a46152 box36647_6_gram446_run16_eq (run_from_eq row36647Orientation.signs 8 28 0x96434382937263724372321063a831767154749263727691a39193613120321063a882a6749642969276716592a491a43184816482549372637274527691a391a961a46142518641 box36647_6_gram446_run24_eq (run_from_eq row36647Orientation.signs 8 20 0x96434382937263724372321063a831767154749263727691a39193613120321063a882a6749642969276716592a491a43184816482549372 box36647_6_gram446_run32_eq (run_from_eq row36647Orientation.signs 8 12 0x96434382937263724372321063a831767154749263727691a39193613120321063a882a674964296 box36647_6_gram446_run40_eq (run_from_eq row36647Orientation.signs 8 4 0x96434382937263724372321063a831767154749263727691 box36647_6_gram446_run48_eq (box36647_6_gram446_run56_eq)))))))

def box36647_6_gram446 : Tree 11 := .close 60 0x96434382937263724372321063a831767154749263727691a39193613120321063a882a6749642969276716592a491a43184816482549372637274527691a391a961a461425186413120321081a972a5a76586a491a46152a7917691a961a461312021656184615281a921a942a6927691a47694a9649864
private theorem box36647_6_gram446_checked : box36647_6_gram446.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram444_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram446_run (by decide +kernel)

def box36647_6_gram444 : Tree 11 := .split 1 0xa265 4 6 (-171787356780043) box36647_6_gram445 box36647_6_gram446
private theorem box36647_6_gram444_checked : box36647_6_gram444.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram438_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram444_run box36647_6_gram444_left_eq box36647_6_gram444_right_eq box36647_6_gram445_checked box36647_6_gram446_checked

def box36647_6_gram438 : Tree 11 := .split 3 0x915471547451 5 6 (70029626330934) box36647_6_gram439 box36647_6_gram444
private theorem box36647_6_gram438_checked : box36647_6_gram438.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram437_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram438_run box36647_6_gram438_left_eq box36647_6_gram438_right_eq box36647_6_gram439_checked box36647_6_gram444_checked

private def box36647_6_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram437_right.bind (run row36647Orientation.signs 8 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a9617451749661847154769164a9749671547691a961745174966184715464a9749691a461527691a96121a991a4618471546152a961745181a921a9927691a4715461527691a961745121a6769461847154745181a982a691a4a96498648654a451))).map Grid.toRows)
private def box36647_6_gram447_run0 : Option (Grid 11) := box36647_6_gram447_run0Rows.map Grid.ofRows
private theorem box36647_6_gram447_run0_eq : (box36647_6_gram437_right.bind (run row36647Orientation.signs 8 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a9617451749661847154769164a9749671547691a961745174966184715464a9749691a461527691a96121a991a4618471546152a961745181a921a9927691a4715461527691a961745121a6769461847154745181a982a691a4a96498648654a451)) = box36647_6_gram447_run0 := by decide +kernel

private def box36647_6_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram447_run0.bind (run row36647Orientation.signs 8 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a9617451749661847154769164a9749671547691a961745174966184715464a9749691a461527691a96121a991a4618471546152a961745181a921a9927691a4715461527691a961745121a6769461847154))).map Grid.toRows)
private def box36647_6_gram447_run8 : Option (Grid 11) := box36647_6_gram447_run8Rows.map Grid.ofRows
private theorem box36647_6_gram447_run8_eq : (box36647_6_gram447_run0.bind (run row36647Orientation.signs 8 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a9617451749661847154769164a9749671547691a961745174966184715464a9749691a461527691a96121a991a4618471546152a961745181a921a9927691a4715461527691a961745121a6769461847154)) = box36647_6_gram447_run8 := by decide +kernel

private def box36647_6_gram447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram447_run8.bind (run row36647Orientation.signs 8 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a9617451749661847154769164a9749671547691a961745174966184715464a9749691a461527691a96121a991a4618471546152a961745181a921a9927691a47154))).map Grid.toRows)
private def box36647_6_gram447_run16 : Option (Grid 11) := box36647_6_gram447_run16Rows.map Grid.ofRows
private theorem box36647_6_gram447_run16_eq : (box36647_6_gram447_run8.bind (run row36647Orientation.signs 8 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a9617451749661847154769164a9749671547691a961745174966184715464a9749691a461527691a96121a991a4618471546152a961745181a921a9927691a47154)) = box36647_6_gram447_run16 := by decide +kernel

private def box36647_6_gram447_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram447_run16.bind (run row36647Orientation.signs 8 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a9617451749661847154769164a9749671547691a961745174966184715464a9749691a461527691a96121a991a461847154))).map Grid.toRows)
private def box36647_6_gram447_run24 : Option (Grid 11) := box36647_6_gram447_run24Rows.map Grid.ofRows
private theorem box36647_6_gram447_run24_eq : (box36647_6_gram447_run16.bind (run row36647Orientation.signs 8 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a9617451749661847154769164a9749671547691a961745174966184715464a9749691a461527691a96121a991a461847154)) = box36647_6_gram447_run24 := by decide +kernel

private def box36647_6_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram447_run24.bind (run row36647Orientation.signs 8 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a9617451749661847154769164a9749671547691a961745174966184715464a97496))).map Grid.toRows)
private def box36647_6_gram447_run32 : Option (Grid 11) := box36647_6_gram447_run32Rows.map Grid.ofRows
private theorem box36647_6_gram447_run32_eq : (box36647_6_gram447_run24.bind (run row36647Orientation.signs 8 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a9617451749661847154769164a9749671547691a961745174966184715464a97496)) = box36647_6_gram447_run32 := by decide +kernel

private def box36647_6_gram447_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram447_run32.bind (run row36647Orientation.signs 8 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a9617451749661847154769164a974967154))).map Grid.toRows)
private def box36647_6_gram447_run40 : Option (Grid 11) := box36647_6_gram447_run40Rows.map Grid.ofRows
private theorem box36647_6_gram447_run40_eq : (box36647_6_gram447_run32.bind (run row36647Orientation.signs 8 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a9617451749661847154769164a974967154)) = box36647_6_gram447_run40 := by decide +kernel

private def box36647_6_gram447_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram447_run40.bind (run row36647Orientation.signs 8 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a961))).map Grid.toRows)
private def box36647_6_gram447_run48 : Option (Grid 11) := box36647_6_gram447_run48Rows.map Grid.ofRows
private theorem box36647_6_gram447_run48_eq : (box36647_6_gram447_run40.bind (run row36647Orientation.signs 8 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a961)) = box36647_6_gram447_run48 := by decide +kernel

private def box36647_6_gram447_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram447_run48.bind (run row36647Orientation.signs 8 0x64a9749671547691a9617451749671547691745174966184))).map Grid.toRows)
private def box36647_6_gram447_run56 : Option (Grid 11) := box36647_6_gram447_run56Rows.map Grid.ofRows
private theorem box36647_6_gram447_run56_eq : (box36647_6_gram447_run48.bind (run row36647Orientation.signs 8 0x64a9749671547691a9617451749671547691745174966184)) = box36647_6_gram447_run56 := by decide +kernel

private def box36647_6_gram447_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram447_run56.bind (run row36647Orientation.signs 4 0x64a9749671547691))).map Grid.toRows)
private def box36647_6_gram447_run64 : Option (Grid 11) := box36647_6_gram447_run64Rows.map Grid.ofRows
private theorem box36647_6_gram447_run64_eq : (box36647_6_gram447_run56.bind (run row36647Orientation.signs 4 0x64a9749671547691)) = box36647_6_gram447_run64 := by decide +kernel

private theorem box36647_6_gram447_run : box36647_6_gram437_right.bind (run row36647Orientation.signs 68 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a9617451749661847154769164a9749671547691a961745174966184715464a9749691a461527691a96121a991a4618471546152a961745181a921a9927691a4715461527691a961745121a6769461847154745181a982a691a4a96498648654a451) = box36647_6_gram447_run64 :=
  run_from_eq row36647Orientation.signs 8 60 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a9617451749661847154769164a9749671547691a961745174966184715464a9749691a461527691a96121a991a4618471546152a961745181a921a9927691a4715461527691a961745121a6769461847154745181a982a691a4a96498648654a451 box36647_6_gram447_run0_eq (run_from_eq row36647Orientation.signs 8 52 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a9617451749661847154769164a9749671547691a961745174966184715464a9749691a461527691a96121a991a4618471546152a961745181a921a9927691a4715461527691a961745121a6769461847154 box36647_6_gram447_run8_eq (run_from_eq row36647Orientation.signs 8 44 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a9617451749661847154769164a9749671547691a961745174966184715464a9749691a461527691a96121a991a4618471546152a961745181a921a9927691a47154 box36647_6_gram447_run16_eq (run_from_eq row36647Orientation.signs 8 36 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a9617451749661847154769164a9749671547691a961745174966184715464a9749691a461527691a96121a991a461847154 box36647_6_gram447_run24_eq (run_from_eq row36647Orientation.signs 8 28 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a9617451749661847154769164a9749671547691a961745174966184715464a97496 box36647_6_gram447_run32_eq (run_from_eq row36647Orientation.signs 8 20 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a9617451749661847154769164a974967154 box36647_6_gram447_run40_eq (run_from_eq row36647Orientation.signs 8 12 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a961 box36647_6_gram447_run48_eq (run_from_eq row36647Orientation.signs 8 4 0x64a9749671547691a9617451749671547691745174966184 box36647_6_gram447_run56_eq (box36647_6_gram447_run64_eq))))))))

private def box36647_6_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram447_run64 0 0 5 6 (70029626330934) false).map Grid.toRows)
private def box36647_6_gram447_left : Option (Grid 11) := box36647_6_gram447_leftRows.map Grid.ofRows
private theorem box36647_6_gram447_left_eq : splitChild? row36647Orientation.signs box36647_6_gram447_run64 0 0 5 6 (70029626330934) false = box36647_6_gram447_left := by decide +kernel

private def box36647_6_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram447_run64 0 0 5 6 (70029626330934) true).map Grid.toRows)
private def box36647_6_gram447_right : Option (Grid 11) := box36647_6_gram447_rightRows.map Grid.ofRows
private theorem box36647_6_gram447_right_eq : splitChild? row36647Orientation.signs box36647_6_gram447_run64 0 0 5 6 (70029626330934) true = box36647_6_gram447_right := by decide +kernel

private def box36647_6_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram447_left.bind (run row36647Orientation.signs 8 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a961745164a9a475716591a461848254a06260527691a96174514251504164a9a4757165216591a4618440a17691745164a9a47571657691a9617451716591a46184769164a9a475745171656184769164a97165a0527691a961a26571656152a7917691))).map Grid.toRows)
private def box36647_6_gram448_run0 : Option (Grid 11) := box36647_6_gram448_run0Rows.map Grid.ofRows
private theorem box36647_6_gram448_run0_eq : (box36647_6_gram447_left.bind (run row36647Orientation.signs 8 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a961745164a9a475716591a461848254a06260527691a96174514251504164a9a4757165216591a4618440a17691745164a9a47571657691a9617451716591a46184769164a9a475745171656184769164a97165a0527691a961a26571656152a7917691)) = box36647_6_gram448_run0 := by decide +kernel

private def box36647_6_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram448_run0.bind (run row36647Orientation.signs 8 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a961745164a9a475716591a461848254a06260527691a96174514251504164a9a4757165216591a4618440a17691745164a9a47571657691a9617451716591a46184769164a9a475745171656184769164a97165))).map Grid.toRows)
private def box36647_6_gram448_run8 : Option (Grid 11) := box36647_6_gram448_run8Rows.map Grid.ofRows
private theorem box36647_6_gram448_run8_eq : (box36647_6_gram448_run0.bind (run row36647Orientation.signs 8 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a961745164a9a475716591a461848254a06260527691a96174514251504164a9a4757165216591a4618440a17691745164a9a47571657691a9617451716591a46184769164a9a475745171656184769164a97165)) = box36647_6_gram448_run8 := by decide +kernel

private def box36647_6_gram448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram448_run8.bind (run row36647Orientation.signs 8 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a961745164a9a475716591a461848254a06260527691a96174514251504164a9a4757165216591a4618440a17691745164a9a47571657691a9617451716591a461847691))).map Grid.toRows)
private def box36647_6_gram448_run16 : Option (Grid 11) := box36647_6_gram448_run16Rows.map Grid.ofRows
private theorem box36647_6_gram448_run16_eq : (box36647_6_gram448_run8.bind (run row36647Orientation.signs 8 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a961745164a9a475716591a461848254a06260527691a96174514251504164a9a4757165216591a4618440a17691745164a9a47571657691a9617451716591a461847691)) = box36647_6_gram448_run16 := by decide +kernel

private def box36647_6_gram448_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram448_run16.bind (run row36647Orientation.signs 8 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a961745164a9a475716591a461848254a06260527691a96174514251504164a9a4757165216591a4618440a17691745164a9a475))).map Grid.toRows)
private def box36647_6_gram448_run24 : Option (Grid 11) := box36647_6_gram448_run24Rows.map Grid.ofRows
private theorem box36647_6_gram448_run24_eq : (box36647_6_gram448_run16.bind (run row36647Orientation.signs 8 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a961745164a9a475716591a461848254a06260527691a96174514251504164a9a4757165216591a4618440a17691745164a9a475)) = box36647_6_gram448_run24 := by decide +kernel

private def box36647_6_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram448_run24.bind (run row36647Orientation.signs 8 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a961745164a9a475716591a461848254a06260527691a96174514251504164a9a4757165))).map Grid.toRows)
private def box36647_6_gram448_run32 : Option (Grid 11) := box36647_6_gram448_run32Rows.map Grid.ofRows
private theorem box36647_6_gram448_run32_eq : (box36647_6_gram448_run24.bind (run row36647Orientation.signs 8 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a961745164a9a475716591a461848254a06260527691a96174514251504164a9a4757165)) = box36647_6_gram448_run32 := by decide +kernel

private def box36647_6_gram448_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram448_run32.bind (run row36647Orientation.signs 8 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a961745164a9a475716591a461848254a0626052))).map Grid.toRows)
private def box36647_6_gram448_run40 : Option (Grid 11) := box36647_6_gram448_run40Rows.map Grid.ofRows
private theorem box36647_6_gram448_run40_eq : (box36647_6_gram448_run32.bind (run row36647Orientation.signs 8 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a961745164a9a475716591a461848254a0626052)) = box36647_6_gram448_run40 := by decide +kernel

private def box36647_6_gram448_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram448_run40.bind (run row36647Orientation.signs 8 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a9617451))).map Grid.toRows)
private def box36647_6_gram448_run48 : Option (Grid 11) := box36647_6_gram448_run48Rows.map Grid.ofRows
private theorem box36647_6_gram448_run48_eq : (box36647_6_gram448_run40.bind (run row36647Orientation.signs 8 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a9617451)) = box36647_6_gram448_run48 := by decide +kernel

private def box36647_6_gram448_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram448_run48.bind (run row36647Orientation.signs 8 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475))).map Grid.toRows)
private def box36647_6_gram448_run56 : Option (Grid 11) := box36647_6_gram448_run56Rows.map Grid.ofRows
private theorem box36647_6_gram448_run56_eq : (box36647_6_gram448_run48.bind (run row36647Orientation.signs 8 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475)) = box36647_6_gram448_run56 := by decide +kernel

private def box36647_6_gram448_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram448_run56.bind (run row36647Orientation.signs 8 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a06260528742))).map Grid.toRows)
private def box36647_6_gram448_run64 : Option (Grid 11) := box36647_6_gram448_run64Rows.map Grid.ofRows
private theorem box36647_6_gram448_run64_eq : (box36647_6_gram448_run56.bind (run row36647Orientation.signs 8 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a06260528742)) = box36647_6_gram448_run64 := by decide +kernel

private def box36647_6_gram448_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram448_run64.bind (run row36647Orientation.signs 8 0x63a8a385716591a46184704240a17691854164a981a9538774964285a475))).map Grid.toRows)
private def box36647_6_gram448_run72 : Option (Grid 11) := box36647_6_gram448_run72Rows.map Grid.ofRows
private theorem box36647_6_gram448_run72_eq : (box36647_6_gram448_run64.bind (run row36647Orientation.signs 8 0x63a8a385716591a46184704240a17691854164a981a9538774964285a475)) = box36647_6_gram448_run72 := by decide +kernel

private def box36647_6_gram448_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram448_run72.bind (run row36647Orientation.signs 7 0x63a8a385716591a46184704240a1))).map Grid.toRows)
private def box36647_6_gram448_run80 : Option (Grid 11) := box36647_6_gram448_run80Rows.map Grid.ofRows
private theorem box36647_6_gram448_run80_eq : (box36647_6_gram448_run72.bind (run row36647Orientation.signs 7 0x63a8a385716591a46184704240a1)) = box36647_6_gram448_run80 := by decide +kernel

private theorem box36647_6_gram448_run : box36647_6_gram447_left.bind (run row36647Orientation.signs 87 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a961745164a9a475716591a461848254a06260527691a96174514251504164a9a4757165216591a4618440a17691745164a9a47571657691a9617451716591a46184769164a9a475745171656184769164a97165a0527691a961a26571656152a7917691) = box36647_6_gram448_run80 :=
  run_from_eq row36647Orientation.signs 8 79 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a961745164a9a475716591a461848254a06260527691a96174514251504164a9a4757165216591a4618440a17691745164a9a47571657691a9617451716591a46184769164a9a475745171656184769164a97165a0527691a961a26571656152a7917691 box36647_6_gram448_run0_eq (run_from_eq row36647Orientation.signs 8 71 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a961745164a9a475716591a461848254a06260527691a96174514251504164a9a4757165216591a4618440a17691745164a9a47571657691a9617451716591a46184769164a9a475745171656184769164a97165 box36647_6_gram448_run8_eq (run_from_eq row36647Orientation.signs 8 63 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a961745164a9a475716591a461848254a06260527691a96174514251504164a9a4757165216591a4618440a17691745164a9a47571657691a9617451716591a461847691 box36647_6_gram448_run16_eq (run_from_eq row36647Orientation.signs 8 55 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a961745164a9a475716591a461848254a06260527691a96174514251504164a9a4757165216591a4618440a17691745164a9a475 box36647_6_gram448_run24_eq (run_from_eq row36647Orientation.signs 8 47 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a961745164a9a475716591a461848254a06260527691a96174514251504164a9a4757165 box36647_6_gram448_run32_eq (run_from_eq row36647Orientation.signs 8 39 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a961745164a9a475716591a461848254a0626052 box36647_6_gram448_run40_eq (run_from_eq row36647Orientation.signs 8 31 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a9617451 box36647_6_gram448_run48_eq (run_from_eq row36647Orientation.signs 8 23 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475 box36647_6_gram448_run56_eq (run_from_eq row36647Orientation.signs 8 15 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a06260528742 box36647_6_gram448_run64_eq (run_from_eq row36647Orientation.signs 8 7 0x63a8a385716591a46184704240a17691854164a981a9538774964285a475 box36647_6_gram448_run72_eq (box36647_6_gram448_run80_eq))))))))))

private def box36647_6_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram448_run80 0 0 4 6 (-169669044253977) false).map Grid.toRows)
private def box36647_6_gram448_left : Option (Grid 11) := box36647_6_gram448_leftRows.map Grid.ofRows
private theorem box36647_6_gram448_left_eq : splitChild? row36647Orientation.signs box36647_6_gram448_run80 0 0 4 6 (-169669044253977) false = box36647_6_gram448_left := by decide +kernel

private def box36647_6_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram448_run80 0 0 4 6 (-169669044253977) true).map Grid.toRows)
private def box36647_6_gram448_right : Option (Grid 11) := box36647_6_gram448_rightRows.map Grid.ofRows
private theorem box36647_6_gram448_right_eq : splitChild? row36647Orientation.signs box36647_6_gram448_run80 0 0 4 6 (-169669044253977) true = box36647_6_gram448_right := by decide +kernel

private def box36647_6_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram448_left.bind (run row36647Orientation.signs 2 0xa054a496))).map Grid.toRows)
private def box36647_6_gram449_run0 : Option (Grid 11) := box36647_6_gram449_run0Rows.map Grid.ofRows
private theorem box36647_6_gram449_run0_eq : (box36647_6_gram448_left.bind (run row36647Orientation.signs 2 0xa054a496)) = box36647_6_gram449_run0 := by decide +kernel

private theorem box36647_6_gram449_run : box36647_6_gram448_left.bind (run row36647Orientation.signs 2 0xa054a496) = box36647_6_gram449_run0 :=
  box36647_6_gram449_run0_eq

def box36647_6_gram449 : Tree 11 := .close 2 0xa054a496
private theorem box36647_6_gram449_checked : box36647_6_gram449.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram448_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram449_run (by decide +kernel)

private def box36647_6_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram448_right.bind (run row36647Orientation.signs 8 0x5031532150212130312032105397319795a6217672a5a765716593a17691a9613120321031767165216561846372769132703120))).map Grid.toRows)
private def box36647_6_gram450_run0 : Option (Grid 11) := box36647_6_gram450_run0Rows.map Grid.ofRows
private theorem box36647_6_gram450_run0_eq : (box36647_6_gram448_right.bind (run row36647Orientation.signs 8 0x5031532150212130312032105397319795a6217672a5a765716593a17691a9613120321031767165216561846372769132703120)) = box36647_6_gram450_run0 := by decide +kernel

private def box36647_6_gram450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram450_run0.bind (run row36647Orientation.signs 8 0x5031532150212130312032105397319795a6217672a5a765716593a17691a96131203210))).map Grid.toRows)
private def box36647_6_gram450_run8 : Option (Grid 11) := box36647_6_gram450_run8Rows.map Grid.ofRows
private theorem box36647_6_gram450_run8_eq : (box36647_6_gram450_run0.bind (run row36647Orientation.signs 8 0x5031532150212130312032105397319795a6217672a5a765716593a17691a96131203210)) = box36647_6_gram450_run8 := by decide +kernel

private def box36647_6_gram450_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram450_run8.bind (run row36647Orientation.signs 8 0x5031532150212130312032105397319795a62176))).map Grid.toRows)
private def box36647_6_gram450_run16 : Option (Grid 11) := box36647_6_gram450_run16Rows.map Grid.ofRows
private theorem box36647_6_gram450_run16_eq : (box36647_6_gram450_run8.bind (run row36647Orientation.signs 8 0x5031532150212130312032105397319795a62176)) = box36647_6_gram450_run16 := by decide +kernel

private def box36647_6_gram450_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram450_run16.bind (run row36647Orientation.signs 2 0x50315321))).map Grid.toRows)
private def box36647_6_gram450_run24 : Option (Grid 11) := box36647_6_gram450_run24Rows.map Grid.ofRows
private theorem box36647_6_gram450_run24_eq : (box36647_6_gram450_run16.bind (run row36647Orientation.signs 2 0x50315321)) = box36647_6_gram450_run24 := by decide +kernel

private theorem box36647_6_gram450_run : box36647_6_gram448_right.bind (run row36647Orientation.signs 26 0x5031532150212130312032105397319795a6217672a5a765716593a17691a9613120321031767165216561846372769132703120) = box36647_6_gram450_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x5031532150212130312032105397319795a6217672a5a765716593a17691a9613120321031767165216561846372769132703120 box36647_6_gram450_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x5031532150212130312032105397319795a6217672a5a765716593a17691a96131203210 box36647_6_gram450_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x5031532150212130312032105397319795a62176 box36647_6_gram450_run16_eq (box36647_6_gram450_run24_eq)))

def box36647_6_gram450 : Tree 11 := .close 26 0x5031532150212130312032105397319795a6217672a5a765716593a17691a9613120321031767165216561846372769132703120
private theorem box36647_6_gram450_checked : box36647_6_gram450.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram448_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram450_run (by decide +kernel)

def box36647_6_gram448 : Tree 11 := .split 87 0x63a8a385716591a46184704240a17691854164a981a9538774964285a4758765716591a461849864a062605287427691a96174518541504164a981a9a475716591a46184986440a17691a961745164a9a475716591a461848254a06260527691a96174514251504164a9a4757165216591a4618440a17691745164a9a47571657691a9617451716591a46184769164a9a475745171656184769164a97165a0527691a961a26571656152a7917691 4 6 (-169669044253977) box36647_6_gram449 box36647_6_gram450
private theorem box36647_6_gram448_checked : box36647_6_gram448.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram447_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram448_run box36647_6_gram448_left_eq box36647_6_gram448_right_eq box36647_6_gram449_checked box36647_6_gram450_checked

private def box36647_6_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram447_right.bind (run row36647Orientation.signs 8 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a961936142513120321064a921a963a87496927631764285859461847154937263727691a391a96195613120321064a921a963a87496927691a4618471547691a391a961312064a921a982a67496927672a5a4757465a2656184865471546152a79176917451))).map Grid.toRows)
private def box36647_6_gram451_run0 : Option (Grid 11) := box36647_6_gram451_run0Rows.map Grid.ofRows
private theorem box36647_6_gram451_run0_eq : (box36647_6_gram447_right.bind (run row36647Orientation.signs 8 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a961936142513120321064a921a963a87496927631764285859461847154937263727691a391a96195613120321064a921a963a87496927691a4618471547691a391a961312064a921a982a67496927672a5a4757465a2656184865471546152a79176917451)) = box36647_6_gram451_run0 := by decide +kernel

private def box36647_6_gram451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram451_run0.bind (run row36647Orientation.signs 8 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a961936142513120321064a921a963a87496927631764285859461847154937263727691a391a96195613120321064a921a963a87496927691a4618471547691a391a961312064a921a982a67496927672a5a4757465))).map Grid.toRows)
private def box36647_6_gram451_run8 : Option (Grid 11) := box36647_6_gram451_run8Rows.map Grid.ofRows
private theorem box36647_6_gram451_run8_eq : (box36647_6_gram451_run0.bind (run row36647Orientation.signs 8 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a961936142513120321064a921a963a87496927631764285859461847154937263727691a391a96195613120321064a921a963a87496927691a4618471547691a391a961312064a921a982a67496927672a5a4757465)) = box36647_6_gram451_run8 := by decide +kernel

private def box36647_6_gram451_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram451_run8.bind (run row36647Orientation.signs 8 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a961936142513120321064a921a963a87496927631764285859461847154937263727691a391a96195613120321064a921a963a87496927691a4618471547691a391a9613120))).map Grid.toRows)
private def box36647_6_gram451_run16 : Option (Grid 11) := box36647_6_gram451_run16Rows.map Grid.ofRows
private theorem box36647_6_gram451_run16_eq : (box36647_6_gram451_run8.bind (run row36647Orientation.signs 8 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a961936142513120321064a921a963a87496927631764285859461847154937263727691a391a96195613120321064a921a963a87496927691a4618471547691a391a9613120)) = box36647_6_gram451_run16 := by decide +kernel

private def box36647_6_gram451_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram451_run16.bind (run row36647Orientation.signs 8 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a961936142513120321064a921a963a87496927631764285859461847154937263727691a391a96195613120321064a921a963a87496))).map Grid.toRows)
private def box36647_6_gram451_run24 : Option (Grid 11) := box36647_6_gram451_run24Rows.map Grid.ofRows
private theorem box36647_6_gram451_run24_eq : (box36647_6_gram451_run16.bind (run row36647Orientation.signs 8 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a961936142513120321064a921a963a87496927631764285859461847154937263727691a391a96195613120321064a921a963a87496)) = box36647_6_gram451_run24 := by decide +kernel

private def box36647_6_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram451_run24.bind (run row36647Orientation.signs 8 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a961936142513120321064a921a963a87496927631764285859461847154937263727691a391))).map Grid.toRows)
private def box36647_6_gram451_run32 : Option (Grid 11) := box36647_6_gram451_run32Rows.map Grid.ofRows
private theorem box36647_6_gram451_run32_eq : (box36647_6_gram451_run24.bind (run row36647Orientation.signs 8 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a961936142513120321064a921a963a87496927631764285859461847154937263727691a391)) = box36647_6_gram451_run32 := by decide +kernel

private def box36647_6_gram451_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram451_run32.bind (run row36647Orientation.signs 8 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a961936142513120321064a921a963a8749692763176))).map Grid.toRows)
private def box36647_6_gram451_run40 : Option (Grid 11) := box36647_6_gram451_run40Rows.map Grid.ofRows
private theorem box36647_6_gram451_run40_eq : (box36647_6_gram451_run32.bind (run row36647Orientation.signs 8 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a961936142513120321064a921a963a8749692763176)) = box36647_6_gram451_run40 := by decide +kernel

private def box36647_6_gram451_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram451_run40.bind (run row36647Orientation.signs 8 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a96193614251))).map Grid.toRows)
private def box36647_6_gram451_run48 : Option (Grid 11) := box36647_6_gram451_run48Rows.map Grid.ofRows
private theorem box36647_6_gram451_run48_eq : (box36647_6_gram451_run40.bind (run row36647Orientation.signs 8 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a96193614251)) = box36647_6_gram451_run48 := by decide +kernel

private def box36647_6_gram451_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram451_run48.bind (run row36647Orientation.signs 8 0x87657694649374824382937263728732321021a963a87496927631766184))).map Grid.toRows)
private def box36647_6_gram451_run56 : Option (Grid 11) := box36647_6_gram451_run56Rows.map Grid.ofRows
private theorem box36647_6_gram451_run56_eq : (box36647_6_gram451_run48.bind (run row36647Orientation.signs 8 0x87657694649374824382937263728732321021a963a87496927631766184)) = box36647_6_gram451_run56 := by decide +kernel

private def box36647_6_gram451_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram451_run56.bind (run row36647Orientation.signs 7 0x8765769464937482438293726372))).map Grid.toRows)
private def box36647_6_gram451_run64 : Option (Grid 11) := box36647_6_gram451_run64Rows.map Grid.ofRows
private theorem box36647_6_gram451_run64_eq : (box36647_6_gram451_run56.bind (run row36647Orientation.signs 7 0x8765769464937482438293726372)) = box36647_6_gram451_run64 := by decide +kernel

private theorem box36647_6_gram451_run : box36647_6_gram447_right.bind (run row36647Orientation.signs 71 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a961936142513120321064a921a963a87496927631764285859461847154937263727691a391a96195613120321064a921a963a87496927691a4618471547691a391a961312064a921a982a67496927672a5a4757465a2656184865471546152a79176917451) = box36647_6_gram451_run64 :=
  run_from_eq row36647Orientation.signs 8 63 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a961936142513120321064a921a963a87496927631764285859461847154937263727691a391a96195613120321064a921a963a87496927691a4618471547691a391a961312064a921a982a67496927672a5a4757465a2656184865471546152a79176917451 box36647_6_gram451_run0_eq (run_from_eq row36647Orientation.signs 8 55 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a961936142513120321064a921a963a87496927631764285859461847154937263727691a391a96195613120321064a921a963a87496927691a4618471547691a391a961312064a921a982a67496927672a5a4757465 box36647_6_gram451_run8_eq (run_from_eq row36647Orientation.signs 8 47 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a961936142513120321064a921a963a87496927631764285859461847154937263727691a391a96195613120321064a921a963a87496927691a4618471547691a391a9613120 box36647_6_gram451_run16_eq (run_from_eq row36647Orientation.signs 8 39 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a961936142513120321064a921a963a87496927631764285859461847154937263727691a391a96195613120321064a921a963a87496 box36647_6_gram451_run24_eq (run_from_eq row36647Orientation.signs 8 31 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a961936142513120321064a921a963a87496927631764285859461847154937263727691a391 box36647_6_gram451_run32_eq (run_from_eq row36647Orientation.signs 8 23 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a961936142513120321064a921a963a8749692763176 box36647_6_gram451_run40_eq (run_from_eq row36647Orientation.signs 8 15 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a96193614251 box36647_6_gram451_run48_eq (run_from_eq row36647Orientation.signs 8 7 0x87657694649374824382937263728732321021a963a87496927631766184 box36647_6_gram451_run56_eq (box36647_6_gram451_run64_eq))))))))

def box36647_6_gram451 : Tree 11 := .close 71 0x87657694649374824382937263728732321021a963a874969276317661848254715463727691a391a961936142513120321064a921a963a87496927631764285859461847154937263727691a391a96195613120321064a921a963a87496927691a4618471547691a391a961312064a921a982a67496927672a5a4757465a2656184865471546152a79176917451
private theorem box36647_6_gram451_checked : box36647_6_gram451.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram447_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram451_run (by decide +kernel)

def box36647_6_gram447 : Tree 11 := .split 68 0x64a9749671547691a961745174967154769174517496618471547691745164a9749671547691a9617451749661847154769164a9749671547691a961745174966184715464a9749691a461527691a96121a991a4618471546152a961745181a921a9927691a4715461527691a961745121a6769461847154745181a982a691a4a96498648654a451 5 6 (70029626330934) box36647_6_gram448 box36647_6_gram451
private theorem box36647_6_gram447_checked : box36647_6_gram447.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram437_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram447_run box36647_6_gram447_left_eq box36647_6_gram447_right_eq box36647_6_gram448_checked box36647_6_gram451_checked

def box36647_6_gram437 : Tree 11 := .split 2 0xa2656152 4 5 (171787356780042) box36647_6_gram438 box36647_6_gram447
private theorem box36647_6_gram437_checked : box36647_6_gram437.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram431_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram437_run box36647_6_gram437_left_eq box36647_6_gram437_right_eq box36647_6_gram438_checked box36647_6_gram447_checked

def box36647_6_gram431 : Tree 11 := .split 2 0xa49686a4 5 6 (44590193718657) box36647_6_gram432 box36647_6_gram437
theorem box36647_6_gram431_checked : box36647_6_gram431.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram430_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram431_run box36647_6_gram431_left_eq box36647_6_gram431_right_eq box36647_6_gram432_checked box36647_6_gram437_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

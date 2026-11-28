module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

/-! # Gram checks for row 36647 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_1_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram230_right.bind (run row36647Orientation.signs 8 0x215091547154954150419154a4517451405195415041))).map Grid.toRows)
private def box36647_1_gram260_run0 : Option (Grid 11) := box36647_1_gram260_run0Rows.map Grid.ofRows
private theorem box36647_1_gram260_run0_eq : (box36647_1_gram230_right.bind (run row36647Orientation.signs 8 0x215091547154954150419154a4517451405195415041)) = box36647_1_gram260_run0 := by decide +kernel

private def box36647_1_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram260_run0.bind (run row36647Orientation.signs 3 0x215091547154))).map Grid.toRows)
private def box36647_1_gram260_run8 : Option (Grid 11) := box36647_1_gram260_run8Rows.map Grid.ofRows
private theorem box36647_1_gram260_run8_eq : (box36647_1_gram260_run0.bind (run row36647Orientation.signs 3 0x215091547154)) = box36647_1_gram260_run8 := by decide +kernel

private theorem box36647_1_gram260_run : box36647_1_gram230_right.bind (run row36647Orientation.signs 11 0x215091547154954150419154a4517451405195415041) = box36647_1_gram260_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x215091547154954150419154a4517451405195415041 box36647_1_gram260_run0_eq (box36647_1_gram260_run8_eq)

private def box36647_1_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram260_run8 0 0 4 6 (-143241407212878) false).map Grid.toRows)
private def box36647_1_gram260_left : Option (Grid 11) := box36647_1_gram260_leftRows.map Grid.ofRows
private theorem box36647_1_gram260_left_eq : splitChild? row36647Orientation.signs box36647_1_gram260_run8 0 0 4 6 (-143241407212878) false = box36647_1_gram260_left := by decide +kernel

private def box36647_1_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram260_run8 0 0 4 6 (-143241407212878) true).map Grid.toRows)
private def box36647_1_gram260_right : Option (Grid 11) := box36647_1_gram260_rightRows.map Grid.ofRows
private theorem box36647_1_gram260_right_eq : splitChild? row36647Orientation.signs box36647_1_gram260_run8 0 0 4 6 (-143241407212878) true = box36647_1_gram260_right := by decide +kernel

private def box36647_1_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram260_left.bind (run row36647Orientation.signs 2 0xa49686a4))).map Grid.toRows)
private def box36647_1_gram261_run0 : Option (Grid 11) := box36647_1_gram261_run0Rows.map Grid.ofRows
private theorem box36647_1_gram261_run0_eq : (box36647_1_gram260_left.bind (run row36647Orientation.signs 2 0xa49686a4)) = box36647_1_gram261_run0 := by decide +kernel

private theorem box36647_1_gram261_run : box36647_1_gram260_left.bind (run row36647Orientation.signs 2 0xa49686a4) = box36647_1_gram261_run0 :=
  box36647_1_gram261_run0_eq

private def box36647_1_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram261_run0 0 0 5 6 (39569293513950) false).map Grid.toRows)
private def box36647_1_gram261_left : Option (Grid 11) := box36647_1_gram261_leftRows.map Grid.ofRows
private theorem box36647_1_gram261_left_eq : splitChild? row36647Orientation.signs box36647_1_gram261_run0 0 0 5 6 (39569293513950) false = box36647_1_gram261_left := by decide +kernel

private def box36647_1_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram261_run0 0 0 5 6 (39569293513950) true).map Grid.toRows)
private def box36647_1_gram261_right : Option (Grid 11) := box36647_1_gram261_rightRows.map Grid.ofRows
private theorem box36647_1_gram261_right_eq : splitChild? row36647Orientation.signs box36647_1_gram261_run0 0 0 5 6 (39569293513950) true = box36647_1_gram261_right := by decide +kernel

private def box36647_1_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram261_left.bind (run row36647Orientation.signs 8 0x749676947496769465a2a06261a5a26576526052))).map Grid.toRows)
private def box36647_1_gram262_run0 : Option (Grid 11) := box36647_1_gram262_run0Rows.map Grid.ofRows
private theorem box36647_1_gram262_run0_eq : (box36647_1_gram261_left.bind (run row36647Orientation.signs 8 0x749676947496769465a2a06261a5a26576526052)) = box36647_1_gram262_run0 := by decide +kernel

private def box36647_1_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram262_run0.bind (run row36647Orientation.signs 2 0x74967694))).map Grid.toRows)
private def box36647_1_gram262_run8 : Option (Grid 11) := box36647_1_gram262_run8Rows.map Grid.ofRows
private theorem box36647_1_gram262_run8_eq : (box36647_1_gram262_run0.bind (run row36647Orientation.signs 2 0x74967694)) = box36647_1_gram262_run8 := by decide +kernel

private theorem box36647_1_gram262_run : box36647_1_gram261_left.bind (run row36647Orientation.signs 10 0x749676947496769465a2a06261a5a26576526052) = box36647_1_gram262_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x749676947496769465a2a06261a5a26576526052 box36647_1_gram262_run0_eq (box36647_1_gram262_run8_eq)

private def box36647_1_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram262_run8 0 0 4 5 (169159435637610) false).map Grid.toRows)
private def box36647_1_gram262_left : Option (Grid 11) := box36647_1_gram262_leftRows.map Grid.ofRows
private theorem box36647_1_gram262_left_eq : splitChild? row36647Orientation.signs box36647_1_gram262_run8 0 0 4 5 (169159435637610) false = box36647_1_gram262_left := by decide +kernel

private def box36647_1_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram262_run8 0 0 4 5 (169159435637610) true).map Grid.toRows)
private def box36647_1_gram262_right : Option (Grid 11) := box36647_1_gram262_rightRows.map Grid.ofRows
private theorem box36647_1_gram262_right_eq : splitChild? row36647Orientation.signs box36647_1_gram262_run8 0 0 4 5 (169159435637610) true = box36647_1_gram262_right := by decide +kernel

private def box36647_1_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram262_left.bind (run row36647Orientation.signs 2 0x61949154))).map Grid.toRows)
private def box36647_1_gram263_run0 : Option (Grid 11) := box36647_1_gram263_run0Rows.map Grid.ofRows
private theorem box36647_1_gram263_run0_eq : (box36647_1_gram262_left.bind (run row36647Orientation.signs 2 0x61949154)) = box36647_1_gram263_run0 := by decide +kernel

private theorem box36647_1_gram263_run : box36647_1_gram262_left.bind (run row36647Orientation.signs 2 0x61949154) = box36647_1_gram263_run0 :=
  box36647_1_gram263_run0_eq

private def box36647_1_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram263_run0 0 0 4 6 (-169159435637610) false).map Grid.toRows)
private def box36647_1_gram263_left : Option (Grid 11) := box36647_1_gram263_leftRows.map Grid.ofRows
private theorem box36647_1_gram263_left_eq : splitChild? row36647Orientation.signs box36647_1_gram263_run0 0 0 4 6 (-169159435637610) false = box36647_1_gram263_left := by decide +kernel

private def box36647_1_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram263_run0 0 0 4 6 (-169159435637610) true).map Grid.toRows)
private def box36647_1_gram263_right : Option (Grid 11) := box36647_1_gram263_rightRows.map Grid.ofRows
private theorem box36647_1_gram263_right_eq : splitChild? row36647Orientation.signs box36647_1_gram263_run0 0 0 4 6 (-169159435637610) true = box36647_1_gram263_right := by decide +kernel

private def box36647_1_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram263_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042425182a992a682a674962165769461742174a9649864715440a142a6a4967496a46586a47694))).map Grid.toRows)
private def box36647_1_gram264_run0 : Option (Grid 11) := box36647_1_gram264_run0Rows.map Grid.ofRows
private theorem box36647_1_gram264_run0_eq : (box36647_1_gram263_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042425182a992a682a674962165769461742174a9649864715440a142a6a4967496a46586a47694)) = box36647_1_gram264_run0 := by decide +kernel

private def box36647_1_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram264_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042425182a992a682a674962165769461742174a9649864))).map Grid.toRows)
private def box36647_1_gram264_run8 : Option (Grid 11) := box36647_1_gram264_run8Rows.map Grid.ofRows
private theorem box36647_1_gram264_run8_eq : (box36647_1_gram264_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042425182a992a682a674962165769461742174a9649864)) = box36647_1_gram264_run8 := by decide +kernel

private def box36647_1_gram264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram264_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042425182a992a6))).map Grid.toRows)
private def box36647_1_gram264_run16 : Option (Grid 11) := box36647_1_gram264_run16Rows.map Grid.ofRows
private theorem box36647_1_gram264_run16_eq : (box36647_1_gram264_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042425182a992a6)) = box36647_1_gram264_run16 := by decide +kernel

private def box36647_1_gram264_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram264_run16.bind (run row36647Orientation.signs 1 0x40a8))).map Grid.toRows)
private def box36647_1_gram264_run24 : Option (Grid 11) := box36647_1_gram264_run24Rows.map Grid.ofRows
private theorem box36647_1_gram264_run24_eq : (box36647_1_gram264_run16.bind (run row36647Orientation.signs 1 0x40a8)) = box36647_1_gram264_run24 := by decide +kernel

private theorem box36647_1_gram264_run : box36647_1_gram263_left.bind (run row36647Orientation.signs 25 0x40a8a08480738742a0427042425182a992a682a674962165769461742174a9649864715440a142a6a4967496a46586a47694) = box36647_1_gram264_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x40a8a08480738742a0427042425182a992a682a674962165769461742174a9649864715440a142a6a4967496a46586a47694 box36647_1_gram264_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x40a8a08480738742a0427042425182a992a682a674962165769461742174a9649864 box36647_1_gram264_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x40a8a08480738742a0427042425182a992a6 box36647_1_gram264_run16_eq (box36647_1_gram264_run24_eq)))

def box36647_1_gram264 : Tree 11 := .close 25 0x40a8a08480738742a0427042425182a992a682a674962165769461742174a9649864715440a142a6a4967496a46586a47694
private theorem box36647_1_gram264_checked : box36647_1_gram264.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram263_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram264_run (by decide +kernel)

private def box36647_1_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram263_right.bind (run row36647Orientation.signs 4 0x5164615461949164))).map Grid.toRows)
private def box36647_1_gram265_run0 : Option (Grid 11) := box36647_1_gram265_run0Rows.map Grid.ofRows
private theorem box36647_1_gram265_run0_eq : (box36647_1_gram263_right.bind (run row36647Orientation.signs 4 0x5164615461949164)) = box36647_1_gram265_run0 := by decide +kernel

private theorem box36647_1_gram265_run : box36647_1_gram263_right.bind (run row36647Orientation.signs 4 0x5164615461949164) = box36647_1_gram265_run0 :=
  box36647_1_gram265_run0_eq

def box36647_1_gram265 : Tree 11 := .close 4 0x5164615461949164
private theorem box36647_1_gram265_checked : box36647_1_gram265.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram263_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram265_run (by decide +kernel)

def box36647_1_gram263 : Tree 11 := .split 2 0x61949154 4 6 (-169159435637610) box36647_1_gram264 box36647_1_gram265
private theorem box36647_1_gram263_checked : box36647_1_gram263.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram262_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram263_run box36647_1_gram263_left_eq box36647_1_gram263_right_eq box36647_1_gram264_checked box36647_1_gram265_checked

private def box36647_1_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram262_right.bind (run row36647Orientation.signs 8 0x9173719231929372917293a172919271a961312032106197219792a6716591a47691a9613140619791a47694a964715440a1a4517451))).map Grid.toRows)
private def box36647_1_gram266_run0 : Option (Grid 11) := box36647_1_gram266_run0Rows.map Grid.ofRows
private theorem box36647_1_gram266_run0_eq : (box36647_1_gram262_right.bind (run row36647Orientation.signs 8 0x9173719231929372917293a172919271a961312032106197219792a6716591a47691a9613140619791a47694a964715440a1a4517451)) = box36647_1_gram266_run0 := by decide +kernel

private def box36647_1_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram266_run0.bind (run row36647Orientation.signs 8 0x9173719231929372917293a172919271a961312032106197219792a6716591a47691a9613140))).map Grid.toRows)
private def box36647_1_gram266_run8 : Option (Grid 11) := box36647_1_gram266_run8Rows.map Grid.ofRows
private theorem box36647_1_gram266_run8_eq : (box36647_1_gram266_run0.bind (run row36647Orientation.signs 8 0x9173719231929372917293a172919271a961312032106197219792a6716591a47691a9613140)) = box36647_1_gram266_run8 := by decide +kernel

private def box36647_1_gram266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram266_run8.bind (run row36647Orientation.signs 8 0x9173719231929372917293a172919271a96131203210))).map Grid.toRows)
private def box36647_1_gram266_run16 : Option (Grid 11) := box36647_1_gram266_run16Rows.map Grid.ofRows
private theorem box36647_1_gram266_run16_eq : (box36647_1_gram266_run8.bind (run row36647Orientation.signs 8 0x9173719231929372917293a172919271a96131203210)) = box36647_1_gram266_run16 := by decide +kernel

private def box36647_1_gram266_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram266_run16.bind (run row36647Orientation.signs 3 0x917371923192))).map Grid.toRows)
private def box36647_1_gram266_run24 : Option (Grid 11) := box36647_1_gram266_run24Rows.map Grid.ofRows
private theorem box36647_1_gram266_run24_eq : (box36647_1_gram266_run16.bind (run row36647Orientation.signs 3 0x917371923192)) = box36647_1_gram266_run24 := by decide +kernel

private theorem box36647_1_gram266_run : box36647_1_gram262_right.bind (run row36647Orientation.signs 27 0x9173719231929372917293a172919271a961312032106197219792a6716591a47691a9613140619791a47694a964715440a1a4517451) = box36647_1_gram266_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x9173719231929372917293a172919271a961312032106197219792a6716591a47691a9613140619791a47694a964715440a1a4517451 box36647_1_gram266_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x9173719231929372917293a172919271a961312032106197219792a6716591a47691a9613140 box36647_1_gram266_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x9173719231929372917293a172919271a96131203210 box36647_1_gram266_run16_eq (box36647_1_gram266_run24_eq)))

def box36647_1_gram266 : Tree 11 := .close 27 0x9173719231929372917293a172919271a961312032106197219792a6716591a47691a9613140619791a47694a964715440a1a4517451
private theorem box36647_1_gram266_checked : box36647_1_gram266.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram262_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram266_run (by decide +kernel)

def box36647_1_gram262 : Tree 11 := .split 10 0x749676947496769465a2a06261a5a26576526052 4 5 (169159435637610) box36647_1_gram263 box36647_1_gram266
private theorem box36647_1_gram262_checked : box36647_1_gram262.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram261_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram262_run box36647_1_gram262_left_eq box36647_1_gram262_right_eq box36647_1_gram263_checked box36647_1_gram266_checked

private def box36647_1_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram261_right.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_1_gram267_run0 : Option (Grid 11) := box36647_1_gram267_run0Rows.map Grid.ofRows
private theorem box36647_1_gram267_run0_eq : (box36647_1_gram261_right.bind (run row36647Orientation.signs 1 0x6152)) = box36647_1_gram267_run0 := by decide +kernel

private theorem box36647_1_gram267_run : box36647_1_gram261_right.bind (run row36647Orientation.signs 1 0x6152) = box36647_1_gram267_run0 :=
  box36647_1_gram267_run0_eq

private def box36647_1_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram267_run0 0 0 4 5 (169159435637610) false).map Grid.toRows)
private def box36647_1_gram267_left : Option (Grid 11) := box36647_1_gram267_leftRows.map Grid.ofRows
private theorem box36647_1_gram267_left_eq : splitChild? row36647Orientation.signs box36647_1_gram267_run0 0 0 4 5 (169159435637610) false = box36647_1_gram267_left := by decide +kernel

private def box36647_1_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram267_run0 0 0 4 5 (169159435637610) true).map Grid.toRows)
private def box36647_1_gram267_right : Option (Grid 11) := box36647_1_gram267_rightRows.map Grid.ofRows
private theorem box36647_1_gram267_right_eq : splitChild? row36647Orientation.signs box36647_1_gram267_run0 0 0 4 5 (169159435637610) true = box36647_1_gram267_right := by decide +kernel

private def box36647_1_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram267_left.bind (run row36647Orientation.signs 6 0x915471547451954191547154))).map Grid.toRows)
private def box36647_1_gram268_run0 : Option (Grid 11) := box36647_1_gram268_run0Rows.map Grid.ofRows
private theorem box36647_1_gram268_run0_eq : (box36647_1_gram267_left.bind (run row36647Orientation.signs 6 0x915471547451954191547154)) = box36647_1_gram268_run0 := by decide +kernel

private theorem box36647_1_gram268_run : box36647_1_gram267_left.bind (run row36647Orientation.signs 6 0x915471547451954191547154) = box36647_1_gram268_run0 :=
  box36647_1_gram268_run0_eq

private def box36647_1_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram268_run0 0 0 4 6 (-169159435637610) false).map Grid.toRows)
private def box36647_1_gram268_left : Option (Grid 11) := box36647_1_gram268_leftRows.map Grid.ofRows
private theorem box36647_1_gram268_left_eq : splitChild? row36647Orientation.signs box36647_1_gram268_run0 0 0 4 6 (-169159435637610) false = box36647_1_gram268_left := by decide +kernel

private def box36647_1_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram268_run0 0 0 4 6 (-169159435637610) true).map Grid.toRows)
private def box36647_1_gram268_right : Option (Grid 11) := box36647_1_gram268_rightRows.map Grid.ofRows
private theorem box36647_1_gram268_right_eq : splitChild? row36647Orientation.signs box36647_1_gram268_run0 0 0 4 6 (-169159435637610) true = box36647_1_gram268_right := by decide +kernel

private def box36647_1_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram268_left.bind (run row36647Orientation.signs 8 0x91a4715421a67496a475a7917691a96161847154615281a921a6749686a491a476946184a96481a9a496749691a47694a96498648654))).map Grid.toRows)
private def box36647_1_gram269_run0 : Option (Grid 11) := box36647_1_gram269_run0Rows.map Grid.ofRows
private theorem box36647_1_gram269_run0_eq : (box36647_1_gram268_left.bind (run row36647Orientation.signs 8 0x91a4715421a67496a475a7917691a96161847154615281a921a6749686a491a476946184a96481a9a496749691a47694a96498648654)) = box36647_1_gram269_run0 := by decide +kernel

private def box36647_1_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram269_run0.bind (run row36647Orientation.signs 8 0x91a4715421a67496a475a7917691a96161847154615281a921a6749686a491a476946184a964))).map Grid.toRows)
private def box36647_1_gram269_run8 : Option (Grid 11) := box36647_1_gram269_run8Rows.map Grid.ofRows
private theorem box36647_1_gram269_run8_eq : (box36647_1_gram269_run0.bind (run row36647Orientation.signs 8 0x91a4715421a67496a475a7917691a96161847154615281a921a6749686a491a476946184a964)) = box36647_1_gram269_run8 := by decide +kernel

private def box36647_1_gram269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram269_run8.bind (run row36647Orientation.signs 8 0x91a4715421a67496a475a7917691a961618471546152))).map Grid.toRows)
private def box36647_1_gram269_run16 : Option (Grid 11) := box36647_1_gram269_run16Rows.map Grid.ofRows
private theorem box36647_1_gram269_run16_eq : (box36647_1_gram269_run8.bind (run row36647Orientation.signs 8 0x91a4715421a67496a475a7917691a961618471546152)) = box36647_1_gram269_run16 := by decide +kernel

private def box36647_1_gram269_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram269_run16.bind (run row36647Orientation.signs 3 0x91a4715421a6))).map Grid.toRows)
private def box36647_1_gram269_run24 : Option (Grid 11) := box36647_1_gram269_run24Rows.map Grid.ofRows
private theorem box36647_1_gram269_run24_eq : (box36647_1_gram269_run16.bind (run row36647Orientation.signs 3 0x91a4715421a6)) = box36647_1_gram269_run24 := by decide +kernel

private theorem box36647_1_gram269_run : box36647_1_gram268_left.bind (run row36647Orientation.signs 27 0x91a4715421a67496a475a7917691a96161847154615281a921a6749686a491a476946184a96481a9a496749691a47694a96498648654) = box36647_1_gram269_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x91a4715421a67496a475a7917691a96161847154615281a921a6749686a491a476946184a96481a9a496749691a47694a96498648654 box36647_1_gram269_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x91a4715421a67496a475a7917691a96161847154615281a921a6749686a491a476946184a964 box36647_1_gram269_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x91a4715421a67496a475a7917691a961618471546152 box36647_1_gram269_run16_eq (box36647_1_gram269_run24_eq)))

private def box36647_1_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram269_run24 0 0 5 6 (65487321938682) false).map Grid.toRows)
private def box36647_1_gram269_left : Option (Grid 11) := box36647_1_gram269_leftRows.map Grid.ofRows
private theorem box36647_1_gram269_left_eq : splitChild? row36647Orientation.signs box36647_1_gram269_run24 0 0 5 6 (65487321938682) false = box36647_1_gram269_left := by decide +kernel

private def box36647_1_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram269_run24 0 0 5 6 (65487321938682) true).map Grid.toRows)
private def box36647_1_gram269_right : Option (Grid 11) := box36647_1_gram269_rightRows.map Grid.ofRows
private theorem box36647_1_gram269_right_eq : splitChild? row36647Orientation.signs box36647_1_gram269_run24 0 0 5 6 (65487321938682) true = box36647_1_gram269_right := by decide +kernel

private def box36647_1_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram269_left.bind (run row36647Orientation.signs 8 0x873282303210319782a68765716593a186917691312032107165216561527691a961854131203210))).map Grid.toRows)
private def box36647_1_gram270_run0 : Option (Grid 11) := box36647_1_gram270_run0Rows.map Grid.ofRows
private theorem box36647_1_gram270_run0_eq : (box36647_1_gram269_left.bind (run row36647Orientation.signs 8 0x873282303210319782a68765716593a186917691312032107165216561527691a961854131203210)) = box36647_1_gram270_run0 := by decide +kernel

private def box36647_1_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram270_run0.bind (run row36647Orientation.signs 8 0x873282303210319782a68765716593a18691769131203210))).map Grid.toRows)
private def box36647_1_gram270_run8 : Option (Grid 11) := box36647_1_gram270_run8Rows.map Grid.ofRows
private theorem box36647_1_gram270_run8_eq : (box36647_1_gram270_run0.bind (run row36647Orientation.signs 8 0x873282303210319782a68765716593a18691769131203210)) = box36647_1_gram270_run8 := by decide +kernel

private def box36647_1_gram270_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram270_run8.bind (run row36647Orientation.signs 4 0x8732823032103197))).map Grid.toRows)
private def box36647_1_gram270_run16 : Option (Grid 11) := box36647_1_gram270_run16Rows.map Grid.ofRows
private theorem box36647_1_gram270_run16_eq : (box36647_1_gram270_run8.bind (run row36647Orientation.signs 4 0x8732823032103197)) = box36647_1_gram270_run16 := by decide +kernel

private theorem box36647_1_gram270_run : box36647_1_gram269_left.bind (run row36647Orientation.signs 20 0x873282303210319782a68765716593a186917691312032107165216561527691a961854131203210) = box36647_1_gram270_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x873282303210319782a68765716593a186917691312032107165216561527691a961854131203210 box36647_1_gram270_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x873282303210319782a68765716593a18691769131203210 box36647_1_gram270_run8_eq (box36647_1_gram270_run16_eq))

def box36647_1_gram270 : Tree 11 := .close 20 0x873282303210319782a68765716593a186917691312032107165216561527691a961854131203210
private theorem box36647_1_gram270_checked : box36647_1_gram270.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram269_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram270_run (by decide +kernel)

private def box36647_1_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram269_right.bind (run row36647Orientation.signs 8 0x873232103184437287423120321081a982a642a6749676a572a5a265216591648654825461527691425131203210))).map Grid.toRows)
private def box36647_1_gram271_run0 : Option (Grid 11) := box36647_1_gram271_run0Rows.map Grid.ofRows
private theorem box36647_1_gram271_run0_eq : (box36647_1_gram269_right.bind (run row36647Orientation.signs 8 0x873232103184437287423120321081a982a642a6749676a572a5a265216591648654825461527691425131203210)) = box36647_1_gram271_run0 := by decide +kernel

private def box36647_1_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram271_run0.bind (run row36647Orientation.signs 8 0x873232103184437287423120321081a982a642a6749676a572a5a2652165))).map Grid.toRows)
private def box36647_1_gram271_run8 : Option (Grid 11) := box36647_1_gram271_run8Rows.map Grid.ofRows
private theorem box36647_1_gram271_run8_eq : (box36647_1_gram271_run0.bind (run row36647Orientation.signs 8 0x873232103184437287423120321081a982a642a6749676a572a5a2652165)) = box36647_1_gram271_run8 := by decide +kernel

private def box36647_1_gram271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram271_run8.bind (run row36647Orientation.signs 7 0x8732321031844372874231203210))).map Grid.toRows)
private def box36647_1_gram271_run16 : Option (Grid 11) := box36647_1_gram271_run16Rows.map Grid.ofRows
private theorem box36647_1_gram271_run16_eq : (box36647_1_gram271_run8.bind (run row36647Orientation.signs 7 0x8732321031844372874231203210)) = box36647_1_gram271_run16 := by decide +kernel

private theorem box36647_1_gram271_run : box36647_1_gram269_right.bind (run row36647Orientation.signs 23 0x873232103184437287423120321081a982a642a6749676a572a5a265216591648654825461527691425131203210) = box36647_1_gram271_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x873232103184437287423120321081a982a642a6749676a572a5a265216591648654825461527691425131203210 box36647_1_gram271_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x873232103184437287423120321081a982a642a6749676a572a5a2652165 box36647_1_gram271_run8_eq (box36647_1_gram271_run16_eq))

def box36647_1_gram271 : Tree 11 := .close 23 0x873232103184437287423120321081a982a642a6749676a572a5a265216591648654825461527691425131203210
private theorem box36647_1_gram271_checked : box36647_1_gram271.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram269_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram271_run (by decide +kernel)

def box36647_1_gram269 : Tree 11 := .split 27 0x91a4715421a67496a475a7917691a96161847154615281a921a6749686a491a476946184a96481a9a496749691a47694a96498648654 5 6 (65487321938682) box36647_1_gram270 box36647_1_gram271
private theorem box36647_1_gram269_checked : box36647_1_gram269.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram268_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram269_run box36647_1_gram269_left_eq box36647_1_gram269_right_eq box36647_1_gram270_checked box36647_1_gram271_checked

private def box36647_1_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram268_right.bind (run row36647Orientation.signs 8 0x6543538243826372437285326532769185415341321081a963a843a85397319795a682a6749642969276716586a492a491a48254637293a17691a391a961a46142513120321021a671659164615276913120321021a691a461846152a96181a921a691a476946194a9649864))).map Grid.toRows)
private def box36647_1_gram272_run0 : Option (Grid 11) := box36647_1_gram272_run0Rows.map Grid.ofRows
private theorem box36647_1_gram272_run0_eq : (box36647_1_gram268_right.bind (run row36647Orientation.signs 8 0x6543538243826372437285326532769185415341321081a963a843a85397319795a682a6749642969276716586a492a491a48254637293a17691a391a961a46142513120321021a671659164615276913120321021a691a461846152a96181a921a691a476946194a9649864)) = box36647_1_gram272_run0 := by decide +kernel

private def box36647_1_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram272_run0.bind (run row36647Orientation.signs 8 0x6543538243826372437285326532769185415341321081a963a843a85397319795a682a6749642969276716586a492a491a48254637293a17691a391a961a46142513120321021a671659164615276913120321021a691a461846152))).map Grid.toRows)
private def box36647_1_gram272_run8 : Option (Grid 11) := box36647_1_gram272_run8Rows.map Grid.ofRows
private theorem box36647_1_gram272_run8_eq : (box36647_1_gram272_run0.bind (run row36647Orientation.signs 8 0x6543538243826372437285326532769185415341321081a963a843a85397319795a682a6749642969276716586a492a491a48254637293a17691a391a961a46142513120321021a671659164615276913120321021a691a461846152)) = box36647_1_gram272_run8 := by decide +kernel

private def box36647_1_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram272_run8.bind (run row36647Orientation.signs 8 0x6543538243826372437285326532769185415341321081a963a843a85397319795a682a6749642969276716586a492a491a48254637293a17691a391a961a46142513120321021a671659164))).map Grid.toRows)
private def box36647_1_gram272_run16 : Option (Grid 11) := box36647_1_gram272_run16Rows.map Grid.ofRows
private theorem box36647_1_gram272_run16_eq : (box36647_1_gram272_run8.bind (run row36647Orientation.signs 8 0x6543538243826372437285326532769185415341321081a963a843a85397319795a682a6749642969276716586a492a491a48254637293a17691a391a961a46142513120321021a671659164)) = box36647_1_gram272_run16 := by decide +kernel

private def box36647_1_gram272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram272_run16.bind (run row36647Orientation.signs 8 0x6543538243826372437285326532769185415341321081a963a843a85397319795a682a6749642969276716586a492a491a48254637293a17691a391))).map Grid.toRows)
private def box36647_1_gram272_run24 : Option (Grid 11) := box36647_1_gram272_run24Rows.map Grid.ofRows
private theorem box36647_1_gram272_run24_eq : (box36647_1_gram272_run16.bind (run row36647Orientation.signs 8 0x6543538243826372437285326532769185415341321081a963a843a85397319795a682a6749642969276716586a492a491a48254637293a17691a391)) = box36647_1_gram272_run24 := by decide +kernel

private def box36647_1_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram272_run24.bind (run row36647Orientation.signs 8 0x6543538243826372437285326532769185415341321081a963a843a85397319795a682a67496429692767165))).map Grid.toRows)
private def box36647_1_gram272_run32 : Option (Grid 11) := box36647_1_gram272_run32Rows.map Grid.ofRows
private theorem box36647_1_gram272_run32_eq : (box36647_1_gram272_run24.bind (run row36647Orientation.signs 8 0x6543538243826372437285326532769185415341321081a963a843a85397319795a682a67496429692767165)) = box36647_1_gram272_run32 := by decide +kernel

private def box36647_1_gram272_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram272_run32.bind (run row36647Orientation.signs 8 0x6543538243826372437285326532769185415341321081a963a843a8))).map Grid.toRows)
private def box36647_1_gram272_run40 : Option (Grid 11) := box36647_1_gram272_run40Rows.map Grid.ofRows
private theorem box36647_1_gram272_run40_eq : (box36647_1_gram272_run32.bind (run row36647Orientation.signs 8 0x6543538243826372437285326532769185415341321081a963a843a8)) = box36647_1_gram272_run40 := by decide +kernel

private def box36647_1_gram272_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram272_run40.bind (run row36647Orientation.signs 6 0x654353824382637243728532))).map Grid.toRows)
private def box36647_1_gram272_run48 : Option (Grid 11) := box36647_1_gram272_run48Rows.map Grid.ofRows
private theorem box36647_1_gram272_run48_eq : (box36647_1_gram272_run40.bind (run row36647Orientation.signs 6 0x654353824382637243728532)) = box36647_1_gram272_run48 := by decide +kernel

private theorem box36647_1_gram272_run : box36647_1_gram268_right.bind (run row36647Orientation.signs 54 0x6543538243826372437285326532769185415341321081a963a843a85397319795a682a6749642969276716586a492a491a48254637293a17691a391a961a46142513120321021a671659164615276913120321021a691a461846152a96181a921a691a476946194a9649864) = box36647_1_gram272_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x6543538243826372437285326532769185415341321081a963a843a85397319795a682a6749642969276716586a492a491a48254637293a17691a391a961a46142513120321021a671659164615276913120321021a691a461846152a96181a921a691a476946194a9649864 box36647_1_gram272_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x6543538243826372437285326532769185415341321081a963a843a85397319795a682a6749642969276716586a492a491a48254637293a17691a391a961a46142513120321021a671659164615276913120321021a691a461846152 box36647_1_gram272_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x6543538243826372437285326532769185415341321081a963a843a85397319795a682a6749642969276716586a492a491a48254637293a17691a391a961a46142513120321021a671659164 box36647_1_gram272_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x6543538243826372437285326532769185415341321081a963a843a85397319795a682a6749642969276716586a492a491a48254637293a17691a391 box36647_1_gram272_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x6543538243826372437285326532769185415341321081a963a843a85397319795a682a67496429692767165 box36647_1_gram272_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x6543538243826372437285326532769185415341321081a963a843a8 box36647_1_gram272_run40_eq (box36647_1_gram272_run48_eq))))))

def box36647_1_gram272 : Tree 11 := .close 54 0x6543538243826372437285326532769185415341321081a963a843a85397319795a682a6749642969276716586a492a491a48254637293a17691a391a961a46142513120321021a671659164615276913120321021a691a461846152a96181a921a691a476946194a9649864
private theorem box36647_1_gram272_checked : box36647_1_gram272.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram268_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram272_run (by decide +kernel)

def box36647_1_gram268 : Tree 11 := .split 6 0x915471547451954191547154 4 6 (-169159435637610) box36647_1_gram269 box36647_1_gram272
private theorem box36647_1_gram268_checked : box36647_1_gram268.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram267_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram268_run box36647_1_gram268_left_eq box36647_1_gram268_right_eq box36647_1_gram269_checked box36647_1_gram272_checked

private def box36647_1_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram267_right.bind (run row36647Orientation.signs 8 0x7496a47571547691745174967154a79176917451715474517496769171547451749661846152769181a921a691a4618471546152a961745181a921a691a461847154a96181a991a46194a964986486549154a45174519541))).map Grid.toRows)
private def box36647_1_gram273_run0 : Option (Grid 11) := box36647_1_gram273_run0Rows.map Grid.ofRows
private theorem box36647_1_gram273_run0_eq : (box36647_1_gram267_right.bind (run row36647Orientation.signs 8 0x7496a47571547691745174967154a79176917451715474517496769171547451749661846152769181a921a691a4618471546152a961745181a921a691a461847154a96181a991a46194a964986486549154a45174519541)) = box36647_1_gram273_run0 := by decide +kernel

private def box36647_1_gram273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram273_run0.bind (run row36647Orientation.signs 8 0x7496a47571547691745174967154a79176917451715474517496769171547451749661846152769181a921a691a4618471546152a961745181a921a691a461847154a96181a991a4))).map Grid.toRows)
private def box36647_1_gram273_run8 : Option (Grid 11) := box36647_1_gram273_run8Rows.map Grid.ofRows
private theorem box36647_1_gram273_run8_eq : (box36647_1_gram273_run0.bind (run row36647Orientation.signs 8 0x7496a47571547691745174967154a79176917451715474517496769171547451749661846152769181a921a691a4618471546152a961745181a921a691a461847154a96181a991a4)) = box36647_1_gram273_run8 := by decide +kernel

private def box36647_1_gram273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram273_run8.bind (run row36647Orientation.signs 8 0x7496a47571547691745174967154a79176917451715474517496769171547451749661846152769181a921a691a4618471546152a9617451))).map Grid.toRows)
private def box36647_1_gram273_run16 : Option (Grid 11) := box36647_1_gram273_run16Rows.map Grid.ofRows
private theorem box36647_1_gram273_run16_eq : (box36647_1_gram273_run8.bind (run row36647Orientation.signs 8 0x7496a47571547691745174967154a79176917451715474517496769171547451749661846152769181a921a691a4618471546152a9617451)) = box36647_1_gram273_run16 := by decide +kernel

private def box36647_1_gram273_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram273_run16.bind (run row36647Orientation.signs 8 0x7496a47571547691745174967154a791769174517154745174967691715474517496618461527691))).map Grid.toRows)
private def box36647_1_gram273_run24 : Option (Grid 11) := box36647_1_gram273_run24Rows.map Grid.ofRows
private theorem box36647_1_gram273_run24_eq : (box36647_1_gram273_run16.bind (run row36647Orientation.signs 8 0x7496a47571547691745174967154a791769174517154745174967691715474517496618461527691)) = box36647_1_gram273_run24 := by decide +kernel

private def box36647_1_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram273_run24.bind (run row36647Orientation.signs 8 0x7496a47571547691745174967154a7917691745171547451))).map Grid.toRows)
private def box36647_1_gram273_run32 : Option (Grid 11) := box36647_1_gram273_run32Rows.map Grid.ofRows
private theorem box36647_1_gram273_run32_eq : (box36647_1_gram273_run24.bind (run row36647Orientation.signs 8 0x7496a47571547691745174967154a7917691745171547451)) = box36647_1_gram273_run32 := by decide +kernel

private def box36647_1_gram273_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram273_run32.bind (run row36647Orientation.signs 4 0x7496a47571547691))).map Grid.toRows)
private def box36647_1_gram273_run40 : Option (Grid 11) := box36647_1_gram273_run40Rows.map Grid.ofRows
private theorem box36647_1_gram273_run40_eq : (box36647_1_gram273_run32.bind (run row36647Orientation.signs 4 0x7496a47571547691)) = box36647_1_gram273_run40 := by decide +kernel

private theorem box36647_1_gram273_run : box36647_1_gram267_right.bind (run row36647Orientation.signs 44 0x7496a47571547691745174967154a79176917451715474517496769171547451749661846152769181a921a691a4618471546152a961745181a921a691a461847154a96181a991a46194a964986486549154a45174519541) = box36647_1_gram273_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x7496a47571547691745174967154a79176917451715474517496769171547451749661846152769181a921a691a4618471546152a961745181a921a691a461847154a96181a991a46194a964986486549154a45174519541 box36647_1_gram273_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x7496a47571547691745174967154a79176917451715474517496769171547451749661846152769181a921a691a4618471546152a961745181a921a691a461847154a96181a991a4 box36647_1_gram273_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x7496a47571547691745174967154a79176917451715474517496769171547451749661846152769181a921a691a4618471546152a9617451 box36647_1_gram273_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x7496a47571547691745174967154a791769174517154745174967691715474517496618461527691 box36647_1_gram273_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x7496a47571547691745174967154a7917691745171547451 box36647_1_gram273_run32_eq (box36647_1_gram273_run40_eq)))))

private def box36647_1_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram273_run40 0 0 4 6 (-169159435637610) false).map Grid.toRows)
private def box36647_1_gram273_left : Option (Grid 11) := box36647_1_gram273_leftRows.map Grid.ofRows
private theorem box36647_1_gram273_left_eq : splitChild? row36647Orientation.signs box36647_1_gram273_run40 0 0 4 6 (-169159435637610) false = box36647_1_gram273_left := by decide +kernel

private def box36647_1_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram273_run40 0 0 4 6 (-169159435637610) true).map Grid.toRows)
private def box36647_1_gram273_right : Option (Grid 11) := box36647_1_gram273_rightRows.map Grid.ofRows
private theorem box36647_1_gram273_right_eq : splitChild? row36647Orientation.signs box36647_1_gram273_run40 0 0 4 6 (-169159435637610) true = box36647_1_gram273_right := by decide +kernel

private def box36647_1_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram273_left.bind (run row36647Orientation.signs 8 0x814343824372315242513120321081a9539731977496217642a5719598a495a491a4825495a193a17691a96142513120321082a621a6a496a47591a46184865471547451))).map Grid.toRows)
private def box36647_1_gram274_run0 : Option (Grid 11) := box36647_1_gram274_run0Rows.map Grid.ofRows
private theorem box36647_1_gram274_run0_eq : (box36647_1_gram273_left.bind (run row36647Orientation.signs 8 0x814343824372315242513120321081a9539731977496217642a5719598a495a491a4825495a193a17691a96142513120321082a621a6a496a47591a46184865471547451)) = box36647_1_gram274_run0 := by decide +kernel

private def box36647_1_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram274_run0.bind (run row36647Orientation.signs 8 0x814343824372315242513120321081a9539731977496217642a5719598a495a491a4825495a193a17691a96142513120321082a6))).map Grid.toRows)
private def box36647_1_gram274_run8 : Option (Grid 11) := box36647_1_gram274_run8Rows.map Grid.ofRows
private theorem box36647_1_gram274_run8_eq : (box36647_1_gram274_run0.bind (run row36647Orientation.signs 8 0x814343824372315242513120321081a9539731977496217642a5719598a495a491a4825495a193a17691a96142513120321082a6)) = box36647_1_gram274_run8 := by decide +kernel

private def box36647_1_gram274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram274_run8.bind (run row36647Orientation.signs 8 0x814343824372315242513120321081a9539731977496217642a5719598a495a491a48254))).map Grid.toRows)
private def box36647_1_gram274_run16 : Option (Grid 11) := box36647_1_gram274_run16Rows.map Grid.ofRows
private theorem box36647_1_gram274_run16_eq : (box36647_1_gram274_run8.bind (run row36647Orientation.signs 8 0x814343824372315242513120321081a9539731977496217642a5719598a495a491a48254)) = box36647_1_gram274_run16 := by decide +kernel

private def box36647_1_gram274_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram274_run16.bind (run row36647Orientation.signs 8 0x814343824372315242513120321081a953973197))).map Grid.toRows)
private def box36647_1_gram274_run24 : Option (Grid 11) := box36647_1_gram274_run24Rows.map Grid.ofRows
private theorem box36647_1_gram274_run24_eq : (box36647_1_gram274_run16.bind (run row36647Orientation.signs 8 0x814343824372315242513120321081a953973197)) = box36647_1_gram274_run24 := by decide +kernel

private def box36647_1_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram274_run24.bind (run row36647Orientation.signs 2 0x81434382))).map Grid.toRows)
private def box36647_1_gram274_run32 : Option (Grid 11) := box36647_1_gram274_run32Rows.map Grid.ofRows
private theorem box36647_1_gram274_run32_eq : (box36647_1_gram274_run24.bind (run row36647Orientation.signs 2 0x81434382)) = box36647_1_gram274_run32 := by decide +kernel

private theorem box36647_1_gram274_run : box36647_1_gram273_left.bind (run row36647Orientation.signs 34 0x814343824372315242513120321081a9539731977496217642a5719598a495a491a4825495a193a17691a96142513120321082a621a6a496a47591a46184865471547451) = box36647_1_gram274_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x814343824372315242513120321081a9539731977496217642a5719598a495a491a4825495a193a17691a96142513120321082a621a6a496a47591a46184865471547451 box36647_1_gram274_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x814343824372315242513120321081a9539731977496217642a5719598a495a491a4825495a193a17691a96142513120321082a6 box36647_1_gram274_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x814343824372315242513120321081a9539731977496217642a5719598a495a491a48254 box36647_1_gram274_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x814343824372315242513120321081a953973197 box36647_1_gram274_run24_eq (box36647_1_gram274_run32_eq))))

def box36647_1_gram274 : Tree 11 := .close 34 0x814343824372315242513120321081a9539731977496217642a5719598a495a491a4825495a193a17691a96142513120321082a621a6a496a47591a46184865471547451
private theorem box36647_1_gram274_checked : box36647_1_gram274.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram273_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram274_run (by decide +kernel)

private def box36647_1_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram273_right.bind (run row36647Orientation.signs 8 0x32515321312032105397319795a62176716593a17691a961312032107165216561843120))).map Grid.toRows)
private def box36647_1_gram275_run0 : Option (Grid 11) := box36647_1_gram275_run0Rows.map Grid.ofRows
private theorem box36647_1_gram275_run0_eq : (box36647_1_gram273_right.bind (run row36647Orientation.signs 8 0x32515321312032105397319795a62176716593a17691a961312032107165216561843120)) = box36647_1_gram275_run0 := by decide +kernel

private def box36647_1_gram275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram275_run0.bind (run row36647Orientation.signs 8 0x32515321312032105397319795a62176716593a1))).map Grid.toRows)
private def box36647_1_gram275_run8 : Option (Grid 11) := box36647_1_gram275_run8Rows.map Grid.ofRows
private theorem box36647_1_gram275_run8_eq : (box36647_1_gram275_run0.bind (run row36647Orientation.signs 8 0x32515321312032105397319795a62176716593a1)) = box36647_1_gram275_run8 := by decide +kernel

private def box36647_1_gram275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram275_run8.bind (run row36647Orientation.signs 2 0x32515321))).map Grid.toRows)
private def box36647_1_gram275_run16 : Option (Grid 11) := box36647_1_gram275_run16Rows.map Grid.ofRows
private theorem box36647_1_gram275_run16_eq : (box36647_1_gram275_run8.bind (run row36647Orientation.signs 2 0x32515321)) = box36647_1_gram275_run16 := by decide +kernel

private theorem box36647_1_gram275_run : box36647_1_gram273_right.bind (run row36647Orientation.signs 18 0x32515321312032105397319795a62176716593a17691a961312032107165216561843120) = box36647_1_gram275_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x32515321312032105397319795a62176716593a17691a961312032107165216561843120 box36647_1_gram275_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x32515321312032105397319795a62176716593a1 box36647_1_gram275_run8_eq (box36647_1_gram275_run16_eq))

def box36647_1_gram275 : Tree 11 := .close 18 0x32515321312032105397319795a62176716593a17691a961312032107165216561843120
private theorem box36647_1_gram275_checked : box36647_1_gram275.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram273_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram275_run (by decide +kernel)

def box36647_1_gram273 : Tree 11 := .split 44 0x7496a47571547691745174967154a79176917451715474517496769171547451749661846152769181a921a691a4618471546152a961745181a921a691a461847154a96181a991a46194a964986486549154a45174519541 4 6 (-169159435637610) box36647_1_gram274 box36647_1_gram275
private theorem box36647_1_gram273_checked : box36647_1_gram273.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram267_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram273_run box36647_1_gram273_left_eq box36647_1_gram273_right_eq box36647_1_gram274_checked box36647_1_gram275_checked

def box36647_1_gram267 : Tree 11 := .split 1 0x6152 4 5 (169159435637610) box36647_1_gram268 box36647_1_gram273
private theorem box36647_1_gram267_checked : box36647_1_gram267.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram261_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram267_run box36647_1_gram267_left_eq box36647_1_gram267_right_eq box36647_1_gram268_checked box36647_1_gram273_checked

def box36647_1_gram261 : Tree 11 := .split 2 0xa49686a4 5 6 (39569293513950) box36647_1_gram262 box36647_1_gram267
private theorem box36647_1_gram261_checked : box36647_1_gram261.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram260_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram261_run box36647_1_gram261_left_eq box36647_1_gram261_right_eq box36647_1_gram262_checked box36647_1_gram267_checked

private def box36647_1_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram260_right.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_1_gram276_run0 : Option (Grid 11) := box36647_1_gram276_run0Rows.map Grid.ofRows
private theorem box36647_1_gram276_run0_eq : (box36647_1_gram260_right.bind (run row36647Orientation.signs 1 0x6194)) = box36647_1_gram276_run0 := by decide +kernel

private theorem box36647_1_gram276_run : box36647_1_gram260_right.bind (run row36647Orientation.signs 1 0x6194) = box36647_1_gram276_run0 :=
  box36647_1_gram276_run0_eq

private def box36647_1_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram276_run0 0 0 5 6 (39569293513950) false).map Grid.toRows)
private def box36647_1_gram276_left : Option (Grid 11) := box36647_1_gram276_leftRows.map Grid.ofRows
private theorem box36647_1_gram276_left_eq : splitChild? row36647Orientation.signs box36647_1_gram276_run0 0 0 5 6 (39569293513950) false = box36647_1_gram276_left := by decide +kernel

private def box36647_1_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram276_run0 0 0 5 6 (39569293513950) true).map Grid.toRows)
private def box36647_1_gram276_right : Option (Grid 11) := box36647_1_gram276_rightRows.map Grid.ofRows
private theorem box36647_1_gram276_right_eq : splitChild? row36647Orientation.signs box36647_1_gram276_run0 0 0 5 6 (39569293513950) true = box36647_1_gram276_right := by decide +kernel

private def box36647_1_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram276_left.bind (run row36647Orientation.signs 3 0x65a261a5a265))).map Grid.toRows)
private def box36647_1_gram277_run0 : Option (Grid 11) := box36647_1_gram277_run0Rows.map Grid.ofRows
private theorem box36647_1_gram277_run0_eq : (box36647_1_gram276_left.bind (run row36647Orientation.signs 3 0x65a261a5a265)) = box36647_1_gram277_run0 := by decide +kernel

private theorem box36647_1_gram277_run : box36647_1_gram276_left.bind (run row36647Orientation.signs 3 0x65a261a5a265) = box36647_1_gram277_run0 :=
  box36647_1_gram277_run0_eq

private def box36647_1_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram277_run0 0 0 4 5 (169159435637610) false).map Grid.toRows)
private def box36647_1_gram277_left : Option (Grid 11) := box36647_1_gram277_leftRows.map Grid.ofRows
private theorem box36647_1_gram277_left_eq : splitChild? row36647Orientation.signs box36647_1_gram277_run0 0 0 4 5 (169159435637610) false = box36647_1_gram277_left := by decide +kernel

private def box36647_1_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram277_run0 0 0 4 5 (169159435637610) true).map Grid.toRows)
private def box36647_1_gram277_right : Option (Grid 11) := box36647_1_gram277_rightRows.map Grid.ofRows
private theorem box36647_1_gram277_right_eq : splitChild? row36647Orientation.signs box36647_1_gram277_run0 0 0 4 5 (169159435637610) true = box36647_1_gram277_right := by decide +kernel

private def box36647_1_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram277_left.bind (run row36647Orientation.signs 3 0x619491646154))).map Grid.toRows)
private def box36647_1_gram278_run0 : Option (Grid 11) := box36647_1_gram278_run0Rows.map Grid.ofRows
private theorem box36647_1_gram278_run0_eq : (box36647_1_gram277_left.bind (run row36647Orientation.signs 3 0x619491646154)) = box36647_1_gram278_run0 := by decide +kernel

private theorem box36647_1_gram278_run : box36647_1_gram277_left.bind (run row36647Orientation.signs 3 0x619491646154) = box36647_1_gram278_run0 :=
  box36647_1_gram278_run0_eq

def box36647_1_gram278 : Tree 11 := .close 3 0x619491646154
private theorem box36647_1_gram278_checked : box36647_1_gram278.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram277_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram278_run (by decide +kernel)

private def box36647_1_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram277_right.bind (run row36647Orientation.signs 5 0x61546451619491649154))).map Grid.toRows)
private def box36647_1_gram279_run0 : Option (Grid 11) := box36647_1_gram279_run0Rows.map Grid.ofRows
private theorem box36647_1_gram279_run0_eq : (box36647_1_gram277_right.bind (run row36647Orientation.signs 5 0x61546451619491649154)) = box36647_1_gram279_run0 := by decide +kernel

private theorem box36647_1_gram279_run : box36647_1_gram277_right.bind (run row36647Orientation.signs 5 0x61546451619491649154) = box36647_1_gram279_run0 :=
  box36647_1_gram279_run0_eq

def box36647_1_gram279 : Tree 11 := .close 5 0x61546451619491649154
private theorem box36647_1_gram279_checked : box36647_1_gram279.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram277_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram279_run (by decide +kernel)

def box36647_1_gram277 : Tree 11 := .split 3 0x65a261a5a265 4 5 (169159435637610) box36647_1_gram278 box36647_1_gram279
private theorem box36647_1_gram277_checked : box36647_1_gram277.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram276_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram277_run box36647_1_gram277_left_eq box36647_1_gram277_right_eq box36647_1_gram278_checked box36647_1_gram279_checked

private def box36647_1_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram276_right.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_1_gram280_run0 : Option (Grid 11) := box36647_1_gram280_run0Rows.map Grid.ofRows
private theorem box36647_1_gram280_run0_eq : (box36647_1_gram276_right.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_1_gram280_run0 := by decide +kernel

private theorem box36647_1_gram280_run : box36647_1_gram276_right.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_1_gram280_run0 :=
  box36647_1_gram280_run0_eq

private def box36647_1_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram280_run0 0 0 4 5 (169159435637610) false).map Grid.toRows)
private def box36647_1_gram280_left : Option (Grid 11) := box36647_1_gram280_leftRows.map Grid.ofRows
private theorem box36647_1_gram280_left_eq : splitChild? row36647Orientation.signs box36647_1_gram280_run0 0 0 4 5 (169159435637610) false = box36647_1_gram280_left := by decide +kernel

private def box36647_1_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram280_run0 0 0 4 5 (169159435637610) true).map Grid.toRows)
private def box36647_1_gram280_right : Option (Grid 11) := box36647_1_gram280_rightRows.map Grid.ofRows
private theorem box36647_1_gram280_right_eq : splitChild? row36647Orientation.signs box36647_1_gram280_run0 0 0 4 5 (169159435637610) true = box36647_1_gram280_right := by decide +kernel

private def box36647_1_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram280_left.bind (run row36647Orientation.signs 8 0x40314321402132403120321042962196927692a432a491a461a4a264a1644372a4627462645261527691a9614251405165415021312032106194916471542154645261527451425121a6769461949154))).map Grid.toRows)
private def box36647_1_gram281_run0 : Option (Grid 11) := box36647_1_gram281_run0Rows.map Grid.ofRows
private theorem box36647_1_gram281_run0_eq : (box36647_1_gram280_left.bind (run row36647Orientation.signs 8 0x40314321402132403120321042962196927692a432a491a461a4a264a1644372a4627462645261527691a9614251405165415021312032106194916471542154645261527451425121a6769461949154)) = box36647_1_gram281_run0 := by decide +kernel

private def box36647_1_gram281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram281_run0.bind (run row36647Orientation.signs 8 0x40314321402132403120321042962196927692a432a491a461a4a264a1644372a4627462645261527691a9614251405165415021312032106194916471542154))).map Grid.toRows)
private def box36647_1_gram281_run8 : Option (Grid 11) := box36647_1_gram281_run8Rows.map Grid.ofRows
private theorem box36647_1_gram281_run8_eq : (box36647_1_gram281_run0.bind (run row36647Orientation.signs 8 0x40314321402132403120321042962196927692a432a491a461a4a264a1644372a4627462645261527691a9614251405165415021312032106194916471542154)) = box36647_1_gram281_run8 := by decide +kernel

private def box36647_1_gram281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram281_run8.bind (run row36647Orientation.signs 8 0x40314321402132403120321042962196927692a432a491a461a4a264a1644372a4627462645261527691a96142514051))).map Grid.toRows)
private def box36647_1_gram281_run16 : Option (Grid 11) := box36647_1_gram281_run16Rows.map Grid.ofRows
private theorem box36647_1_gram281_run16_eq : (box36647_1_gram281_run8.bind (run row36647Orientation.signs 8 0x40314321402132403120321042962196927692a432a491a461a4a264a1644372a4627462645261527691a96142514051)) = box36647_1_gram281_run16 := by decide +kernel

private def box36647_1_gram281_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram281_run16.bind (run row36647Orientation.signs 8 0x40314321402132403120321042962196927692a432a491a461a4a264a1644372))).map Grid.toRows)
private def box36647_1_gram281_run24 : Option (Grid 11) := box36647_1_gram281_run24Rows.map Grid.ofRows
private theorem box36647_1_gram281_run24_eq : (box36647_1_gram281_run16.bind (run row36647Orientation.signs 8 0x40314321402132403120321042962196927692a432a491a461a4a264a1644372)) = box36647_1_gram281_run24 := by decide +kernel

private def box36647_1_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram281_run24.bind (run row36647Orientation.signs 8 0x40314321402132403120321042962196))).map Grid.toRows)
private def box36647_1_gram281_run32 : Option (Grid 11) := box36647_1_gram281_run32Rows.map Grid.ofRows
private theorem box36647_1_gram281_run32_eq : (box36647_1_gram281_run24.bind (run row36647Orientation.signs 8 0x40314321402132403120321042962196)) = box36647_1_gram281_run32 := by decide +kernel

private theorem box36647_1_gram281_run : box36647_1_gram280_left.bind (run row36647Orientation.signs 40 0x40314321402132403120321042962196927692a432a491a461a4a264a1644372a4627462645261527691a9614251405165415021312032106194916471542154645261527451425121a6769461949154) = box36647_1_gram281_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x40314321402132403120321042962196927692a432a491a461a4a264a1644372a4627462645261527691a9614251405165415021312032106194916471542154645261527451425121a6769461949154 box36647_1_gram281_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x40314321402132403120321042962196927692a432a491a461a4a264a1644372a4627462645261527691a9614251405165415021312032106194916471542154 box36647_1_gram281_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x40314321402132403120321042962196927692a432a491a461a4a264a1644372a4627462645261527691a96142514051 box36647_1_gram281_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x40314321402132403120321042962196927692a432a491a461a4a264a1644372 box36647_1_gram281_run24_eq (box36647_1_gram281_run32_eq))))

def box36647_1_gram281 : Tree 11 := .close 40 0x40314321402132403120321042962196927692a432a491a461a4a264a1644372a4627462645261527691a9614251405165415021312032106194916471542154645261527451425121a6769461949154
private theorem box36647_1_gram281_checked : box36647_1_gram281.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram280_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram281_run (by decide +kernel)

private def box36647_1_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram280_right.bind (run row36647Orientation.signs 8 0x103232515321312032105397319795a62176716561a4a164615293a17691a961a4613120321021a691a461a4619471546152a961745121a691a46194a96491547154a45174519541))).map Grid.toRows)
private def box36647_1_gram282_run0 : Option (Grid 11) := box36647_1_gram282_run0Rows.map Grid.ofRows
private theorem box36647_1_gram282_run0_eq : (box36647_1_gram280_right.bind (run row36647Orientation.signs 8 0x103232515321312032105397319795a62176716561a4a164615293a17691a961a4613120321021a691a461a4619471546152a961745121a691a46194a96491547154a45174519541)) = box36647_1_gram282_run0 := by decide +kernel

private def box36647_1_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram282_run0.bind (run row36647Orientation.signs 8 0x103232515321312032105397319795a62176716561a4a164615293a17691a961a4613120321021a691a461a4619471546152a961745121a6))).map Grid.toRows)
private def box36647_1_gram282_run8 : Option (Grid 11) := box36647_1_gram282_run8Rows.map Grid.ofRows
private theorem box36647_1_gram282_run8_eq : (box36647_1_gram282_run0.bind (run row36647Orientation.signs 8 0x103232515321312032105397319795a62176716561a4a164615293a17691a961a4613120321021a691a461a4619471546152a961745121a6)) = box36647_1_gram282_run8 := by decide +kernel

private def box36647_1_gram282_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram282_run8.bind (run row36647Orientation.signs 8 0x103232515321312032105397319795a62176716561a4a164615293a17691a961a4613120321021a6))).map Grid.toRows)
private def box36647_1_gram282_run16 : Option (Grid 11) := box36647_1_gram282_run16Rows.map Grid.ofRows
private theorem box36647_1_gram282_run16_eq : (box36647_1_gram282_run8.bind (run row36647Orientation.signs 8 0x103232515321312032105397319795a62176716561a4a164615293a17691a961a4613120321021a6)) = box36647_1_gram282_run16 := by decide +kernel

private def box36647_1_gram282_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram282_run16.bind (run row36647Orientation.signs 8 0x103232515321312032105397319795a62176716561a4a164))).map Grid.toRows)
private def box36647_1_gram282_run24 : Option (Grid 11) := box36647_1_gram282_run24Rows.map Grid.ofRows
private theorem box36647_1_gram282_run24_eq : (box36647_1_gram282_run16.bind (run row36647Orientation.signs 8 0x103232515321312032105397319795a62176716561a4a164)) = box36647_1_gram282_run24 := by decide +kernel

private def box36647_1_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram282_run24.bind (run row36647Orientation.signs 4 0x1032325153213120))).map Grid.toRows)
private def box36647_1_gram282_run32 : Option (Grid 11) := box36647_1_gram282_run32Rows.map Grid.ofRows
private theorem box36647_1_gram282_run32_eq : (box36647_1_gram282_run24.bind (run row36647Orientation.signs 4 0x1032325153213120)) = box36647_1_gram282_run32 := by decide +kernel

private theorem box36647_1_gram282_run : box36647_1_gram280_right.bind (run row36647Orientation.signs 36 0x103232515321312032105397319795a62176716561a4a164615293a17691a961a4613120321021a691a461a4619471546152a961745121a691a46194a96491547154a45174519541) = box36647_1_gram282_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x103232515321312032105397319795a62176716561a4a164615293a17691a961a4613120321021a691a461a4619471546152a961745121a691a46194a96491547154a45174519541 box36647_1_gram282_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x103232515321312032105397319795a62176716561a4a164615293a17691a961a4613120321021a691a461a4619471546152a961745121a6 box36647_1_gram282_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x103232515321312032105397319795a62176716561a4a164615293a17691a961a4613120321021a6 box36647_1_gram282_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x103232515321312032105397319795a62176716561a4a164 box36647_1_gram282_run24_eq (box36647_1_gram282_run32_eq))))

def box36647_1_gram282 : Tree 11 := .close 36 0x103232515321312032105397319795a62176716561a4a164615293a17691a961a4613120321021a691a461a4619471546152a961745121a691a46194a96491547154a45174519541
private theorem box36647_1_gram282_checked : box36647_1_gram282.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram280_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram282_run (by decide +kernel)

def box36647_1_gram280 : Tree 11 := .split 3 0x42a6a2656152 4 5 (169159435637610) box36647_1_gram281 box36647_1_gram282
private theorem box36647_1_gram280_checked : box36647_1_gram280.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram276_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram280_run box36647_1_gram280_left_eq box36647_1_gram280_right_eq box36647_1_gram281_checked box36647_1_gram282_checked

def box36647_1_gram276 : Tree 11 := .split 1 0x6194 5 6 (39569293513950) box36647_1_gram277 box36647_1_gram280
private theorem box36647_1_gram276_checked : box36647_1_gram276.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram260_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram276_run box36647_1_gram276_left_eq box36647_1_gram276_right_eq box36647_1_gram277_checked box36647_1_gram280_checked

def box36647_1_gram260 : Tree 11 := .split 11 0x215091547154954150419154a4517451405195415041 4 6 (-143241407212878) box36647_1_gram261 box36647_1_gram276
theorem box36647_1_gram260_checked : box36647_1_gram260.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram230_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram260_run box36647_1_gram260_left_eq box36647_1_gram260_right_eq box36647_1_gram261_checked box36647_1_gram276_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

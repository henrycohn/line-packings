module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box13.Bounds

/-! # Gram checks for row 26397 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26397_13_gram51_run : box26397_13_gram23_right.bind (run row26397Orientation.signs 0 0x0) = box26397_13_gram23_right :=
  run_from_zero row26397Orientation.signs 0 box26397_13_gram23_right

private def box26397_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram23_right 0 0 2 4 (-137337993850792) false).map Grid.toRows)
private def box26397_13_gram51_left : Option (Grid 12) := box26397_13_gram51_leftRows.map Grid.ofRows
private theorem box26397_13_gram51_left_eq : splitChild? row26397Orientation.signs box26397_13_gram23_right 0 0 2 4 (-137337993850792) false = box26397_13_gram51_left := by decide +kernel

private def box26397_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram23_right 0 0 2 4 (-137337993850792) true).map Grid.toRows)
private def box26397_13_gram51_right : Option (Grid 12) := box26397_13_gram51_rightRows.map Grid.ofRows
private theorem box26397_13_gram51_right_eq : splitChild? row26397Orientation.signs box26397_13_gram23_right 0 0 2 4 (-137337993850792) true = box26397_13_gram51_right := by decide +kernel

private def box26397_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram51_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_13_gram52_run0 : Option (Grid 12) := box26397_13_gram52_run0Rows.map Grid.ofRows
private theorem box26397_13_gram52_run0_eq : (box26397_13_gram51_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_13_gram52_run0 := by decide +kernel

private theorem box26397_13_gram52_run : box26397_13_gram51_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_13_gram52_run0 :=
  box26397_13_gram52_run0_eq

def box26397_13_gram52 : Tree 12 := .close 1 0x4120
private theorem box26397_13_gram52_checked : box26397_13_gram52.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram52_run (by decide +kernel)

private theorem box26397_13_gram53_run : box26397_13_gram51_right.bind (run row26397Orientation.signs 0 0x0) = box26397_13_gram51_right :=
  run_from_zero row26397Orientation.signs 0 box26397_13_gram51_right

private def box26397_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram51_right 0 0 4 7 (-50342003818984) false).map Grid.toRows)
private def box26397_13_gram53_left : Option (Grid 12) := box26397_13_gram53_leftRows.map Grid.ofRows
private theorem box26397_13_gram53_left_eq : splitChild? row26397Orientation.signs box26397_13_gram51_right 0 0 4 7 (-50342003818984) false = box26397_13_gram53_left := by decide +kernel

private def box26397_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram51_right 0 0 4 7 (-50342003818984) true).map Grid.toRows)
private def box26397_13_gram53_right : Option (Grid 12) := box26397_13_gram53_rightRows.map Grid.ofRows
private theorem box26397_13_gram53_right_eq : splitChild? row26397Orientation.signs box26397_13_gram51_right 0 0 4 7 (-50342003818984) true = box26397_13_gram53_right := by decide +kernel

private theorem box26397_13_gram54_run : box26397_13_gram53_left.bind (run row26397Orientation.signs 0 0x0) = box26397_13_gram53_left :=
  run_from_zero row26397Orientation.signs 0 box26397_13_gram53_left

private def box26397_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram53_left 0 0 2 4 (-121468412159136) false).map Grid.toRows)
private def box26397_13_gram54_left : Option (Grid 12) := box26397_13_gram54_leftRows.map Grid.ofRows
private theorem box26397_13_gram54_left_eq : splitChild? row26397Orientation.signs box26397_13_gram53_left 0 0 2 4 (-121468412159136) false = box26397_13_gram54_left := by decide +kernel

private def box26397_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram53_left 0 0 2 4 (-121468412159136) true).map Grid.toRows)
private def box26397_13_gram54_right : Option (Grid 12) := box26397_13_gram54_rightRows.map Grid.ofRows
private theorem box26397_13_gram54_right_eq : splitChild? row26397Orientation.signs box26397_13_gram53_left 0 0 2 4 (-121468412159136) true = box26397_13_gram54_right := by decide +kernel

private def box26397_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram54_left.bind (run row26397Orientation.signs 8 0xb964b476639496747642704232402140))).map Grid.toRows)
private def box26397_13_gram55_run0 : Option (Grid 12) := box26397_13_gram55_run0Rows.map Grid.ofRows
private theorem box26397_13_gram55_run0_eq : (box26397_13_gram54_left.bind (run row26397Orientation.signs 8 0xb964b476639496747642704232402140)) = box26397_13_gram55_run0 := by decide +kernel

private theorem box26397_13_gram55_run : box26397_13_gram54_left.bind (run row26397Orientation.signs 8 0xb964b476639496747642704232402140) = box26397_13_gram55_run0 :=
  box26397_13_gram55_run0_eq

private def box26397_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram55_run0 0 0 4 7 (-61671859677312) false).map Grid.toRows)
private def box26397_13_gram55_left : Option (Grid 12) := box26397_13_gram55_leftRows.map Grid.ofRows
private theorem box26397_13_gram55_left_eq : splitChild? row26397Orientation.signs box26397_13_gram55_run0 0 0 4 7 (-61671859677312) false = box26397_13_gram55_left := by decide +kernel

private def box26397_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram55_run0 0 0 4 7 (-61671859677312) true).map Grid.toRows)
private def box26397_13_gram55_right : Option (Grid 12) := box26397_13_gram55_rightRows.map Grid.ofRows
private theorem box26397_13_gram55_right_eq : splitChild? row26397Orientation.signs box26397_13_gram55_run0 0 0 4 7 (-61671859677312) true = box26397_13_gram55_right := by decide +kernel

private def box26397_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram55_left.bind (run row26397Orientation.signs 9 0xa79371949074736490729132639496749274))).map Grid.toRows)
private def box26397_13_gram56_run0 : Option (Grid 12) := box26397_13_gram56_run0Rows.map Grid.ofRows
private theorem box26397_13_gram56_run0_eq : (box26397_13_gram55_left.bind (run row26397Orientation.signs 9 0xa79371949074736490729132639496749274)) = box26397_13_gram56_run0 := by decide +kernel

private theorem box26397_13_gram56_run : box26397_13_gram55_left.bind (run row26397Orientation.signs 9 0xa79371949074736490729132639496749274) = box26397_13_gram56_run0 :=
  box26397_13_gram56_run0_eq

private def box26397_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram56_run0 0 0 2 4 (-129403203004964) false).map Grid.toRows)
private def box26397_13_gram56_left : Option (Grid 12) := box26397_13_gram56_leftRows.map Grid.ofRows
private theorem box26397_13_gram56_left_eq : splitChild? row26397Orientation.signs box26397_13_gram56_run0 0 0 2 4 (-129403203004964) false = box26397_13_gram56_left := by decide +kernel

private def box26397_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram56_run0 0 0 2 4 (-129403203004964) true).map Grid.toRows)
private def box26397_13_gram56_right : Option (Grid 12) := box26397_13_gram56_rightRows.map Grid.ofRows
private theorem box26397_13_gram56_right_eq : splitChild? row26397Orientation.signs box26397_13_gram56_run0 0 0 2 4 (-129403203004964) true = box26397_13_gram56_right := by decide +kernel

private def box26397_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram56_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_13_gram57_run0 : Option (Grid 12) := box26397_13_gram57_run0Rows.map Grid.ofRows
private theorem box26397_13_gram57_run0_eq : (box26397_13_gram56_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_13_gram57_run0 := by decide +kernel

private theorem box26397_13_gram57_run : box26397_13_gram56_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_13_gram57_run0 :=
  box26397_13_gram57_run0_eq

def box26397_13_gram57 : Tree 12 := .close 1 0x4120
private theorem box26397_13_gram57_checked : box26397_13_gram57.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram56_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram57_run (by decide +kernel)

private def box26397_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram56_right.bind (run row26397Orientation.signs 32 0x21a8a297a1b5ba428132a2b1a761b261ba51a6b88297b176a1b5b1a5ba74b1746174a1328671a490714098b7a297b974b274a793a293a042a4327132a297b476927473647642))).map Grid.toRows)
private def box26397_13_gram58_run0 : Option (Grid 12) := box26397_13_gram58_run0Rows.map Grid.ofRows
private theorem box26397_13_gram58_run0_eq : (box26397_13_gram56_right.bind (run row26397Orientation.signs 32 0x21a8a297a1b5ba428132a2b1a761b261ba51a6b88297b176a1b5b1a5ba74b1746174a1328671a490714098b7a297b974b274a793a293a042a4327132a297b476927473647642)) = box26397_13_gram58_run0 := by decide +kernel

private def box26397_13_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram58_run0.bind (run row26397Orientation.signs 3 0x21a8a297a1b5))).map Grid.toRows)
private def box26397_13_gram58_run32 : Option (Grid 12) := box26397_13_gram58_run32Rows.map Grid.ofRows
private theorem box26397_13_gram58_run32_eq : (box26397_13_gram58_run0.bind (run row26397Orientation.signs 3 0x21a8a297a1b5)) = box26397_13_gram58_run32 := by decide +kernel

private theorem box26397_13_gram58_run : box26397_13_gram56_right.bind (run row26397Orientation.signs 35 0x21a8a297a1b5ba428132a2b1a761b261ba51a6b88297b176a1b5b1a5ba74b1746174a1328671a490714098b7a297b974b274a793a293a042a4327132a297b476927473647642) = box26397_13_gram58_run32 :=
  run_from_eq row26397Orientation.signs 32 3 0x21a8a297a1b5ba428132a2b1a761b261ba51a6b88297b176a1b5b1a5ba74b1746174a1328671a490714098b7a297b974b274a793a293a042a4327132a297b476927473647642 box26397_13_gram58_run0_eq (box26397_13_gram58_run32_eq)

def box26397_13_gram58 : Tree 12 := .close 35 0x21a8a297a1b5ba428132a2b1a761b261ba51a6b88297b176a1b5b1a5ba74b1746174a1328671a490714098b7a297b974b274a793a293a042a4327132a297b476927473647642
private theorem box26397_13_gram58_checked : box26397_13_gram58.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram56_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram58_run (by decide +kernel)

def box26397_13_gram56 : Tree 12 := .split 9 0xa79371949074736490729132639496749274 2 4 (-129403203004964) box26397_13_gram57 box26397_13_gram58
private theorem box26397_13_gram56_checked : box26397_13_gram56.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram56_run box26397_13_gram56_left_eq box26397_13_gram56_right_eq box26397_13_gram57_checked box26397_13_gram58_checked

private def box26397_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram55_right.bind (run row26397Orientation.signs 14 0xa132a297b074a793a293b0437340b976b47663949674927473647642))).map Grid.toRows)
private def box26397_13_gram59_run0 : Option (Grid 12) := box26397_13_gram59_run0Rows.map Grid.ofRows
private theorem box26397_13_gram59_run0_eq : (box26397_13_gram55_right.bind (run row26397Orientation.signs 14 0xa132a297b074a793a293b0437340b976b47663949674927473647642)) = box26397_13_gram59_run0 := by decide +kernel

private theorem box26397_13_gram59_run : box26397_13_gram55_right.bind (run row26397Orientation.signs 14 0xa132a297b074a793a293b0437340b976b47663949674927473647642) = box26397_13_gram59_run0 :=
  box26397_13_gram59_run0_eq

private def box26397_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram59_run0 0 0 2 4 (-129403203004964) false).map Grid.toRows)
private def box26397_13_gram59_left : Option (Grid 12) := box26397_13_gram59_leftRows.map Grid.ofRows
private theorem box26397_13_gram59_left_eq : splitChild? row26397Orientation.signs box26397_13_gram59_run0 0 0 2 4 (-129403203004964) false = box26397_13_gram59_left := by decide +kernel

private def box26397_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram59_run0 0 0 2 4 (-129403203004964) true).map Grid.toRows)
private def box26397_13_gram59_right : Option (Grid 12) := box26397_13_gram59_rightRows.map Grid.ofRows
private theorem box26397_13_gram59_right_eq : splitChild? row26397Orientation.signs box26397_13_gram59_run0 0 0 2 4 (-129403203004964) true = box26397_13_gram59_right := by decide +kernel

private def box26397_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram59_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_13_gram60_run0 : Option (Grid 12) := box26397_13_gram60_run0Rows.map Grid.ofRows
private theorem box26397_13_gram60_run0_eq : (box26397_13_gram59_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_13_gram60_run0 := by decide +kernel

private theorem box26397_13_gram60_run : box26397_13_gram59_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_13_gram60_run0 :=
  box26397_13_gram60_run0_eq

def box26397_13_gram60 : Tree 12 := .close 1 0x4120
private theorem box26397_13_gram60_checked : box26397_13_gram60.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram60_run (by decide +kernel)

private def box26397_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram59_right.bind (run row26397Orientation.signs 28 0xa231a297a1b5ba93a761b340a6b8ba97a1b5b974b1746174b074a7b3b043ba818671b340b14071407130b476927473647642634271427042))).map Grid.toRows)
private def box26397_13_gram61_run0 : Option (Grid 12) := box26397_13_gram61_run0Rows.map Grid.ofRows
private theorem box26397_13_gram61_run0_eq : (box26397_13_gram59_right.bind (run row26397Orientation.signs 28 0xa231a297a1b5ba93a761b340a6b8ba97a1b5b974b1746174b074a7b3b043ba818671b340b14071407130b476927473647642634271427042)) = box26397_13_gram61_run0 := by decide +kernel

private theorem box26397_13_gram61_run : box26397_13_gram59_right.bind (run row26397Orientation.signs 28 0xa231a297a1b5ba93a761b340a6b8ba97a1b5b974b1746174b074a7b3b043ba818671b340b14071407130b476927473647642634271427042) = box26397_13_gram61_run0 :=
  box26397_13_gram61_run0_eq

def box26397_13_gram61 : Tree 12 := .close 28 0xa231a297a1b5ba93a761b340a6b8ba97a1b5b974b1746174b074a7b3b043ba818671b340b14071407130b476927473647642634271427042
private theorem box26397_13_gram61_checked : box26397_13_gram61.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram59_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram61_run (by decide +kernel)

def box26397_13_gram59 : Tree 12 := .split 14 0xa132a297b074a793a293b0437340b976b47663949674927473647642 2 4 (-129403203004964) box26397_13_gram60 box26397_13_gram61
private theorem box26397_13_gram59_checked : box26397_13_gram59.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram59_run box26397_13_gram59_left_eq box26397_13_gram59_right_eq box26397_13_gram60_checked box26397_13_gram61_checked

def box26397_13_gram55 : Tree 12 := .split 8 0xb964b476639496747642704232402140 4 7 (-61671859677312) box26397_13_gram56 box26397_13_gram59
private theorem box26397_13_gram55_checked : box26397_13_gram55.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram55_run box26397_13_gram55_left_eq box26397_13_gram55_right_eq box26397_13_gram56_checked box26397_13_gram59_checked

private theorem box26397_13_gram62_run : box26397_13_gram54_right.bind (run row26397Orientation.signs 0 0x0) = box26397_13_gram54_right :=
  run_from_zero row26397Orientation.signs 0 box26397_13_gram54_right

private def box26397_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram54_right 0 0 4 7 (-61671859677312) false).map Grid.toRows)
private def box26397_13_gram62_left : Option (Grid 12) := box26397_13_gram62_leftRows.map Grid.ofRows
private theorem box26397_13_gram62_left_eq : splitChild? row26397Orientation.signs box26397_13_gram54_right 0 0 4 7 (-61671859677312) false = box26397_13_gram62_left := by decide +kernel

private def box26397_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram54_right 0 0 4 7 (-61671859677312) true).map Grid.toRows)
private def box26397_13_gram62_right : Option (Grid 12) := box26397_13_gram62_rightRows.map Grid.ofRows
private theorem box26397_13_gram62_right_eq : splitChild? row26397Orientation.signs box26397_13_gram54_right 0 0 4 7 (-61671859677312) true = box26397_13_gram62_right := by decide +kernel

private def box26397_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram62_left.bind (run row26397Orientation.signs 4 0xb964b47696747642))).map Grid.toRows)
private def box26397_13_gram63_run0 : Option (Grid 12) := box26397_13_gram63_run0Rows.map Grid.ofRows
private theorem box26397_13_gram63_run0_eq : (box26397_13_gram62_left.bind (run row26397Orientation.signs 4 0xb964b47696747642)) = box26397_13_gram63_run0 := by decide +kernel

private theorem box26397_13_gram63_run : box26397_13_gram62_left.bind (run row26397Orientation.signs 4 0xb964b47696747642) = box26397_13_gram63_run0 :=
  box26397_13_gram63_run0_eq

private def box26397_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram63_run0 0 0 2 4 (-113533621313308) false).map Grid.toRows)
private def box26397_13_gram63_left : Option (Grid 12) := box26397_13_gram63_leftRows.map Grid.ofRows
private theorem box26397_13_gram63_left_eq : splitChild? row26397Orientation.signs box26397_13_gram63_run0 0 0 2 4 (-113533621313308) false = box26397_13_gram63_left := by decide +kernel

private def box26397_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram63_run0 0 0 2 4 (-113533621313308) true).map Grid.toRows)
private def box26397_13_gram63_right : Option (Grid 12) := box26397_13_gram63_rightRows.map Grid.ofRows
private theorem box26397_13_gram63_right_eq : splitChild? row26397Orientation.signs box26397_13_gram63_run0 0 0 2 4 (-113533621313308) true = box26397_13_gram63_right := by decide +kernel

private def box26397_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram63_left.bind (run row26397Orientation.signs 19 0xa042a432a297a7937364a293b0439072634084b7b47663946094967492747642704232402140))).map Grid.toRows)
private def box26397_13_gram64_run0 : Option (Grid 12) := box26397_13_gram64_run0Rows.map Grid.ofRows
private theorem box26397_13_gram64_run0_eq : (box26397_13_gram63_left.bind (run row26397Orientation.signs 19 0xa042a432a297a7937364a293b0439072634084b7b47663946094967492747642704232402140)) = box26397_13_gram64_run0 := by decide +kernel

private theorem box26397_13_gram64_run : box26397_13_gram63_left.bind (run row26397Orientation.signs 19 0xa042a432a297a7937364a293b0439072634084b7b47663946094967492747642704232402140) = box26397_13_gram64_run0 :=
  box26397_13_gram64_run0_eq

private def box26397_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram64_run0 0 0 4 7 (-67336787606476) false).map Grid.toRows)
private def box26397_13_gram64_left : Option (Grid 12) := box26397_13_gram64_leftRows.map Grid.ofRows
private theorem box26397_13_gram64_left_eq : splitChild? row26397Orientation.signs box26397_13_gram64_run0 0 0 4 7 (-67336787606476) false = box26397_13_gram64_left := by decide +kernel

private def box26397_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram64_run0 0 0 4 7 (-67336787606476) true).map Grid.toRows)
private def box26397_13_gram64_right : Option (Grid 12) := box26397_13_gram64_rightRows.map Grid.ofRows
private theorem box26397_13_gram64_right_eq : splitChild? row26397Orientation.signs box26397_13_gram64_run0 0 0 4 7 (-67336787606476) true = box26397_13_gram64_right := by decide +kernel

private def box26397_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram64_left.bind (run row26397Orientation.signs 32 0xb051b041b14050b9b1a590b4a132a2b1b261b041ba97a297a1b5b1a5b1746174ba93a793a132b340b9a898b7a297b387a1b57194ba74b9749874b274b0747364a793a293a490b1409140913084b7b476639496749274b074907473647642))).map Grid.toRows)
private def box26397_13_gram65_run0 : Option (Grid 12) := box26397_13_gram65_run0Rows.map Grid.ofRows
private theorem box26397_13_gram65_run0_eq : (box26397_13_gram64_left.bind (run row26397Orientation.signs 32 0xb051b041b14050b9b1a590b4a132a2b1b261b041ba97a297a1b5b1a5b1746174ba93a793a132b340b9a898b7a297b387a1b57194ba74b9749874b274b0747364a793a293a490b1409140913084b7b476639496749274b074907473647642)) = box26397_13_gram65_run0 := by decide +kernel

private def box26397_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram65_run0.bind (run row26397Orientation.signs 15 0xb051b041b14050b9b1a590b4a132a2b1b261b041ba97a297a1b5b1a5b174))).map Grid.toRows)
private def box26397_13_gram65_run32 : Option (Grid 12) := box26397_13_gram65_run32Rows.map Grid.ofRows
private theorem box26397_13_gram65_run32_eq : (box26397_13_gram65_run0.bind (run row26397Orientation.signs 15 0xb051b041b14050b9b1a590b4a132a2b1b261b041ba97a297a1b5b1a5b174)) = box26397_13_gram65_run32 := by decide +kernel

private theorem box26397_13_gram65_run : box26397_13_gram64_left.bind (run row26397Orientation.signs 47 0xb051b041b14050b9b1a590b4a132a2b1b261b041ba97a297a1b5b1a5b1746174ba93a793a132b340b9a898b7a297b387a1b57194ba74b9749874b274b0747364a793a293a490b1409140913084b7b476639496749274b074907473647642) = box26397_13_gram65_run32 :=
  run_from_eq row26397Orientation.signs 32 15 0xb051b041b14050b9b1a590b4a132a2b1b261b041ba97a297a1b5b1a5b1746174ba93a793a132b340b9a898b7a297b387a1b57194ba74b9749874b274b0747364a793a293a490b1409140913084b7b476639496749274b074907473647642 box26397_13_gram65_run0_eq (box26397_13_gram65_run32_eq)

def box26397_13_gram65 : Tree 12 := .close 47 0xb051b041b14050b9b1a590b4a132a2b1b261b041ba97a297a1b5b1a5b1746174ba93a793a132b340b9a898b7a297b387a1b57194ba74b9749874b274b0747364a793a293a490b1409140913084b7b476639496749274b074907473647642
private theorem box26397_13_gram65_checked : box26397_13_gram65.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram64_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram65_run (by decide +kernel)

private def box26397_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram64_right.bind (run row26397Orientation.signs 32 0x21a8a297a1b5b1742174a2b1a761b2617140a6b88297a1b5b1a571b470b4b1746174b043a1328671b341ba97a1b5b1a57194ba93a793a293a132b340b14091409130b9a898b7ba97b476ba74b9749874b2749274b074907473647642))).map Grid.toRows)
private def box26397_13_gram66_run0 : Option (Grid 12) := box26397_13_gram66_run0Rows.map Grid.ofRows
private theorem box26397_13_gram66_run0_eq : (box26397_13_gram64_right.bind (run row26397Orientation.signs 32 0x21a8a297a1b5b1742174a2b1a761b2617140a6b88297a1b5b1a571b470b4b1746174b043a1328671b341ba97a1b5b1a57194ba93a793a293a132b340b14091409130b9a898b7ba97b476ba74b9749874b2749274b074907473647642)) = box26397_13_gram66_run0 := by decide +kernel

private def box26397_13_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram66_run0.bind (run row26397Orientation.signs 14 0x21a8a297a1b5b1742174a2b1a761b2617140a6b88297a1b5b1a571b4))).map Grid.toRows)
private def box26397_13_gram66_run32 : Option (Grid 12) := box26397_13_gram66_run32Rows.map Grid.ofRows
private theorem box26397_13_gram66_run32_eq : (box26397_13_gram66_run0.bind (run row26397Orientation.signs 14 0x21a8a297a1b5b1742174a2b1a761b2617140a6b88297a1b5b1a571b4)) = box26397_13_gram66_run32 := by decide +kernel

private theorem box26397_13_gram66_run : box26397_13_gram64_right.bind (run row26397Orientation.signs 46 0x21a8a297a1b5b1742174a2b1a761b2617140a6b88297a1b5b1a571b470b4b1746174b043a1328671b341ba97a1b5b1a57194ba93a793a293a132b340b14091409130b9a898b7ba97b476ba74b9749874b2749274b074907473647642) = box26397_13_gram66_run32 :=
  run_from_eq row26397Orientation.signs 32 14 0x21a8a297a1b5b1742174a2b1a761b2617140a6b88297a1b5b1a571b470b4b1746174b043a1328671b341ba97a1b5b1a57194ba93a793a293a132b340b14091409130b9a898b7ba97b476ba74b9749874b2749274b074907473647642 box26397_13_gram66_run0_eq (box26397_13_gram66_run32_eq)

def box26397_13_gram66 : Tree 12 := .close 46 0x21a8a297a1b5b1742174a2b1a761b2617140a6b88297a1b5b1a571b470b4b1746174b043a1328671b341ba97a1b5b1a57194ba93a793a293a132b340b14091409130b9a898b7ba97b476ba74b9749874b2749274b074907473647642
private theorem box26397_13_gram66_checked : box26397_13_gram66.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram64_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram66_run (by decide +kernel)

def box26397_13_gram64 : Tree 12 := .split 19 0xa042a432a297a7937364a293b0439072634084b7b47663946094967492747642704232402140 4 7 (-67336787606476) box26397_13_gram65 box26397_13_gram66
private theorem box26397_13_gram64_checked : box26397_13_gram64.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram63_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram64_run box26397_13_gram64_left_eq box26397_13_gram64_right_eq box26397_13_gram65_checked box26397_13_gram66_checked

private def box26397_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram63_right.bind (run row26397Orientation.signs 3 0x70b4b0439274))).map Grid.toRows)
private def box26397_13_gram67_run0 : Option (Grid 12) := box26397_13_gram67_run0Rows.map Grid.ofRows
private theorem box26397_13_gram67_run0_eq : (box26397_13_gram63_right.bind (run row26397Orientation.signs 3 0x70b4b0439274)) = box26397_13_gram67_run0 := by decide +kernel

private theorem box26397_13_gram67_run : box26397_13_gram63_right.bind (run row26397Orientation.signs 3 0x70b4b0439274) = box26397_13_gram67_run0 :=
  box26397_13_gram67_run0_eq

private def box26397_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram67_run0 0 0 4 7 (-67336787606476) false).map Grid.toRows)
private def box26397_13_gram67_left : Option (Grid 12) := box26397_13_gram67_leftRows.map Grid.ofRows
private theorem box26397_13_gram67_left_eq : splitChild? row26397Orientation.signs box26397_13_gram67_run0 0 0 4 7 (-67336787606476) false = box26397_13_gram67_left := by decide +kernel

private def box26397_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram67_run0 0 0 4 7 (-67336787606476) true).map Grid.toRows)
private def box26397_13_gram67_right : Option (Grid 12) := box26397_13_gram67_rightRows.map Grid.ofRows
private theorem box26397_13_gram67_right_eq : splitChild? row26397Orientation.signs box26397_13_gram67_run0 0 0 4 7 (-67336787606476) true = box26397_13_gram67_right := by decide +kernel

private def box26397_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram67_left.bind (run row26397Orientation.signs 4 0x7240709290429274))).map Grid.toRows)
private def box26397_13_gram68_run0 : Option (Grid 12) := box26397_13_gram68_run0Rows.map Grid.ofRows
private theorem box26397_13_gram68_run0_eq : (box26397_13_gram67_left.bind (run row26397Orientation.signs 4 0x7240709290429274)) = box26397_13_gram68_run0 := by decide +kernel

private theorem box26397_13_gram68_run : box26397_13_gram67_left.bind (run row26397Orientation.signs 4 0x7240709290429274) = box26397_13_gram68_run0 :=
  box26397_13_gram68_run0_eq

def box26397_13_gram68 : Tree 12 := .close 4 0x7240709290429274
private theorem box26397_13_gram68_checked : box26397_13_gram68.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram67_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram68_run (by decide +kernel)

private def box26397_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram67_right.bind (run row26397Orientation.signs 3 0x907490727042))).map Grid.toRows)
private def box26397_13_gram69_run0 : Option (Grid 12) := box26397_13_gram69_run0Rows.map Grid.ofRows
private theorem box26397_13_gram69_run0_eq : (box26397_13_gram67_right.bind (run row26397Orientation.signs 3 0x907490727042)) = box26397_13_gram69_run0 := by decide +kernel

private theorem box26397_13_gram69_run : box26397_13_gram67_right.bind (run row26397Orientation.signs 3 0x907490727042) = box26397_13_gram69_run0 :=
  box26397_13_gram69_run0_eq

def box26397_13_gram69 : Tree 12 := .close 3 0x907490727042
private theorem box26397_13_gram69_checked : box26397_13_gram69.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram67_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram69_run (by decide +kernel)

def box26397_13_gram67 : Tree 12 := .split 3 0x70b4b0439274 4 7 (-67336787606476) box26397_13_gram68 box26397_13_gram69
private theorem box26397_13_gram67_checked : box26397_13_gram67.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram63_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram67_run box26397_13_gram67_left_eq box26397_13_gram67_right_eq box26397_13_gram68_checked box26397_13_gram69_checked

def box26397_13_gram63 : Tree 12 := .split 4 0xb964b47696747642 2 4 (-113533621313308) box26397_13_gram64 box26397_13_gram67
private theorem box26397_13_gram63_checked : box26397_13_gram63.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram62_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram63_run box26397_13_gram63_left_eq box26397_13_gram63_right_eq box26397_13_gram64_checked box26397_13_gram67_checked

private def box26397_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram62_right.bind (run row26397Orientation.signs 6 0xb964804384b7b47696747642))).map Grid.toRows)
private def box26397_13_gram70_run0 : Option (Grid 12) := box26397_13_gram70_run0Rows.map Grid.ofRows
private theorem box26397_13_gram70_run0_eq : (box26397_13_gram62_right.bind (run row26397Orientation.signs 6 0xb964804384b7b47696747642)) = box26397_13_gram70_run0 := by decide +kernel

private theorem box26397_13_gram70_run : box26397_13_gram62_right.bind (run row26397Orientation.signs 6 0xb964804384b7b47696747642) = box26397_13_gram70_run0 :=
  box26397_13_gram70_run0_eq

private def box26397_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram70_run0 0 0 2 4 (-113533621313308) false).map Grid.toRows)
private def box26397_13_gram70_left : Option (Grid 12) := box26397_13_gram70_leftRows.map Grid.ofRows
private theorem box26397_13_gram70_left_eq : splitChild? row26397Orientation.signs box26397_13_gram70_run0 0 0 2 4 (-113533621313308) false = box26397_13_gram70_left := by decide +kernel

private def box26397_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram70_run0 0 0 2 4 (-113533621313308) true).map Grid.toRows)
private def box26397_13_gram70_right : Option (Grid 12) := box26397_13_gram70_rightRows.map Grid.ofRows
private theorem box26397_13_gram70_right_eq : splitChild? row26397Orientation.signs box26397_13_gram70_run0 0 0 2 4 (-113533621313308) true = box26397_13_gram70_right := by decide +kernel

private def box26397_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram70_left.bind (run row26397Orientation.signs 20 0xba81a132a297a793b140b0747364a293b04390726340b47663949674927460747642704232402140))).map Grid.toRows)
private def box26397_13_gram71_run0 : Option (Grid 12) := box26397_13_gram71_run0Rows.map Grid.ofRows
private theorem box26397_13_gram71_run0_eq : (box26397_13_gram70_left.bind (run row26397Orientation.signs 20 0xba81a132a297a793b140b0747364a293b04390726340b47663949674927460747642704232402140)) = box26397_13_gram71_run0 := by decide +kernel

private theorem box26397_13_gram71_run : box26397_13_gram70_left.bind (run row26397Orientation.signs 20 0xba81a132a297a793b140b0747364a293b04390726340b47663949674927460747642704232402140) = box26397_13_gram71_run0 :=
  box26397_13_gram71_run0_eq

private def box26397_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram71_run0 0 0 4 7 (-56006931748148) false).map Grid.toRows)
private def box26397_13_gram71_left : Option (Grid 12) := box26397_13_gram71_leftRows.map Grid.ofRows
private theorem box26397_13_gram71_left_eq : splitChild? row26397Orientation.signs box26397_13_gram71_run0 0 0 4 7 (-56006931748148) false = box26397_13_gram71_left := by decide +kernel

private def box26397_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram71_run0 0 0 4 7 (-56006931748148) true).map Grid.toRows)
private def box26397_13_gram71_right : Option (Grid 12) := box26397_13_gram71_rightRows.map Grid.ofRows
private theorem box26397_13_gram71_right_eq : splitChild? row26397Orientation.signs box26397_13_gram71_run0 0 0 4 7 (-56006931748148) true = box26397_13_gram71_right := by decide +kernel

private def box26397_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram71_left.bind (run row26397Orientation.signs 32 0xb951954154b0b940b140914050b990b5b1a5ba9350b1b341b041b340b1409130b9a898b7a1b5b1a5b974b074ba93a132b340ba97a297b476b97498749274b07490747642))).map Grid.toRows)
private def box26397_13_gram72_run0 : Option (Grid 12) := box26397_13_gram72_run0Rows.map Grid.ofRows
private theorem box26397_13_gram72_run0_eq : (box26397_13_gram71_left.bind (run row26397Orientation.signs 32 0xb951954154b0b940b140914050b990b5b1a5ba9350b1b341b041b340b1409130b9a898b7a1b5b1a5b974b074ba93a132b340ba97a297b476b97498749274b07490747642)) = box26397_13_gram72_run0 := by decide +kernel

private def box26397_13_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram72_run0.bind (run row26397Orientation.signs 2 0xb9519541))).map Grid.toRows)
private def box26397_13_gram72_run32 : Option (Grid 12) := box26397_13_gram72_run32Rows.map Grid.ofRows
private theorem box26397_13_gram72_run32_eq : (box26397_13_gram72_run0.bind (run row26397Orientation.signs 2 0xb9519541)) = box26397_13_gram72_run32 := by decide +kernel

private theorem box26397_13_gram72_run : box26397_13_gram71_left.bind (run row26397Orientation.signs 34 0xb951954154b0b940b140914050b990b5b1a5ba9350b1b341b041b340b1409130b9a898b7a1b5b1a5b974b074ba93a132b340ba97a297b476b97498749274b07490747642) = box26397_13_gram72_run32 :=
  run_from_eq row26397Orientation.signs 32 2 0xb951954154b0b940b140914050b990b5b1a5ba9350b1b341b041b340b1409130b9a898b7a1b5b1a5b974b074ba93a132b340ba97a297b476b97498749274b07490747642 box26397_13_gram72_run0_eq (box26397_13_gram72_run32_eq)

def box26397_13_gram72 : Tree 12 := .close 34 0xb951954154b0b940b140914050b990b5b1a5ba9350b1b341b041b340b1409130b9a898b7a1b5b1a5b974b074ba93a132b340ba97a297b476b97498749274b07490747642
private theorem box26397_13_gram72_checked : box26397_13_gram72.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram71_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram72_run (by decide +kernel)

private def box26397_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram71_right.bind (run row26397Orientation.signs 14 0x7240742070b4b041b140b1a5ba93a132b340ba97a297b9749274b074))).map Grid.toRows)
private def box26397_13_gram73_run0 : Option (Grid 12) := box26397_13_gram73_run0Rows.map Grid.ofRows
private theorem box26397_13_gram73_run0_eq : (box26397_13_gram71_right.bind (run row26397Orientation.signs 14 0x7240742070b4b041b140b1a5ba93a132b340ba97a297b9749274b074)) = box26397_13_gram73_run0 := by decide +kernel

private theorem box26397_13_gram73_run : box26397_13_gram71_right.bind (run row26397Orientation.signs 14 0x7240742070b4b041b140b1a5ba93a132b340ba97a297b9749274b074) = box26397_13_gram73_run0 :=
  box26397_13_gram73_run0_eq

def box26397_13_gram73 : Tree 12 := .close 14 0x7240742070b4b041b140b1a5ba93a132b340ba97a297b9749274b074
private theorem box26397_13_gram73_checked : box26397_13_gram73.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram71_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram73_run (by decide +kernel)

def box26397_13_gram71 : Tree 12 := .split 20 0xba81a132a297a793b140b0747364a293b04390726340b47663949674927460747642704232402140 4 7 (-56006931748148) box26397_13_gram72 box26397_13_gram73
private theorem box26397_13_gram71_checked : box26397_13_gram71.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram70_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram71_run box26397_13_gram71_left_eq box26397_13_gram71_right_eq box26397_13_gram72_checked box26397_13_gram73_checked

private def box26397_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram70_right.bind (run row26397Orientation.signs 3 0x70b8b0747042))).map Grid.toRows)
private def box26397_13_gram74_run0 : Option (Grid 12) := box26397_13_gram74_run0Rows.map Grid.ofRows
private theorem box26397_13_gram74_run0_eq : (box26397_13_gram70_right.bind (run row26397Orientation.signs 3 0x70b8b0747042)) = box26397_13_gram74_run0 := by decide +kernel

private theorem box26397_13_gram74_run : box26397_13_gram70_right.bind (run row26397Orientation.signs 3 0x70b8b0747042) = box26397_13_gram74_run0 :=
  box26397_13_gram74_run0_eq

def box26397_13_gram74 : Tree 12 := .close 3 0x70b8b0747042
private theorem box26397_13_gram74_checked : box26397_13_gram74.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram70_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram74_run (by decide +kernel)

def box26397_13_gram70 : Tree 12 := .split 6 0xb964804384b7b47696747642 2 4 (-113533621313308) box26397_13_gram71 box26397_13_gram74
private theorem box26397_13_gram70_checked : box26397_13_gram70.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram62_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram70_run box26397_13_gram70_left_eq box26397_13_gram70_right_eq box26397_13_gram71_checked box26397_13_gram74_checked

def box26397_13_gram62 : Tree 12 := .split 0 0x0 4 7 (-61671859677312) box26397_13_gram63 box26397_13_gram70
private theorem box26397_13_gram62_checked : box26397_13_gram62.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram62_run box26397_13_gram62_left_eq box26397_13_gram62_right_eq box26397_13_gram63_checked box26397_13_gram70_checked

def box26397_13_gram54 : Tree 12 := .split 0 0x0 2 4 (-121468412159136) box26397_13_gram55 box26397_13_gram62
private theorem box26397_13_gram54_checked : box26397_13_gram54.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram53_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram54_run box26397_13_gram54_left_eq box26397_13_gram54_right_eq box26397_13_gram55_checked box26397_13_gram62_checked

private theorem box26397_13_gram75_run : box26397_13_gram53_right.bind (run row26397Orientation.signs 0 0x0) = box26397_13_gram53_right :=
  run_from_zero row26397Orientation.signs 0 box26397_13_gram53_right

private def box26397_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram53_right 0 0 2 4 (-121468412159136) false).map Grid.toRows)
private def box26397_13_gram75_left : Option (Grid 12) := box26397_13_gram75_leftRows.map Grid.ofRows
private theorem box26397_13_gram75_left_eq : splitChild? row26397Orientation.signs box26397_13_gram53_right 0 0 2 4 (-121468412159136) false = box26397_13_gram75_left := by decide +kernel

private def box26397_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram53_right 0 0 2 4 (-121468412159136) true).map Grid.toRows)
private def box26397_13_gram75_right : Option (Grid 12) := box26397_13_gram75_rightRows.map Grid.ofRows
private theorem box26397_13_gram75_right_eq : splitChild? row26397Orientation.signs box26397_13_gram53_right 0 0 2 4 (-121468412159136) true = box26397_13_gram75_right := by decide +kernel

private def box26397_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram75_left.bind (run row26397Orientation.signs 11 0xa793a293734092747364764271427042632132402140))).map Grid.toRows)
private def box26397_13_gram76_run0 : Option (Grid 12) := box26397_13_gram76_run0Rows.map Grid.ofRows
private theorem box26397_13_gram76_run0_eq : (box26397_13_gram75_left.bind (run row26397Orientation.signs 11 0xa793a293734092747364764271427042632132402140)) = box26397_13_gram76_run0 := by decide +kernel

private theorem box26397_13_gram76_run : box26397_13_gram75_left.bind (run row26397Orientation.signs 11 0xa793a293734092747364764271427042632132402140) = box26397_13_gram76_run0 :=
  box26397_13_gram76_run0_eq

private def box26397_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram76_run0 0 0 4 7 (-39012147960656) false).map Grid.toRows)
private def box26397_13_gram76_left : Option (Grid 12) := box26397_13_gram76_leftRows.map Grid.ofRows
private theorem box26397_13_gram76_left_eq : splitChild? row26397Orientation.signs box26397_13_gram76_run0 0 0 4 7 (-39012147960656) false = box26397_13_gram76_left := by decide +kernel

private def box26397_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram76_run0 0 0 4 7 (-39012147960656) true).map Grid.toRows)
private def box26397_13_gram76_right : Option (Grid 12) := box26397_13_gram76_rightRows.map Grid.ofRows
private theorem box26397_13_gram76_right_eq : splitChild? row26397Orientation.signs box26397_13_gram76_run0 0 0 4 7 (-39012147960656) true = box26397_13_gram76_right := by decide +kernel

private def box26397_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram76_left.bind (run row26397Orientation.signs 32 0x71b4b794b974b9a3b3a2b1a2a382b7a1b2a182a132a18271ba61b261ba51a231a621a321a297a1b5b1a5ba74a132a761a261a6b8ba97a497a297a761ba51a6b8a1b5b165ba93a13265b1ba818671b340b976b165b974b1746174b074b964a293b043a13271407130a697a297b4769674927473647642))).map Grid.toRows)
private def box26397_13_gram77_run0 : Option (Grid 12) := box26397_13_gram77_run0Rows.map Grid.ofRows
private theorem box26397_13_gram77_run0_eq : (box26397_13_gram76_left.bind (run row26397Orientation.signs 32 0x71b4b794b974b9a3b3a2b1a2a382b7a1b2a182a132a18271ba61b261ba51a231a621a321a297a1b5b1a5ba74a132a761a261a6b8ba97a497a297a761ba51a6b8a1b5b165ba93a13265b1ba818671b340b976b165b974b1746174b074b964a293b043a13271407130a697a297b4769674927473647642)) = box26397_13_gram77_run0 := by decide +kernel

private def box26397_13_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram77_run0.bind (run row26397Orientation.signs 27 0x71b4b794b974b9a3b3a2b1a2a382b7a1b2a182a132a18271ba61b261ba51a231a621a321a297a1b5b1a5ba74a132a761a261a6b8ba97))).map Grid.toRows)
private def box26397_13_gram77_run32 : Option (Grid 12) := box26397_13_gram77_run32Rows.map Grid.ofRows
private theorem box26397_13_gram77_run32_eq : (box26397_13_gram77_run0.bind (run row26397Orientation.signs 27 0x71b4b794b974b9a3b3a2b1a2a382b7a1b2a182a132a18271ba61b261ba51a231a621a321a297a1b5b1a5ba74a132a761a261a6b8ba97)) = box26397_13_gram77_run32 := by decide +kernel

private theorem box26397_13_gram77_run : box26397_13_gram76_left.bind (run row26397Orientation.signs 59 0x71b4b794b974b9a3b3a2b1a2a382b7a1b2a182a132a18271ba61b261ba51a231a621a321a297a1b5b1a5ba74a132a761a261a6b8ba97a497a297a761ba51a6b8a1b5b165ba93a13265b1ba818671b340b976b165b974b1746174b074b964a293b043a13271407130a697a297b4769674927473647642) = box26397_13_gram77_run32 :=
  run_from_eq row26397Orientation.signs 32 27 0x71b4b794b974b9a3b3a2b1a2a382b7a1b2a182a132a18271ba61b261ba51a231a621a321a297a1b5b1a5ba74a132a761a261a6b8ba97a497a297a761ba51a6b8a1b5b165ba93a13265b1ba818671b340b976b165b974b1746174b074b964a293b043a13271407130a697a297b4769674927473647642 box26397_13_gram77_run0_eq (box26397_13_gram77_run32_eq)

def box26397_13_gram77 : Tree 12 := .close 59 0x71b4b794b974b9a3b3a2b1a2a382b7a1b2a182a132a18271ba61b261ba51a231a621a321a297a1b5b1a5ba74a132a761a261a6b8ba97a497a297a761ba51a6b8a1b5b165ba93a13265b1ba818671b340b976b165b974b1746174b074b964a293b043a13271407130a697a297b4769674927473647642
private theorem box26397_13_gram77_checked : box26397_13_gram77.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram76_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram77_run (by decide +kernel)

private def box26397_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram76_right.bind (run row26397Orientation.signs 32 0xa18381a2a382a182813282a132a1a231a321a297a1b58132ba718271a761a6b8a1b5b1a5a132ba818671a297b1746174a793a293a13281328271734071407130a297b4769274a793764270427340))).map Grid.toRows)
private def box26397_13_gram78_run0 : Option (Grid 12) := box26397_13_gram78_run0Rows.map Grid.ofRows
private theorem box26397_13_gram78_run0_eq : (box26397_13_gram76_right.bind (run row26397Orientation.signs 32 0xa18381a2a382a182813282a132a1a231a321a297a1b58132ba718271a761a6b8a1b5b1a5a132ba818671a297b1746174a793a293a13281328271734071407130a297b4769274a793764270427340)) = box26397_13_gram78_run0 := by decide +kernel

private def box26397_13_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram78_run0.bind (run row26397Orientation.signs 7 0xa18381a2a382a182813282a132a1))).map Grid.toRows)
private def box26397_13_gram78_run32 : Option (Grid 12) := box26397_13_gram78_run32Rows.map Grid.ofRows
private theorem box26397_13_gram78_run32_eq : (box26397_13_gram78_run0.bind (run row26397Orientation.signs 7 0xa18381a2a382a182813282a132a1)) = box26397_13_gram78_run32 := by decide +kernel

private theorem box26397_13_gram78_run : box26397_13_gram76_right.bind (run row26397Orientation.signs 39 0xa18381a2a382a182813282a132a1a231a321a297a1b58132ba718271a761a6b8a1b5b1a5a132ba818671a297b1746174a793a293a13281328271734071407130a297b4769274a793764270427340) = box26397_13_gram78_run32 :=
  run_from_eq row26397Orientation.signs 32 7 0xa18381a2a382a182813282a132a1a231a321a297a1b58132ba718271a761a6b8a1b5b1a5a132ba818671a297b1746174a793a293a13281328271734071407130a297b4769274a793764270427340 box26397_13_gram78_run0_eq (box26397_13_gram78_run32_eq)

def box26397_13_gram78 : Tree 12 := .close 39 0xa18381a2a382a182813282a132a1a231a321a297a1b58132ba718271a761a6b8a1b5b1a5a132ba818671a297b1746174a793a293a13281328271734071407130a297b4769274a793764270427340
private theorem box26397_13_gram78_checked : box26397_13_gram78.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram76_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram78_run (by decide +kernel)

def box26397_13_gram76 : Tree 12 := .split 11 0xa793a293734092747364764271427042632132402140 4 7 (-39012147960656) box26397_13_gram77 box26397_13_gram78
private theorem box26397_13_gram76_checked : box26397_13_gram76.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram75_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram76_run box26397_13_gram76_left_eq box26397_13_gram76_right_eq box26397_13_gram77_checked box26397_13_gram78_checked

private theorem box26397_13_gram79_run : box26397_13_gram75_right.bind (run row26397Orientation.signs 0 0x0) = box26397_13_gram75_right :=
  run_from_zero row26397Orientation.signs 0 box26397_13_gram75_right

private def box26397_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram75_right 0 0 4 7 (-39012147960656) false).map Grid.toRows)
private def box26397_13_gram79_left : Option (Grid 12) := box26397_13_gram79_leftRows.map Grid.ofRows
private theorem box26397_13_gram79_left_eq : splitChild? row26397Orientation.signs box26397_13_gram75_right 0 0 4 7 (-39012147960656) false = box26397_13_gram79_left := by decide +kernel

private def box26397_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram75_right 0 0 4 7 (-39012147960656) true).map Grid.toRows)
private def box26397_13_gram79_right : Option (Grid 12) := box26397_13_gram79_rightRows.map Grid.ofRows
private theorem box26397_13_gram79_right_eq : splitChild? row26397Orientation.signs box26397_13_gram75_right 0 0 4 7 (-39012147960656) true = box26397_13_gram79_right := by decide +kernel

private def box26397_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram79_left.bind (run row26397Orientation.signs 14 0x52a3a297a79373b4b340b974b274b074a2935293b043b47692747642))).map Grid.toRows)
private def box26397_13_gram80_run0 : Option (Grid 12) := box26397_13_gram80_run0Rows.map Grid.ofRows
private theorem box26397_13_gram80_run0_eq : (box26397_13_gram79_left.bind (run row26397Orientation.signs 14 0x52a3a297a79373b4b340b974b274b074a2935293b043b47692747642)) = box26397_13_gram80_run0 := by decide +kernel

private theorem box26397_13_gram80_run : box26397_13_gram79_left.bind (run row26397Orientation.signs 14 0x52a3a297a79373b4b340b974b274b074a2935293b043b47692747642) = box26397_13_gram80_run0 :=
  box26397_13_gram80_run0_eq

private def box26397_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram80_run0 0 0 2 4 (-113533621313308) false).map Grid.toRows)
private def box26397_13_gram80_left : Option (Grid 12) := box26397_13_gram80_leftRows.map Grid.ofRows
private theorem box26397_13_gram80_left_eq : splitChild? row26397Orientation.signs box26397_13_gram80_run0 0 0 2 4 (-113533621313308) false = box26397_13_gram80_left := by decide +kernel

private def box26397_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram80_run0 0 0 2 4 (-113533621313308) true).map Grid.toRows)
private def box26397_13_gram80_right : Option (Grid 12) := box26397_13_gram80_rightRows.map Grid.ofRows
private theorem box26397_13_gram80_right_eq : splitChild? row26397Orientation.signs box26397_13_gram80_run0 0 0 2 4 (-113533621313308) true = box26397_13_gram80_right := by decide +kernel

private def box26397_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram80_left.bind (run row26397Orientation.signs 12 0xb043ba81b140b976b476b16596746574b942764232402140))).map Grid.toRows)
private def box26397_13_gram81_run0 : Option (Grid 12) := box26397_13_gram81_run0Rows.map Grid.ofRows
private theorem box26397_13_gram81_run0_eq : (box26397_13_gram80_left.bind (run row26397Orientation.signs 12 0xb043ba81b140b976b476b16596746574b942764232402140)) = box26397_13_gram81_run0 := by decide +kernel

private theorem box26397_13_gram81_run : box26397_13_gram80_left.bind (run row26397Orientation.signs 12 0xb043ba81b140b976b476b16596746574b942764232402140) = box26397_13_gram81_run0 :=
  box26397_13_gram81_run0_eq

private def box26397_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram81_run0 0 0 4 7 (-44677075889820) false).map Grid.toRows)
private def box26397_13_gram81_left : Option (Grid 12) := box26397_13_gram81_leftRows.map Grid.ofRows
private theorem box26397_13_gram81_left_eq : splitChild? row26397Orientation.signs box26397_13_gram81_run0 0 0 4 7 (-44677075889820) false = box26397_13_gram81_left := by decide +kernel

private def box26397_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram81_run0 0 0 4 7 (-44677075889820) true).map Grid.toRows)
private def box26397_13_gram81_right : Option (Grid 12) := box26397_13_gram81_rightRows.map Grid.ofRows
private theorem box26397_13_gram81_right_eq : splitChild? row26397Orientation.signs box26397_13_gram81_run0 0 0 4 7 (-44677075889820) true = box26397_13_gram81_right := by decide +kernel

private def box26397_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram81_left.bind (run row26397Orientation.signs 15 0x742070b4b041b140b1a5ba93a132b340ba97a297b476b9749274b0747642))).map Grid.toRows)
private def box26397_13_gram82_run0 : Option (Grid 12) := box26397_13_gram82_run0Rows.map Grid.ofRows
private theorem box26397_13_gram82_run0_eq : (box26397_13_gram81_left.bind (run row26397Orientation.signs 15 0x742070b4b041b140b1a5ba93a132b340ba97a297b476b9749274b0747642)) = box26397_13_gram82_run0 := by decide +kernel

private theorem box26397_13_gram82_run : box26397_13_gram81_left.bind (run row26397Orientation.signs 15 0x742070b4b041b140b1a5ba93a132b340ba97a297b476b9749274b0747642) = box26397_13_gram82_run0 :=
  box26397_13_gram82_run0_eq

def box26397_13_gram82 : Tree 12 := .close 15 0x742070b4b041b140b1a5ba93a132b340ba97a297b476b9749274b0747642
private theorem box26397_13_gram82_checked : box26397_13_gram82.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram81_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram82_run (by decide +kernel)

private def box26397_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram81_right.bind (run row26397Orientation.signs 18 0xb951954154b0b940b1409140913050b9b476b9749174b074907450939072764271427042))).map Grid.toRows)
private def box26397_13_gram83_run0 : Option (Grid 12) := box26397_13_gram83_run0Rows.map Grid.ofRows
private theorem box26397_13_gram83_run0_eq : (box26397_13_gram81_right.bind (run row26397Orientation.signs 18 0xb951954154b0b940b1409140913050b9b476b9749174b074907450939072764271427042)) = box26397_13_gram83_run0 := by decide +kernel

private theorem box26397_13_gram83_run : box26397_13_gram81_right.bind (run row26397Orientation.signs 18 0xb951954154b0b940b1409140913050b9b476b9749174b074907450939072764271427042) = box26397_13_gram83_run0 :=
  box26397_13_gram83_run0_eq

def box26397_13_gram83 : Tree 12 := .close 18 0xb951954154b0b940b1409140913050b9b476b9749174b074907450939072764271427042
private theorem box26397_13_gram83_checked : box26397_13_gram83.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram81_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram83_run (by decide +kernel)

def box26397_13_gram81 : Tree 12 := .split 12 0xb043ba81b140b976b476b16596746574b942764232402140 4 7 (-44677075889820) box26397_13_gram82 box26397_13_gram83
private theorem box26397_13_gram81_checked : box26397_13_gram81.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram80_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram81_run box26397_13_gram81_left_eq box26397_13_gram81_right_eq box26397_13_gram82_checked box26397_13_gram83_checked

private def box26397_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram80_right.bind (run row26397Orientation.signs 10 0xb25152b021b0b240b140b476b165b07476427042))).map Grid.toRows)
private def box26397_13_gram84_run0 : Option (Grid 12) := box26397_13_gram84_run0Rows.map Grid.ofRows
private theorem box26397_13_gram84_run0_eq : (box26397_13_gram80_right.bind (run row26397Orientation.signs 10 0xb25152b021b0b240b140b476b165b07476427042)) = box26397_13_gram84_run0 := by decide +kernel

private theorem box26397_13_gram84_run : box26397_13_gram80_right.bind (run row26397Orientation.signs 10 0xb25152b021b0b240b140b476b165b07476427042) = box26397_13_gram84_run0 :=
  box26397_13_gram84_run0_eq

def box26397_13_gram84 : Tree 12 := .close 10 0xb25152b021b0b240b140b476b165b07476427042
private theorem box26397_13_gram84_checked : box26397_13_gram84.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram80_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram84_run (by decide +kernel)

def box26397_13_gram80 : Tree 12 := .split 14 0x52a3a297a79373b4b340b974b274b074a2935293b043b47692747642 2 4 (-113533621313308) box26397_13_gram81 box26397_13_gram84
private theorem box26397_13_gram80_checked : box26397_13_gram80.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram79_left = true :=
  Tree.checkToFrom_split_eq box26397_13_gram80_run box26397_13_gram80_left_eq box26397_13_gram80_right_eq box26397_13_gram81_checked box26397_13_gram84_checked

private def box26397_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram79_right.bind (run row26397Orientation.signs 12 0x75a9a79373b4b340b074b043804384b7a487b47692747642))).map Grid.toRows)
private def box26397_13_gram85_run0 : Option (Grid 12) := box26397_13_gram85_run0Rows.map Grid.ofRows
private theorem box26397_13_gram85_run0_eq : (box26397_13_gram79_right.bind (run row26397Orientation.signs 12 0x75a9a79373b4b340b074b043804384b7a487b47692747642)) = box26397_13_gram85_run0 := by decide +kernel

private theorem box26397_13_gram85_run : box26397_13_gram79_right.bind (run row26397Orientation.signs 12 0x75a9a79373b4b340b074b043804384b7a487b47692747642) = box26397_13_gram85_run0 :=
  box26397_13_gram85_run0_eq

private def box26397_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram85_run0 0 0 2 4 (-113533621313308) false).map Grid.toRows)
private def box26397_13_gram85_left : Option (Grid 12) := box26397_13_gram85_leftRows.map Grid.ofRows
private theorem box26397_13_gram85_left_eq : splitChild? row26397Orientation.signs box26397_13_gram85_run0 0 0 2 4 (-113533621313308) false = box26397_13_gram85_left := by decide +kernel

private def box26397_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_13_gram85_run0 0 0 2 4 (-113533621313308) true).map Grid.toRows)
private def box26397_13_gram85_right : Option (Grid 12) := box26397_13_gram85_rightRows.map Grid.ofRows
private theorem box26397_13_gram85_right_eq : splitChild? row26397Orientation.signs box26397_13_gram85_run0 0 0 2 4 (-113533621313308) true = box26397_13_gram85_right := by decide +kernel

private def box26397_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram85_left.bind (run row26397Orientation.signs 30 0x716575b475a46174a7b365b3a4b354b3ba5365b1b78154717531a490b3406340b14071407130a087b4765476b16580b4b07490746074907276427042))).map Grid.toRows)
private def box26397_13_gram86_run0 : Option (Grid 12) := box26397_13_gram86_run0Rows.map Grid.ofRows
private theorem box26397_13_gram86_run0_eq : (box26397_13_gram85_left.bind (run row26397Orientation.signs 30 0x716575b475a46174a7b365b3a4b354b3ba5365b1b78154717531a490b3406340b14071407130a087b4765476b16580b4b07490746074907276427042)) = box26397_13_gram86_run0 := by decide +kernel

private theorem box26397_13_gram86_run : box26397_13_gram85_left.bind (run row26397Orientation.signs 30 0x716575b475a46174a7b365b3a4b354b3ba5365b1b78154717531a490b3406340b14071407130a087b4765476b16580b4b07490746074907276427042) = box26397_13_gram86_run0 :=
  box26397_13_gram86_run0_eq

def box26397_13_gram86 : Tree 12 := .close 30 0x716575b475a46174a7b365b3a4b354b3ba5365b1b78154717531a490b3406340b14071407130a087b4765476b16580b4b07490746074907276427042
private theorem box26397_13_gram86_checked : box26397_13_gram86.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram85_left = true :=
  Tree.checkToFrom_close_eq box26397_13_gram86_run (by decide +kernel)

private def box26397_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_13_gram85_right.bind (run row26397Orientation.signs 7 0xba83ba53b340b476b07476427042))).map Grid.toRows)
private def box26397_13_gram87_run0 : Option (Grid 12) := box26397_13_gram87_run0Rows.map Grid.ofRows
private theorem box26397_13_gram87_run0_eq : (box26397_13_gram85_right.bind (run row26397Orientation.signs 7 0xba83ba53b340b476b07476427042)) = box26397_13_gram87_run0 := by decide +kernel

private theorem box26397_13_gram87_run : box26397_13_gram85_right.bind (run row26397Orientation.signs 7 0xba83ba53b340b476b07476427042) = box26397_13_gram87_run0 :=
  box26397_13_gram87_run0_eq

def box26397_13_gram87 : Tree 12 := .close 7 0xba83ba53b340b476b07476427042
private theorem box26397_13_gram87_checked : box26397_13_gram87.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram85_right = true :=
  Tree.checkToFrom_close_eq box26397_13_gram87_run (by decide +kernel)

def box26397_13_gram85 : Tree 12 := .split 12 0x75a9a79373b4b340b074b043804384b7a487b47692747642 2 4 (-113533621313308) box26397_13_gram86 box26397_13_gram87
private theorem box26397_13_gram85_checked : box26397_13_gram85.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram79_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram85_run box26397_13_gram85_left_eq box26397_13_gram85_right_eq box26397_13_gram86_checked box26397_13_gram87_checked

def box26397_13_gram79 : Tree 12 := .split 0 0x0 4 7 (-39012147960656) box26397_13_gram80 box26397_13_gram85
private theorem box26397_13_gram79_checked : box26397_13_gram79.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram75_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram79_run box26397_13_gram79_left_eq box26397_13_gram79_right_eq box26397_13_gram80_checked box26397_13_gram85_checked

def box26397_13_gram75 : Tree 12 := .split 0 0x0 2 4 (-121468412159136) box26397_13_gram76 box26397_13_gram79
private theorem box26397_13_gram75_checked : box26397_13_gram75.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram53_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram75_run box26397_13_gram75_left_eq box26397_13_gram75_right_eq box26397_13_gram76_checked box26397_13_gram79_checked

def box26397_13_gram53 : Tree 12 := .split 0 0x0 4 7 (-50342003818984) box26397_13_gram54 box26397_13_gram75
private theorem box26397_13_gram53_checked : box26397_13_gram53.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram51_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram53_run box26397_13_gram53_left_eq box26397_13_gram53_right_eq box26397_13_gram54_checked box26397_13_gram75_checked

def box26397_13_gram51 : Tree 12 := .split 0 0x0 2 4 (-137337993850792) box26397_13_gram52 box26397_13_gram53
theorem box26397_13_gram51_checked : box26397_13_gram51.checkToFrom row26397Orientation.signs (fun _ => false) box26397_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box26397_13_gram51_run box26397_13_gram51_left_eq box26397_13_gram51_right_eq box26397_13_gram52_checked box26397_13_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

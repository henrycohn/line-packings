module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box03.Bounds

/-! # Gram checks for row 36653 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_3_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram110_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_3_gram138_run0 : Option (Grid 11) := box36653_3_gram138_run0Rows.map Grid.ofRows
private theorem box36653_3_gram138_run0_eq : (box36653_3_gram110_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_3_gram138_run0 := by decide +kernel

private theorem box36653_3_gram138_run : box36653_3_gram110_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_3_gram138_run0 :=
  box36653_3_gram138_run0_eq

private def box36653_3_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram138_run0 0 0 0 8 (41571745234831) false).map Grid.toRows)
private def box36653_3_gram138_left : Option (Grid 11) := box36653_3_gram138_leftRows.map Grid.ofRows
private theorem box36653_3_gram138_left_eq : splitChild? row36653Orientation.signs box36653_3_gram138_run0 0 0 0 8 (41571745234831) false = box36653_3_gram138_left := by decide +kernel

private def box36653_3_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram138_run0 0 0 0 8 (41571745234831) true).map Grid.toRows)
private def box36653_3_gram138_right : Option (Grid 11) := box36653_3_gram138_rightRows.map Grid.ofRows
private theorem box36653_3_gram138_right_eq : splitChild? row36653Orientation.signs box36653_3_gram138_run0 0 0 0 8 (41571745234831) true = box36653_3_gram138_right := by decide +kernel

private def box36653_3_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram138_left.bind (run row36653Orientation.signs 1 0x6083))).map Grid.toRows)
private def box36653_3_gram139_run0 : Option (Grid 11) := box36653_3_gram139_run0Rows.map Grid.ofRows
private theorem box36653_3_gram139_run0_eq : (box36653_3_gram138_left.bind (run row36653Orientation.signs 1 0x6083)) = box36653_3_gram139_run0 := by decide +kernel

private theorem box36653_3_gram139_run : box36653_3_gram138_left.bind (run row36653Orientation.signs 1 0x6083) = box36653_3_gram139_run0 :=
  box36653_3_gram139_run0_eq

private def box36653_3_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram139_run0 0 0 5 8 (-144482044541166) false).map Grid.toRows)
private def box36653_3_gram139_left : Option (Grid 11) := box36653_3_gram139_leftRows.map Grid.ofRows
private theorem box36653_3_gram139_left_eq : splitChild? row36653Orientation.signs box36653_3_gram139_run0 0 0 5 8 (-144482044541166) false = box36653_3_gram139_left := by decide +kernel

private def box36653_3_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram139_run0 0 0 5 8 (-144482044541166) true).map Grid.toRows)
private def box36653_3_gram139_right : Option (Grid 11) := box36653_3_gram139_rightRows.map Grid.ofRows
private theorem box36653_3_gram139_right_eq : splitChild? row36653Orientation.signs box36653_3_gram139_run0 0 0 5 8 (-144482044541166) true = box36653_3_gram139_right := by decide +kernel

private def box36653_3_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram139_left.bind (run row36653Orientation.signs 8 0x64806430408664a5a685806360526520605265a854a8))).map Grid.toRows)
private def box36653_3_gram140_run0 : Option (Grid 11) := box36653_3_gram140_run0Rows.map Grid.ofRows
private theorem box36653_3_gram140_run0_eq : (box36653_3_gram139_left.bind (run row36653Orientation.signs 8 0x64806430408664a5a685806360526520605265a854a8)) = box36653_3_gram140_run0 := by decide +kernel

private def box36653_3_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram140_run0.bind (run row36653Orientation.signs 3 0x648064304086))).map Grid.toRows)
private def box36653_3_gram140_run8 : Option (Grid 11) := box36653_3_gram140_run8Rows.map Grid.ofRows
private theorem box36653_3_gram140_run8_eq : (box36653_3_gram140_run0.bind (run row36653Orientation.signs 3 0x648064304086)) = box36653_3_gram140_run8 := by decide +kernel

private theorem box36653_3_gram140_run : box36653_3_gram139_left.bind (run row36653Orientation.signs 11 0x64806430408664a5a685806360526520605265a854a8) = box36653_3_gram140_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x64806430408664a5a685806360526520605265a854a8 box36653_3_gram140_run0_eq (box36653_3_gram140_run8_eq)

def box36653_3_gram140 : Tree 11 := .close 11 0x64806430408664a5a685806360526520605265a854a8
private theorem box36653_3_gram140_checked : box36653_3_gram140.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram139_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram140_run (by decide +kernel)

private def box36653_3_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram139_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_3_gram141_run0 : Option (Grid 11) := box36653_3_gram141_run0Rows.map Grid.ofRows
private theorem box36653_3_gram141_run0_eq : (box36653_3_gram139_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_3_gram141_run0 := by decide +kernel

private theorem box36653_3_gram141_run : box36653_3_gram139_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_3_gram141_run0 :=
  box36653_3_gram141_run0_eq

private def box36653_3_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram141_run0 0 0 0 5 (170209619367749) false).map Grid.toRows)
private def box36653_3_gram141_left : Option (Grid 11) := box36653_3_gram141_leftRows.map Grid.ofRows
private theorem box36653_3_gram141_left_eq : splitChild? row36653Orientation.signs box36653_3_gram141_run0 0 0 0 5 (170209619367749) false = box36653_3_gram141_left := by decide +kernel

private def box36653_3_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram141_run0 0 0 0 5 (170209619367749) true).map Grid.toRows)
private def box36653_3_gram141_right : Option (Grid 11) := box36653_3_gram141_rightRows.map Grid.ofRows
private theorem box36653_3_gram141_right_eq : splitChild? row36653Orientation.signs box36653_3_gram141_run0 0 0 0 5 (170209619367749) true = box36653_3_gram141_right := by decide +kernel

private def box36653_3_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram141_left.bind (run row36653Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box36653_3_gram142_run0 : Option (Grid 11) := box36653_3_gram142_run0Rows.map Grid.ofRows
private theorem box36653_3_gram142_run0_eq : (box36653_3_gram141_left.bind (run row36653Orientation.signs 2 0x60522150)) = box36653_3_gram142_run0 := by decide +kernel

private theorem box36653_3_gram142_run : box36653_3_gram141_left.bind (run row36653Orientation.signs 2 0x60522150) = box36653_3_gram142_run0 :=
  box36653_3_gram142_run0_eq

private def box36653_3_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram142_run0 0 0 0 8 (15844170408247) false).map Grid.toRows)
private def box36653_3_gram142_left : Option (Grid 11) := box36653_3_gram142_leftRows.map Grid.ofRows
private theorem box36653_3_gram142_left_eq : splitChild? row36653Orientation.signs box36653_3_gram142_run0 0 0 0 8 (15844170408247) false = box36653_3_gram142_left := by decide +kernel

private def box36653_3_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram142_run0 0 0 0 8 (15844170408247) true).map Grid.toRows)
private def box36653_3_gram142_right : Option (Grid 11) := box36653_3_gram142_rightRows.map Grid.ofRows
private theorem box36653_3_gram142_right_eq : splitChild? row36653Orientation.signs box36653_3_gram142_run0 0 0 0 8 (15844170408247) true = box36653_3_gram142_right := by decide +kernel

private def box36653_3_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram142_left.bind (run row36653Orientation.signs 8 0x541054a6408660a46532405164a0a68053a854a6a685a085a365a0526052652053103210a286a685a08360836582318082508150))).map Grid.toRows)
private def box36653_3_gram143_run0 : Option (Grid 11) := box36653_3_gram143_run0Rows.map Grid.ofRows
private theorem box36653_3_gram143_run0_eq : (box36653_3_gram142_left.bind (run row36653Orientation.signs 8 0x541054a6408660a46532405164a0a68053a854a6a685a085a365a0526052652053103210a286a685a08360836582318082508150)) = box36653_3_gram143_run0 := by decide +kernel

private def box36653_3_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram143_run0.bind (run row36653Orientation.signs 8 0x541054a6408660a46532405164a0a68053a854a6a685a085a365a0526052652053103210))).map Grid.toRows)
private def box36653_3_gram143_run8 : Option (Grid 11) := box36653_3_gram143_run8Rows.map Grid.ofRows
private theorem box36653_3_gram143_run8_eq : (box36653_3_gram143_run0.bind (run row36653Orientation.signs 8 0x541054a6408660a46532405164a0a68053a854a6a685a085a365a0526052652053103210)) = box36653_3_gram143_run8 := by decide +kernel

private def box36653_3_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram143_run8.bind (run row36653Orientation.signs 8 0x541054a6408660a46532405164a0a68053a854a6))).map Grid.toRows)
private def box36653_3_gram143_run16 : Option (Grid 11) := box36653_3_gram143_run16Rows.map Grid.ofRows
private theorem box36653_3_gram143_run16_eq : (box36653_3_gram143_run8.bind (run row36653Orientation.signs 8 0x541054a6408660a46532405164a0a68053a854a6)) = box36653_3_gram143_run16 := by decide +kernel

private def box36653_3_gram143_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram143_run16.bind (run row36653Orientation.signs 2 0x541054a6))).map Grid.toRows)
private def box36653_3_gram143_run24 : Option (Grid 11) := box36653_3_gram143_run24Rows.map Grid.ofRows
private theorem box36653_3_gram143_run24_eq : (box36653_3_gram143_run16.bind (run row36653Orientation.signs 2 0x541054a6)) = box36653_3_gram143_run24 := by decide +kernel

private theorem box36653_3_gram143_run : box36653_3_gram142_left.bind (run row36653Orientation.signs 26 0x541054a6408660a46532405164a0a68053a854a6a685a085a365a0526052652053103210a286a685a08360836582318082508150) = box36653_3_gram143_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x541054a6408660a46532405164a0a68053a854a6a685a085a365a0526052652053103210a286a685a08360836582318082508150 box36653_3_gram143_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x541054a6408660a46532405164a0a68053a854a6a685a085a365a0526052652053103210 box36653_3_gram143_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x541054a6408660a46532405164a0a68053a854a6 box36653_3_gram143_run16_eq (box36653_3_gram143_run24_eq)))

def box36653_3_gram143 : Tree 11 := .close 26 0x541054a6408660a46532405164a0a68053a854a6a685a085a365a0526052652053103210a286a685a08360836582318082508150
private theorem box36653_3_gram143_checked : box36653_3_gram143.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram142_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram143_run (by decide +kernel)

private def box36653_3_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram142_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_3_gram144_run0 : Option (Grid 11) := box36653_3_gram144_run0Rows.map Grid.ofRows
private theorem box36653_3_gram144_run0_eq : (box36653_3_gram142_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_3_gram144_run0 := by decide +kernel

private theorem box36653_3_gram144_run : box36653_3_gram142_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_3_gram144_run0 :=
  box36653_3_gram144_run0_eq

private def box36653_3_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram144_run0 0 0 5 8 (-118754469714583) false).map Grid.toRows)
private def box36653_3_gram144_left : Option (Grid 11) := box36653_3_gram144_leftRows.map Grid.ofRows
private theorem box36653_3_gram144_left_eq : splitChild? row36653Orientation.signs box36653_3_gram144_run0 0 0 5 8 (-118754469714583) false = box36653_3_gram144_left := by decide +kernel

private def box36653_3_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram144_run0 0 0 5 8 (-118754469714583) true).map Grid.toRows)
private def box36653_3_gram144_right : Option (Grid 11) := box36653_3_gram144_rightRows.map Grid.ofRows
private theorem box36653_3_gram144_right_eq : splitChild? row36653Orientation.signs box36653_3_gram144_run0 0 0 5 8 (-118754469714583) true = box36653_3_gram144_right := by decide +kernel

private def box36653_3_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram144_left.bind (run row36653Orientation.signs 8 0x635065306520651053a8a36560a46184a0836152a05260524051531065a864a854a853a8a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_3_gram145_run0 : Option (Grid 11) := box36653_3_gram145_run0Rows.map Grid.ofRows
private theorem box36653_3_gram145_run0_eq : (box36653_3_gram144_left.bind (run row36653Orientation.signs 8 0x635065306520651053a8a36560a46184a0836152a05260524051531065a864a854a853a8a386a685a2856582318082508150)) = box36653_3_gram145_run0 := by decide +kernel

private def box36653_3_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram145_run0.bind (run row36653Orientation.signs 8 0x635065306520651053a8a36560a46184a0836152a05260524051531065a864a854a8))).map Grid.toRows)
private def box36653_3_gram145_run8 : Option (Grid 11) := box36653_3_gram145_run8Rows.map Grid.ofRows
private theorem box36653_3_gram145_run8_eq : (box36653_3_gram145_run0.bind (run row36653Orientation.signs 8 0x635065306520651053a8a36560a46184a0836152a05260524051531065a864a854a8)) = box36653_3_gram145_run8 := by decide +kernel

private def box36653_3_gram145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram145_run8.bind (run row36653Orientation.signs 8 0x635065306520651053a8a36560a46184a083))).map Grid.toRows)
private def box36653_3_gram145_run16 : Option (Grid 11) := box36653_3_gram145_run16Rows.map Grid.ofRows
private theorem box36653_3_gram145_run16_eq : (box36653_3_gram145_run8.bind (run row36653Orientation.signs 8 0x635065306520651053a8a36560a46184a083)) = box36653_3_gram145_run16 := by decide +kernel

private def box36653_3_gram145_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram145_run16.bind (run row36653Orientation.signs 1 0x6350))).map Grid.toRows)
private def box36653_3_gram145_run24 : Option (Grid 11) := box36653_3_gram145_run24Rows.map Grid.ofRows
private theorem box36653_3_gram145_run24_eq : (box36653_3_gram145_run16.bind (run row36653Orientation.signs 1 0x6350)) = box36653_3_gram145_run24 := by decide +kernel

private theorem box36653_3_gram145_run : box36653_3_gram144_left.bind (run row36653Orientation.signs 25 0x635065306520651053a8a36560a46184a0836152a05260524051531065a864a854a853a8a386a685a2856582318082508150) = box36653_3_gram145_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x635065306520651053a8a36560a46184a0836152a05260524051531065a864a854a853a8a386a685a2856582318082508150 box36653_3_gram145_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x635065306520651053a8a36560a46184a0836152a05260524051531065a864a854a8 box36653_3_gram145_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x635065306520651053a8a36560a46184a083 box36653_3_gram145_run16_eq (box36653_3_gram145_run24_eq)))

def box36653_3_gram145 : Tree 11 := .close 25 0x635065306520651053a8a36560a46184a0836152a05260524051531065a864a854a853a8a386a685a2856582318082508150
private theorem box36653_3_gram145_checked : box36653_3_gram145.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram144_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram145_run (by decide +kernel)

private def box36653_3_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram144_right.bind (run row36653Orientation.signs 8 0xa064a0836453805365324051a6805480538043808530541053a840a6a685a085a365a083a052605265324051321053a854a6a386a685a28565825380318082508150))).map Grid.toRows)
private def box36653_3_gram146_run0 : Option (Grid 11) := box36653_3_gram146_run0Rows.map Grid.ofRows
private theorem box36653_3_gram146_run0_eq : (box36653_3_gram144_right.bind (run row36653Orientation.signs 8 0xa064a0836453805365324051a6805480538043808530541053a840a6a685a085a365a083a052605265324051321053a854a6a386a685a28565825380318082508150)) = box36653_3_gram146_run0 := by decide +kernel

private def box36653_3_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram146_run0.bind (run row36653Orientation.signs 8 0xa064a0836453805365324051a6805480538043808530541053a840a6a685a085a365a083a052605265324051321053a854a6))).map Grid.toRows)
private def box36653_3_gram146_run8 : Option (Grid 11) := box36653_3_gram146_run8Rows.map Grid.ofRows
private theorem box36653_3_gram146_run8_eq : (box36653_3_gram146_run0.bind (run row36653Orientation.signs 8 0xa064a0836453805365324051a6805480538043808530541053a840a6a685a085a365a083a052605265324051321053a854a6)) = box36653_3_gram146_run8 := by decide +kernel

private def box36653_3_gram146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram146_run8.bind (run row36653Orientation.signs 8 0xa064a0836453805365324051a6805480538043808530541053a840a6a685a085a365))).map Grid.toRows)
private def box36653_3_gram146_run16 : Option (Grid 11) := box36653_3_gram146_run16Rows.map Grid.ofRows
private theorem box36653_3_gram146_run16_eq : (box36653_3_gram146_run8.bind (run row36653Orientation.signs 8 0xa064a0836453805365324051a6805480538043808530541053a840a6a685a085a365)) = box36653_3_gram146_run16 := by decide +kernel

private def box36653_3_gram146_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram146_run16.bind (run row36653Orientation.signs 8 0xa064a0836453805365324051a68054805380))).map Grid.toRows)
private def box36653_3_gram146_run24 : Option (Grid 11) := box36653_3_gram146_run24Rows.map Grid.ofRows
private theorem box36653_3_gram146_run24_eq : (box36653_3_gram146_run16.bind (run row36653Orientation.signs 8 0xa064a0836453805365324051a68054805380)) = box36653_3_gram146_run24 := by decide +kernel

private def box36653_3_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram146_run24.bind (run row36653Orientation.signs 1 0xa064))).map Grid.toRows)
private def box36653_3_gram146_run32 : Option (Grid 11) := box36653_3_gram146_run32Rows.map Grid.ofRows
private theorem box36653_3_gram146_run32_eq : (box36653_3_gram146_run24.bind (run row36653Orientation.signs 1 0xa064)) = box36653_3_gram146_run32 := by decide +kernel

private theorem box36653_3_gram146_run : box36653_3_gram144_right.bind (run row36653Orientation.signs 33 0xa064a0836453805365324051a6805480538043808530541053a840a6a685a085a365a083a052605265324051321053a854a6a386a685a28565825380318082508150) = box36653_3_gram146_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0xa064a0836453805365324051a6805480538043808530541053a840a6a685a085a365a083a052605265324051321053a854a6a386a685a28565825380318082508150 box36653_3_gram146_run0_eq (run_from_eq row36653Orientation.signs 8 17 0xa064a0836453805365324051a6805480538043808530541053a840a6a685a085a365a083a052605265324051321053a854a6 box36653_3_gram146_run8_eq (run_from_eq row36653Orientation.signs 8 9 0xa064a0836453805365324051a6805480538043808530541053a840a6a685a085a365 box36653_3_gram146_run16_eq (run_from_eq row36653Orientation.signs 8 1 0xa064a0836453805365324051a68054805380 box36653_3_gram146_run24_eq (box36653_3_gram146_run32_eq))))

def box36653_3_gram146 : Tree 11 := .close 33 0xa064a0836453805365324051a6805480538043808530541053a840a6a685a085a365a083a052605265324051321053a854a6a386a685a28565825380318082508150
private theorem box36653_3_gram146_checked : box36653_3_gram146.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram144_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram146_run (by decide +kernel)

def box36653_3_gram144 : Tree 11 := .split 3 0x531031808150 5 8 (-118754469714583) box36653_3_gram145 box36653_3_gram146
private theorem box36653_3_gram144_checked : box36653_3_gram144.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram142_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram144_run box36653_3_gram144_left_eq box36653_3_gram144_right_eq box36653_3_gram145_checked box36653_3_gram146_checked

def box36653_3_gram142 : Tree 11 := .split 2 0x60522150 0 8 (15844170408247) box36653_3_gram143 box36653_3_gram144
private theorem box36653_3_gram142_checked : box36653_3_gram142.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram141_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram142_run box36653_3_gram142_left_eq box36653_3_gram142_right_eq box36653_3_gram143_checked box36653_3_gram144_checked

private def box36653_3_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram141_right.bind (run row36653Orientation.signs 2 0x21506520))).map Grid.toRows)
private def box36653_3_gram147_run0 : Option (Grid 11) := box36653_3_gram147_run0Rows.map Grid.ofRows
private theorem box36653_3_gram147_run0_eq : (box36653_3_gram141_right.bind (run row36653Orientation.signs 2 0x21506520)) = box36653_3_gram147_run0 := by decide +kernel

private theorem box36653_3_gram147_run : box36653_3_gram141_right.bind (run row36653Orientation.signs 2 0x21506520) = box36653_3_gram147_run0 :=
  box36653_3_gram147_run0_eq

private def box36653_3_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram147_run0 0 0 0 8 (15844170408247) false).map Grid.toRows)
private def box36653_3_gram147_left : Option (Grid 11) := box36653_3_gram147_leftRows.map Grid.ofRows
private theorem box36653_3_gram147_left_eq : splitChild? row36653Orientation.signs box36653_3_gram147_run0 0 0 0 8 (15844170408247) false = box36653_3_gram147_left := by decide +kernel

private def box36653_3_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram147_run0 0 0 0 8 (15844170408247) true).map Grid.toRows)
private def box36653_3_gram147_right : Option (Grid 11) := box36653_3_gram147_rightRows.map Grid.ofRows
private theorem box36653_3_gram147_right_eq : splitChild? row36653Orientation.signs box36653_3_gram147_run0 0 0 0 8 (15844170408247) true = box36653_3_gram147_right := by decide +kernel

private def box36653_3_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram147_left.bind (run row36653Orientation.signs 8 0x8064405164806450541054a640a6a685a065a06260524051652054a6a685605265206083603232808250))).map Grid.toRows)
private def box36653_3_gram148_run0 : Option (Grid 11) := box36653_3_gram148_run0Rows.map Grid.ofRows
private theorem box36653_3_gram148_run0_eq : (box36653_3_gram147_left.bind (run row36653Orientation.signs 8 0x8064405164806450541054a640a6a685a065a06260524051652054a6a685605265206083603232808250)) = box36653_3_gram148_run0 := by decide +kernel

private def box36653_3_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram148_run0.bind (run row36653Orientation.signs 8 0x8064405164806450541054a640a6a685a065a062605240516520))).map Grid.toRows)
private def box36653_3_gram148_run8 : Option (Grid 11) := box36653_3_gram148_run8Rows.map Grid.ofRows
private theorem box36653_3_gram148_run8_eq : (box36653_3_gram148_run0.bind (run row36653Orientation.signs 8 0x8064405164806450541054a640a6a685a065a062605240516520)) = box36653_3_gram148_run8 := by decide +kernel

private def box36653_3_gram148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram148_run8.bind (run row36653Orientation.signs 5 0x80644051648064505410))).map Grid.toRows)
private def box36653_3_gram148_run16 : Option (Grid 11) := box36653_3_gram148_run16Rows.map Grid.ofRows
private theorem box36653_3_gram148_run16_eq : (box36653_3_gram148_run8.bind (run row36653Orientation.signs 5 0x80644051648064505410)) = box36653_3_gram148_run16 := by decide +kernel

private theorem box36653_3_gram148_run : box36653_3_gram147_left.bind (run row36653Orientation.signs 21 0x8064405164806450541054a640a6a685a065a06260524051652054a6a685605265206083603232808250) = box36653_3_gram148_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x8064405164806450541054a640a6a685a065a06260524051652054a6a685605265206083603232808250 box36653_3_gram148_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x8064405164806450541054a640a6a685a065a062605240516520 box36653_3_gram148_run8_eq (box36653_3_gram148_run16_eq))

def box36653_3_gram148 : Tree 11 := .close 21 0x8064405164806450541054a640a6a685a065a06260524051652054a6a685605265206083603232808250
private theorem box36653_3_gram148_checked : box36653_3_gram148.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram147_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram148_run (by decide +kernel)

private def box36653_3_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram147_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_3_gram149_run0 : Option (Grid 11) := box36653_3_gram149_run0Rows.map Grid.ofRows
private theorem box36653_3_gram149_run0_eq : (box36653_3_gram147_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_3_gram149_run0 := by decide +kernel

private theorem box36653_3_gram149_run : box36653_3_gram147_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_3_gram149_run0 :=
  box36653_3_gram149_run0_eq

private def box36653_3_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram149_run0 0 0 5 8 (-118754469714583) false).map Grid.toRows)
private def box36653_3_gram149_left : Option (Grid 11) := box36653_3_gram149_leftRows.map Grid.ofRows
private theorem box36653_3_gram149_left_eq : splitChild? row36653Orientation.signs box36653_3_gram149_run0 0 0 5 8 (-118754469714583) false = box36653_3_gram149_left := by decide +kernel

private def box36653_3_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram149_run0 0 0 5 8 (-118754469714583) true).map Grid.toRows)
private def box36653_3_gram149_right : Option (Grid 11) := box36653_3_gram149_rightRows.map Grid.ofRows
private theorem box36653_3_gram149_right_eq : splitChild? row36653Orientation.signs box36653_3_gram149_run0 0 0 5 8 (-118754469714583) true = box36653_3_gram149_right := by decide +kernel

private def box36653_3_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram149_left.bind (run row36653Orientation.signs 8 0x504154804086605264a0a6806520a0626052405165a854a8a685a285))).map Grid.toRows)
private def box36653_3_gram150_run0 : Option (Grid 11) := box36653_3_gram150_run0Rows.map Grid.ofRows
private theorem box36653_3_gram150_run0_eq : (box36653_3_gram149_left.bind (run row36653Orientation.signs 8 0x504154804086605264a0a6806520a0626052405165a854a8a685a285)) = box36653_3_gram150_run0 := by decide +kernel

private def box36653_3_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram150_run0.bind (run row36653Orientation.signs 6 0x504154804086605264a0a680))).map Grid.toRows)
private def box36653_3_gram150_run8 : Option (Grid 11) := box36653_3_gram150_run8Rows.map Grid.ofRows
private theorem box36653_3_gram150_run8_eq : (box36653_3_gram150_run0.bind (run row36653Orientation.signs 6 0x504154804086605264a0a680)) = box36653_3_gram150_run8 := by decide +kernel

private theorem box36653_3_gram150_run : box36653_3_gram149_left.bind (run row36653Orientation.signs 14 0x504154804086605264a0a6806520a0626052405165a854a8a685a285) = box36653_3_gram150_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x504154804086605264a0a6806520a0626052405165a854a8a685a285 box36653_3_gram150_run0_eq (box36653_3_gram150_run8_eq)

def box36653_3_gram150 : Tree 11 := .close 14 0x504154804086605264a0a6806520a0626052405165a854a8a685a285
private theorem box36653_3_gram150_checked : box36653_3_gram150.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram149_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram150_run (by decide +kernel)

private def box36653_3_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram149_right.bind (run row36653Orientation.signs 8 0x50415420421054a642862186408681a561a560a2a1424051648065205410421040a6428660a46184a08364a0a680a085a365a083a05260525310a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_3_gram151_run0 : Option (Grid 11) := box36653_3_gram151_run0Rows.map Grid.ofRows
private theorem box36653_3_gram151_run0_eq : (box36653_3_gram149_right.bind (run row36653Orientation.signs 8 0x50415420421054a642862186408681a561a560a2a1424051648065205410421040a6428660a46184a08364a0a680a085a365a083a05260525310a386a685a2856582318082508150)) = box36653_3_gram151_run0 := by decide +kernel

private def box36653_3_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram151_run0.bind (run row36653Orientation.signs 8 0x50415420421054a642862186408681a561a560a2a1424051648065205410421040a6428660a46184a08364a0a680a085a365a083a0526052))).map Grid.toRows)
private def box36653_3_gram151_run8 : Option (Grid 11) := box36653_3_gram151_run8Rows.map Grid.ofRows
private theorem box36653_3_gram151_run8_eq : (box36653_3_gram151_run0.bind (run row36653Orientation.signs 8 0x50415420421054a642862186408681a561a560a2a1424051648065205410421040a6428660a46184a08364a0a680a085a365a083a0526052)) = box36653_3_gram151_run8 := by decide +kernel

private def box36653_3_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram151_run8.bind (run row36653Orientation.signs 8 0x50415420421054a642862186408681a561a560a2a1424051648065205410421040a6428660a46184))).map Grid.toRows)
private def box36653_3_gram151_run16 : Option (Grid 11) := box36653_3_gram151_run16Rows.map Grid.ofRows
private theorem box36653_3_gram151_run16_eq : (box36653_3_gram151_run8.bind (run row36653Orientation.signs 8 0x50415420421054a642862186408681a561a560a2a1424051648065205410421040a6428660a46184)) = box36653_3_gram151_run16 := by decide +kernel

private def box36653_3_gram151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram151_run16.bind (run row36653Orientation.signs 8 0x50415420421054a642862186408681a561a560a2a1424051))).map Grid.toRows)
private def box36653_3_gram151_run24 : Option (Grid 11) := box36653_3_gram151_run24Rows.map Grid.ofRows
private theorem box36653_3_gram151_run24_eq : (box36653_3_gram151_run16.bind (run row36653Orientation.signs 8 0x50415420421054a642862186408681a561a560a2a1424051)) = box36653_3_gram151_run24 := by decide +kernel

private def box36653_3_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram151_run24.bind (run row36653Orientation.signs 4 0x50415420421054a6))).map Grid.toRows)
private def box36653_3_gram151_run32 : Option (Grid 11) := box36653_3_gram151_run32Rows.map Grid.ofRows
private theorem box36653_3_gram151_run32_eq : (box36653_3_gram151_run24.bind (run row36653Orientation.signs 4 0x50415420421054a6)) = box36653_3_gram151_run32 := by decide +kernel

private theorem box36653_3_gram151_run : box36653_3_gram149_right.bind (run row36653Orientation.signs 36 0x50415420421054a642862186408681a561a560a2a1424051648065205410421040a6428660a46184a08364a0a680a085a365a083a05260525310a386a685a2856582318082508150) = box36653_3_gram151_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x50415420421054a642862186408681a561a560a2a1424051648065205410421040a6428660a46184a08364a0a680a085a365a083a05260525310a386a685a2856582318082508150 box36653_3_gram151_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x50415420421054a642862186408681a561a560a2a1424051648065205410421040a6428660a46184a08364a0a680a085a365a083a0526052 box36653_3_gram151_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x50415420421054a642862186408681a561a560a2a1424051648065205410421040a6428660a46184 box36653_3_gram151_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x50415420421054a642862186408681a561a560a2a1424051 box36653_3_gram151_run24_eq (box36653_3_gram151_run32_eq))))

def box36653_3_gram151 : Tree 11 := .close 36 0x50415420421054a642862186408681a561a560a2a1424051648065205410421040a6428660a46184a08364a0a680a085a365a083a05260525310a386a685a2856582318082508150
private theorem box36653_3_gram151_checked : box36653_3_gram151.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram149_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram151_run (by decide +kernel)

def box36653_3_gram149 : Tree 11 := .split 1 0xa083 5 8 (-118754469714583) box36653_3_gram150 box36653_3_gram151
private theorem box36653_3_gram149_checked : box36653_3_gram149.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram147_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram149_run box36653_3_gram149_left_eq box36653_3_gram149_right_eq box36653_3_gram150_checked box36653_3_gram151_checked

def box36653_3_gram147 : Tree 11 := .split 2 0x21506520 0 8 (15844170408247) box36653_3_gram148 box36653_3_gram149
private theorem box36653_3_gram147_checked : box36653_3_gram147.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram141_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram147_run box36653_3_gram147_left_eq box36653_3_gram147_right_eq box36653_3_gram148_checked box36653_3_gram149_checked

def box36653_3_gram141 : Tree 11 := .split 1 0xa285 0 5 (170209619367749) box36653_3_gram142 box36653_3_gram147
private theorem box36653_3_gram141_checked : box36653_3_gram141.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram139_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram141_run box36653_3_gram141_left_eq box36653_3_gram141_right_eq box36653_3_gram142_checked box36653_3_gram147_checked

def box36653_3_gram139 : Tree 11 := .split 1 0x6083 5 8 (-144482044541166) box36653_3_gram140 box36653_3_gram141
private theorem box36653_3_gram139_checked : box36653_3_gram139.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram138_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram139_run box36653_3_gram139_left_eq box36653_3_gram139_right_eq box36653_3_gram140_checked box36653_3_gram141_checked

private def box36653_3_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram138_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_3_gram152_run0 : Option (Grid 11) := box36653_3_gram152_run0Rows.map Grid.ofRows
private theorem box36653_3_gram152_run0_eq : (box36653_3_gram138_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_3_gram152_run0 := by decide +kernel

private theorem box36653_3_gram152_run : box36653_3_gram138_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_3_gram152_run0 :=
  box36653_3_gram152_run0_eq

private def box36653_3_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram152_run0 0 0 5 8 (-144482044541166) false).map Grid.toRows)
private def box36653_3_gram152_left : Option (Grid 11) := box36653_3_gram152_leftRows.map Grid.ofRows
private theorem box36653_3_gram152_left_eq : splitChild? row36653Orientation.signs box36653_3_gram152_run0 0 0 5 8 (-144482044541166) false = box36653_3_gram152_left := by decide +kernel

private def box36653_3_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram152_run0 0 0 5 8 (-144482044541166) true).map Grid.toRows)
private def box36653_3_gram152_right : Option (Grid 11) := box36653_3_gram152_rightRows.map Grid.ofRows
private theorem box36653_3_gram152_right_eq : splitChild? row36653Orientation.signs box36653_3_gram152_run0 0 0 5 8 (-144482044541166) true = box36653_3_gram152_right := by decide +kernel

private def box36653_3_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram152_left.bind (run row36653Orientation.signs 8 0x605243806520a2856052405165a854a882a5))).map Grid.toRows)
private def box36653_3_gram153_run0 : Option (Grid 11) := box36653_3_gram153_run0Rows.map Grid.ofRows
private theorem box36653_3_gram153_run0_eq : (box36653_3_gram152_left.bind (run row36653Orientation.signs 8 0x605243806520a2856052405165a854a882a5)) = box36653_3_gram153_run0 := by decide +kernel

private def box36653_3_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram153_run0.bind (run row36653Orientation.signs 1 0x6052))).map Grid.toRows)
private def box36653_3_gram153_run8 : Option (Grid 11) := box36653_3_gram153_run8Rows.map Grid.ofRows
private theorem box36653_3_gram153_run8_eq : (box36653_3_gram153_run0.bind (run row36653Orientation.signs 1 0x6052)) = box36653_3_gram153_run8 := by decide +kernel

private theorem box36653_3_gram153_run : box36653_3_gram152_left.bind (run row36653Orientation.signs 9 0x605243806520a2856052405165a854a882a5) = box36653_3_gram153_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x605243806520a2856052405165a854a882a5 box36653_3_gram153_run0_eq (box36653_3_gram153_run8_eq)

private def box36653_3_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram153_run8 0 0 0 5 (170209619367749) false).map Grid.toRows)
private def box36653_3_gram153_left : Option (Grid 11) := box36653_3_gram153_leftRows.map Grid.ofRows
private theorem box36653_3_gram153_left_eq : splitChild? row36653Orientation.signs box36653_3_gram153_run8 0 0 0 5 (170209619367749) false = box36653_3_gram153_left := by decide +kernel

private def box36653_3_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram153_run8 0 0 0 5 (170209619367749) true).map Grid.toRows)
private def box36653_3_gram153_right : Option (Grid 11) := box36653_3_gram153_rightRows.map Grid.ofRows
private theorem box36653_3_gram153_right_eq : splitChild? row36653Orientation.signs box36653_3_gram153_run8 0 0 0 5 (170209619367749) true = box36653_3_gram153_right := by decide +kernel

private def box36653_3_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram153_left.bind (run row36653Orientation.signs 8 0x54606450654065205410408664a0a685a05260526520))).map Grid.toRows)
private def box36653_3_gram154_run0 : Option (Grid 11) := box36653_3_gram154_run0Rows.map Grid.ofRows
private theorem box36653_3_gram154_run0_eq : (box36653_3_gram153_left.bind (run row36653Orientation.signs 8 0x54606450654065205410408664a0a685a05260526520)) = box36653_3_gram154_run0 := by decide +kernel

private def box36653_3_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram154_run0.bind (run row36653Orientation.signs 3 0x546064506540))).map Grid.toRows)
private def box36653_3_gram154_run8 : Option (Grid 11) := box36653_3_gram154_run8Rows.map Grid.ofRows
private theorem box36653_3_gram154_run8_eq : (box36653_3_gram154_run0.bind (run row36653Orientation.signs 3 0x546064506540)) = box36653_3_gram154_run8 := by decide +kernel

private theorem box36653_3_gram154_run : box36653_3_gram153_left.bind (run row36653Orientation.signs 11 0x54606450654065205410408664a0a685a05260526520) = box36653_3_gram154_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x54606450654065205410408664a0a685a05260526520 box36653_3_gram154_run0_eq (box36653_3_gram154_run8_eq)

def box36653_3_gram154 : Tree 11 := .close 11 0x54606450654065205410408664a0a685a05260526520
private theorem box36653_3_gram154_checked : box36653_3_gram154.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram153_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram154_run (by decide +kernel)

private def box36653_3_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram153_right.bind (run row36653Orientation.signs 8 0x4086408560524051548064306520605240516520))).map Grid.toRows)
private def box36653_3_gram155_run0 : Option (Grid 11) := box36653_3_gram155_run0Rows.map Grid.ofRows
private theorem box36653_3_gram155_run0_eq : (box36653_3_gram153_right.bind (run row36653Orientation.signs 8 0x4086408560524051548064306520605240516520)) = box36653_3_gram155_run0 := by decide +kernel

private def box36653_3_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram155_run0.bind (run row36653Orientation.signs 2 0x40864085))).map Grid.toRows)
private def box36653_3_gram155_run8 : Option (Grid 11) := box36653_3_gram155_run8Rows.map Grid.ofRows
private theorem box36653_3_gram155_run8_eq : (box36653_3_gram155_run0.bind (run row36653Orientation.signs 2 0x40864085)) = box36653_3_gram155_run8 := by decide +kernel

private theorem box36653_3_gram155_run : box36653_3_gram153_right.bind (run row36653Orientation.signs 10 0x4086408560524051548064306520605240516520) = box36653_3_gram155_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4086408560524051548064306520605240516520 box36653_3_gram155_run0_eq (box36653_3_gram155_run8_eq)

def box36653_3_gram155 : Tree 11 := .close 10 0x4086408560524051548064306520605240516520
private theorem box36653_3_gram155_checked : box36653_3_gram155.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram153_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram155_run (by decide +kernel)

def box36653_3_gram153 : Tree 11 := .split 9 0x605243806520a2856052405165a854a882a5 0 5 (170209619367749) box36653_3_gram154 box36653_3_gram155
private theorem box36653_3_gram153_checked : box36653_3_gram153.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram152_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram153_run box36653_3_gram153_left_eq box36653_3_gram153_right_eq box36653_3_gram154_checked box36653_3_gram155_checked

private theorem box36653_3_gram156_run : box36653_3_gram152_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram152_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram152_right

private def box36653_3_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram152_right 0 0 0 5 (170209619367749) false).map Grid.toRows)
private def box36653_3_gram156_left : Option (Grid 11) := box36653_3_gram156_leftRows.map Grid.ofRows
private theorem box36653_3_gram156_left_eq : splitChild? row36653Orientation.signs box36653_3_gram152_right 0 0 0 5 (170209619367749) false = box36653_3_gram156_left := by decide +kernel

private def box36653_3_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram152_right 0 0 0 5 (170209619367749) true).map Grid.toRows)
private def box36653_3_gram156_right : Option (Grid 11) := box36653_3_gram156_rightRows.map Grid.ofRows
private theorem box36653_3_gram156_right_eq : splitChild? row36653Orientation.signs box36653_3_gram152_right 0 0 0 5 (170209619367749) true = box36653_3_gram156_right := by decide +kernel

private def box36653_3_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram156_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_3_gram157_run0 : Option (Grid 11) := box36653_3_gram157_run0Rows.map Grid.ofRows
private theorem box36653_3_gram157_run0_eq : (box36653_3_gram156_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_3_gram157_run0 := by decide +kernel

private theorem box36653_3_gram157_run : box36653_3_gram156_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_3_gram157_run0 :=
  box36653_3_gram157_run0_eq

private def box36653_3_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram157_run0 0 0 0 8 (67299320061414) false).map Grid.toRows)
private def box36653_3_gram157_left : Option (Grid 11) := box36653_3_gram157_leftRows.map Grid.ofRows
private theorem box36653_3_gram157_left_eq : splitChild? row36653Orientation.signs box36653_3_gram157_run0 0 0 0 8 (67299320061414) false = box36653_3_gram157_left := by decide +kernel

private def box36653_3_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram157_run0 0 0 0 8 (67299320061414) true).map Grid.toRows)
private def box36653_3_gram157_right : Option (Grid 11) := box36653_3_gram157_rightRows.map Grid.ofRows
private theorem box36653_3_gram157_right_eq : splitChild? row36653Orientation.signs box36653_3_gram157_run0 0 0 0 8 (67299320061414) true = box36653_3_gram157_right := by decide +kernel

private def box36653_3_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram157_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_3_gram158_run0 : Option (Grid 11) := box36653_3_gram158_run0Rows.map Grid.ofRows
private theorem box36653_3_gram158_run0_eq : (box36653_3_gram157_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_3_gram158_run0 := by decide +kernel

private theorem box36653_3_gram158_run : box36653_3_gram157_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_3_gram158_run0 :=
  box36653_3_gram158_run0_eq

private def box36653_3_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram158_run0 0 0 5 8 (-118754469714583) false).map Grid.toRows)
private def box36653_3_gram158_left : Option (Grid 11) := box36653_3_gram158_leftRows.map Grid.ofRows
private theorem box36653_3_gram158_left_eq : splitChild? row36653Orientation.signs box36653_3_gram158_run0 0 0 5 8 (-118754469714583) false = box36653_3_gram158_left := by decide +kernel

private def box36653_3_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram158_run0 0 0 5 8 (-118754469714583) true).map Grid.toRows)
private def box36653_3_gram158_right : Option (Grid 11) := box36653_3_gram158_rightRows.map Grid.ofRows
private theorem box36653_3_gram158_right_eq : splitChild? row36653Orientation.signs box36653_3_gram158_run0 0 0 5 8 (-118754469714583) true = box36653_3_gram158_right := by decide +kernel

private def box36653_3_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram158_left.bind (run row36653Orientation.signs 8 0x5042425140515480541042864086605264a0651040a6a6856184605264a065206120a685a0526052405165a854a8a28582508150))).map Grid.toRows)
private def box36653_3_gram159_run0 : Option (Grid 11) := box36653_3_gram159_run0Rows.map Grid.ofRows
private theorem box36653_3_gram159_run0_eq : (box36653_3_gram158_left.bind (run row36653Orientation.signs 8 0x5042425140515480541042864086605264a0651040a6a6856184605264a065206120a685a0526052405165a854a8a28582508150)) = box36653_3_gram159_run0 := by decide +kernel

private def box36653_3_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram159_run0.bind (run row36653Orientation.signs 8 0x5042425140515480541042864086605264a0651040a6a6856184605264a065206120a685))).map Grid.toRows)
private def box36653_3_gram159_run8 : Option (Grid 11) := box36653_3_gram159_run8Rows.map Grid.ofRows
private theorem box36653_3_gram159_run8_eq : (box36653_3_gram159_run0.bind (run row36653Orientation.signs 8 0x5042425140515480541042864086605264a0651040a6a6856184605264a065206120a685)) = box36653_3_gram159_run8 := by decide +kernel

private def box36653_3_gram159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram159_run8.bind (run row36653Orientation.signs 8 0x5042425140515480541042864086605264a06510))).map Grid.toRows)
private def box36653_3_gram159_run16 : Option (Grid 11) := box36653_3_gram159_run16Rows.map Grid.ofRows
private theorem box36653_3_gram159_run16_eq : (box36653_3_gram159_run8.bind (run row36653Orientation.signs 8 0x5042425140515480541042864086605264a06510)) = box36653_3_gram159_run16 := by decide +kernel

private def box36653_3_gram159_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram159_run16.bind (run row36653Orientation.signs 2 0x50424251))).map Grid.toRows)
private def box36653_3_gram159_run24 : Option (Grid 11) := box36653_3_gram159_run24Rows.map Grid.ofRows
private theorem box36653_3_gram159_run24_eq : (box36653_3_gram159_run16.bind (run row36653Orientation.signs 2 0x50424251)) = box36653_3_gram159_run24 := by decide +kernel

private theorem box36653_3_gram159_run : box36653_3_gram158_left.bind (run row36653Orientation.signs 26 0x5042425140515480541042864086605264a0651040a6a6856184605264a065206120a685a0526052405165a854a8a28582508150) = box36653_3_gram159_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x5042425140515480541042864086605264a0651040a6a6856184605264a065206120a685a0526052405165a854a8a28582508150 box36653_3_gram159_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x5042425140515480541042864086605264a0651040a6a6856184605264a065206120a685 box36653_3_gram159_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x5042425140515480541042864086605264a06510 box36653_3_gram159_run16_eq (box36653_3_gram159_run24_eq)))

def box36653_3_gram159 : Tree 11 := .close 26 0x5042425140515480541042864086605264a0651040a6a6856184605264a065206120a685a0526052405165a854a8a28582508150
private theorem box36653_3_gram159_checked : box36653_3_gram159.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram158_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram159_run (by decide +kernel)

private def box36653_3_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram158_right.bind (run row36653Orientation.signs 8 0x853053a8a36553805310a386a6856582318082508150))).map Grid.toRows)
private def box36653_3_gram160_run0 : Option (Grid 11) := box36653_3_gram160_run0Rows.map Grid.ofRows
private theorem box36653_3_gram160_run0_eq : (box36653_3_gram158_right.bind (run row36653Orientation.signs 8 0x853053a8a36553805310a386a6856582318082508150)) = box36653_3_gram160_run0 := by decide +kernel

private def box36653_3_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram160_run0.bind (run row36653Orientation.signs 3 0x853053a8a365))).map Grid.toRows)
private def box36653_3_gram160_run8 : Option (Grid 11) := box36653_3_gram160_run8Rows.map Grid.ofRows
private theorem box36653_3_gram160_run8_eq : (box36653_3_gram160_run0.bind (run row36653Orientation.signs 3 0x853053a8a365)) = box36653_3_gram160_run8 := by decide +kernel

private theorem box36653_3_gram160_run : box36653_3_gram158_right.bind (run row36653Orientation.signs 11 0x853053a8a36553805310a386a6856582318082508150) = box36653_3_gram160_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x853053a8a36553805310a386a6856582318082508150 box36653_3_gram160_run0_eq (box36653_3_gram160_run8_eq)

def box36653_3_gram160 : Tree 11 := .close 11 0x853053a8a36553805310a386a6856582318082508150
private theorem box36653_3_gram160_checked : box36653_3_gram160.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram158_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram160_run (by decide +kernel)

def box36653_3_gram158 : Tree 11 := .split 1 0xa083 5 8 (-118754469714583) box36653_3_gram159 box36653_3_gram160
private theorem box36653_3_gram158_checked : box36653_3_gram158.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram157_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram158_run box36653_3_gram158_left_eq box36653_3_gram158_right_eq box36653_3_gram159_checked box36653_3_gram160_checked

private theorem box36653_3_gram161_run : box36653_3_gram157_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram157_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram157_right

private def box36653_3_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram157_right 0 0 5 8 (-118754469714583) false).map Grid.toRows)
private def box36653_3_gram161_left : Option (Grid 11) := box36653_3_gram161_leftRows.map Grid.ofRows
private theorem box36653_3_gram161_left_eq : splitChild? row36653Orientation.signs box36653_3_gram157_right 0 0 5 8 (-118754469714583) false = box36653_3_gram161_left := by decide +kernel

private def box36653_3_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram157_right 0 0 5 8 (-118754469714583) true).map Grid.toRows)
private def box36653_3_gram161_right : Option (Grid 11) := box36653_3_gram161_rightRows.map Grid.ofRows
private theorem box36653_3_gram161_right_eq : splitChild? row36653Orientation.signs box36653_3_gram157_right 0 0 5 8 (-118754469714583) true = box36653_3_gram161_right := by decide +kernel

private def box36653_3_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram161_left.bind (run row36653Orientation.signs 8 0x806460524051504164806520541065a84086a643605264a04380652065a840a6a685a083a64360524380a360652040a6a685a0836052405154806520a384a052605240515480438065a8a28540515480))).map Grid.toRows)
private def box36653_3_gram162_run0 : Option (Grid 11) := box36653_3_gram162_run0Rows.map Grid.ofRows
private theorem box36653_3_gram162_run0_eq : (box36653_3_gram161_left.bind (run row36653Orientation.signs 8 0x806460524051504164806520541065a84086a643605264a04380652065a840a6a685a083a64360524380a360652040a6a685a0836052405154806520a384a052605240515480438065a8a28540515480)) = box36653_3_gram162_run0 := by decide +kernel

private def box36653_3_gram162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram162_run0.bind (run row36653Orientation.signs 8 0x806460524051504164806520541065a84086a643605264a04380652065a840a6a685a083a64360524380a360652040a6a685a0836052405154806520a384a052))).map Grid.toRows)
private def box36653_3_gram162_run8 : Option (Grid 11) := box36653_3_gram162_run8Rows.map Grid.ofRows
private theorem box36653_3_gram162_run8_eq : (box36653_3_gram162_run0.bind (run row36653Orientation.signs 8 0x806460524051504164806520541065a84086a643605264a04380652065a840a6a685a083a64360524380a360652040a6a685a0836052405154806520a384a052)) = box36653_3_gram162_run8 := by decide +kernel

private def box36653_3_gram162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram162_run8.bind (run row36653Orientation.signs 8 0x806460524051504164806520541065a84086a643605264a04380652065a840a6a685a083a64360524380a360652040a6))).map Grid.toRows)
private def box36653_3_gram162_run16 : Option (Grid 11) := box36653_3_gram162_run16Rows.map Grid.ofRows
private theorem box36653_3_gram162_run16_eq : (box36653_3_gram162_run8.bind (run row36653Orientation.signs 8 0x806460524051504164806520541065a84086a643605264a04380652065a840a6a685a083a64360524380a360652040a6)) = box36653_3_gram162_run16 := by decide +kernel

private def box36653_3_gram162_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram162_run16.bind (run row36653Orientation.signs 8 0x806460524051504164806520541065a84086a643605264a04380652065a840a6))).map Grid.toRows)
private def box36653_3_gram162_run24 : Option (Grid 11) := box36653_3_gram162_run24Rows.map Grid.ofRows
private theorem box36653_3_gram162_run24_eq : (box36653_3_gram162_run16.bind (run row36653Orientation.signs 8 0x806460524051504164806520541065a84086a643605264a04380652065a840a6)) = box36653_3_gram162_run24 := by decide +kernel

private def box36653_3_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram162_run24.bind (run row36653Orientation.signs 8 0x806460524051504164806520541065a8))).map Grid.toRows)
private def box36653_3_gram162_run32 : Option (Grid 11) := box36653_3_gram162_run32Rows.map Grid.ofRows
private theorem box36653_3_gram162_run32_eq : (box36653_3_gram162_run24.bind (run row36653Orientation.signs 8 0x806460524051504164806520541065a8)) = box36653_3_gram162_run32 := by decide +kernel

private theorem box36653_3_gram162_run : box36653_3_gram161_left.bind (run row36653Orientation.signs 40 0x806460524051504164806520541065a84086a643605264a04380652065a840a6a685a083a64360524380a360652040a6a685a0836052405154806520a384a052605240515480438065a8a28540515480) = box36653_3_gram162_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x806460524051504164806520541065a84086a643605264a04380652065a840a6a685a083a64360524380a360652040a6a685a0836052405154806520a384a052605240515480438065a8a28540515480 box36653_3_gram162_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x806460524051504164806520541065a84086a643605264a04380652065a840a6a685a083a64360524380a360652040a6a685a0836052405154806520a384a052 box36653_3_gram162_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x806460524051504164806520541065a84086a643605264a04380652065a840a6a685a083a64360524380a360652040a6 box36653_3_gram162_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x806460524051504164806520541065a84086a643605264a04380652065a840a6 box36653_3_gram162_run24_eq (box36653_3_gram162_run32_eq))))

def box36653_3_gram162 : Tree 11 := .close 40 0x806460524051504164806520541065a84086a643605264a04380652065a840a6a685a083a64360524380a360652040a6a685a0836052405154806520a384a052605240515480438065a8a28540515480
private theorem box36653_3_gram162_checked : box36653_3_gram162.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram161_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram162_run (by decide +kernel)

private def box36653_3_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram161_right.bind (run row36653Orientation.signs 2 0x31808150))).map Grid.toRows)
private def box36653_3_gram163_run0 : Option (Grid 11) := box36653_3_gram163_run0Rows.map Grid.ofRows
private theorem box36653_3_gram163_run0_eq : (box36653_3_gram161_right.bind (run row36653Orientation.signs 2 0x31808150)) = box36653_3_gram163_run0 := by decide +kernel

private theorem box36653_3_gram163_run : box36653_3_gram161_right.bind (run row36653Orientation.signs 2 0x31808150) = box36653_3_gram163_run0 :=
  box36653_3_gram163_run0_eq

private def box36653_3_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram163_run0 0 0 0 5 (157345831954457) false).map Grid.toRows)
private def box36653_3_gram163_left : Option (Grid 11) := box36653_3_gram163_leftRows.map Grid.ofRows
private theorem box36653_3_gram163_left_eq : splitChild? row36653Orientation.signs box36653_3_gram163_run0 0 0 0 5 (157345831954457) false = box36653_3_gram163_left := by decide +kernel

private def box36653_3_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram163_run0 0 0 0 5 (157345831954457) true).map Grid.toRows)
private def box36653_3_gram163_right : Option (Grid 11) := box36653_3_gram163_rightRows.map Grid.ofRows
private theorem box36653_3_gram163_right_eq : splitChild? row36653Orientation.signs box36653_3_gram163_run0 0 0 0 5 (157345831954457) true = box36653_3_gram163_right := by decide +kernel

private def box36653_3_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram163_left.bind (run row36653Orientation.signs 8 0x853053a8a36553a8a386a6856582538082505310))).map Grid.toRows)
private def box36653_3_gram164_run0 : Option (Grid 11) := box36653_3_gram164_run0Rows.map Grid.ofRows
private theorem box36653_3_gram164_run0_eq : (box36653_3_gram163_left.bind (run row36653Orientation.signs 8 0x853053a8a36553a8a386a6856582538082505310)) = box36653_3_gram164_run0 := by decide +kernel

private def box36653_3_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram164_run0.bind (run row36653Orientation.signs 2 0x853053a8))).map Grid.toRows)
private def box36653_3_gram164_run8 : Option (Grid 11) := box36653_3_gram164_run8Rows.map Grid.ofRows
private theorem box36653_3_gram164_run8_eq : (box36653_3_gram164_run0.bind (run row36653Orientation.signs 2 0x853053a8)) = box36653_3_gram164_run8 := by decide +kernel

private theorem box36653_3_gram164_run : box36653_3_gram163_left.bind (run row36653Orientation.signs 10 0x853053a8a36553a8a386a6856582538082505310) = box36653_3_gram164_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x853053a8a36553a8a386a6856582538082505310 box36653_3_gram164_run0_eq (box36653_3_gram164_run8_eq)

def box36653_3_gram164 : Tree 11 := .close 10 0x853053a8a36553a8a386a6856582538082505310
private theorem box36653_3_gram164_checked : box36653_3_gram164.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram163_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram164_run (by decide +kernel)

private def box36653_3_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram163_right.bind (run row36653Orientation.signs 8 0x6184648340515480438061206032405154803210405154803180815021505310))).map Grid.toRows)
private def box36653_3_gram165_run0 : Option (Grid 11) := box36653_3_gram165_run0Rows.map Grid.ofRows
private theorem box36653_3_gram165_run0_eq : (box36653_3_gram163_right.bind (run row36653Orientation.signs 8 0x6184648340515480438061206032405154803210405154803180815021505310)) = box36653_3_gram165_run0 := by decide +kernel

private def box36653_3_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram165_run0.bind (run row36653Orientation.signs 8 0x61846483405154804380612060324051))).map Grid.toRows)
private def box36653_3_gram165_run8 : Option (Grid 11) := box36653_3_gram165_run8Rows.map Grid.ofRows
private theorem box36653_3_gram165_run8_eq : (box36653_3_gram165_run0.bind (run row36653Orientation.signs 8 0x61846483405154804380612060324051)) = box36653_3_gram165_run8 := by decide +kernel

private theorem box36653_3_gram165_run : box36653_3_gram163_right.bind (run row36653Orientation.signs 16 0x6184648340515480438061206032405154803210405154803180815021505310) = box36653_3_gram165_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x6184648340515480438061206032405154803210405154803180815021505310 box36653_3_gram165_run0_eq (box36653_3_gram165_run8_eq)

private def box36653_3_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram165_run8 0 0 0 8 (80163107474706) false).map Grid.toRows)
private def box36653_3_gram165_left : Option (Grid 11) := box36653_3_gram165_leftRows.map Grid.ofRows
private theorem box36653_3_gram165_left_eq : splitChild? row36653Orientation.signs box36653_3_gram165_run8 0 0 0 8 (80163107474706) false = box36653_3_gram165_left := by decide +kernel

private def box36653_3_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram165_run8 0 0 0 8 (80163107474706) true).map Grid.toRows)
private def box36653_3_gram165_right : Option (Grid 11) := box36653_3_gram165_rightRows.map Grid.ofRows
private theorem box36653_3_gram165_right_eq : splitChild? row36653Orientation.signs box36653_3_gram165_run8 0 0 0 8 (80163107474706) true = box36653_3_gram165_right := by decide +kernel

private def box36653_3_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram165_left.bind (run row36653Orientation.signs 8 0x31626132321061846453658253804380318082508150))).map Grid.toRows)
private def box36653_3_gram166_run0 : Option (Grid 11) := box36653_3_gram166_run0Rows.map Grid.ofRows
private theorem box36653_3_gram166_run0_eq : (box36653_3_gram165_left.bind (run row36653Orientation.signs 8 0x31626132321061846453658253804380318082508150)) = box36653_3_gram166_run0 := by decide +kernel

private def box36653_3_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram166_run0.bind (run row36653Orientation.signs 3 0x316261323210))).map Grid.toRows)
private def box36653_3_gram166_run8 : Option (Grid 11) := box36653_3_gram166_run8Rows.map Grid.ofRows
private theorem box36653_3_gram166_run8_eq : (box36653_3_gram166_run0.bind (run row36653Orientation.signs 3 0x316261323210)) = box36653_3_gram166_run8 := by decide +kernel

private theorem box36653_3_gram166_run : box36653_3_gram165_left.bind (run row36653Orientation.signs 11 0x31626132321061846453658253804380318082508150) = box36653_3_gram166_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x31626132321061846453658253804380318082508150 box36653_3_gram166_run0_eq (box36653_3_gram166_run8_eq)

def box36653_3_gram166 : Tree 11 := .close 11 0x31626132321061846453658253804380318082508150
private theorem box36653_3_gram166_checked : box36653_3_gram166.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram165_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram166_run (by decide +kernel)

private def box36653_3_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram165_right.bind (run row36653Orientation.signs 8 0x31626152321065a86184a643658264314380318082508150))).map Grid.toRows)
private def box36653_3_gram167_run0 : Option (Grid 11) := box36653_3_gram167_run0Rows.map Grid.ofRows
private theorem box36653_3_gram167_run0_eq : (box36653_3_gram165_right.bind (run row36653Orientation.signs 8 0x31626152321065a86184a643658264314380318082508150)) = box36653_3_gram167_run0 := by decide +kernel

private def box36653_3_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram167_run0.bind (run row36653Orientation.signs 4 0x31626152321065a8))).map Grid.toRows)
private def box36653_3_gram167_run8 : Option (Grid 11) := box36653_3_gram167_run8Rows.map Grid.ofRows
private theorem box36653_3_gram167_run8_eq : (box36653_3_gram167_run0.bind (run row36653Orientation.signs 4 0x31626152321065a8)) = box36653_3_gram167_run8 := by decide +kernel

private theorem box36653_3_gram167_run : box36653_3_gram165_right.bind (run row36653Orientation.signs 12 0x31626152321065a86184a643658264314380318082508150) = box36653_3_gram167_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x31626152321065a86184a643658264314380318082508150 box36653_3_gram167_run0_eq (box36653_3_gram167_run8_eq)

def box36653_3_gram167 : Tree 11 := .close 12 0x31626152321065a86184a643658264314380318082508150
private theorem box36653_3_gram167_checked : box36653_3_gram167.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram165_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram167_run (by decide +kernel)

def box36653_3_gram165 : Tree 11 := .split 16 0x6184648340515480438061206032405154803210405154803180815021505310 0 8 (80163107474706) box36653_3_gram166 box36653_3_gram167
private theorem box36653_3_gram165_checked : box36653_3_gram165.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram163_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram165_run box36653_3_gram165_left_eq box36653_3_gram165_right_eq box36653_3_gram166_checked box36653_3_gram167_checked

def box36653_3_gram163 : Tree 11 := .split 2 0x31808150 0 5 (157345831954457) box36653_3_gram164 box36653_3_gram165
private theorem box36653_3_gram163_checked : box36653_3_gram163.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram161_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram163_run box36653_3_gram163_left_eq box36653_3_gram163_right_eq box36653_3_gram164_checked box36653_3_gram165_checked

def box36653_3_gram161 : Tree 11 := .split 0 0x0 5 8 (-118754469714583) box36653_3_gram162 box36653_3_gram163
private theorem box36653_3_gram161_checked : box36653_3_gram161.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram157_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram161_run box36653_3_gram161_left_eq box36653_3_gram161_right_eq box36653_3_gram162_checked box36653_3_gram163_checked

def box36653_3_gram157 : Tree 11 := .split 1 0x2150 0 8 (67299320061414) box36653_3_gram158 box36653_3_gram161
private theorem box36653_3_gram157_checked : box36653_3_gram157.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram156_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram157_run box36653_3_gram157_left_eq box36653_3_gram157_right_eq box36653_3_gram158_checked box36653_3_gram161_checked

private theorem box36653_3_gram168_run : box36653_3_gram156_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram156_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram156_right

private def box36653_3_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram156_right 0 0 0 8 (67299320061414) false).map Grid.toRows)
private def box36653_3_gram168_left : Option (Grid 11) := box36653_3_gram168_leftRows.map Grid.ofRows
private theorem box36653_3_gram168_left_eq : splitChild? row36653Orientation.signs box36653_3_gram156_right 0 0 0 8 (67299320061414) false = box36653_3_gram168_left := by decide +kernel

private def box36653_3_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram156_right 0 0 0 8 (67299320061414) true).map Grid.toRows)
private def box36653_3_gram168_right : Option (Grid 11) := box36653_3_gram168_rightRows.map Grid.ofRows
private theorem box36653_3_gram168_right_eq : splitChild? row36653Orientation.signs box36653_3_gram156_right 0 0 0 8 (67299320061414) true = box36653_3_gram168_right := by decide +kernel

private theorem box36653_3_gram169_run : box36653_3_gram168_left.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram168_left :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram168_left

private def box36653_3_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram168_left 0 0 5 8 (-118754469714583) false).map Grid.toRows)
private def box36653_3_gram169_left : Option (Grid 11) := box36653_3_gram169_leftRows.map Grid.ofRows
private theorem box36653_3_gram169_left_eq : splitChild? row36653Orientation.signs box36653_3_gram168_left 0 0 5 8 (-118754469714583) false = box36653_3_gram169_left := by decide +kernel

private def box36653_3_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram168_left 0 0 5 8 (-118754469714583) true).map Grid.toRows)
private def box36653_3_gram169_right : Option (Grid 11) := box36653_3_gram169_rightRows.map Grid.ofRows
private theorem box36653_3_gram169_right_eq : splitChild? row36653Orientation.signs box36653_3_gram168_left 0 0 5 8 (-118754469714583) true = box36653_3_gram169_right := by decide +kernel

private def box36653_3_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram169_left.bind (run row36653Orientation.signs 8 0x40a6a386a685a0836052405165205410605240516520541040a6a386a685a083605240516520a386a6856052652060526520605254806520a052605265a8a285))).map Grid.toRows)
private def box36653_3_gram170_run0 : Option (Grid 11) := box36653_3_gram170_run0Rows.map Grid.ofRows
private theorem box36653_3_gram170_run0_eq : (box36653_3_gram169_left.bind (run row36653Orientation.signs 8 0x40a6a386a685a0836052405165205410605240516520541040a6a386a685a083605240516520a386a6856052652060526520605254806520a052605265a8a285)) = box36653_3_gram170_run0 := by decide +kernel

private def box36653_3_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram170_run0.bind (run row36653Orientation.signs 8 0x40a6a386a685a0836052405165205410605240516520541040a6a386a685a083605240516520a386a685605265206052))).map Grid.toRows)
private def box36653_3_gram170_run8 : Option (Grid 11) := box36653_3_gram170_run8Rows.map Grid.ofRows
private theorem box36653_3_gram170_run8_eq : (box36653_3_gram170_run0.bind (run row36653Orientation.signs 8 0x40a6a386a685a0836052405165205410605240516520541040a6a386a685a083605240516520a386a685605265206052)) = box36653_3_gram170_run8 := by decide +kernel

private def box36653_3_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram170_run8.bind (run row36653Orientation.signs 8 0x40a6a386a685a0836052405165205410605240516520541040a6a386a685a083))).map Grid.toRows)
private def box36653_3_gram170_run16 : Option (Grid 11) := box36653_3_gram170_run16Rows.map Grid.ofRows
private theorem box36653_3_gram170_run16_eq : (box36653_3_gram170_run8.bind (run row36653Orientation.signs 8 0x40a6a386a685a0836052405165205410605240516520541040a6a386a685a083)) = box36653_3_gram170_run16 := by decide +kernel

private def box36653_3_gram170_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram170_run16.bind (run row36653Orientation.signs 8 0x40a6a386a685a0836052405165205410))).map Grid.toRows)
private def box36653_3_gram170_run24 : Option (Grid 11) := box36653_3_gram170_run24Rows.map Grid.ofRows
private theorem box36653_3_gram170_run24_eq : (box36653_3_gram170_run16.bind (run row36653Orientation.signs 8 0x40a6a386a685a0836052405165205410)) = box36653_3_gram170_run24 := by decide +kernel

private theorem box36653_3_gram170_run : box36653_3_gram169_left.bind (run row36653Orientation.signs 32 0x40a6a386a685a0836052405165205410605240516520541040a6a386a685a083605240516520a386a6856052652060526520605254806520a052605265a8a285) = box36653_3_gram170_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x40a6a386a685a0836052405165205410605240516520541040a6a386a685a083605240516520a386a6856052652060526520605254806520a052605265a8a285 box36653_3_gram170_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x40a6a386a685a0836052405165205410605240516520541040a6a386a685a083605240516520a386a685605265206052 box36653_3_gram170_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x40a6a386a685a0836052405165205410605240516520541040a6a386a685a083 box36653_3_gram170_run16_eq (box36653_3_gram170_run24_eq)))

private def box36653_3_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram170_run24 0 0 0 5 (183073406781041) false).map Grid.toRows)
private def box36653_3_gram170_left : Option (Grid 11) := box36653_3_gram170_leftRows.map Grid.ofRows
private theorem box36653_3_gram170_left_eq : splitChild? row36653Orientation.signs box36653_3_gram170_run24 0 0 0 5 (183073406781041) false = box36653_3_gram170_left := by decide +kernel

private def box36653_3_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram170_run24 0 0 0 5 (183073406781041) true).map Grid.toRows)
private def box36653_3_gram170_right : Option (Grid 11) := box36653_3_gram170_rightRows.map Grid.ofRows
private theorem box36653_3_gram170_right_eq : splitChild? row36653Orientation.signs box36653_3_gram170_run24 0 0 0 5 (183073406781041) true = box36653_3_gram170_right := by decide +kernel

private def box36653_3_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram170_left.bind (run row36653Orientation.signs 8 0x10866184816260526520612065106184605264a082508150215065206120))).map Grid.toRows)
private def box36653_3_gram171_run0 : Option (Grid 11) := box36653_3_gram171_run0Rows.map Grid.ofRows
private theorem box36653_3_gram171_run0_eq : (box36653_3_gram170_left.bind (run row36653Orientation.signs 8 0x10866184816260526520612065106184605264a082508150215065206120)) = box36653_3_gram171_run0 := by decide +kernel

private def box36653_3_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram171_run0.bind (run row36653Orientation.signs 7 0x1086618481626052652061206510))).map Grid.toRows)
private def box36653_3_gram171_run8 : Option (Grid 11) := box36653_3_gram171_run8Rows.map Grid.ofRows
private theorem box36653_3_gram171_run8_eq : (box36653_3_gram171_run0.bind (run row36653Orientation.signs 7 0x1086618481626052652061206510)) = box36653_3_gram171_run8 := by decide +kernel

private theorem box36653_3_gram171_run : box36653_3_gram170_left.bind (run row36653Orientation.signs 15 0x10866184816260526520612065106184605264a082508150215065206120) = box36653_3_gram171_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x10866184816260526520612065106184605264a082508150215065206120 box36653_3_gram171_run0_eq (box36653_3_gram171_run8_eq)

def box36653_3_gram171 : Tree 11 := .close 15 0x10866184816260526520612065106184605264a082508150215065206120
private theorem box36653_3_gram171_checked : box36653_3_gram171.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram170_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram171_run (by decide +kernel)

private def box36653_3_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram170_right.bind (run row36653Orientation.signs 8 0x4120421042a642864086a6856084605240516480643065205410821043a640a6a685a0836052405143808150215065205410))).map Grid.toRows)
private def box36653_3_gram172_run0 : Option (Grid 11) := box36653_3_gram172_run0Rows.map Grid.ofRows
private theorem box36653_3_gram172_run0_eq : (box36653_3_gram170_right.bind (run row36653Orientation.signs 8 0x4120421042a642864086a6856084605240516480643065205410821043a640a6a685a0836052405143808150215065205410)) = box36653_3_gram172_run0 := by decide +kernel

private def box36653_3_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram172_run0.bind (run row36653Orientation.signs 8 0x4120421042a642864086a6856084605240516480643065205410821043a640a6a685))).map Grid.toRows)
private def box36653_3_gram172_run8 : Option (Grid 11) := box36653_3_gram172_run8Rows.map Grid.ofRows
private theorem box36653_3_gram172_run8_eq : (box36653_3_gram172_run0.bind (run row36653Orientation.signs 8 0x4120421042a642864086a6856084605240516480643065205410821043a640a6a685)) = box36653_3_gram172_run8 := by decide +kernel

private def box36653_3_gram172_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram172_run8.bind (run row36653Orientation.signs 8 0x4120421042a642864086a685608460524051))).map Grid.toRows)
private def box36653_3_gram172_run16 : Option (Grid 11) := box36653_3_gram172_run16Rows.map Grid.ofRows
private theorem box36653_3_gram172_run16_eq : (box36653_3_gram172_run8.bind (run row36653Orientation.signs 8 0x4120421042a642864086a685608460524051)) = box36653_3_gram172_run16 := by decide +kernel

private def box36653_3_gram172_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram172_run16.bind (run row36653Orientation.signs 1 0x4120))).map Grid.toRows)
private def box36653_3_gram172_run24 : Option (Grid 11) := box36653_3_gram172_run24Rows.map Grid.ofRows
private theorem box36653_3_gram172_run24_eq : (box36653_3_gram172_run16.bind (run row36653Orientation.signs 1 0x4120)) = box36653_3_gram172_run24 := by decide +kernel

private theorem box36653_3_gram172_run : box36653_3_gram170_right.bind (run row36653Orientation.signs 25 0x4120421042a642864086a6856084605240516480643065205410821043a640a6a685a0836052405143808150215065205410) = box36653_3_gram172_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x4120421042a642864086a6856084605240516480643065205410821043a640a6a685a0836052405143808150215065205410 box36653_3_gram172_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x4120421042a642864086a6856084605240516480643065205410821043a640a6a685 box36653_3_gram172_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x4120421042a642864086a685608460524051 box36653_3_gram172_run16_eq (box36653_3_gram172_run24_eq)))

def box36653_3_gram172 : Tree 11 := .close 25 0x4120421042a642864086a6856084605240516480643065205410821043a640a6a685a0836052405143808150215065205410
private theorem box36653_3_gram172_checked : box36653_3_gram172.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram170_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram172_run (by decide +kernel)

def box36653_3_gram170 : Tree 11 := .split 32 0x40a6a386a685a0836052405165205410605240516520541040a6a386a685a083605240516520a386a6856052652060526520605254806520a052605265a8a285 0 5 (183073406781041) box36653_3_gram171 box36653_3_gram172
private theorem box36653_3_gram170_checked : box36653_3_gram170.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram169_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram170_run box36653_3_gram170_left_eq box36653_3_gram170_right_eq box36653_3_gram171_checked box36653_3_gram172_checked

private theorem box36653_3_gram173_run : box36653_3_gram169_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram169_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram169_right

private def box36653_3_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram169_right 0 0 0 5 (183073406781041) false).map Grid.toRows)
private def box36653_3_gram173_left : Option (Grid 11) := box36653_3_gram173_leftRows.map Grid.ofRows
private theorem box36653_3_gram173_left_eq : splitChild? row36653Orientation.signs box36653_3_gram169_right 0 0 0 5 (183073406781041) false = box36653_3_gram173_left := by decide +kernel

private def box36653_3_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram169_right 0 0 0 5 (183073406781041) true).map Grid.toRows)
private def box36653_3_gram173_right : Option (Grid 11) := box36653_3_gram173_rightRows.map Grid.ofRows
private theorem box36653_3_gram173_right_eq : splitChild? row36653Orientation.signs box36653_3_gram169_right 0 0 0 5 (183073406781041) true = box36653_3_gram173_right := by decide +kernel

private def box36653_3_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram173_left.bind (run row36653Orientation.signs 8 0x3162613232616321318081508530612053a8a36560a46184a083a052605253805310321064a8a386a685a285658240813180825081502150))).map Grid.toRows)
private def box36653_3_gram174_run0 : Option (Grid 11) := box36653_3_gram174_run0Rows.map Grid.ofRows
private theorem box36653_3_gram174_run0_eq : (box36653_3_gram173_left.bind (run row36653Orientation.signs 8 0x3162613232616321318081508530612053a8a36560a46184a083a052605253805310321064a8a386a685a285658240813180825081502150)) = box36653_3_gram174_run0 := by decide +kernel

private def box36653_3_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram174_run0.bind (run row36653Orientation.signs 8 0x3162613232616321318081508530612053a8a36560a46184a083a052605253805310321064a8a386))).map Grid.toRows)
private def box36653_3_gram174_run8 : Option (Grid 11) := box36653_3_gram174_run8Rows.map Grid.ofRows
private theorem box36653_3_gram174_run8_eq : (box36653_3_gram174_run0.bind (run row36653Orientation.signs 8 0x3162613232616321318081508530612053a8a36560a46184a083a052605253805310321064a8a386)) = box36653_3_gram174_run8 := by decide +kernel

private def box36653_3_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram174_run8.bind (run row36653Orientation.signs 8 0x3162613232616321318081508530612053a8a36560a46184))).map Grid.toRows)
private def box36653_3_gram174_run16 : Option (Grid 11) := box36653_3_gram174_run16Rows.map Grid.ofRows
private theorem box36653_3_gram174_run16_eq : (box36653_3_gram174_run8.bind (run row36653Orientation.signs 8 0x3162613232616321318081508530612053a8a36560a46184)) = box36653_3_gram174_run16 := by decide +kernel

private def box36653_3_gram174_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram174_run16.bind (run row36653Orientation.signs 4 0x3162613232616321))).map Grid.toRows)
private def box36653_3_gram174_run24 : Option (Grid 11) := box36653_3_gram174_run24Rows.map Grid.ofRows
private theorem box36653_3_gram174_run24_eq : (box36653_3_gram174_run16.bind (run row36653Orientation.signs 4 0x3162613232616321)) = box36653_3_gram174_run24 := by decide +kernel

private theorem box36653_3_gram174_run : box36653_3_gram173_left.bind (run row36653Orientation.signs 28 0x3162613232616321318081508530612053a8a36560a46184a083a052605253805310321064a8a386a685a285658240813180825081502150) = box36653_3_gram174_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x3162613232616321318081508530612053a8a36560a46184a083a052605253805310321064a8a386a685a285658240813180825081502150 box36653_3_gram174_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x3162613232616321318081508530612053a8a36560a46184a083a052605253805310321064a8a386 box36653_3_gram174_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x3162613232616321318081508530612053a8a36560a46184 box36653_3_gram174_run16_eq (box36653_3_gram174_run24_eq)))

def box36653_3_gram174 : Tree 11 := .close 28 0x3162613232616321318081508530612053a8a36560a46184a083a052605253805310321064a8a386a685a285658240813180825081502150
private theorem box36653_3_gram174_checked : box36653_3_gram174.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram173_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram174_run (by decide +kernel)

private def box36653_3_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram173_right.bind (run row36653Orientation.signs 8 0x4286531064a8a68565823180825081502150))).map Grid.toRows)
private def box36653_3_gram175_run0 : Option (Grid 11) := box36653_3_gram175_run0Rows.map Grid.ofRows
private theorem box36653_3_gram175_run0_eq : (box36653_3_gram173_right.bind (run row36653Orientation.signs 8 0x4286531064a8a68565823180825081502150)) = box36653_3_gram175_run0 := by decide +kernel

private def box36653_3_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram175_run0.bind (run row36653Orientation.signs 1 0x4286))).map Grid.toRows)
private def box36653_3_gram175_run8 : Option (Grid 11) := box36653_3_gram175_run8Rows.map Grid.ofRows
private theorem box36653_3_gram175_run8_eq : (box36653_3_gram175_run0.bind (run row36653Orientation.signs 1 0x4286)) = box36653_3_gram175_run8 := by decide +kernel

private theorem box36653_3_gram175_run : box36653_3_gram173_right.bind (run row36653Orientation.signs 9 0x4286531064a8a68565823180825081502150) = box36653_3_gram175_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x4286531064a8a68565823180825081502150 box36653_3_gram175_run0_eq (box36653_3_gram175_run8_eq)

private def box36653_3_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram175_run8 0 0 5 8 (-105890682301291) false).map Grid.toRows)
private def box36653_3_gram175_left : Option (Grid 11) := box36653_3_gram175_leftRows.map Grid.ofRows
private theorem box36653_3_gram175_left_eq : splitChild? row36653Orientation.signs box36653_3_gram175_run8 0 0 5 8 (-105890682301291) false = box36653_3_gram175_left := by decide +kernel

private def box36653_3_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram175_run8 0 0 5 8 (-105890682301291) true).map Grid.toRows)
private def box36653_3_gram175_right : Option (Grid 11) := box36653_3_gram175_rightRows.map Grid.ofRows
private theorem box36653_3_gram175_right_eq : splitChild? row36653Orientation.signs box36653_3_gram175_run8 0 0 5 8 (-105890682301291) true = box36653_3_gram175_right := by decide +kernel

private def box36653_3_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram175_left.bind (run row36653Orientation.signs 8 0x60323261605165316321318032606520612053a8a385a36560a46184a08364a281626152a052605240515480421065a853a8a386a685a2856184658240515480538082508150))).map Grid.toRows)
private def box36653_3_gram176_run0 : Option (Grid 11) := box36653_3_gram176_run0Rows.map Grid.ofRows
private theorem box36653_3_gram176_run0_eq : (box36653_3_gram175_left.bind (run row36653Orientation.signs 8 0x60323261605165316321318032606520612053a8a385a36560a46184a08364a281626152a052605240515480421065a853a8a386a685a2856184658240515480538082508150)) = box36653_3_gram176_run0 := by decide +kernel

private def box36653_3_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram176_run0.bind (run row36653Orientation.signs 8 0x60323261605165316321318032606520612053a8a385a36560a46184a08364a281626152a052605240515480421065a853a8a386a685))).map Grid.toRows)
private def box36653_3_gram176_run8 : Option (Grid 11) := box36653_3_gram176_run8Rows.map Grid.ofRows
private theorem box36653_3_gram176_run8_eq : (box36653_3_gram176_run0.bind (run row36653Orientation.signs 8 0x60323261605165316321318032606520612053a8a385a36560a46184a08364a281626152a052605240515480421065a853a8a386a685)) = box36653_3_gram176_run8 := by decide +kernel

private def box36653_3_gram176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram176_run8.bind (run row36653Orientation.signs 8 0x60323261605165316321318032606520612053a8a385a36560a46184a08364a281626152a052))).map Grid.toRows)
private def box36653_3_gram176_run16 : Option (Grid 11) := box36653_3_gram176_run16Rows.map Grid.ofRows
private theorem box36653_3_gram176_run16_eq : (box36653_3_gram176_run8.bind (run row36653Orientation.signs 8 0x60323261605165316321318032606520612053a8a385a36560a46184a08364a281626152a052)) = box36653_3_gram176_run16 := by decide +kernel

private def box36653_3_gram176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram176_run16.bind (run row36653Orientation.signs 8 0x60323261605165316321318032606520612053a8a385))).map Grid.toRows)
private def box36653_3_gram176_run24 : Option (Grid 11) := box36653_3_gram176_run24Rows.map Grid.ofRows
private theorem box36653_3_gram176_run24_eq : (box36653_3_gram176_run16.bind (run row36653Orientation.signs 8 0x60323261605165316321318032606520612053a8a385)) = box36653_3_gram176_run24 := by decide +kernel

private def box36653_3_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram176_run24.bind (run row36653Orientation.signs 3 0x603232616051))).map Grid.toRows)
private def box36653_3_gram176_run32 : Option (Grid 11) := box36653_3_gram176_run32Rows.map Grid.ofRows
private theorem box36653_3_gram176_run32_eq : (box36653_3_gram176_run24.bind (run row36653Orientation.signs 3 0x603232616051)) = box36653_3_gram176_run32 := by decide +kernel

private theorem box36653_3_gram176_run : box36653_3_gram175_left.bind (run row36653Orientation.signs 35 0x60323261605165316321318032606520612053a8a385a36560a46184a08364a281626152a052605240515480421065a853a8a386a685a2856184658240515480538082508150) = box36653_3_gram176_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x60323261605165316321318032606520612053a8a385a36560a46184a08364a281626152a052605240515480421065a853a8a386a685a2856184658240515480538082508150 box36653_3_gram176_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x60323261605165316321318032606520612053a8a385a36560a46184a08364a281626152a052605240515480421065a853a8a386a685 box36653_3_gram176_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x60323261605165316321318032606520612053a8a385a36560a46184a08364a281626152a052 box36653_3_gram176_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x60323261605165316321318032606520612053a8a385 box36653_3_gram176_run24_eq (box36653_3_gram176_run32_eq))))

def box36653_3_gram176 : Tree 11 := .close 35 0x60323261605165316321318032606520612053a8a385a36560a46184a08364a281626152a052605240515480421065a853a8a386a685a2856184658240515480538082508150
private theorem box36653_3_gram176_checked : box36653_3_gram176.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram175_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram176_run (by decide +kernel)

private def box36653_3_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram175_right.bind (run row36653Orientation.signs 8 0x43213250321053a84286a38531656184645361525480438053a843a6a685a36565824081538082508150))).map Grid.toRows)
private def box36653_3_gram177_run0 : Option (Grid 11) := box36653_3_gram177_run0Rows.map Grid.ofRows
private theorem box36653_3_gram177_run0_eq : (box36653_3_gram175_right.bind (run row36653Orientation.signs 8 0x43213250321053a84286a38531656184645361525480438053a843a6a685a36565824081538082508150)) = box36653_3_gram177_run0 := by decide +kernel

private def box36653_3_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram177_run0.bind (run row36653Orientation.signs 8 0x43213250321053a84286a38531656184645361525480438053a8))).map Grid.toRows)
private def box36653_3_gram177_run8 : Option (Grid 11) := box36653_3_gram177_run8Rows.map Grid.ofRows
private theorem box36653_3_gram177_run8_eq : (box36653_3_gram177_run0.bind (run row36653Orientation.signs 8 0x43213250321053a84286a38531656184645361525480438053a8)) = box36653_3_gram177_run8 := by decide +kernel

private def box36653_3_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram177_run8.bind (run row36653Orientation.signs 5 0x43213250321053a84286))).map Grid.toRows)
private def box36653_3_gram177_run16 : Option (Grid 11) := box36653_3_gram177_run16Rows.map Grid.ofRows
private theorem box36653_3_gram177_run16_eq : (box36653_3_gram177_run8.bind (run row36653Orientation.signs 5 0x43213250321053a84286)) = box36653_3_gram177_run16 := by decide +kernel

private theorem box36653_3_gram177_run : box36653_3_gram175_right.bind (run row36653Orientation.signs 21 0x43213250321053a84286a38531656184645361525480438053a843a6a685a36565824081538082508150) = box36653_3_gram177_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x43213250321053a84286a38531656184645361525480438053a843a6a685a36565824081538082508150 box36653_3_gram177_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x43213250321053a84286a38531656184645361525480438053a8 box36653_3_gram177_run8_eq (box36653_3_gram177_run16_eq))

def box36653_3_gram177 : Tree 11 := .close 21 0x43213250321053a84286a38531656184645361525480438053a843a6a685a36565824081538082508150
private theorem box36653_3_gram177_checked : box36653_3_gram177.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram175_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram177_run (by decide +kernel)

def box36653_3_gram175 : Tree 11 := .split 9 0x4286531064a8a68565823180825081502150 5 8 (-105890682301291) box36653_3_gram176 box36653_3_gram177
private theorem box36653_3_gram175_checked : box36653_3_gram175.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram173_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram175_run box36653_3_gram175_left_eq box36653_3_gram175_right_eq box36653_3_gram176_checked box36653_3_gram177_checked

def box36653_3_gram173 : Tree 11 := .split 0 0x0 0 5 (183073406781041) box36653_3_gram174 box36653_3_gram175
private theorem box36653_3_gram173_checked : box36653_3_gram173.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram169_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram173_run box36653_3_gram173_left_eq box36653_3_gram173_right_eq box36653_3_gram174_checked box36653_3_gram175_checked

def box36653_3_gram169 : Tree 11 := .split 0 0x0 5 8 (-118754469714583) box36653_3_gram170 box36653_3_gram173
private theorem box36653_3_gram169_checked : box36653_3_gram169.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram168_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram169_run box36653_3_gram169_left_eq box36653_3_gram169_right_eq box36653_3_gram170_checked box36653_3_gram173_checked

private theorem box36653_3_gram178_run : box36653_3_gram168_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram168_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram168_right

private def box36653_3_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram168_right 0 0 5 8 (-118754469714583) false).map Grid.toRows)
private def box36653_3_gram178_left : Option (Grid 11) := box36653_3_gram178_leftRows.map Grid.ofRows
private theorem box36653_3_gram178_left_eq : splitChild? row36653Orientation.signs box36653_3_gram168_right 0 0 5 8 (-118754469714583) false = box36653_3_gram178_left := by decide +kernel

private def box36653_3_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram168_right 0 0 5 8 (-118754469714583) true).map Grid.toRows)
private def box36653_3_gram178_right : Option (Grid 11) := box36653_3_gram178_rightRows.map Grid.ofRows
private theorem box36653_3_gram178_right_eq : splitChild? row36653Orientation.signs box36653_3_gram168_right 0 0 5 8 (-118754469714583) true = box36653_3_gram178_right := by decide +kernel

private def box36653_3_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram178_left.bind (run row36653Orientation.signs 8 0x40866084406360524051648043806430652043a640a6a68560525480652065a8a643a0526052405154804380652065a8a28540856052405165805480))).map Grid.toRows)
private def box36653_3_gram179_run0 : Option (Grid 11) := box36653_3_gram179_run0Rows.map Grid.ofRows
private theorem box36653_3_gram179_run0_eq : (box36653_3_gram178_left.bind (run row36653Orientation.signs 8 0x40866084406360524051648043806430652043a640a6a68560525480652065a8a643a0526052405154804380652065a8a28540856052405165805480)) = box36653_3_gram179_run0 := by decide +kernel

private def box36653_3_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram179_run0.bind (run row36653Orientation.signs 8 0x40866084406360524051648043806430652043a640a6a68560525480652065a8a643a0526052405154804380))).map Grid.toRows)
private def box36653_3_gram179_run8 : Option (Grid 11) := box36653_3_gram179_run8Rows.map Grid.ofRows
private theorem box36653_3_gram179_run8_eq : (box36653_3_gram179_run0.bind (run row36653Orientation.signs 8 0x40866084406360524051648043806430652043a640a6a68560525480652065a8a643a0526052405154804380)) = box36653_3_gram179_run8 := by decide +kernel

private def box36653_3_gram179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram179_run8.bind (run row36653Orientation.signs 8 0x40866084406360524051648043806430652043a640a6a68560525480))).map Grid.toRows)
private def box36653_3_gram179_run16 : Option (Grid 11) := box36653_3_gram179_run16Rows.map Grid.ofRows
private theorem box36653_3_gram179_run16_eq : (box36653_3_gram179_run8.bind (run row36653Orientation.signs 8 0x40866084406360524051648043806430652043a640a6a68560525480)) = box36653_3_gram179_run16 := by decide +kernel

private def box36653_3_gram179_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram179_run16.bind (run row36653Orientation.signs 6 0x408660844063605240516480))).map Grid.toRows)
private def box36653_3_gram179_run24 : Option (Grid 11) := box36653_3_gram179_run24Rows.map Grid.ofRows
private theorem box36653_3_gram179_run24_eq : (box36653_3_gram179_run16.bind (run row36653Orientation.signs 6 0x408660844063605240516480)) = box36653_3_gram179_run24 := by decide +kernel

private theorem box36653_3_gram179_run : box36653_3_gram178_left.bind (run row36653Orientation.signs 30 0x40866084406360524051648043806430652043a640a6a68560525480652065a8a643a0526052405154804380652065a8a28540856052405165805480) = box36653_3_gram179_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x40866084406360524051648043806430652043a640a6a68560525480652065a8a643a0526052405154804380652065a8a28540856052405165805480 box36653_3_gram179_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x40866084406360524051648043806430652043a640a6a68560525480652065a8a643a0526052405154804380 box36653_3_gram179_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x40866084406360524051648043806430652043a640a6a68560525480 box36653_3_gram179_run16_eq (box36653_3_gram179_run24_eq)))

def box36653_3_gram179 : Tree 11 := .close 30 0x40866084406360524051648043806430652043a640a6a68560525480652065a8a643a0526052405154804380652065a8a28540856052405165805480
private theorem box36653_3_gram179_checked : box36653_3_gram179.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram178_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram179_run (by decide +kernel)

private theorem box36653_3_gram180_run : box36653_3_gram178_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram178_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram178_right

private def box36653_3_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram178_right 0 0 0 5 (183073406781041) false).map Grid.toRows)
private def box36653_3_gram180_left : Option (Grid 11) := box36653_3_gram180_leftRows.map Grid.ofRows
private theorem box36653_3_gram180_left_eq : splitChild? row36653Orientation.signs box36653_3_gram178_right 0 0 0 5 (183073406781041) false = box36653_3_gram180_left := by decide +kernel

private def box36653_3_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram178_right 0 0 0 5 (183073406781041) true).map Grid.toRows)
private def box36653_3_gram180_right : Option (Grid 11) := box36653_3_gram180_rightRows.map Grid.ofRows
private theorem box36653_3_gram180_right_eq : splitChild? row36653Orientation.signs box36653_3_gram178_right 0 0 0 5 (183073406781041) true = box36653_3_gram180_right := by decide +kernel

private def box36653_3_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram180_left.bind (run row36653Orientation.signs 8 0x40515480612060324051548053103210318081502150))).map Grid.toRows)
private def box36653_3_gram181_run0 : Option (Grid 11) := box36653_3_gram181_run0Rows.map Grid.ofRows
private theorem box36653_3_gram181_run0_eq : (box36653_3_gram180_left.bind (run row36653Orientation.signs 8 0x40515480612060324051548053103210318081502150)) = box36653_3_gram181_run0 := by decide +kernel

private def box36653_3_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram181_run0.bind (run row36653Orientation.signs 3 0x405154806120))).map Grid.toRows)
private def box36653_3_gram181_run8 : Option (Grid 11) := box36653_3_gram181_run8Rows.map Grid.ofRows
private theorem box36653_3_gram181_run8_eq : (box36653_3_gram181_run0.bind (run row36653Orientation.signs 3 0x405154806120)) = box36653_3_gram181_run8 := by decide +kernel

private theorem box36653_3_gram181_run : box36653_3_gram180_left.bind (run row36653Orientation.signs 11 0x40515480612060324051548053103210318081502150) = box36653_3_gram181_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x40515480612060324051548053103210318081502150 box36653_3_gram181_run0_eq (box36653_3_gram181_run8_eq)

private def box36653_3_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram181_run8 0 0 0 8 (80163107474706) false).map Grid.toRows)
private def box36653_3_gram181_left : Option (Grid 11) := box36653_3_gram181_leftRows.map Grid.ofRows
private theorem box36653_3_gram181_left_eq : splitChild? row36653Orientation.signs box36653_3_gram181_run8 0 0 0 8 (80163107474706) false = box36653_3_gram181_left := by decide +kernel

private def box36653_3_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram181_run8 0 0 0 8 (80163107474706) true).map Grid.toRows)
private def box36653_3_gram181_right : Option (Grid 11) := box36653_3_gram181_rightRows.map Grid.ofRows
private theorem box36653_3_gram181_right_eq : splitChild? row36653Orientation.signs box36653_3_gram181_run8 0 0 0 8 (80163107474706) true = box36653_3_gram181_right := by decide +kernel

private def box36653_3_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram181_left.bind (run row36653Orientation.signs 8 0x612060a46184a083216364a2a052a342603232614231438032104286a685a28561846453658240815480538043803180825081504210))).map Grid.toRows)
private def box36653_3_gram182_run0 : Option (Grid 11) := box36653_3_gram182_run0Rows.map Grid.ofRows
private theorem box36653_3_gram182_run0_eq : (box36653_3_gram181_left.bind (run row36653Orientation.signs 8 0x612060a46184a083216364a2a052a342603232614231438032104286a685a28561846453658240815480538043803180825081504210)) = box36653_3_gram182_run0 := by decide +kernel

private def box36653_3_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram182_run0.bind (run row36653Orientation.signs 8 0x612060a46184a083216364a2a052a342603232614231438032104286a685a285618464536582))).map Grid.toRows)
private def box36653_3_gram182_run8 : Option (Grid 11) := box36653_3_gram182_run8Rows.map Grid.ofRows
private theorem box36653_3_gram182_run8_eq : (box36653_3_gram182_run0.bind (run row36653Orientation.signs 8 0x612060a46184a083216364a2a052a342603232614231438032104286a685a285618464536582)) = box36653_3_gram182_run8 := by decide +kernel

private def box36653_3_gram182_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram182_run8.bind (run row36653Orientation.signs 8 0x612060a46184a083216364a2a052a342603232614231))).map Grid.toRows)
private def box36653_3_gram182_run16 : Option (Grid 11) := box36653_3_gram182_run16Rows.map Grid.ofRows
private theorem box36653_3_gram182_run16_eq : (box36653_3_gram182_run8.bind (run row36653Orientation.signs 8 0x612060a46184a083216364a2a052a342603232614231)) = box36653_3_gram182_run16 := by decide +kernel

private def box36653_3_gram182_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram182_run16.bind (run row36653Orientation.signs 3 0x612060a46184))).map Grid.toRows)
private def box36653_3_gram182_run24 : Option (Grid 11) := box36653_3_gram182_run24Rows.map Grid.ofRows
private theorem box36653_3_gram182_run24_eq : (box36653_3_gram182_run16.bind (run row36653Orientation.signs 3 0x612060a46184)) = box36653_3_gram182_run24 := by decide +kernel

private theorem box36653_3_gram182_run : box36653_3_gram181_left.bind (run row36653Orientation.signs 27 0x612060a46184a083216364a2a052a342603232614231438032104286a685a28561846453658240815480538043803180825081504210) = box36653_3_gram182_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x612060a46184a083216364a2a052a342603232614231438032104286a685a28561846453658240815480538043803180825081504210 box36653_3_gram182_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x612060a46184a083216364a2a052a342603232614231438032104286a685a285618464536582 box36653_3_gram182_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x612060a46184a083216364a2a052a342603232614231 box36653_3_gram182_run16_eq (box36653_3_gram182_run24_eq)))

def box36653_3_gram182 : Tree 11 := .close 27 0x612060a46184a083216364a2a052a342603232614231438032104286a685a28561846453658240815480538043803180825081504210
private theorem box36653_3_gram182_checked : box36653_3_gram182.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram181_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram182_run (by decide +kernel)

private def box36653_3_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram181_right.bind (run row36653Orientation.signs 8 0x41204210428640864063605265316431438053a8a38461846453658240515431548053804380318082508150))).map Grid.toRows)
private def box36653_3_gram183_run0 : Option (Grid 11) := box36653_3_gram183_run0Rows.map Grid.ofRows
private theorem box36653_3_gram183_run0_eq : (box36653_3_gram181_right.bind (run row36653Orientation.signs 8 0x41204210428640864063605265316431438053a8a38461846453658240515431548053804380318082508150)) = box36653_3_gram183_run0 := by decide +kernel

private def box36653_3_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram183_run0.bind (run row36653Orientation.signs 8 0x41204210428640864063605265316431438053a8a384618464536582))).map Grid.toRows)
private def box36653_3_gram183_run8 : Option (Grid 11) := box36653_3_gram183_run8Rows.map Grid.ofRows
private theorem box36653_3_gram183_run8_eq : (box36653_3_gram183_run0.bind (run row36653Orientation.signs 8 0x41204210428640864063605265316431438053a8a384618464536582)) = box36653_3_gram183_run8 := by decide +kernel

private def box36653_3_gram183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram183_run8.bind (run row36653Orientation.signs 6 0x412042104286408640636052))).map Grid.toRows)
private def box36653_3_gram183_run16 : Option (Grid 11) := box36653_3_gram183_run16Rows.map Grid.ofRows
private theorem box36653_3_gram183_run16_eq : (box36653_3_gram183_run8.bind (run row36653Orientation.signs 6 0x412042104286408640636052)) = box36653_3_gram183_run16 := by decide +kernel

private theorem box36653_3_gram183_run : box36653_3_gram181_right.bind (run row36653Orientation.signs 22 0x41204210428640864063605265316431438053a8a38461846453658240515431548053804380318082508150) = box36653_3_gram183_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x41204210428640864063605265316431438053a8a38461846453658240515431548053804380318082508150 box36653_3_gram183_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x41204210428640864063605265316431438053a8a384618464536582 box36653_3_gram183_run8_eq (box36653_3_gram183_run16_eq))

def box36653_3_gram183 : Tree 11 := .close 22 0x41204210428640864063605265316431438053a8a38461846453658240515431548053804380318082508150
private theorem box36653_3_gram183_checked : box36653_3_gram183.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram181_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram183_run (by decide +kernel)

def box36653_3_gram181 : Tree 11 := .split 11 0x40515480612060324051548053103210318081502150 0 8 (80163107474706) box36653_3_gram182 box36653_3_gram183
private theorem box36653_3_gram181_checked : box36653_3_gram181.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram180_left = true :=
  Tree.checkToFrom_split_eq box36653_3_gram181_run box36653_3_gram181_left_eq box36653_3_gram181_right_eq box36653_3_gram182_checked box36653_3_gram183_checked

private def box36653_3_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram180_right.bind (run row36653Orientation.signs 8 0x6120421060324051548053203210318081502150))).map Grid.toRows)
private def box36653_3_gram184_run0 : Option (Grid 11) := box36653_3_gram184_run0Rows.map Grid.ofRows
private theorem box36653_3_gram184_run0_eq : (box36653_3_gram180_right.bind (run row36653Orientation.signs 8 0x6120421060324051548053203210318081502150)) = box36653_3_gram184_run0 := by decide +kernel

private def box36653_3_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram184_run0.bind (run row36653Orientation.signs 2 0x61204210))).map Grid.toRows)
private def box36653_3_gram184_run8 : Option (Grid 11) := box36653_3_gram184_run8Rows.map Grid.ofRows
private theorem box36653_3_gram184_run8_eq : (box36653_3_gram184_run0.bind (run row36653Orientation.signs 2 0x61204210)) = box36653_3_gram184_run8 := by decide +kernel

private theorem box36653_3_gram184_run : box36653_3_gram180_right.bind (run row36653Orientation.signs 10 0x6120421060324051548053203210318081502150) = box36653_3_gram184_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x6120421060324051548053203210318081502150 box36653_3_gram184_run0_eq (box36653_3_gram184_run8_eq)

private def box36653_3_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram184_run8 0 0 0 8 (80163107474706) false).map Grid.toRows)
private def box36653_3_gram184_left : Option (Grid 11) := box36653_3_gram184_leftRows.map Grid.ofRows
private theorem box36653_3_gram184_left_eq : splitChild? row36653Orientation.signs box36653_3_gram184_run8 0 0 0 8 (80163107474706) false = box36653_3_gram184_left := by decide +kernel

private def box36653_3_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram184_run8 0 0 0 8 (80163107474706) true).map Grid.toRows)
private def box36653_3_gram184_right : Option (Grid 11) := box36653_3_gram184_rightRows.map Grid.ofRows
private theorem box36653_3_gram184_right_eq : splitChild? row36653Orientation.signs box36653_3_gram184_run8 0 0 0 8 (80163107474706) true = box36653_3_gram184_right := by decide +kernel

private def box36653_3_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram184_left.bind (run row36653Orientation.signs 8 0x8562824165314231326053a842866184a3546032326164315431538043805310a3846184648340515431548053804380318082508150))).map Grid.toRows)
private def box36653_3_gram185_run0 : Option (Grid 11) := box36653_3_gram185_run0Rows.map Grid.ofRows
private theorem box36653_3_gram185_run0_eq : (box36653_3_gram184_left.bind (run row36653Orientation.signs 8 0x8562824165314231326053a842866184a3546032326164315431538043805310a3846184648340515431548053804380318082508150)) = box36653_3_gram185_run0 := by decide +kernel

private def box36653_3_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram185_run0.bind (run row36653Orientation.signs 8 0x8562824165314231326053a842866184a3546032326164315431538043805310a38461846483))).map Grid.toRows)
private def box36653_3_gram185_run8 : Option (Grid 11) := box36653_3_gram185_run8Rows.map Grid.ofRows
private theorem box36653_3_gram185_run8_eq : (box36653_3_gram185_run0.bind (run row36653Orientation.signs 8 0x8562824165314231326053a842866184a3546032326164315431538043805310a38461846483)) = box36653_3_gram185_run8 := by decide +kernel

private def box36653_3_gram185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram185_run8.bind (run row36653Orientation.signs 8 0x8562824165314231326053a842866184a35460323261))).map Grid.toRows)
private def box36653_3_gram185_run16 : Option (Grid 11) := box36653_3_gram185_run16Rows.map Grid.ofRows
private theorem box36653_3_gram185_run16_eq : (box36653_3_gram185_run8.bind (run row36653Orientation.signs 8 0x8562824165314231326053a842866184a35460323261)) = box36653_3_gram185_run16 := by decide +kernel

private def box36653_3_gram185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram185_run16.bind (run row36653Orientation.signs 3 0x856282416531))).map Grid.toRows)
private def box36653_3_gram185_run24 : Option (Grid 11) := box36653_3_gram185_run24Rows.map Grid.ofRows
private theorem box36653_3_gram185_run24_eq : (box36653_3_gram185_run16.bind (run row36653Orientation.signs 3 0x856282416531)) = box36653_3_gram185_run24 := by decide +kernel

private theorem box36653_3_gram185_run : box36653_3_gram184_left.bind (run row36653Orientation.signs 27 0x8562824165314231326053a842866184a3546032326164315431538043805310a3846184648340515431548053804380318082508150) = box36653_3_gram185_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x8562824165314231326053a842866184a3546032326164315431538043805310a3846184648340515431548053804380318082508150 box36653_3_gram185_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x8562824165314231326053a842866184a3546032326164315431538043805310a38461846483 box36653_3_gram185_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x8562824165314231326053a842866184a35460323261 box36653_3_gram185_run16_eq (box36653_3_gram185_run24_eq)))

def box36653_3_gram185 : Tree 11 := .close 27 0x8562824165314231326053a842866184a3546032326164315431538043805310a3846184648340515431548053804380318082508150
private theorem box36653_3_gram185_checked : box36653_3_gram185.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram184_left = true :=
  Tree.checkToFrom_close_eq box36653_3_gram185_run (by decide +kernel)

private def box36653_3_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram184_right.bind (run row36653Orientation.signs 8 0x4086406360524051653164315431438053a86184a3546453405154315380438031808150))).map Grid.toRows)
private def box36653_3_gram186_run0 : Option (Grid 11) := box36653_3_gram186_run0Rows.map Grid.ofRows
private theorem box36653_3_gram186_run0_eq : (box36653_3_gram184_right.bind (run row36653Orientation.signs 8 0x4086406360524051653164315431438053a86184a3546453405154315380438031808150)) = box36653_3_gram186_run0 := by decide +kernel

private def box36653_3_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram186_run0.bind (run row36653Orientation.signs 8 0x4086406360524051653164315431438053a86184))).map Grid.toRows)
private def box36653_3_gram186_run8 : Option (Grid 11) := box36653_3_gram186_run8Rows.map Grid.ofRows
private theorem box36653_3_gram186_run8_eq : (box36653_3_gram186_run0.bind (run row36653Orientation.signs 8 0x4086406360524051653164315431438053a86184)) = box36653_3_gram186_run8 := by decide +kernel

private def box36653_3_gram186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram186_run8.bind (run row36653Orientation.signs 2 0x40864063))).map Grid.toRows)
private def box36653_3_gram186_run16 : Option (Grid 11) := box36653_3_gram186_run16Rows.map Grid.ofRows
private theorem box36653_3_gram186_run16_eq : (box36653_3_gram186_run8.bind (run row36653Orientation.signs 2 0x40864063)) = box36653_3_gram186_run16 := by decide +kernel

private theorem box36653_3_gram186_run : box36653_3_gram184_right.bind (run row36653Orientation.signs 18 0x4086406360524051653164315431438053a86184a3546453405154315380438031808150) = box36653_3_gram186_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x4086406360524051653164315431438053a86184a3546453405154315380438031808150 box36653_3_gram186_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x4086406360524051653164315431438053a86184 box36653_3_gram186_run8_eq (box36653_3_gram186_run16_eq))

def box36653_3_gram186 : Tree 11 := .close 18 0x4086406360524051653164315431438053a86184a3546453405154315380438031808150
private theorem box36653_3_gram186_checked : box36653_3_gram186.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram184_right = true :=
  Tree.checkToFrom_close_eq box36653_3_gram186_run (by decide +kernel)

def box36653_3_gram184 : Tree 11 := .split 10 0x6120421060324051548053203210318081502150 0 8 (80163107474706) box36653_3_gram185 box36653_3_gram186
private theorem box36653_3_gram184_checked : box36653_3_gram184.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram180_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram184_run box36653_3_gram184_left_eq box36653_3_gram184_right_eq box36653_3_gram185_checked box36653_3_gram186_checked

def box36653_3_gram180 : Tree 11 := .split 0 0x0 0 5 (183073406781041) box36653_3_gram181 box36653_3_gram184
private theorem box36653_3_gram180_checked : box36653_3_gram180.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram178_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram180_run box36653_3_gram180_left_eq box36653_3_gram180_right_eq box36653_3_gram181_checked box36653_3_gram184_checked

def box36653_3_gram178 : Tree 11 := .split 0 0x0 5 8 (-118754469714583) box36653_3_gram179 box36653_3_gram180
private theorem box36653_3_gram178_checked : box36653_3_gram178.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram168_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram178_run box36653_3_gram178_left_eq box36653_3_gram178_right_eq box36653_3_gram179_checked box36653_3_gram180_checked

def box36653_3_gram168 : Tree 11 := .split 0 0x0 0 8 (67299320061414) box36653_3_gram169 box36653_3_gram178
private theorem box36653_3_gram168_checked : box36653_3_gram168.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram156_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram168_run box36653_3_gram168_left_eq box36653_3_gram168_right_eq box36653_3_gram169_checked box36653_3_gram178_checked

def box36653_3_gram156 : Tree 11 := .split 0 0x0 0 5 (170209619367749) box36653_3_gram157 box36653_3_gram168
private theorem box36653_3_gram156_checked : box36653_3_gram156.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram152_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram156_run box36653_3_gram156_left_eq box36653_3_gram156_right_eq box36653_3_gram157_checked box36653_3_gram168_checked

def box36653_3_gram152 : Tree 11 := .split 1 0xa083 5 8 (-144482044541166) box36653_3_gram153 box36653_3_gram156
private theorem box36653_3_gram152_checked : box36653_3_gram152.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram138_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram152_run box36653_3_gram152_left_eq box36653_3_gram152_right_eq box36653_3_gram153_checked box36653_3_gram156_checked

def box36653_3_gram138 : Tree 11 := .split 1 0x4051 0 8 (41571745234831) box36653_3_gram139 box36653_3_gram152
theorem box36653_3_gram138_checked : box36653_3_gram138.checkToFrom row36653Orientation.signs (fun _ => false) box36653_3_gram110_right = true :=
  Tree.checkToFrom_split_eq box36653_3_gram138_run box36653_3_gram138_left_eq box36653_3_gram138_right_eq box36653_3_gram139_checked box36653_3_gram152_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

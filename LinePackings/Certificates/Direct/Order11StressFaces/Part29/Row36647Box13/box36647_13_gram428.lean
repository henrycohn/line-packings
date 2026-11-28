module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram290_right.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_13_gram428_run0 : Option (Grid 11) := box36647_13_gram428_run0Rows.map Grid.ofRows
private theorem box36647_13_gram428_run0_eq : (box36647_13_gram290_right.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_13_gram428_run0 := by decide +kernel

private theorem box36647_13_gram428_run : box36647_13_gram290_right.bind (run row36647Orientation.signs 1 0x42a6) = box36647_13_gram428_run0 :=
  box36647_13_gram428_run0_eq

private def box36647_13_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram428_run0 0 0 4 5 (26946558760064) false).map Grid.toRows)
private def box36647_13_gram428_left : Option (Grid 11) := box36647_13_gram428_leftRows.map Grid.ofRows
private theorem box36647_13_gram428_left_eq : splitChild? row36647Orientation.signs box36647_13_gram428_run0 0 0 4 5 (26946558760064) false = box36647_13_gram428_left := by decide +kernel

private def box36647_13_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram428_run0 0 0 4 5 (26946558760064) true).map Grid.toRows)
private def box36647_13_gram428_right : Option (Grid 11) := box36647_13_gram428_rightRows.map Grid.ofRows
private theorem box36647_13_gram428_right_eq : splitChild? row36647Orientation.signs box36647_13_gram428_run0 0 0 4 5 (26946558760064) true = box36647_13_gram428_right := by decide +kernel

private def box36647_13_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram428_left.bind (run row36647Orientation.signs 5 0x61522154426591544251))).map Grid.toRows)
private def box36647_13_gram429_run0 : Option (Grid 11) := box36647_13_gram429_run0Rows.map Grid.ofRows
private theorem box36647_13_gram429_run0_eq : (box36647_13_gram428_left.bind (run row36647Orientation.signs 5 0x61522154426591544251)) = box36647_13_gram429_run0 := by decide +kernel

private theorem box36647_13_gram429_run : box36647_13_gram428_left.bind (run row36647Orientation.signs 5 0x61522154426591544251) = box36647_13_gram429_run0 :=
  box36647_13_gram429_run0_eq

private def box36647_13_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram429_run0 0 0 4 6 (-125969007956764) false).map Grid.toRows)
private def box36647_13_gram429_left : Option (Grid 11) := box36647_13_gram429_leftRows.map Grid.ofRows
private theorem box36647_13_gram429_left_eq : splitChild? row36647Orientation.signs box36647_13_gram429_run0 0 0 4 6 (-125969007956764) false = box36647_13_gram429_left := by decide +kernel

private def box36647_13_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram429_run0 0 0 4 6 (-125969007956764) true).map Grid.toRows)
private def box36647_13_gram429_right : Option (Grid 11) := box36647_13_gram429_rightRows.map Grid.ofRows
private theorem box36647_13_gram429_right_eq : splitChild? row36647Orientation.signs box36647_13_gram429_run0 0 0 4 6 (-125969007956764) true = box36647_13_gram429_right := by decide +kernel

private def box36647_13_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram429_left.bind (run row36647Orientation.signs 7 0x619491649154615221a661949564))).map Grid.toRows)
private def box36647_13_gram430_run0 : Option (Grid 11) := box36647_13_gram430_run0Rows.map Grid.ofRows
private theorem box36647_13_gram430_run0_eq : (box36647_13_gram429_left.bind (run row36647Orientation.signs 7 0x619491649154615221a661949564)) = box36647_13_gram430_run0 := by decide +kernel

private theorem box36647_13_gram430_run : box36647_13_gram429_left.bind (run row36647Orientation.signs 7 0x619491649154615221a661949564) = box36647_13_gram430_run0 :=
  box36647_13_gram430_run0_eq

private def box36647_13_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram430_run0 0 0 5 6 (125969007956762) false).map Grid.toRows)
private def box36647_13_gram430_left : Option (Grid 11) := box36647_13_gram430_leftRows.map Grid.ofRows
private theorem box36647_13_gram430_left_eq : splitChild? row36647Orientation.signs box36647_13_gram430_run0 0 0 5 6 (125969007956762) false = box36647_13_gram430_left := by decide +kernel

private def box36647_13_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram430_run0 0 0 5 6 (125969007956762) true).map Grid.toRows)
private def box36647_13_gram430_right : Option (Grid 11) := box36647_13_gram430_rightRows.map Grid.ofRows
private theorem box36647_13_gram430_right_eq : splitChild? row36647Orientation.signs box36647_13_gram430_run0 0 0 5 6 (125969007956762) true = box36647_13_gram430_right := by decide +kernel

private def box36647_13_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram430_left.bind (run row36647Orientation.signs 5 0x615240515021a2652165))).map Grid.toRows)
private def box36647_13_gram431_run0 : Option (Grid 11) := box36647_13_gram431_run0Rows.map Grid.ofRows
private theorem box36647_13_gram431_run0_eq : (box36647_13_gram430_left.bind (run row36647Orientation.signs 5 0x615240515021a2652165)) = box36647_13_gram431_run0 := by decide +kernel

private theorem box36647_13_gram431_run : box36647_13_gram430_left.bind (run row36647Orientation.signs 5 0x615240515021a2652165) = box36647_13_gram431_run0 :=
  box36647_13_gram431_run0_eq

private def box36647_13_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram431_run0 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram431_left : Option (Grid 11) := box36647_13_gram431_leftRows.map Grid.ofRows
private theorem box36647_13_gram431_left_eq : splitChild? row36647Orientation.signs box36647_13_gram431_run0 0 0 4 5 (14568752610477) false = box36647_13_gram431_left := by decide +kernel

private def box36647_13_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram431_run0 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram431_right : Option (Grid 11) := box36647_13_gram431_rightRows.map Grid.ofRows
private theorem box36647_13_gram431_right_eq : splitChild? row36647Orientation.signs box36647_13_gram431_run0 0 0 4 5 (14568752610477) true = box36647_13_gram431_right := by decide +kernel

private def box36647_13_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram431_left.bind (run row36647Orientation.signs 6 0x86a482a5a465605240515041))).map Grid.toRows)
private def box36647_13_gram432_run0 : Option (Grid 11) := box36647_13_gram432_run0Rows.map Grid.ofRows
private theorem box36647_13_gram432_run0_eq : (box36647_13_gram431_left.bind (run row36647Orientation.signs 6 0x86a482a5a465605240515041)) = box36647_13_gram432_run0 := by decide +kernel

private theorem box36647_13_gram432_run : box36647_13_gram431_left.bind (run row36647Orientation.signs 6 0x86a482a5a465605240515041) = box36647_13_gram432_run0 :=
  box36647_13_gram432_run0_eq

private def box36647_13_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram432_run0 0 0 4 6 (-138346814106351) false).map Grid.toRows)
private def box36647_13_gram432_left : Option (Grid 11) := box36647_13_gram432_leftRows.map Grid.ofRows
private theorem box36647_13_gram432_left_eq : splitChild? row36647Orientation.signs box36647_13_gram432_run0 0 0 4 6 (-138346814106351) false = box36647_13_gram432_left := by decide +kernel

private def box36647_13_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram432_run0 0 0 4 6 (-138346814106351) true).map Grid.toRows)
private def box36647_13_gram432_right : Option (Grid 11) := box36647_13_gram432_rightRows.map Grid.ofRows
private theorem box36647_13_gram432_right_eq : splitChild? row36647Orientation.signs box36647_13_gram432_run0 0 0 4 6 (-138346814106351) true = box36647_13_gram432_right := by decide +kernel

private def box36647_13_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram432_left.bind (run row36647Orientation.signs 3 0x406160416194))).map Grid.toRows)
private def box36647_13_gram433_run0 : Option (Grid 11) := box36647_13_gram433_run0Rows.map Grid.ofRows
private theorem box36647_13_gram433_run0_eq : (box36647_13_gram432_left.bind (run row36647Orientation.signs 3 0x406160416194)) = box36647_13_gram433_run0 := by decide +kernel

private theorem box36647_13_gram433_run : box36647_13_gram432_left.bind (run row36647Orientation.signs 3 0x406160416194) = box36647_13_gram433_run0 :=
  box36647_13_gram433_run0_eq

private def box36647_13_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram433_run0 0 0 5 6 (113591201807175) false).map Grid.toRows)
private def box36647_13_gram433_left : Option (Grid 11) := box36647_13_gram433_leftRows.map Grid.ofRows
private theorem box36647_13_gram433_left_eq : splitChild? row36647Orientation.signs box36647_13_gram433_run0 0 0 5 6 (113591201807175) false = box36647_13_gram433_left := by decide +kernel

private def box36647_13_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram433_run0 0 0 5 6 (113591201807175) true).map Grid.toRows)
private def box36647_13_gram433_right : Option (Grid 11) := box36647_13_gram433_rightRows.map Grid.ofRows
private theorem box36647_13_gram433_right_eq : splitChild? row36647Orientation.signs box36647_13_gram433_run0 0 0 5 6 (113591201807175) true = box36647_13_gram433_right := by decide +kernel

private def box36647_13_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram433_left.bind (run row36647Orientation.signs 8 0xa120a0989075986470838073a0528742504282908210421082a980a992a686a4a96498648164a052504286a1a06190417495a465a2654265a1659564916481646152))).map Grid.toRows)
private def box36647_13_gram434_run0 : Option (Grid 11) := box36647_13_gram434_run0Rows.map Grid.ofRows
private theorem box36647_13_gram434_run0_eq : (box36647_13_gram433_left.bind (run row36647Orientation.signs 8 0xa120a0989075986470838073a0528742504282908210421082a980a992a686a4a96498648164a052504286a1a06190417495a465a2654265a1659564916481646152)) = box36647_13_gram434_run0 := by decide +kernel

private def box36647_13_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram434_run0.bind (run row36647Orientation.signs 8 0xa120a0989075986470838073a0528742504282908210421082a980a992a686a4a96498648164a052504286a1a06190417495))).map Grid.toRows)
private def box36647_13_gram434_run8 : Option (Grid 11) := box36647_13_gram434_run8Rows.map Grid.ofRows
private theorem box36647_13_gram434_run8_eq : (box36647_13_gram434_run0.bind (run row36647Orientation.signs 8 0xa120a0989075986470838073a0528742504282908210421082a980a992a686a4a96498648164a052504286a1a06190417495)) = box36647_13_gram434_run8 := by decide +kernel

private def box36647_13_gram434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram434_run8.bind (run row36647Orientation.signs 8 0xa120a0989075986470838073a0528742504282908210421082a980a992a686a4a964))).map Grid.toRows)
private def box36647_13_gram434_run16 : Option (Grid 11) := box36647_13_gram434_run16Rows.map Grid.ofRows
private theorem box36647_13_gram434_run16_eq : (box36647_13_gram434_run8.bind (run row36647Orientation.signs 8 0xa120a0989075986470838073a0528742504282908210421082a980a992a686a4a964)) = box36647_13_gram434_run16 := by decide +kernel

private def box36647_13_gram434_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram434_run16.bind (run row36647Orientation.signs 8 0xa120a0989075986470838073a05287425042))).map Grid.toRows)
private def box36647_13_gram434_run24 : Option (Grid 11) := box36647_13_gram434_run24Rows.map Grid.ofRows
private theorem box36647_13_gram434_run24_eq : (box36647_13_gram434_run16.bind (run row36647Orientation.signs 8 0xa120a0989075986470838073a05287425042)) = box36647_13_gram434_run24 := by decide +kernel

private def box36647_13_gram434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram434_run24.bind (run row36647Orientation.signs 1 0xa120))).map Grid.toRows)
private def box36647_13_gram434_run32 : Option (Grid 11) := box36647_13_gram434_run32Rows.map Grid.ofRows
private theorem box36647_13_gram434_run32_eq : (box36647_13_gram434_run24.bind (run row36647Orientation.signs 1 0xa120)) = box36647_13_gram434_run32 := by decide +kernel

private theorem box36647_13_gram434_run : box36647_13_gram433_left.bind (run row36647Orientation.signs 33 0xa120a0989075986470838073a0528742504282908210421082a980a992a686a4a96498648164a052504286a1a06190417495a465a2654265a1659564916481646152) = box36647_13_gram434_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0xa120a0989075986470838073a0528742504282908210421082a980a992a686a4a96498648164a052504286a1a06190417495a465a2654265a1659564916481646152 box36647_13_gram434_run0_eq (run_from_eq row36647Orientation.signs 8 17 0xa120a0989075986470838073a0528742504282908210421082a980a992a686a4a96498648164a052504286a1a06190417495 box36647_13_gram434_run8_eq (run_from_eq row36647Orientation.signs 8 9 0xa120a0989075986470838073a0528742504282908210421082a980a992a686a4a964 box36647_13_gram434_run16_eq (run_from_eq row36647Orientation.signs 8 1 0xa120a0989075986470838073a05287425042 box36647_13_gram434_run24_eq (box36647_13_gram434_run32_eq))))

def box36647_13_gram434 : Tree 11 := .close 33 0xa120a0989075986470838073a0528742504282908210421082a980a992a686a4a96498648164a052504286a1a06190417495a465a2654265a1659564916481646152
private theorem box36647_13_gram434_checked : box36647_13_gram434.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram433_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram434_run (by decide +kernel)

private def box36647_13_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram433_right.bind (run row36647Orientation.signs 8 0xa120a210a09890757083807387428290821082a980a9a09892a6809686a4a084a96498648164a0526052504286a18061904140217495a465a2654265a1652165956491648164))).map Grid.toRows)
private def box36647_13_gram435_run0 : Option (Grid 11) := box36647_13_gram435_run0Rows.map Grid.ofRows
private theorem box36647_13_gram435_run0_eq : (box36647_13_gram433_right.bind (run row36647Orientation.signs 8 0xa120a210a09890757083807387428290821082a980a9a09892a6809686a4a084a96498648164a0526052504286a18061904140217495a465a2654265a1652165956491648164)) = box36647_13_gram435_run0 := by decide +kernel

private def box36647_13_gram435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram435_run0.bind (run row36647Orientation.signs 8 0xa120a210a09890757083807387428290821082a980a9a09892a6809686a4a084a96498648164a0526052504286a18061904140217495))).map Grid.toRows)
private def box36647_13_gram435_run8 : Option (Grid 11) := box36647_13_gram435_run8Rows.map Grid.ofRows
private theorem box36647_13_gram435_run8_eq : (box36647_13_gram435_run0.bind (run row36647Orientation.signs 8 0xa120a210a09890757083807387428290821082a980a9a09892a6809686a4a084a96498648164a0526052504286a18061904140217495)) = box36647_13_gram435_run8 := by decide +kernel

private def box36647_13_gram435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram435_run8.bind (run row36647Orientation.signs 8 0xa120a210a09890757083807387428290821082a980a9a09892a6809686a4a084a96498648164))).map Grid.toRows)
private def box36647_13_gram435_run16 : Option (Grid 11) := box36647_13_gram435_run16Rows.map Grid.ofRows
private theorem box36647_13_gram435_run16_eq : (box36647_13_gram435_run8.bind (run row36647Orientation.signs 8 0xa120a210a09890757083807387428290821082a980a9a09892a6809686a4a084a96498648164)) = box36647_13_gram435_run16 := by decide +kernel

private def box36647_13_gram435_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram435_run16.bind (run row36647Orientation.signs 8 0xa120a210a09890757083807387428290821082a980a9))).map Grid.toRows)
private def box36647_13_gram435_run24 : Option (Grid 11) := box36647_13_gram435_run24Rows.map Grid.ofRows
private theorem box36647_13_gram435_run24_eq : (box36647_13_gram435_run16.bind (run row36647Orientation.signs 8 0xa120a210a09890757083807387428290821082a980a9)) = box36647_13_gram435_run24 := by decide +kernel

private def box36647_13_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram435_run24.bind (run row36647Orientation.signs 3 0xa120a210a098))).map Grid.toRows)
private def box36647_13_gram435_run32 : Option (Grid 11) := box36647_13_gram435_run32Rows.map Grid.ofRows
private theorem box36647_13_gram435_run32_eq : (box36647_13_gram435_run24.bind (run row36647Orientation.signs 3 0xa120a210a098)) = box36647_13_gram435_run32 := by decide +kernel

private theorem box36647_13_gram435_run : box36647_13_gram433_right.bind (run row36647Orientation.signs 35 0xa120a210a09890757083807387428290821082a980a9a09892a6809686a4a084a96498648164a0526052504286a18061904140217495a465a2654265a1652165956491648164) = box36647_13_gram435_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0xa120a210a09890757083807387428290821082a980a9a09892a6809686a4a084a96498648164a0526052504286a18061904140217495a465a2654265a1652165956491648164 box36647_13_gram435_run0_eq (run_from_eq row36647Orientation.signs 8 19 0xa120a210a09890757083807387428290821082a980a9a09892a6809686a4a084a96498648164a0526052504286a18061904140217495 box36647_13_gram435_run8_eq (run_from_eq row36647Orientation.signs 8 11 0xa120a210a09890757083807387428290821082a980a9a09892a6809686a4a084a96498648164 box36647_13_gram435_run16_eq (run_from_eq row36647Orientation.signs 8 3 0xa120a210a09890757083807387428290821082a980a9 box36647_13_gram435_run24_eq (box36647_13_gram435_run32_eq))))

def box36647_13_gram435 : Tree 11 := .close 35 0xa120a210a09890757083807387428290821082a980a9a09892a6809686a4a084a96498648164a0526052504286a18061904140217495a465a2654265a1652165956491648164
private theorem box36647_13_gram435_checked : box36647_13_gram435.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram433_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram435_run (by decide +kernel)

def box36647_13_gram433 : Tree 11 := .split 3 0x406160416194 5 6 (113591201807175) box36647_13_gram434 box36647_13_gram435
private theorem box36647_13_gram433_checked : box36647_13_gram433.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram432_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram433_run box36647_13_gram433_left_eq box36647_13_gram433_right_eq box36647_13_gram434_checked box36647_13_gram435_checked

private def box36647_13_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram432_right.bind (run row36647Orientation.signs 8 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054708380738742a790829095707450421082a992869075725470838742406182908210421082a980a9a098a9649864816492547254a0625062605286a1a06180615061406190416041421082a57495a4654265a165619495648564916481644061))).map Grid.toRows)
private def box36647_13_gram436_run0 : Option (Grid 11) := box36647_13_gram436_run0Rows.map Grid.ofRows
private theorem box36647_13_gram436_run0_eq : (box36647_13_gram432_right.bind (run row36647Orientation.signs 8 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054708380738742a790829095707450421082a992869075725470838742406182908210421082a980a9a098a9649864816492547254a0625062605286a1a06180615061406190416041421082a57495a4654265a165619495648564916481644061)) = box36647_13_gram436_run0 := by decide +kernel

private def box36647_13_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram436_run0.bind (run row36647Orientation.signs 8 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054708380738742a790829095707450421082a992869075725470838742406182908210421082a980a9a098a9649864816492547254a0625062605286a1a06180615061406190416041421082a57495a465))).map Grid.toRows)
private def box36647_13_gram436_run8 : Option (Grid 11) := box36647_13_gram436_run8Rows.map Grid.ofRows
private theorem box36647_13_gram436_run8_eq : (box36647_13_gram436_run0.bind (run row36647Orientation.signs 8 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054708380738742a790829095707450421082a992869075725470838742406182908210421082a980a9a098a9649864816492547254a0625062605286a1a06180615061406190416041421082a57495a465)) = box36647_13_gram436_run8 := by decide +kernel

private def box36647_13_gram436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram436_run8.bind (run row36647Orientation.signs 8 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054708380738742a790829095707450421082a992869075725470838742406182908210421082a980a9a098a9649864816492547254a0625062605286a1a0618061))).map Grid.toRows)
private def box36647_13_gram436_run16 : Option (Grid 11) := box36647_13_gram436_run16Rows.map Grid.ofRows
private theorem box36647_13_gram436_run16_eq : (box36647_13_gram436_run8.bind (run row36647Orientation.signs 8 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054708380738742a790829095707450421082a992869075725470838742406182908210421082a980a9a098a9649864816492547254a0625062605286a1a0618061)) = box36647_13_gram436_run16 := by decide +kernel

private def box36647_13_gram436_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram436_run16.bind (run row36647Orientation.signs 8 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054708380738742a790829095707450421082a992869075725470838742406182908210421082a980a9a098a96498648164))).map Grid.toRows)
private def box36647_13_gram436_run24 : Option (Grid 11) := box36647_13_gram436_run24Rows.map Grid.ofRows
private theorem box36647_13_gram436_run24_eq : (box36647_13_gram436_run16.bind (run row36647Orientation.signs 8 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054708380738742a790829095707450421082a992869075725470838742406182908210421082a980a9a098a96498648164)) = box36647_13_gram436_run24 := by decide +kernel

private def box36647_13_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram436_run24.bind (run row36647Orientation.signs 8 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054708380738742a790829095707450421082a99286907572547083874240618290))).map Grid.toRows)
private def box36647_13_gram436_run32 : Option (Grid 11) := box36647_13_gram436_run32Rows.map Grid.ofRows
private theorem box36647_13_gram436_run32_eq : (box36647_13_gram436_run24.bind (run row36647Orientation.signs 8 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054708380738742a790829095707450421082a99286907572547083874240618290)) = box36647_13_gram436_run32 := by decide +kernel

private def box36647_13_gram436_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram436_run32.bind (run row36647Orientation.signs 8 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054708380738742a7908290957074504210))).map Grid.toRows)
private def box36647_13_gram436_run40 : Option (Grid 11) := box36647_13_gram436_run40Rows.map Grid.ofRows
private theorem box36647_13_gram436_run40_eq : (box36647_13_gram436_run32.bind (run row36647Orientation.signs 8 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054708380738742a7908290957074504210)) = box36647_13_gram436_run40 := by decide +kernel

private def box36647_13_gram436_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram436_run40.bind (run row36647Orientation.signs 8 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054))).map Grid.toRows)
private def box36647_13_gram436_run48 : Option (Grid 11) := box36647_13_gram436_run48Rows.map Grid.ofRows
private theorem box36647_13_gram436_run48_eq : (box36647_13_gram436_run40.bind (run row36647Orientation.signs 8 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054)) = box36647_13_gram436_run48 := by decide +kernel

private def box36647_13_gram436_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram436_run48.bind (run row36647Orientation.signs 8 0xa750a720a210a098725490547054708380738092a072407287429570a7507450))).map Grid.toRows)
private def box36647_13_gram436_run56 : Option (Grid 11) := box36647_13_gram436_run56Rows.map Grid.ofRows
private theorem box36647_13_gram436_run56_eq : (box36647_13_gram436_run48.bind (run row36647Orientation.signs 8 0xa750a720a210a098725490547054708380738092a072407287429570a7507450)) = box36647_13_gram436_run56 := by decide +kernel

private def box36647_13_gram436_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram436_run56.bind (run row36647Orientation.signs 8 0xa750a720a210a0987254905470547083))).map Grid.toRows)
private def box36647_13_gram436_run64 : Option (Grid 11) := box36647_13_gram436_run64Rows.map Grid.ofRows
private theorem box36647_13_gram436_run64_eq : (box36647_13_gram436_run56.bind (run row36647Orientation.signs 8 0xa750a720a210a0987254905470547083)) = box36647_13_gram436_run64 := by decide +kernel

private theorem box36647_13_gram436_run : box36647_13_gram432_right.bind (run row36647Orientation.signs 72 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054708380738742a790829095707450421082a992869075725470838742406182908210421082a980a9a098a9649864816492547254a0625062605286a1a06180615061406190416041421082a57495a4654265a165619495648564916481644061) = box36647_13_gram436_run64 :=
  run_from_eq row36647Orientation.signs 8 64 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054708380738742a790829095707450421082a992869075725470838742406182908210421082a980a9a098a9649864816492547254a0625062605286a1a06180615061406190416041421082a57495a4654265a165619495648564916481644061 box36647_13_gram436_run0_eq (run_from_eq row36647Orientation.signs 8 56 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054708380738742a790829095707450421082a992869075725470838742406182908210421082a980a9a098a9649864816492547254a0625062605286a1a06180615061406190416041421082a57495a465 box36647_13_gram436_run8_eq (run_from_eq row36647Orientation.signs 8 48 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054708380738742a790829095707450421082a992869075725470838742406182908210421082a980a9a098a9649864816492547254a0625062605286a1a0618061 box36647_13_gram436_run16_eq (run_from_eq row36647Orientation.signs 8 40 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054708380738742a790829095707450421082a992869075725470838742406182908210421082a980a9a098a96498648164 box36647_13_gram436_run24_eq (run_from_eq row36647Orientation.signs 8 32 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054708380738742a790829095707450421082a99286907572547083874240618290 box36647_13_gram436_run32_eq (run_from_eq row36647Orientation.signs 8 24 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054708380738742a7908290957074504210 box36647_13_gram436_run40_eq (run_from_eq row36647Orientation.signs 8 16 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054 box36647_13_gram436_run48_eq (run_from_eq row36647Orientation.signs 8 8 0xa750a720a210a098725490547054708380738092a072407287429570a7507450 box36647_13_gram436_run56_eq (box36647_13_gram436_run64_eq))))))))

def box36647_13_gram436 : Tree 11 := .close 72 0xa750a720a210a098725490547054708380738092a072407287429570a750745082a9a098509792867495907572549054708380738742a790829095707450421082a992869075725470838742406182908210421082a980a9a098a9649864816492547254a0625062605286a1a06180615061406190416041421082a57495a4654265a165619495648564916481644061
private theorem box36647_13_gram436_checked : box36647_13_gram436.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram432_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram436_run (by decide +kernel)

def box36647_13_gram432 : Tree 11 := .split 6 0x86a482a5a465605240515041 4 6 (-138346814106351) box36647_13_gram433 box36647_13_gram436
private theorem box36647_13_gram432_checked : box36647_13_gram432.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram431_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram432_run box36647_13_gram432_left_eq box36647_13_gram432_right_eq box36647_13_gram433_checked box36647_13_gram436_checked

private def box36647_13_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram431_right.bind (run row36647Orientation.signs 8 0x807380929842874292514251705190415021402182a992a621a682a574957195a2654265a165a964986495648564916461545462a4526452615265424251))).map Grid.toRows)
private def box36647_13_gram437_run0 : Option (Grid 11) := box36647_13_gram437_run0Rows.map Grid.ofRows
private theorem box36647_13_gram437_run0_eq : (box36647_13_gram431_right.bind (run row36647Orientation.signs 8 0x807380929842874292514251705190415021402182a992a621a682a574957195a2654265a165a964986495648564916461545462a4526452615265424251)) = box36647_13_gram437_run0 := by decide +kernel

private def box36647_13_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram437_run0.bind (run row36647Orientation.signs 8 0x807380929842874292514251705190415021402182a992a621a682a574957195a2654265a165a964986495648564))).map Grid.toRows)
private def box36647_13_gram437_run8 : Option (Grid 11) := box36647_13_gram437_run8Rows.map Grid.ofRows
private theorem box36647_13_gram437_run8_eq : (box36647_13_gram437_run0.bind (run row36647Orientation.signs 8 0x807380929842874292514251705190415021402182a992a621a682a574957195a2654265a165a964986495648564)) = box36647_13_gram437_run8 := by decide +kernel

private def box36647_13_gram437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram437_run8.bind (run row36647Orientation.signs 8 0x807380929842874292514251705190415021402182a992a621a682a57495))).map Grid.toRows)
private def box36647_13_gram437_run16 : Option (Grid 11) := box36647_13_gram437_run16Rows.map Grid.ofRows
private theorem box36647_13_gram437_run16_eq : (box36647_13_gram437_run8.bind (run row36647Orientation.signs 8 0x807380929842874292514251705190415021402182a992a621a682a57495)) = box36647_13_gram437_run16 := by decide +kernel

private def box36647_13_gram437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram437_run16.bind (run row36647Orientation.signs 7 0x8073809298428742925142517051))).map Grid.toRows)
private def box36647_13_gram437_run24 : Option (Grid 11) := box36647_13_gram437_run24Rows.map Grid.ofRows
private theorem box36647_13_gram437_run24_eq : (box36647_13_gram437_run16.bind (run row36647Orientation.signs 7 0x8073809298428742925142517051)) = box36647_13_gram437_run24 := by decide +kernel

private theorem box36647_13_gram437_run : box36647_13_gram431_right.bind (run row36647Orientation.signs 31 0x807380929842874292514251705190415021402182a992a621a682a574957195a2654265a165a964986495648564916461545462a4526452615265424251) = box36647_13_gram437_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x807380929842874292514251705190415021402182a992a621a682a574957195a2654265a165a964986495648564916461545462a4526452615265424251 box36647_13_gram437_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x807380929842874292514251705190415021402182a992a621a682a574957195a2654265a165a964986495648564 box36647_13_gram437_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x807380929842874292514251705190415021402182a992a621a682a57495 box36647_13_gram437_run16_eq (box36647_13_gram437_run24_eq)))

def box36647_13_gram437 : Tree 11 := .close 31 0x807380929842874292514251705190415021402182a992a621a682a574957195a2654265a165a964986495648564916461545462a4526452615265424251
private theorem box36647_13_gram437_checked : box36647_13_gram437.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram431_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram437_run (by decide +kernel)

def box36647_13_gram431 : Tree 11 := .split 5 0x615240515021a2652165 4 5 (14568752610477) box36647_13_gram432 box36647_13_gram437
private theorem box36647_13_gram431_checked : box36647_13_gram431.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram430_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram431_run box36647_13_gram431_left_eq box36647_13_gram431_right_eq box36647_13_gram432_checked box36647_13_gram437_checked

private def box36647_13_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram430_right.bind (run row36647Orientation.signs 8 0x6052506186a4819491646152a4652165))).map Grid.toRows)
private def box36647_13_gram438_run0 : Option (Grid 11) := box36647_13_gram438_run0Rows.map Grid.ofRows
private theorem box36647_13_gram438_run0_eq : (box36647_13_gram430_right.bind (run row36647Orientation.signs 8 0x6052506186a4819491646152a4652165)) = box36647_13_gram438_run0 := by decide +kernel

private theorem box36647_13_gram438_run : box36647_13_gram430_right.bind (run row36647Orientation.signs 8 0x6052506186a4819491646152a4652165) = box36647_13_gram438_run0 :=
  box36647_13_gram438_run0_eq

private def box36647_13_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram438_run0 0 0 5 6 (138346814106349) false).map Grid.toRows)
private def box36647_13_gram438_left : Option (Grid 11) := box36647_13_gram438_leftRows.map Grid.ofRows
private theorem box36647_13_gram438_left_eq : splitChild? row36647Orientation.signs box36647_13_gram438_run0 0 0 5 6 (138346814106349) false = box36647_13_gram438_left := by decide +kernel

private def box36647_13_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram438_run0 0 0 5 6 (138346814106349) true).map Grid.toRows)
private def box36647_13_gram438_right : Option (Grid 11) := box36647_13_gram438_rightRows.map Grid.ofRows
private theorem box36647_13_gram438_right_eq : splitChild? row36647Orientation.signs box36647_13_gram438_run0 0 0 5 6 (138346814106349) true = box36647_13_gram438_right := by decide +kernel

private def box36647_13_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram438_left.bind (run row36647Orientation.signs 8 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a16381406181603160632080a9a098a065a084a964986450626452605286a180615061904160414210a465a165216561946384916481646452406131204310421060525061406160416052405286a150616041a2654265a165216540658164615260525061))).map Grid.toRows)
private def box36647_13_gram439_run0 : Option (Grid 11) := box36647_13_gram439_run0Rows.map Grid.ofRows
private theorem box36647_13_gram439_run0_eq : (box36647_13_gram438_left.bind (run row36647Orientation.signs 8 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a16381406181603160632080a9a098a065a084a964986450626452605286a180615061904160414210a465a165216561946384916481646452406131204310421060525061406160416052405286a150616041a2654265a165216540658164615260525061)) = box36647_13_gram439_run0 := by decide +kernel

private def box36647_13_gram439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram439_run0.bind (run row36647Orientation.signs 8 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a16381406181603160632080a9a098a065a084a964986450626452605286a180615061904160414210a465a165216561946384916481646452406131204310421060525061406160416052405286a150616041a265))).map Grid.toRows)
private def box36647_13_gram439_run8 : Option (Grid 11) := box36647_13_gram439_run8Rows.map Grid.ofRows
private theorem box36647_13_gram439_run8_eq : (box36647_13_gram439_run0.bind (run row36647Orientation.signs 8 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a16381406181603160632080a9a098a065a084a964986450626452605286a180615061904160414210a465a165216561946384916481646452406131204310421060525061406160416052405286a150616041a265)) = box36647_13_gram439_run8 := by decide +kernel

private def box36647_13_gram439_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram439_run8.bind (run row36647Orientation.signs 8 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a16381406181603160632080a9a098a065a084a964986450626452605286a180615061904160414210a465a165216561946384916481646452406131204310421060525061))).map Grid.toRows)
private def box36647_13_gram439_run16 : Option (Grid 11) := box36647_13_gram439_run16Rows.map Grid.ofRows
private theorem box36647_13_gram439_run16_eq : (box36647_13_gram439_run8.bind (run row36647Orientation.signs 8 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a16381406181603160632080a9a098a065a084a964986450626452605286a180615061904160414210a465a165216561946384916481646452406131204310421060525061)) = box36647_13_gram439_run16 := by decide +kernel

private def box36647_13_gram439_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram439_run16.bind (run row36647Orientation.signs 8 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a16381406181603160632080a9a098a065a084a964986450626452605286a180615061904160414210a465a1652165619463849164))).map Grid.toRows)
private def box36647_13_gram439_run24 : Option (Grid 11) := box36647_13_gram439_run24Rows.map Grid.ofRows
private theorem box36647_13_gram439_run24_eq : (box36647_13_gram439_run16.bind (run row36647Orientation.signs 8 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a16381406181603160632080a9a098a065a084a964986450626452605286a180615061904160414210a465a1652165619463849164)) = box36647_13_gram439_run24 := by decide +kernel

private def box36647_13_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram439_run24.bind (run row36647Orientation.signs 8 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a16381406181603160632080a9a098a065a084a964986450626452605286a1806150619041))).map Grid.toRows)
private def box36647_13_gram439_run32 : Option (Grid 11) := box36647_13_gram439_run32Rows.map Grid.ofRows
private theorem box36647_13_gram439_run32_eq : (box36647_13_gram439_run24.bind (run row36647Orientation.signs 8 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a16381406181603160632080a9a098a065a084a964986450626452605286a1806150619041)) = box36647_13_gram439_run32 := by decide +kernel

private def box36647_13_gram439_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram439_run32.bind (run row36647Orientation.signs 8 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a16381406181603160632080a9a098a065a084a964))).map Grid.toRows)
private def box36647_13_gram439_run40 : Option (Grid 11) := box36647_13_gram439_run40Rows.map Grid.ofRows
private theorem box36647_13_gram439_run40_eq : (box36647_13_gram439_run32.bind (run row36647Orientation.signs 8 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a16381406181603160632080a9a098a065a084a964)) = box36647_13_gram439_run40 := by decide +kernel

private def box36647_13_gram439_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram439_run40.bind (run row36647Orientation.signs 8 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a163814061))).map Grid.toRows)
private def box36647_13_gram439_run48 : Option (Grid 11) := box36647_13_gram439_run48Rows.map Grid.ofRows
private theorem box36647_13_gram439_run48_eq : (box36647_13_gram439_run40.bind (run row36647Orientation.signs 8 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a163814061)) = box36647_13_gram439_run48 := by decide +kernel

private def box36647_13_gram439_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram439_run48.bind (run row36647Orientation.signs 8 0x21a661a521a521a331a2a381a3618160a120a0989086a96498646452))).map Grid.toRows)
private def box36647_13_gram439_run56 : Option (Grid 11) := box36647_13_gram439_run56Rows.map Grid.ofRows
private theorem box36647_13_gram439_run56_eq : (box36647_13_gram439_run48.bind (run row36647Orientation.signs 8 0x21a661a521a521a331a2a381a3618160a120a0989086a96498646452)) = box36647_13_gram439_run56 := by decide +kernel

private def box36647_13_gram439_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram439_run56.bind (run row36647Orientation.signs 6 0x21a661a521a521a331a2a381))).map Grid.toRows)
private def box36647_13_gram439_run64 : Option (Grid 11) := box36647_13_gram439_run64Rows.map Grid.ofRows
private theorem box36647_13_gram439_run64_eq : (box36647_13_gram439_run56.bind (run row36647Orientation.signs 6 0x21a661a521a521a331a2a381)) = box36647_13_gram439_run64 := by decide +kernel

private theorem box36647_13_gram439_run : box36647_13_gram438_left.bind (run row36647Orientation.signs 70 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a16381406181603160632080a9a098a065a084a964986450626452605286a180615061904160414210a465a165216561946384916481646452406131204310421060525061406160416052405286a150616041a2654265a165216540658164615260525061) = box36647_13_gram439_run64 :=
  run_from_eq row36647Orientation.signs 8 62 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a16381406181603160632080a9a098a065a084a964986450626452605286a180615061904160414210a465a165216561946384916481646452406131204310421060525061406160416052405286a150616041a2654265a165216540658164615260525061 box36647_13_gram439_run0_eq (run_from_eq row36647Orientation.signs 8 54 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a16381406181603160632080a9a098a065a084a964986450626452605286a180615061904160414210a465a165216561946384916481646452406131204310421060525061406160416052405286a150616041a265 box36647_13_gram439_run8_eq (run_from_eq row36647Orientation.signs 8 46 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a16381406181603160632080a9a098a065a084a964986450626452605286a180615061904160414210a465a165216561946384916481646452406131204310421060525061 box36647_13_gram439_run16_eq (run_from_eq row36647Orientation.signs 8 38 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a16381406181603160632080a9a098a065a084a964986450626452605286a180615061904160414210a465a1652165619463849164 box36647_13_gram439_run24_eq (run_from_eq row36647Orientation.signs 8 30 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a16381406181603160632080a9a098a065a084a964986450626452605286a1806150619041 box36647_13_gram439_run32_eq (run_from_eq row36647Orientation.signs 8 22 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a16381406181603160632080a9a098a065a084a964 box36647_13_gram439_run40_eq (run_from_eq row36647Orientation.signs 8 14 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a163814061 box36647_13_gram439_run48_eq (run_from_eq row36647Orientation.signs 8 6 0x21a661a521a521a331a2a381a3618160a120a0989086a96498646452 box36647_13_gram439_run56_eq (box36647_13_gram439_run64_eq))))))))

def box36647_13_gram439 : Tree 11 := .close 70 0x21a661a521a521a331a2a381a3618160a120a0989086a9649864645286a1638181603160421086a16381406181603160632080a9a098a065a084a964986450626452605286a180615061904160414210a465a165216561946384916481646452406131204310421060525061406160416052405286a150616041a2654265a165216540658164615260525061
private theorem box36647_13_gram439_checked : box36647_13_gram439.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram438_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram439_run (by decide +kernel)

private def box36647_13_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram438_right.bind (run row36647Orientation.signs 8 0xa251a120a210a09821a5a165a964986464529041a1204210a09821656194a084a96498649164645240619041421080a9a06586a4a084a964986491646152605250425061406190416041a465216586a461946452a0526052421061528061506140616041a465a26542652165406581645062615260525061))).map Grid.toRows)
private def box36647_13_gram440_run0 : Option (Grid 11) := box36647_13_gram440_run0Rows.map Grid.ofRows
private theorem box36647_13_gram440_run0_eq : (box36647_13_gram438_right.bind (run row36647Orientation.signs 8 0xa251a120a210a09821a5a165a964986464529041a1204210a09821656194a084a96498649164645240619041421080a9a06586a4a084a964986491646152605250425061406190416041a465216586a461946452a0526052421061528061506140616041a465a26542652165406581645062615260525061)) = box36647_13_gram440_run0 := by decide +kernel

private def box36647_13_gram440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram440_run0.bind (run row36647Orientation.signs 8 0xa251a120a210a09821a5a165a964986464529041a1204210a09821656194a084a96498649164645240619041421080a9a06586a4a084a964986491646152605250425061406190416041a465216586a461946452a0526052421061528061506140616041a465a265))).map Grid.toRows)
private def box36647_13_gram440_run8 : Option (Grid 11) := box36647_13_gram440_run8Rows.map Grid.ofRows
private theorem box36647_13_gram440_run8_eq : (box36647_13_gram440_run0.bind (run row36647Orientation.signs 8 0xa251a120a210a09821a5a165a964986464529041a1204210a09821656194a084a96498649164645240619041421080a9a06586a4a084a964986491646152605250425061406190416041a465216586a461946452a0526052421061528061506140616041a465a265)) = box36647_13_gram440_run8 := by decide +kernel

private def box36647_13_gram440_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram440_run8.bind (run row36647Orientation.signs 8 0xa251a120a210a09821a5a165a964986464529041a1204210a09821656194a084a96498649164645240619041421080a9a06586a4a084a964986491646152605250425061406190416041a465216586a461946452a0526052))).map Grid.toRows)
private def box36647_13_gram440_run16 : Option (Grid 11) := box36647_13_gram440_run16Rows.map Grid.ofRows
private theorem box36647_13_gram440_run16_eq : (box36647_13_gram440_run8.bind (run row36647Orientation.signs 8 0xa251a120a210a09821a5a165a964986464529041a1204210a09821656194a084a96498649164645240619041421080a9a06586a4a084a964986491646152605250425061406190416041a465216586a461946452a0526052)) = box36647_13_gram440_run16 := by decide +kernel

private def box36647_13_gram440_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram440_run16.bind (run row36647Orientation.signs 8 0xa251a120a210a09821a5a165a964986464529041a1204210a09821656194a084a96498649164645240619041421080a9a06586a4a084a96498649164615260525042506140619041))).map Grid.toRows)
private def box36647_13_gram440_run24 : Option (Grid 11) := box36647_13_gram440_run24Rows.map Grid.ofRows
private theorem box36647_13_gram440_run24_eq : (box36647_13_gram440_run16.bind (run row36647Orientation.signs 8 0xa251a120a210a09821a5a165a964986464529041a1204210a09821656194a084a96498649164645240619041421080a9a06586a4a084a96498649164615260525042506140619041)) = box36647_13_gram440_run24 := by decide +kernel

private def box36647_13_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram440_run24.bind (run row36647Orientation.signs 8 0xa251a120a210a09821a5a165a964986464529041a1204210a09821656194a084a96498649164645240619041421080a9a06586a4a084a964))).map Grid.toRows)
private def box36647_13_gram440_run32 : Option (Grid 11) := box36647_13_gram440_run32Rows.map Grid.ofRows
private theorem box36647_13_gram440_run32_eq : (box36647_13_gram440_run24.bind (run row36647Orientation.signs 8 0xa251a120a210a09821a5a165a964986464529041a1204210a09821656194a084a96498649164645240619041421080a9a06586a4a084a964)) = box36647_13_gram440_run32 := by decide +kernel

private def box36647_13_gram440_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram440_run32.bind (run row36647Orientation.signs 8 0xa251a120a210a09821a5a165a964986464529041a1204210a09821656194a084a964986491646452))).map Grid.toRows)
private def box36647_13_gram440_run40 : Option (Grid 11) := box36647_13_gram440_run40Rows.map Grid.ofRows
private theorem box36647_13_gram440_run40_eq : (box36647_13_gram440_run32.bind (run row36647Orientation.signs 8 0xa251a120a210a09821a5a165a964986464529041a1204210a09821656194a084a964986491646452)) = box36647_13_gram440_run40 := by decide +kernel

private def box36647_13_gram440_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram440_run40.bind (run row36647Orientation.signs 8 0xa251a120a210a09821a5a165a964986464529041a1204210))).map Grid.toRows)
private def box36647_13_gram440_run48 : Option (Grid 11) := box36647_13_gram440_run48Rows.map Grid.ofRows
private theorem box36647_13_gram440_run48_eq : (box36647_13_gram440_run40.bind (run row36647Orientation.signs 8 0xa251a120a210a09821a5a165a964986464529041a1204210)) = box36647_13_gram440_run48 := by decide +kernel

private def box36647_13_gram440_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram440_run48.bind (run row36647Orientation.signs 4 0xa251a120a210a098))).map Grid.toRows)
private def box36647_13_gram440_run56 : Option (Grid 11) := box36647_13_gram440_run56Rows.map Grid.ofRows
private theorem box36647_13_gram440_run56_eq : (box36647_13_gram440_run48.bind (run row36647Orientation.signs 4 0xa251a120a210a098)) = box36647_13_gram440_run56 := by decide +kernel

private theorem box36647_13_gram440_run : box36647_13_gram438_right.bind (run row36647Orientation.signs 60 0xa251a120a210a09821a5a165a964986464529041a1204210a09821656194a084a96498649164645240619041421080a9a06586a4a084a964986491646152605250425061406190416041a465216586a461946452a0526052421061528061506140616041a465a26542652165406581645062615260525061) = box36647_13_gram440_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0xa251a120a210a09821a5a165a964986464529041a1204210a09821656194a084a96498649164645240619041421080a9a06586a4a084a964986491646152605250425061406190416041a465216586a461946452a0526052421061528061506140616041a465a26542652165406581645062615260525061 box36647_13_gram440_run0_eq (run_from_eq row36647Orientation.signs 8 44 0xa251a120a210a09821a5a165a964986464529041a1204210a09821656194a084a96498649164645240619041421080a9a06586a4a084a964986491646152605250425061406190416041a465216586a461946452a0526052421061528061506140616041a465a265 box36647_13_gram440_run8_eq (run_from_eq row36647Orientation.signs 8 36 0xa251a120a210a09821a5a165a964986464529041a1204210a09821656194a084a96498649164645240619041421080a9a06586a4a084a964986491646152605250425061406190416041a465216586a461946452a0526052 box36647_13_gram440_run16_eq (run_from_eq row36647Orientation.signs 8 28 0xa251a120a210a09821a5a165a964986464529041a1204210a09821656194a084a96498649164645240619041421080a9a06586a4a084a96498649164615260525042506140619041 box36647_13_gram440_run24_eq (run_from_eq row36647Orientation.signs 8 20 0xa251a120a210a09821a5a165a964986464529041a1204210a09821656194a084a96498649164645240619041421080a9a06586a4a084a964 box36647_13_gram440_run32_eq (run_from_eq row36647Orientation.signs 8 12 0xa251a120a210a09821a5a165a964986464529041a1204210a09821656194a084a964986491646452 box36647_13_gram440_run40_eq (run_from_eq row36647Orientation.signs 8 4 0xa251a120a210a09821a5a165a964986464529041a1204210 box36647_13_gram440_run48_eq (box36647_13_gram440_run56_eq)))))))

def box36647_13_gram440 : Tree 11 := .close 60 0xa251a120a210a09821a5a165a964986464529041a1204210a09821656194a084a96498649164645240619041421080a9a06586a4a084a964986491646152605250425061406190416041a465216586a461946452a0526052421061528061506140616041a465a26542652165406581645062615260525061
private theorem box36647_13_gram440_checked : box36647_13_gram440.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram438_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram440_run (by decide +kernel)

def box36647_13_gram438 : Tree 11 := .split 8 0x6052506186a4819491646152a4652165 5 6 (138346814106349) box36647_13_gram439 box36647_13_gram440
private theorem box36647_13_gram438_checked : box36647_13_gram438.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram430_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram438_run box36647_13_gram438_left_eq box36647_13_gram438_right_eq box36647_13_gram439_checked box36647_13_gram440_checked

def box36647_13_gram430 : Tree 11 := .split 7 0x619491649154615221a661949564 5 6 (125969007956762) box36647_13_gram431 box36647_13_gram438
private theorem box36647_13_gram430_checked : box36647_13_gram430.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram429_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram430_run box36647_13_gram430_left_eq box36647_13_gram430_right_eq box36647_13_gram431_checked box36647_13_gram438_checked

private def box36647_13_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram429_right.bind (run row36647Orientation.signs 8 0x638486a18164615286a1816421a686a4819461949164615243a821a6a46561949864))).map Grid.toRows)
private def box36647_13_gram441_run0 : Option (Grid 11) := box36647_13_gram441_run0Rows.map Grid.ofRows
private theorem box36647_13_gram441_run0_eq : (box36647_13_gram429_right.bind (run row36647Orientation.signs 8 0x638486a18164615286a1816421a686a4819461949164615243a821a6a46561949864)) = box36647_13_gram441_run0 := by decide +kernel

private def box36647_13_gram441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram441_run0.bind (run row36647Orientation.signs 8 0x638486a18164615286a1816421a686a48194))).map Grid.toRows)
private def box36647_13_gram441_run8 : Option (Grid 11) := box36647_13_gram441_run8Rows.map Grid.ofRows
private theorem box36647_13_gram441_run8_eq : (box36647_13_gram441_run0.bind (run row36647Orientation.signs 8 0x638486a18164615286a1816421a686a48194)) = box36647_13_gram441_run8 := by decide +kernel

private def box36647_13_gram441_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram441_run8.bind (run row36647Orientation.signs 1 0x6384))).map Grid.toRows)
private def box36647_13_gram441_run16 : Option (Grid 11) := box36647_13_gram441_run16Rows.map Grid.ofRows
private theorem box36647_13_gram441_run16_eq : (box36647_13_gram441_run8.bind (run row36647Orientation.signs 1 0x6384)) = box36647_13_gram441_run16 := by decide +kernel

private theorem box36647_13_gram441_run : box36647_13_gram429_right.bind (run row36647Orientation.signs 17 0x638486a18164615286a1816421a686a4819461949164615243a821a6a46561949864) = box36647_13_gram441_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x638486a18164615286a1816421a686a4819461949164615243a821a6a46561949864 box36647_13_gram441_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x638486a18164615286a1816421a686a48194 box36647_13_gram441_run8_eq (box36647_13_gram441_run16_eq))

private def box36647_13_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram441_run16 0 0 5 6 (125969007956762) false).map Grid.toRows)
private def box36647_13_gram441_left : Option (Grid 11) := box36647_13_gram441_leftRows.map Grid.ofRows
private theorem box36647_13_gram441_left_eq : splitChild? row36647Orientation.signs box36647_13_gram441_run16 0 0 5 6 (125969007956762) false = box36647_13_gram441_left := by decide +kernel

private def box36647_13_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram441_run16 0 0 5 6 (125969007956762) true).map Grid.toRows)
private def box36647_13_gram441_right : Option (Grid 11) := box36647_13_gram441_rightRows.map Grid.ofRows
private theorem box36647_13_gram441_right_eq : splitChild? row36647Orientation.signs box36647_13_gram441_run16 0 0 5 6 (125969007956762) true = box36647_13_gram441_right := by decide +kernel

private def box36647_13_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram441_left.bind (run row36647Orientation.signs 8 0xa073a753a052534253a132a1a381506160414320312043107095a2654265a1656194956481645462645261526542703232a1a381a36140613160a750421090864065a06250626052506190416041406598646052504286a16381506150213120a26542652165916481646152))).map Grid.toRows)
private def box36647_13_gram442_run0 : Option (Grid 11) := box36647_13_gram442_run0Rows.map Grid.ofRows
private theorem box36647_13_gram442_run0_eq : (box36647_13_gram441_left.bind (run row36647Orientation.signs 8 0xa073a753a052534253a132a1a381506160414320312043107095a2654265a1656194956481645462645261526542703232a1a381a36140613160a750421090864065a06250626052506190416041406598646052504286a16381506150213120a26542652165916481646152)) = box36647_13_gram442_run0 := by decide +kernel

private def box36647_13_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram442_run0.bind (run row36647Orientation.signs 8 0xa073a753a052534253a132a1a381506160414320312043107095a2654265a1656194956481645462645261526542703232a1a381a36140613160a750421090864065a06250626052506190416041406598646052504286a163815061))).map Grid.toRows)
private def box36647_13_gram442_run8 : Option (Grid 11) := box36647_13_gram442_run8Rows.map Grid.ofRows
private theorem box36647_13_gram442_run8_eq : (box36647_13_gram442_run0.bind (run row36647Orientation.signs 8 0xa073a753a052534253a132a1a381506160414320312043107095a2654265a1656194956481645462645261526542703232a1a381a36140613160a750421090864065a06250626052506190416041406598646052504286a163815061)) = box36647_13_gram442_run8 := by decide +kernel

private def box36647_13_gram442_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram442_run8.bind (run row36647Orientation.signs 8 0xa073a753a052534253a132a1a381506160414320312043107095a2654265a1656194956481645462645261526542703232a1a381a36140613160a750421090864065a0625062605250619041))).map Grid.toRows)
private def box36647_13_gram442_run16 : Option (Grid 11) := box36647_13_gram442_run16Rows.map Grid.ofRows
private theorem box36647_13_gram442_run16_eq : (box36647_13_gram442_run8.bind (run row36647Orientation.signs 8 0xa073a753a052534253a132a1a381506160414320312043107095a2654265a1656194956481645462645261526542703232a1a381a36140613160a750421090864065a0625062605250619041)) = box36647_13_gram442_run16 := by decide +kernel

private def box36647_13_gram442_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram442_run16.bind (run row36647Orientation.signs 8 0xa073a753a052534253a132a1a381506160414320312043107095a2654265a1656194956481645462645261526542703232a1a381a36140613160a750))).map Grid.toRows)
private def box36647_13_gram442_run24 : Option (Grid 11) := box36647_13_gram442_run24Rows.map Grid.ofRows
private theorem box36647_13_gram442_run24_eq : (box36647_13_gram442_run16.bind (run row36647Orientation.signs 8 0xa073a753a052534253a132a1a381506160414320312043107095a2654265a1656194956481645462645261526542703232a1a381a36140613160a750)) = box36647_13_gram442_run24 := by decide +kernel

private def box36647_13_gram442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram442_run24.bind (run row36647Orientation.signs 8 0xa073a753a052534253a132a1a381506160414320312043107095a2654265a165619495648164546264526152))).map Grid.toRows)
private def box36647_13_gram442_run32 : Option (Grid 11) := box36647_13_gram442_run32Rows.map Grid.ofRows
private theorem box36647_13_gram442_run32_eq : (box36647_13_gram442_run24.bind (run row36647Orientation.signs 8 0xa073a753a052534253a132a1a381506160414320312043107095a2654265a165619495648164546264526152)) = box36647_13_gram442_run32 := by decide +kernel

private def box36647_13_gram442_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram442_run32.bind (run row36647Orientation.signs 8 0xa073a753a052534253a132a1a381506160414320312043107095a265))).map Grid.toRows)
private def box36647_13_gram442_run40 : Option (Grid 11) := box36647_13_gram442_run40Rows.map Grid.ofRows
private theorem box36647_13_gram442_run40_eq : (box36647_13_gram442_run32.bind (run row36647Orientation.signs 8 0xa073a753a052534253a132a1a381506160414320312043107095a265)) = box36647_13_gram442_run40 := by decide +kernel

private def box36647_13_gram442_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram442_run40.bind (run row36647Orientation.signs 6 0xa073a753a052534253a132a1))).map Grid.toRows)
private def box36647_13_gram442_run48 : Option (Grid 11) := box36647_13_gram442_run48Rows.map Grid.ofRows
private theorem box36647_13_gram442_run48_eq : (box36647_13_gram442_run40.bind (run row36647Orientation.signs 6 0xa073a753a052534253a132a1)) = box36647_13_gram442_run48 := by decide +kernel

private theorem box36647_13_gram442_run : box36647_13_gram441_left.bind (run row36647Orientation.signs 54 0xa073a753a052534253a132a1a381506160414320312043107095a2654265a1656194956481645462645261526542703232a1a381a36140613160a750421090864065a06250626052506190416041406598646052504286a16381506150213120a26542652165916481646152) = box36647_13_gram442_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0xa073a753a052534253a132a1a381506160414320312043107095a2654265a1656194956481645462645261526542703232a1a381a36140613160a750421090864065a06250626052506190416041406598646052504286a16381506150213120a26542652165916481646152 box36647_13_gram442_run0_eq (run_from_eq row36647Orientation.signs 8 38 0xa073a753a052534253a132a1a381506160414320312043107095a2654265a1656194956481645462645261526542703232a1a381a36140613160a750421090864065a06250626052506190416041406598646052504286a163815061 box36647_13_gram442_run8_eq (run_from_eq row36647Orientation.signs 8 30 0xa073a753a052534253a132a1a381506160414320312043107095a2654265a1656194956481645462645261526542703232a1a381a36140613160a750421090864065a0625062605250619041 box36647_13_gram442_run16_eq (run_from_eq row36647Orientation.signs 8 22 0xa073a753a052534253a132a1a381506160414320312043107095a2654265a1656194956481645462645261526542703232a1a381a36140613160a750 box36647_13_gram442_run24_eq (run_from_eq row36647Orientation.signs 8 14 0xa073a753a052534253a132a1a381506160414320312043107095a2654265a165619495648164546264526152 box36647_13_gram442_run32_eq (run_from_eq row36647Orientation.signs 8 6 0xa073a753a052534253a132a1a381506160414320312043107095a265 box36647_13_gram442_run40_eq (box36647_13_gram442_run48_eq))))))

def box36647_13_gram442 : Tree 11 := .close 54 0xa073a753a052534253a132a1a381506160414320312043107095a2654265a1656194956481645462645261526542703232a1a381a36140613160a750421090864065a06250626052506190416041406598646052504286a16381506150213120a26542652165916481646152
private theorem box36647_13_gram442_checked : box36647_13_gram442.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram441_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram442_run (by decide +kernel)

private def box36647_13_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram441_right.bind (run row36647Orientation.signs 8 0x65424210406550626052506160414065506260525061))).map Grid.toRows)
private def box36647_13_gram443_run0 : Option (Grid 11) := box36647_13_gram443_run0Rows.map Grid.ofRows
private theorem box36647_13_gram443_run0_eq : (box36647_13_gram441_right.bind (run row36647Orientation.signs 8 0x65424210406550626052506160414065506260525061)) = box36647_13_gram443_run0 := by decide +kernel

private def box36647_13_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram443_run0.bind (run row36647Orientation.signs 3 0x654242104065))).map Grid.toRows)
private def box36647_13_gram443_run8 : Option (Grid 11) := box36647_13_gram443_run8Rows.map Grid.ofRows
private theorem box36647_13_gram443_run8_eq : (box36647_13_gram443_run0.bind (run row36647Orientation.signs 3 0x654242104065)) = box36647_13_gram443_run8 := by decide +kernel

private theorem box36647_13_gram443_run : box36647_13_gram441_right.bind (run row36647Orientation.signs 11 0x65424210406550626052506160414065506260525061) = box36647_13_gram443_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x65424210406550626052506160414065506260525061 box36647_13_gram443_run0_eq (box36647_13_gram443_run8_eq)

def box36647_13_gram443 : Tree 11 := .close 11 0x65424210406550626052506160414065506260525061
private theorem box36647_13_gram443_checked : box36647_13_gram443.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram441_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram443_run (by decide +kernel)

def box36647_13_gram441 : Tree 11 := .split 17 0x638486a18164615286a1816421a686a4819461949164615243a821a6a46561949864 5 6 (125969007956762) box36647_13_gram442 box36647_13_gram443
private theorem box36647_13_gram441_checked : box36647_13_gram441.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram429_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram441_run box36647_13_gram441_left_eq box36647_13_gram441_right_eq box36647_13_gram442_checked box36647_13_gram443_checked

def box36647_13_gram429 : Tree 11 := .split 5 0x61522154426591544251 4 6 (-125969007956764) box36647_13_gram430 box36647_13_gram441
private theorem box36647_13_gram429_checked : box36647_13_gram429.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram428_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram429_run box36647_13_gram429_left_eq box36647_13_gram429_right_eq box36647_13_gram430_checked box36647_13_gram441_checked

private theorem box36647_13_gram444_run : box36647_13_gram428_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram428_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram428_right

private def box36647_13_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram428_right 0 0 4 6 (-125969007956764) false).map Grid.toRows)
private def box36647_13_gram444_left : Option (Grid 11) := box36647_13_gram444_leftRows.map Grid.ofRows
private theorem box36647_13_gram444_left_eq : splitChild? row36647Orientation.signs box36647_13_gram428_right 0 0 4 6 (-125969007956764) false = box36647_13_gram444_left := by decide +kernel

private def box36647_13_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram428_right 0 0 4 6 (-125969007956764) true).map Grid.toRows)
private def box36647_13_gram444_right : Option (Grid 11) := box36647_13_gram444_rightRows.map Grid.ofRows
private theorem box36647_13_gram444_right_eq : splitChild? row36647Orientation.signs box36647_13_gram428_right 0 0 4 6 (-125969007956764) true = box36647_13_gram444_right := by decide +kernel

private def box36647_13_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram444_left.bind (run row36647Orientation.signs 8 0x6542425121a661949154956464526152425121a6215442656194915442a69564))).map Grid.toRows)
private def box36647_13_gram445_run0 : Option (Grid 11) := box36647_13_gram445_run0Rows.map Grid.ofRows
private theorem box36647_13_gram445_run0_eq : (box36647_13_gram444_left.bind (run row36647Orientation.signs 8 0x6542425121a661949154956464526152425121a6215442656194915442a69564)) = box36647_13_gram445_run0 := by decide +kernel

private def box36647_13_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram445_run0.bind (run row36647Orientation.signs 8 0x6542425121a661949154956464526152))).map Grid.toRows)
private def box36647_13_gram445_run8 : Option (Grid 11) := box36647_13_gram445_run8Rows.map Grid.ofRows
private theorem box36647_13_gram445_run8_eq : (box36647_13_gram445_run0.bind (run row36647Orientation.signs 8 0x6542425121a661949154956464526152)) = box36647_13_gram445_run8 := by decide +kernel

private theorem box36647_13_gram445_run : box36647_13_gram444_left.bind (run row36647Orientation.signs 16 0x6542425121a661949154956464526152425121a6215442656194915442a69564) = box36647_13_gram445_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x6542425121a661949154956464526152425121a6215442656194915442a69564 box36647_13_gram445_run0_eq (box36647_13_gram445_run8_eq)

def box36647_13_gram445 : Tree 11 := .close 16 0x6542425121a661949154956464526152425121a6215442656194915442a69564
private theorem box36647_13_gram445_checked : box36647_13_gram445.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram444_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram445_run (by decide +kernel)

private def box36647_13_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram444_right.bind (run row36647Orientation.signs 7 0x6542425121a66194915442a69564))).map Grid.toRows)
private def box36647_13_gram446_run0 : Option (Grid 11) := box36647_13_gram446_run0Rows.map Grid.ofRows
private theorem box36647_13_gram446_run0_eq : (box36647_13_gram444_right.bind (run row36647Orientation.signs 7 0x6542425121a66194915442a69564)) = box36647_13_gram446_run0 := by decide +kernel

private theorem box36647_13_gram446_run : box36647_13_gram444_right.bind (run row36647Orientation.signs 7 0x6542425121a66194915442a69564) = box36647_13_gram446_run0 :=
  box36647_13_gram446_run0_eq

def box36647_13_gram446 : Tree 11 := .close 7 0x6542425121a66194915442a69564
private theorem box36647_13_gram446_checked : box36647_13_gram446.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram444_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram446_run (by decide +kernel)

def box36647_13_gram444 : Tree 11 := .split 0 0x0 4 6 (-125969007956764) box36647_13_gram445 box36647_13_gram446
private theorem box36647_13_gram444_checked : box36647_13_gram444.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram428_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram444_run box36647_13_gram444_left_eq box36647_13_gram444_right_eq box36647_13_gram445_checked box36647_13_gram446_checked

def box36647_13_gram428 : Tree 11 := .split 1 0x42a6 4 5 (26946558760064) box36647_13_gram429 box36647_13_gram444
theorem box36647_13_gram428_checked : box36647_13_gram428.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram290_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram428_run box36647_13_gram428_left_eq box36647_13_gram428_right_eq box36647_13_gram429_checked box36647_13_gram444_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

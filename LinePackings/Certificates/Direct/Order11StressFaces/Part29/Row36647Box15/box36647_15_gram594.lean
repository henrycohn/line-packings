module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_15_gram594_run : box36647_15_gram570_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram570_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram570_right

private def box36647_15_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram570_right 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram594_left : Option (Grid 11) := box36647_15_gram594_leftRows.map Grid.ofRows
private theorem box36647_15_gram594_left_eq : splitChild? row36647Orientation.signs box36647_15_gram570_right 0 0 4 6 (-188816934543098) false = box36647_15_gram594_left := by decide +kernel

private def box36647_15_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram570_right 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram594_right : Option (Grid 11) := box36647_15_gram594_rightRows.map Grid.ofRows
private theorem box36647_15_gram594_right_eq : splitChild? row36647Orientation.signs box36647_15_gram570_right 0 0 4 6 (-188816934543098) true = box36647_15_gram594_right := by decide +kernel

private def box36647_15_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram594_left.bind (run row36647Orientation.signs 5 0x619498649154a4969564))).map Grid.toRows)
private def box36647_15_gram595_run0 : Option (Grid 11) := box36647_15_gram595_run0Rows.map Grid.ofRows
private theorem box36647_15_gram595_run0_eq : (box36647_15_gram594_left.bind (run row36647Orientation.signs 5 0x619498649154a4969564)) = box36647_15_gram595_run0 := by decide +kernel

private theorem box36647_15_gram595_run : box36647_15_gram594_left.bind (run row36647Orientation.signs 5 0x619498649154a4969564) = box36647_15_gram595_run0 :=
  box36647_15_gram595_run0_eq

private def box36647_15_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram595_run0 0 0 5 6 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram595_left : Option (Grid 11) := box36647_15_gram595_leftRows.map Grid.ofRows
private theorem box36647_15_gram595_left_eq : splitChild? row36647Orientation.signs box36647_15_gram595_run0 0 0 5 6 (139702372770378) false = box36647_15_gram595_left := by decide +kernel

private def box36647_15_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram595_run0 0 0 5 6 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram595_right : Option (Grid 11) := box36647_15_gram595_rightRows.map Grid.ofRows
private theorem box36647_15_gram595_right_eq : splitChild? row36647Orientation.signs box36647_15_gram595_run0 0 0 5 6 (139702372770378) true = box36647_15_gram595_right := by decide +kernel

private def box36647_15_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram595_left.bind (run row36647Orientation.signs 8 0x61522154a05250612165615242a621a6a4657465a265))).map Grid.toRows)
private def box36647_15_gram596_run0 : Option (Grid 11) := box36647_15_gram596_run0Rows.map Grid.ofRows
private theorem box36647_15_gram596_run0_eq : (box36647_15_gram595_left.bind (run row36647Orientation.signs 8 0x61522154a05250612165615242a621a6a4657465a265)) = box36647_15_gram596_run0 := by decide +kernel

private def box36647_15_gram596_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram596_run0.bind (run row36647Orientation.signs 3 0x61522154a052))).map Grid.toRows)
private def box36647_15_gram596_run8 : Option (Grid 11) := box36647_15_gram596_run8Rows.map Grid.ofRows
private theorem box36647_15_gram596_run8_eq : (box36647_15_gram596_run0.bind (run row36647Orientation.signs 3 0x61522154a052)) = box36647_15_gram596_run8 := by decide +kernel

private theorem box36647_15_gram596_run : box36647_15_gram595_left.bind (run row36647Orientation.signs 11 0x61522154a05250612165615242a621a6a4657465a265) = box36647_15_gram596_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x61522154a05250612165615242a621a6a4657465a265 box36647_15_gram596_run0_eq (box36647_15_gram596_run8_eq)

private def box36647_15_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram596_run8 0 0 4 5 (47612569446528) false).map Grid.toRows)
private def box36647_15_gram596_left : Option (Grid 11) := box36647_15_gram596_leftRows.map Grid.ofRows
private theorem box36647_15_gram596_left_eq : splitChild? row36647Orientation.signs box36647_15_gram596_run8 0 0 4 5 (47612569446528) false = box36647_15_gram596_left := by decide +kernel

private def box36647_15_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram596_run8 0 0 4 5 (47612569446528) true).map Grid.toRows)
private def box36647_15_gram596_right : Option (Grid 11) := box36647_15_gram596_rightRows.map Grid.ofRows
private theorem box36647_15_gram596_right_eq : splitChild? row36647Orientation.signs box36647_15_gram596_run8 0 0 4 5 (47612569446528) true = box36647_15_gram596_right := by decide +kernel

private def box36647_15_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram596_left.bind (run row36647Orientation.signs 8 0x9854815485a998546052a961312085a981a985a69154a961a165956491546154))).map Grid.toRows)
private def box36647_15_gram597_run0 : Option (Grid 11) := box36647_15_gram597_run0Rows.map Grid.ofRows
private theorem box36647_15_gram597_run0_eq : (box36647_15_gram596_left.bind (run row36647Orientation.signs 8 0x9854815485a998546052a961312085a981a985a69154a961a165956491546154)) = box36647_15_gram597_run0 := by decide +kernel

private def box36647_15_gram597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram597_run0.bind (run row36647Orientation.signs 8 0x9854815485a998546052a961312085a9))).map Grid.toRows)
private def box36647_15_gram597_run8 : Option (Grid 11) := box36647_15_gram597_run8Rows.map Grid.ofRows
private theorem box36647_15_gram597_run8_eq : (box36647_15_gram597_run0.bind (run row36647Orientation.signs 8 0x9854815485a998546052a961312085a9)) = box36647_15_gram597_run8 := by decide +kernel

private theorem box36647_15_gram597_run : box36647_15_gram596_left.bind (run row36647Orientation.signs 16 0x9854815485a998546052a961312085a981a985a69154a961a165956491546154) = box36647_15_gram597_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x9854815485a998546052a961312085a981a985a69154a961a165956491546154 box36647_15_gram597_run0_eq (box36647_15_gram597_run8_eq)

private def box36647_15_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram597_run8 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram597_left : Option (Grid 11) := box36647_15_gram597_leftRows.map Grid.ofRows
private theorem box36647_15_gram597_left_eq : splitChild? row36647Orientation.signs box36647_15_gram597_run8 0 0 4 6 (-194956254764688) false = box36647_15_gram597_left := by decide +kernel

private def box36647_15_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram597_run8 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram597_right : Option (Grid 11) := box36647_15_gram597_rightRows.map Grid.ofRows
private theorem box36647_15_gram597_right_eq : splitChild? row36647Orientation.signs box36647_15_gram597_run8 0 0 4 6 (-194956254764688) true = box36647_15_gram597_right := by decide +kernel

private def box36647_15_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram597_left.bind (run row36647Orientation.signs 8 0x432040a840853254a0615061804143a8539781546052a3424051504185a993a843a89854a3424081a96180415021327085a943a8985491548154215470626052a961a361405185a942a6a465a1659564635461545061))).map Grid.toRows)
private def box36647_15_gram598_run0 : Option (Grid 11) := box36647_15_gram598_run0Rows.map Grid.ofRows
private theorem box36647_15_gram598_run0_eq : (box36647_15_gram597_left.bind (run row36647Orientation.signs 8 0x432040a840853254a0615061804143a8539781546052a3424051504185a993a843a89854a3424081a96180415021327085a943a8985491548154215470626052a961a361405185a942a6a465a1659564635461545061)) = box36647_15_gram598_run0 := by decide +kernel

private def box36647_15_gram598_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram598_run0.bind (run row36647Orientation.signs 8 0x432040a840853254a0615061804143a8539781546052a3424051504185a993a843a89854a3424081a96180415021327085a943a8985491548154215470626052a961a3614051))).map Grid.toRows)
private def box36647_15_gram598_run8 : Option (Grid 11) := box36647_15_gram598_run8Rows.map Grid.ofRows
private theorem box36647_15_gram598_run8_eq : (box36647_15_gram598_run0.bind (run row36647Orientation.signs 8 0x432040a840853254a0615061804143a8539781546052a3424051504185a993a843a89854a3424081a96180415021327085a943a8985491548154215470626052a961a3614051)) = box36647_15_gram598_run8 := by decide +kernel

private def box36647_15_gram598_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram598_run8.bind (run row36647Orientation.signs 8 0x432040a840853254a0615061804143a8539781546052a3424051504185a993a843a89854a3424081a96180415021327085a943a89854))).map Grid.toRows)
private def box36647_15_gram598_run16 : Option (Grid 11) := box36647_15_gram598_run16Rows.map Grid.ofRows
private theorem box36647_15_gram598_run16_eq : (box36647_15_gram598_run8.bind (run row36647Orientation.signs 8 0x432040a840853254a0615061804143a8539781546052a3424051504185a993a843a89854a3424081a96180415021327085a943a89854)) = box36647_15_gram598_run16 := by decide +kernel

private def box36647_15_gram598_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram598_run16.bind (run row36647Orientation.signs 8 0x432040a840853254a0615061804143a8539781546052a3424051504185a993a843a89854a342))).map Grid.toRows)
private def box36647_15_gram598_run24 : Option (Grid 11) := box36647_15_gram598_run24Rows.map Grid.ofRows
private theorem box36647_15_gram598_run24_eq : (box36647_15_gram598_run16.bind (run row36647Orientation.signs 8 0x432040a840853254a0615061804143a8539781546052a3424051504185a993a843a89854a342)) = box36647_15_gram598_run24 := by decide +kernel

private def box36647_15_gram598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram598_run24.bind (run row36647Orientation.signs 8 0x432040a840853254a0615061804143a8539781546052))).map Grid.toRows)
private def box36647_15_gram598_run32 : Option (Grid 11) := box36647_15_gram598_run32Rows.map Grid.ofRows
private theorem box36647_15_gram598_run32_eq : (box36647_15_gram598_run24.bind (run row36647Orientation.signs 8 0x432040a840853254a0615061804143a8539781546052)) = box36647_15_gram598_run32 := by decide +kernel

private def box36647_15_gram598_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram598_run32.bind (run row36647Orientation.signs 3 0x432040a84085))).map Grid.toRows)
private def box36647_15_gram598_run40 : Option (Grid 11) := box36647_15_gram598_run40Rows.map Grid.ofRows
private theorem box36647_15_gram598_run40_eq : (box36647_15_gram598_run32.bind (run row36647Orientation.signs 3 0x432040a84085)) = box36647_15_gram598_run40 := by decide +kernel

private theorem box36647_15_gram598_run : box36647_15_gram597_left.bind (run row36647Orientation.signs 43 0x432040a840853254a0615061804143a8539781546052a3424051504185a993a843a89854a3424081a96180415021327085a943a8985491548154215470626052a961a361405185a942a6a465a1659564635461545061) = box36647_15_gram598_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x432040a840853254a0615061804143a8539781546052a3424051504185a993a843a89854a3424081a96180415021327085a943a8985491548154215470626052a961a361405185a942a6a465a1659564635461545061 box36647_15_gram598_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x432040a840853254a0615061804143a8539781546052a3424051504185a993a843a89854a3424081a96180415021327085a943a8985491548154215470626052a961a3614051 box36647_15_gram598_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x432040a840853254a0615061804143a8539781546052a3424051504185a993a843a89854a3424081a96180415021327085a943a89854 box36647_15_gram598_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x432040a840853254a0615061804143a8539781546052a3424051504185a993a843a89854a342 box36647_15_gram598_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x432040a840853254a0615061804143a8539781546052 box36647_15_gram598_run32_eq (box36647_15_gram598_run40_eq)))))

def box36647_15_gram598 : Tree 11 := .close 43 0x432040a840853254a0615061804143a8539781546052a3424051504185a993a843a89854a3424081a96180415021327085a943a8985491548154215470626052a961a361405185a942a6a465a1659564635461545061
private theorem box36647_15_gram598_checked : box36647_15_gram598.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram597_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram598_run (by decide +kernel)

private def box36647_15_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram597_right.bind (run row36647Orientation.signs 8 0x87328270327087308720821082a99854815470838742a9617061804185a982a99276985487547654925472549154815471546052a961506140515021821085a942a67495a465a165216595646154))).map Grid.toRows)
private def box36647_15_gram599_run0 : Option (Grid 11) := box36647_15_gram599_run0Rows.map Grid.ofRows
private theorem box36647_15_gram599_run0_eq : (box36647_15_gram597_right.bind (run row36647Orientation.signs 8 0x87328270327087308720821082a99854815470838742a9617061804185a982a99276985487547654925472549154815471546052a961506140515021821085a942a67495a465a165216595646154)) = box36647_15_gram599_run0 := by decide +kernel

private def box36647_15_gram599_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram599_run0.bind (run row36647Orientation.signs 8 0x87328270327087308720821082a99854815470838742a9617061804185a982a99276985487547654925472549154815471546052a9615061405150218210))).map Grid.toRows)
private def box36647_15_gram599_run8 : Option (Grid 11) := box36647_15_gram599_run8Rows.map Grid.ofRows
private theorem box36647_15_gram599_run8_eq : (box36647_15_gram599_run0.bind (run row36647Orientation.signs 8 0x87328270327087308720821082a99854815470838742a9617061804185a982a99276985487547654925472549154815471546052a9615061405150218210)) = box36647_15_gram599_run8 := by decide +kernel

private def box36647_15_gram599_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram599_run8.bind (run row36647Orientation.signs 8 0x87328270327087308720821082a99854815470838742a9617061804185a982a99276985487547654925472549154))).map Grid.toRows)
private def box36647_15_gram599_run16 : Option (Grid 11) := box36647_15_gram599_run16Rows.map Grid.ofRows
private theorem box36647_15_gram599_run16_eq : (box36647_15_gram599_run8.bind (run row36647Orientation.signs 8 0x87328270327087308720821082a99854815470838742a9617061804185a982a99276985487547654925472549154)) = box36647_15_gram599_run16 := by decide +kernel

private def box36647_15_gram599_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram599_run16.bind (run row36647Orientation.signs 8 0x87328270327087308720821082a99854815470838742a9617061804185a9))).map Grid.toRows)
private def box36647_15_gram599_run24 : Option (Grid 11) := box36647_15_gram599_run24Rows.map Grid.ofRows
private theorem box36647_15_gram599_run24_eq : (box36647_15_gram599_run16.bind (run row36647Orientation.signs 8 0x87328270327087308720821082a99854815470838742a9617061804185a9)) = box36647_15_gram599_run24 := by decide +kernel

private def box36647_15_gram599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram599_run24.bind (run row36647Orientation.signs 7 0x87328270327087308720821082a9))).map Grid.toRows)
private def box36647_15_gram599_run32 : Option (Grid 11) := box36647_15_gram599_run32Rows.map Grid.ofRows
private theorem box36647_15_gram599_run32_eq : (box36647_15_gram599_run24.bind (run row36647Orientation.signs 7 0x87328270327087308720821082a9)) = box36647_15_gram599_run32 := by decide +kernel

private theorem box36647_15_gram599_run : box36647_15_gram597_right.bind (run row36647Orientation.signs 39 0x87328270327087308720821082a99854815470838742a9617061804185a982a99276985487547654925472549154815471546052a961506140515021821085a942a67495a465a165216595646154) = box36647_15_gram599_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x87328270327087308720821082a99854815470838742a9617061804185a982a99276985487547654925472549154815471546052a961506140515021821085a942a67495a465a165216595646154 box36647_15_gram599_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x87328270327087308720821082a99854815470838742a9617061804185a982a99276985487547654925472549154815471546052a9615061405150218210 box36647_15_gram599_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x87328270327087308720821082a99854815470838742a9617061804185a982a99276985487547654925472549154 box36647_15_gram599_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x87328270327087308720821082a99854815470838742a9617061804185a9 box36647_15_gram599_run24_eq (box36647_15_gram599_run32_eq))))

def box36647_15_gram599 : Tree 11 := .close 39 0x87328270327087308720821082a99854815470838742a9617061804185a982a99276985487547654925472549154815471546052a961506140515021821085a942a67495a465a165216595646154
private theorem box36647_15_gram599_checked : box36647_15_gram599.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram597_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram599_run (by decide +kernel)

def box36647_15_gram597 : Tree 11 := .split 16 0x9854815485a998546052a961312085a981a985a69154a961a165956491546154 4 6 (-194956254764688) box36647_15_gram598 box36647_15_gram599
private theorem box36647_15_gram597_checked : box36647_15_gram597.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram596_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram597_run box36647_15_gram597_left_eq box36647_15_gram597_right_eq box36647_15_gram598_checked box36647_15_gram599_checked

private def box36647_15_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram596_right.bind (run row36647Orientation.signs 8 0x9854a961a361312085a981a985a6915470626052a961a16595646354915461544251))).map Grid.toRows)
private def box36647_15_gram600_run0 : Option (Grid 11) := box36647_15_gram600_run0Rows.map Grid.ofRows
private theorem box36647_15_gram600_run0_eq : (box36647_15_gram596_right.bind (run row36647Orientation.signs 8 0x9854a961a361312085a981a985a6915470626052a961a16595646354915461544251)) = box36647_15_gram600_run0 := by decide +kernel

private def box36647_15_gram600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram600_run0.bind (run row36647Orientation.signs 8 0x9854a961a361312085a981a985a691547062))).map Grid.toRows)
private def box36647_15_gram600_run8 : Option (Grid 11) := box36647_15_gram600_run8Rows.map Grid.ofRows
private theorem box36647_15_gram600_run8_eq : (box36647_15_gram600_run0.bind (run row36647Orientation.signs 8 0x9854a961a361312085a981a985a691547062)) = box36647_15_gram600_run8 := by decide +kernel

private def box36647_15_gram600_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram600_run8.bind (run row36647Orientation.signs 1 0x9854))).map Grid.toRows)
private def box36647_15_gram600_run16 : Option (Grid 11) := box36647_15_gram600_run16Rows.map Grid.ofRows
private theorem box36647_15_gram600_run16_eq : (box36647_15_gram600_run8.bind (run row36647Orientation.signs 1 0x9854)) = box36647_15_gram600_run16 := by decide +kernel

private theorem box36647_15_gram600_run : box36647_15_gram596_right.bind (run row36647Orientation.signs 17 0x9854a961a361312085a981a985a6915470626052a961a16595646354915461544251) = box36647_15_gram600_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x9854a961a361312085a981a985a6915470626052a961a16595646354915461544251 box36647_15_gram600_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x9854a961a361312085a981a985a691547062 box36647_15_gram600_run8_eq (box36647_15_gram600_run16_eq))

private def box36647_15_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram600_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram600_left : Option (Grid 11) := box36647_15_gram600_leftRows.map Grid.ofRows
private theorem box36647_15_gram600_left_eq : splitChild? row36647Orientation.signs box36647_15_gram600_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram600_left := by decide +kernel

private def box36647_15_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram600_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram600_right : Option (Grid 11) := box36647_15_gram600_rightRows.map Grid.ofRows
private theorem box36647_15_gram600_right_eq : splitChild? row36647Orientation.signs box36647_15_gram600_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram600_right := by decide +kernel

private def box36647_15_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram600_left.bind (run row36647Orientation.signs 8 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a3425042408140513160821085a993a863a843a8539742969276985486547654925481546052a34250424081a9615061804185a993a843a874964296927698547654925491548154a342a961405185a943a842a67495a465a1659564615450613270))).map Grid.toRows)
private def box36647_15_gram601_run0 : Option (Grid 11) := box36647_15_gram601_run0Rows.map Grid.ofRows
private theorem box36647_15_gram601_run0_eq : (box36647_15_gram600_left.bind (run row36647Orientation.signs 8 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a3425042408140513160821085a993a863a843a8539742969276985486547654925481546052a34250424081a9615061804185a993a843a874964296927698547654925491548154a342a961405185a943a842a67495a465a1659564615450613270)) = box36647_15_gram601_run0 := by decide +kernel

private def box36647_15_gram601_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram601_run0.bind (run row36647Orientation.signs 8 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a3425042408140513160821085a993a863a843a8539742969276985486547654925481546052a34250424081a9615061804185a993a843a874964296927698547654925491548154a342a961405185a943a8))).map Grid.toRows)
private def box36647_15_gram601_run8 : Option (Grid 11) := box36647_15_gram601_run8Rows.map Grid.ofRows
private theorem box36647_15_gram601_run8_eq : (box36647_15_gram601_run0.bind (run row36647Orientation.signs 8 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a3425042408140513160821085a993a863a843a8539742969276985486547654925481546052a34250424081a9615061804185a993a843a874964296927698547654925491548154a342a961405185a943a8)) = box36647_15_gram601_run8 := by decide +kernel

private def box36647_15_gram601_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram601_run8.bind (run row36647Orientation.signs 8 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a3425042408140513160821085a993a863a843a8539742969276985486547654925481546052a34250424081a9615061804185a993a843a874964296927698547654))).map Grid.toRows)
private def box36647_15_gram601_run16 : Option (Grid 11) := box36647_15_gram601_run16Rows.map Grid.ofRows
private theorem box36647_15_gram601_run16_eq : (box36647_15_gram601_run8.bind (run row36647Orientation.signs 8 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a3425042408140513160821085a993a863a843a8539742969276985486547654925481546052a34250424081a9615061804185a993a843a874964296927698547654)) = box36647_15_gram601_run16 := by decide +kernel

private def box36647_15_gram601_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram601_run16.bind (run row36647Orientation.signs 8 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a3425042408140513160821085a993a863a843a8539742969276985486547654925481546052a34250424081a96150618041))).map Grid.toRows)
private def box36647_15_gram601_run24 : Option (Grid 11) := box36647_15_gram601_run24Rows.map Grid.ofRows
private theorem box36647_15_gram601_run24_eq : (box36647_15_gram601_run16.bind (run row36647Orientation.signs 8 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a3425042408140513160821085a993a863a843a8539742969276985486547654925481546052a34250424081a96150618041)) = box36647_15_gram601_run24 := by decide +kernel

private def box36647_15_gram601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram601_run24.bind (run row36647Orientation.signs 8 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a3425042408140513160821085a993a863a843a85397429692769854865476549254))).map Grid.toRows)
private def box36647_15_gram601_run32 : Option (Grid 11) := box36647_15_gram601_run32Rows.map Grid.ofRows
private theorem box36647_15_gram601_run32_eq : (box36647_15_gram601_run24.bind (run row36647Orientation.signs 8 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a3425042408140513160821085a993a863a843a85397429692769854865476549254)) = box36647_15_gram601_run32 := by decide +kernel

private def box36647_15_gram601_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram601_run32.bind (run row36647Orientation.signs 8 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a3425042408140513160821085a993a863a8))).map Grid.toRows)
private def box36647_15_gram601_run40 : Option (Grid 11) := box36647_15_gram601_run40Rows.map Grid.ofRows
private theorem box36647_15_gram601_run40_eq : (box36647_15_gram601_run32.bind (run row36647Orientation.signs 8 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a3425042408140513160821085a993a863a8)) = box36647_15_gram601_run40 := by decide +kernel

private def box36647_15_gram601_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram601_run40.bind (run row36647Orientation.signs 8 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a342))).map Grid.toRows)
private def box36647_15_gram601_run48 : Option (Grid 11) := box36647_15_gram601_run48Rows.map Grid.ofRows
private theorem box36647_15_gram601_run48_eq : (box36647_15_gram601_run40.bind (run row36647Orientation.signs 8 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a342)) = box36647_15_gram601_run48 := by decide +kernel

private def box36647_15_gram601_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram601_run48.bind (run row36647Orientation.signs 8 0x4053504350828052854253425042504132808230321085a982a943a85397))).map Grid.toRows)
private def box36647_15_gram601_run56 : Option (Grid 11) := box36647_15_gram601_run56Rows.map Grid.ofRows
private theorem box36647_15_gram601_run56_eq : (box36647_15_gram601_run48.bind (run row36647Orientation.signs 8 0x4053504350828052854253425042504132808230321085a982a943a85397)) = box36647_15_gram601_run56 := by decide +kernel

private def box36647_15_gram601_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram601_run56.bind (run row36647Orientation.signs 7 0x4053504350828052854253425042))).map Grid.toRows)
private def box36647_15_gram601_run64 : Option (Grid 11) := box36647_15_gram601_run64Rows.map Grid.ofRows
private theorem box36647_15_gram601_run64_eq : (box36647_15_gram601_run56.bind (run row36647Orientation.signs 7 0x4053504350828052854253425042)) = box36647_15_gram601_run64 := by decide +kernel

private theorem box36647_15_gram601_run : box36647_15_gram600_left.bind (run row36647Orientation.signs 71 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a3425042408140513160821085a993a863a843a8539742969276985486547654925481546052a34250424081a9615061804185a993a843a874964296927698547654925491548154a342a961405185a943a842a67495a465a1659564615450613270) = box36647_15_gram601_run64 :=
  run_from_eq row36647Orientation.signs 8 63 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a3425042408140513160821085a993a863a843a8539742969276985486547654925481546052a34250424081a9615061804185a993a843a874964296927698547654925491548154a342a961405185a943a842a67495a465a1659564615450613270 box36647_15_gram601_run0_eq (run_from_eq row36647Orientation.signs 8 55 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a3425042408140513160821085a993a863a843a8539742969276985486547654925481546052a34250424081a9615061804185a993a843a874964296927698547654925491548154a342a961405185a943a8 box36647_15_gram601_run8_eq (run_from_eq row36647Orientation.signs 8 47 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a3425042408140513160821085a993a863a843a8539742969276985486547654925481546052a34250424081a9615061804185a993a843a874964296927698547654 box36647_15_gram601_run16_eq (run_from_eq row36647Orientation.signs 8 39 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a3425042408140513160821085a993a863a843a8539742969276985486547654925481546052a34250424081a96150618041 box36647_15_gram601_run24_eq (run_from_eq row36647Orientation.signs 8 31 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a3425042408140513160821085a993a863a843a85397429692769854865476549254 box36647_15_gram601_run32_eq (run_from_eq row36647Orientation.signs 8 23 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a3425042408140513160821085a993a863a8 box36647_15_gram601_run40_eq (run_from_eq row36647Orientation.signs 8 15 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a342 box36647_15_gram601_run48_eq (run_from_eq row36647Orientation.signs 8 7 0x4053504350828052854253425042504132808230321085a982a943a85397 box36647_15_gram601_run56_eq (box36647_15_gram601_run64_eq))))))))

def box36647_15_gram601 : Tree 11 := .close 71 0x4053504350828052854253425042504132808230321085a982a943a853974085318498543254815421548054a3425042408140513160821085a993a863a843a8539742969276985486547654925481546052a34250424081a9615061804185a993a843a874964296927698547654925491548154a342a961405185a943a842a67495a465a1659564615450613270
private theorem box36647_15_gram601_checked : box36647_15_gram601.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram600_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram601_run (by decide +kernel)

private def box36647_15_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram600_right.bind (run row36647Orientation.signs 8 0x504343724052534250425041324043a840a8539740858054a34250424081a06140518041502185a993a843a89854725481546052a342a9615061405185a943a842a67495a465a16521659564615450613270))).map Grid.toRows)
private def box36647_15_gram602_run0 : Option (Grid 11) := box36647_15_gram602_run0Rows.map Grid.ofRows
private theorem box36647_15_gram602_run0_eq : (box36647_15_gram600_right.bind (run row36647Orientation.signs 8 0x504343724052534250425041324043a840a8539740858054a34250424081a06140518041502185a993a843a89854725481546052a342a9615061405185a943a842a67495a465a16521659564615450613270)) = box36647_15_gram602_run0 := by decide +kernel

private def box36647_15_gram602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram602_run0.bind (run row36647Orientation.signs 8 0x504343724052534250425041324043a840a8539740858054a34250424081a06140518041502185a993a843a89854725481546052a342a9615061405185a943a842a6))).map Grid.toRows)
private def box36647_15_gram602_run8 : Option (Grid 11) := box36647_15_gram602_run8Rows.map Grid.ofRows
private theorem box36647_15_gram602_run8_eq : (box36647_15_gram602_run0.bind (run row36647Orientation.signs 8 0x504343724052534250425041324043a840a8539740858054a34250424081a06140518041502185a993a843a89854725481546052a342a9615061405185a943a842a6)) = box36647_15_gram602_run8 := by decide +kernel

private def box36647_15_gram602_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram602_run8.bind (run row36647Orientation.signs 8 0x504343724052534250425041324043a840a8539740858054a34250424081a06140518041502185a993a843a8985472548154))).map Grid.toRows)
private def box36647_15_gram602_run16 : Option (Grid 11) := box36647_15_gram602_run16Rows.map Grid.ofRows
private theorem box36647_15_gram602_run16_eq : (box36647_15_gram602_run8.bind (run row36647Orientation.signs 8 0x504343724052534250425041324043a840a8539740858054a34250424081a06140518041502185a993a843a8985472548154)) = box36647_15_gram602_run16 := by decide +kernel

private def box36647_15_gram602_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram602_run16.bind (run row36647Orientation.signs 8 0x504343724052534250425041324043a840a8539740858054a34250424081a0614051))).map Grid.toRows)
private def box36647_15_gram602_run24 : Option (Grid 11) := box36647_15_gram602_run24Rows.map Grid.ofRows
private theorem box36647_15_gram602_run24_eq : (box36647_15_gram602_run16.bind (run row36647Orientation.signs 8 0x504343724052534250425041324043a840a8539740858054a34250424081a0614051)) = box36647_15_gram602_run24 := by decide +kernel

private def box36647_15_gram602_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram602_run24.bind (run row36647Orientation.signs 8 0x504343724052534250425041324043a840a8))).map Grid.toRows)
private def box36647_15_gram602_run32 : Option (Grid 11) := box36647_15_gram602_run32Rows.map Grid.ofRows
private theorem box36647_15_gram602_run32_eq : (box36647_15_gram602_run24.bind (run row36647Orientation.signs 8 0x504343724052534250425041324043a840a8)) = box36647_15_gram602_run32 := by decide +kernel

private def box36647_15_gram602_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram602_run32.bind (run row36647Orientation.signs 1 0x5043))).map Grid.toRows)
private def box36647_15_gram602_run40 : Option (Grid 11) := box36647_15_gram602_run40Rows.map Grid.ofRows
private theorem box36647_15_gram602_run40_eq : (box36647_15_gram602_run32.bind (run row36647Orientation.signs 1 0x5043)) = box36647_15_gram602_run40 := by decide +kernel

private theorem box36647_15_gram602_run : box36647_15_gram600_right.bind (run row36647Orientation.signs 41 0x504343724052534250425041324043a840a8539740858054a34250424081a06140518041502185a993a843a89854725481546052a342a9615061405185a943a842a67495a465a16521659564615450613270) = box36647_15_gram602_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x504343724052534250425041324043a840a8539740858054a34250424081a06140518041502185a993a843a89854725481546052a342a9615061405185a943a842a67495a465a16521659564615450613270 box36647_15_gram602_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x504343724052534250425041324043a840a8539740858054a34250424081a06140518041502185a993a843a89854725481546052a342a9615061405185a943a842a6 box36647_15_gram602_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x504343724052534250425041324043a840a8539740858054a34250424081a06140518041502185a993a843a8985472548154 box36647_15_gram602_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x504343724052534250425041324043a840a8539740858054a34250424081a0614051 box36647_15_gram602_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x504343724052534250425041324043a840a8 box36647_15_gram602_run32_eq (box36647_15_gram602_run40_eq)))))

def box36647_15_gram602 : Tree 11 := .close 41 0x504343724052534250425041324043a840a8539740858054a34250424081a06140518041502185a993a843a89854725481546052a342a9615061405185a943a842a67495a465a16521659564615450613270
private theorem box36647_15_gram602_checked : box36647_15_gram602.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram600_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram602_run (by decide +kernel)

def box36647_15_gram600 : Tree 11 := .split 17 0x9854a961a361312085a981a985a6915470626052a961a16595646354915461544251 4 6 (-194956254764688) box36647_15_gram601 box36647_15_gram602
private theorem box36647_15_gram600_checked : box36647_15_gram600.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram596_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram600_run box36647_15_gram600_left_eq box36647_15_gram600_right_eq box36647_15_gram601_checked box36647_15_gram602_checked

def box36647_15_gram596 : Tree 11 := .split 11 0x61522154a05250612165615242a621a6a4657465a265 4 5 (47612569446528) box36647_15_gram597 box36647_15_gram600
private theorem box36647_15_gram596_checked : box36647_15_gram596.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram595_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram596_run box36647_15_gram596_left_eq box36647_15_gram596_right_eq box36647_15_gram597_checked box36647_15_gram600_checked

private def box36647_15_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram595_right.bind (run row36647Orientation.signs 8 0x4296927681a97496765492542154429692769254a06261526052a9614251904121a97496426576946194a9649854915485a642a6a4657465a26595648654))).map Grid.toRows)
private def box36647_15_gram603_run0 : Option (Grid 11) := box36647_15_gram603_run0Rows.map Grid.ofRows
private theorem box36647_15_gram603_run0_eq : (box36647_15_gram595_right.bind (run row36647Orientation.signs 8 0x4296927681a97496765492542154429692769254a06261526052a9614251904121a97496426576946194a9649854915485a642a6a4657465a26595648654)) = box36647_15_gram603_run0 := by decide +kernel

private def box36647_15_gram603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram603_run0.bind (run row36647Orientation.signs 8 0x4296927681a97496765492542154429692769254a06261526052a9614251904121a97496426576946194a9649854))).map Grid.toRows)
private def box36647_15_gram603_run8 : Option (Grid 11) := box36647_15_gram603_run8Rows.map Grid.ofRows
private theorem box36647_15_gram603_run8_eq : (box36647_15_gram603_run0.bind (run row36647Orientation.signs 8 0x4296927681a97496765492542154429692769254a06261526052a9614251904121a97496426576946194a9649854)) = box36647_15_gram603_run8 := by decide +kernel

private def box36647_15_gram603_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram603_run8.bind (run row36647Orientation.signs 8 0x4296927681a97496765492542154429692769254a06261526052a9614251))).map Grid.toRows)
private def box36647_15_gram603_run16 : Option (Grid 11) := box36647_15_gram603_run16Rows.map Grid.ofRows
private theorem box36647_15_gram603_run16_eq : (box36647_15_gram603_run8.bind (run row36647Orientation.signs 8 0x4296927681a97496765492542154429692769254a06261526052a9614251)) = box36647_15_gram603_run16 := by decide +kernel

private def box36647_15_gram603_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram603_run16.bind (run row36647Orientation.signs 7 0x4296927681a97496765492542154))).map Grid.toRows)
private def box36647_15_gram603_run24 : Option (Grid 11) := box36647_15_gram603_run24Rows.map Grid.ofRows
private theorem box36647_15_gram603_run24_eq : (box36647_15_gram603_run16.bind (run row36647Orientation.signs 7 0x4296927681a97496765492542154)) = box36647_15_gram603_run24 := by decide +kernel

private theorem box36647_15_gram603_run : box36647_15_gram595_right.bind (run row36647Orientation.signs 31 0x4296927681a97496765492542154429692769254a06261526052a9614251904121a97496426576946194a9649854915485a642a6a4657465a26595648654) = box36647_15_gram603_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x4296927681a97496765492542154429692769254a06261526052a9614251904121a97496426576946194a9649854915485a642a6a4657465a26595648654 box36647_15_gram603_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x4296927681a97496765492542154429692769254a06261526052a9614251904121a97496426576946194a9649854 box36647_15_gram603_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x4296927681a97496765492542154429692769254a06261526052a9614251 box36647_15_gram603_run16_eq (box36647_15_gram603_run24_eq)))

private def box36647_15_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram603_run24 0 0 4 5 (47612569446528) false).map Grid.toRows)
private def box36647_15_gram603_left : Option (Grid 11) := box36647_15_gram603_leftRows.map Grid.ofRows
private theorem box36647_15_gram603_left_eq : splitChild? row36647Orientation.signs box36647_15_gram603_run24 0 0 4 5 (47612569446528) false = box36647_15_gram603_left := by decide +kernel

private def box36647_15_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram603_run24 0 0 4 5 (47612569446528) true).map Grid.toRows)
private def box36647_15_gram603_right : Option (Grid 11) := box36647_15_gram603_rightRows.map Grid.ofRows
private theorem box36647_15_gram603_right_eq : splitChild? row36647Orientation.signs box36647_15_gram603_run24 0 0 4 5 (47612569446528) true = box36647_15_gram603_right := by decide +kernel

private def box36647_15_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram603_left.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120821085a974965042408180419854765492548154215485a974964296985476549254a96185a974964296a1659854925461546152a9612154615242969276765492549154215485a9749642969276a46595649854765463549254a96142514051))).map Grid.toRows)
private def box36647_15_gram604_run0 : Option (Grid 11) := box36647_15_gram604_run0Rows.map Grid.ofRows
private theorem box36647_15_gram604_run0_eq : (box36647_15_gram603_left.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120821085a974965042408180419854765492548154215485a974964296985476549254a96185a974964296a1659854925461546152a9612154615242969276765492549154215485a9749642969276a46595649854765463549254a96142514051)) = box36647_15_gram604_run0 := by decide +kernel

private def box36647_15_gram604_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram604_run0.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120821085a974965042408180419854765492548154215485a974964296985476549254a96185a974964296a1659854925461546152a9612154615242969276765492549154215485a9749642969276a465))).map Grid.toRows)
private def box36647_15_gram604_run8 : Option (Grid 11) := box36647_15_gram604_run8Rows.map Grid.ofRows
private theorem box36647_15_gram604_run8_eq : (box36647_15_gram604_run0.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120821085a974965042408180419854765492548154215485a974964296985476549254a96185a974964296a1659854925461546152a9612154615242969276765492549154215485a9749642969276a465)) = box36647_15_gram604_run8 := by decide +kernel

private def box36647_15_gram604_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram604_run8.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120821085a974965042408180419854765492548154215485a974964296985476549254a96185a974964296a1659854925461546152a96121546152429692767654))).map Grid.toRows)
private def box36647_15_gram604_run16 : Option (Grid 11) := box36647_15_gram604_run16Rows.map Grid.ofRows
private theorem box36647_15_gram604_run16_eq : (box36647_15_gram604_run8.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120821085a974965042408180419854765492548154215485a974964296985476549254a96185a974964296a1659854925461546152a96121546152429692767654)) = box36647_15_gram604_run16 := by decide +kernel

private def box36647_15_gram604_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram604_run16.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120821085a974965042408180419854765492548154215485a974964296985476549254a96185a974964296a16598549254))).map Grid.toRows)
private def box36647_15_gram604_run24 : Option (Grid 11) := box36647_15_gram604_run24Rows.map Grid.ofRows
private theorem box36647_15_gram604_run24_eq : (box36647_15_gram604_run16.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120821085a974965042408180419854765492548154215485a974964296985476549254a96185a974964296a16598549254)) = box36647_15_gram604_run24 := by decide +kernel

private def box36647_15_gram604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram604_run24.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120821085a974965042408180419854765492548154215485a97496429698547654))).map Grid.toRows)
private def box36647_15_gram604_run32 : Option (Grid 11) := box36647_15_gram604_run32Rows.map Grid.ofRows
private theorem box36647_15_gram604_run32_eq : (box36647_15_gram604_run24.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120821085a974965042408180419854765492548154215485a97496429698547654)) = box36647_15_gram604_run32 := by decide +kernel

private def box36647_15_gram604_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram604_run32.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120821085a9749650424081804198547654))).map Grid.toRows)
private def box36647_15_gram604_run40 : Option (Grid 11) := box36647_15_gram604_run40Rows.map Grid.ofRows
private theorem box36647_15_gram604_run40_eq : (box36647_15_gram604_run32.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120821085a9749650424081804198547654)) = box36647_15_gram604_run40 := by decide +kernel

private def box36647_15_gram604_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram604_run40.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120))).map Grid.toRows)
private def box36647_15_gram604_run48 : Option (Grid 11) := box36647_15_gram604_run48Rows.map Grid.ofRows
private theorem box36647_15_gram604_run48_eq : (box36647_15_gram604_run40.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120)) = box36647_15_gram604_run48 := by decide +kernel

private def box36647_15_gram604_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram604_run48.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a36150618041))).map Grid.toRows)
private def box36647_15_gram604_run56 : Option (Grid 11) := box36647_15_gram604_run56Rows.map Grid.ofRows
private theorem box36647_15_gram604_run56_eq : (box36647_15_gram604_run48.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a36150618041)) = box36647_15_gram604_run56 := by decide +kernel

private def box36647_15_gram604_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram604_run56.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a84296))).map Grid.toRows)
private def box36647_15_gram604_run64 : Option (Grid 11) := box36647_15_gram604_run64Rows.map Grid.ofRows
private theorem box36647_15_gram604_run64_eq : (box36647_15_gram604_run56.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a84296)) = box36647_15_gram604_run64 := by decide +kernel

private def box36647_15_gram604_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram604_run64.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a0618054))).map Grid.toRows)
private def box36647_15_gram604_run72 : Option (Grid 11) := box36647_15_gram604_run72Rows.map Grid.ofRows
private theorem box36647_15_gram604_run72_eq : (box36647_15_gram604_run64.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a0618054)) = box36647_15_gram604_run72 := by decide +kernel

private def box36647_15_gram604_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram604_run72.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a4603240))).map Grid.toRows)
private def box36647_15_gram604_run80 : Option (Grid 11) := box36647_15_gram604_run80Rows.map Grid.ofRows
private theorem box36647_15_gram604_run80_eq : (box36647_15_gram604_run72.bind (run row36647Orientation.signs 8 0xa06560949054a083906260524052a34250425041a4603240)) = box36647_15_gram604_run80 := by decide +kernel

private def box36647_15_gram604_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram604_run80.bind (run row36647Orientation.signs 4 0xa06560949054a083))).map Grid.toRows)
private def box36647_15_gram604_run88 : Option (Grid 11) := box36647_15_gram604_run88Rows.map Grid.ofRows
private theorem box36647_15_gram604_run88_eq : (box36647_15_gram604_run80.bind (run row36647Orientation.signs 4 0xa06560949054a083)) = box36647_15_gram604_run88 := by decide +kernel

private theorem box36647_15_gram604_run : box36647_15_gram603_left.bind (run row36647Orientation.signs 92 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120821085a974965042408180419854765492548154215485a974964296985476549254a96185a974964296a1659854925461546152a9612154615242969276765492549154215485a9749642969276a46595649854765463549254a96142514051) = box36647_15_gram604_run88 :=
  run_from_eq row36647Orientation.signs 8 84 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120821085a974965042408180419854765492548154215485a974964296985476549254a96185a974964296a1659854925461546152a9612154615242969276765492549154215485a9749642969276a46595649854765463549254a96142514051 box36647_15_gram604_run0_eq (run_from_eq row36647Orientation.signs 8 76 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120821085a974965042408180419854765492548154215485a974964296985476549254a96185a974964296a1659854925461546152a9612154615242969276765492549154215485a9749642969276a465 box36647_15_gram604_run8_eq (run_from_eq row36647Orientation.signs 8 68 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120821085a974965042408180419854765492548154215485a974964296985476549254a96185a974964296a1659854925461546152a96121546152429692767654 box36647_15_gram604_run16_eq (run_from_eq row36647Orientation.signs 8 60 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120821085a974965042408180419854765492548154215485a974964296985476549254a96185a974964296a16598549254 box36647_15_gram604_run24_eq (run_from_eq row36647Orientation.signs 8 52 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120821085a974965042408180419854765492548154215485a97496429698547654 box36647_15_gram604_run32_eq (run_from_eq row36647Orientation.signs 8 44 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120821085a9749650424081804198547654 box36647_15_gram604_run40_eq (run_from_eq row36647Orientation.signs 8 36 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120 box36647_15_gram604_run48_eq (run_from_eq row36647Orientation.signs 8 28 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a36150618041 box36647_15_gram604_run56_eq (run_from_eq row36647Orientation.signs 8 20 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a84296 box36647_15_gram604_run64_eq (run_from_eq row36647Orientation.signs 8 12 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a0618054 box36647_15_gram604_run72_eq (run_from_eq row36647Orientation.signs 8 4 0xa06560949054a083906260524052a34250425041a4603240 box36647_15_gram604_run80_eq (box36647_15_gram604_run88_eq)))))))))))

def box36647_15_gram604 : Tree 11 := .close 92 0xa06560949054a083906260524052a34250425041a460324043a840a842969254a083a342a06180544382605240515041821082a943a8429692764085a16598547654a3615061804132703160706261526052405150413120821085a974965042408180419854765492548154215485a974964296985476549254a96185a974964296a1659854925461546152a9612154615242969276765492549154215485a9749642969276a46595649854765463549254a96142514051
private theorem box36647_15_gram604_checked : box36647_15_gram604.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram603_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram604_run (by decide +kernel)

private def box36647_15_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram603_right.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a87496429692767694985492549154815421549562706261526052a342a96150614051a0215021327085a9749642969276769498549254915421544372706261526052a961506185a9749642969276a465746561949564985476549254915421546152a9614251))).map Grid.toRows)
private def box36647_15_gram605_run0 : Option (Grid 11) := box36647_15_gram605_run0Rows.map Grid.ofRows
private theorem box36647_15_gram605_run0_eq : (box36647_15_gram603_right.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a87496429692767694985492549154815421549562706261526052a342a96150614051a0215021327085a9749642969276769498549254915421544372706261526052a961506185a9749642969276a465746561949564985476549254915421546152a9614251)) = box36647_15_gram605_run0 := by decide +kernel

private def box36647_15_gram605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram605_run0.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a87496429692767694985492549154815421549562706261526052a342a96150614051a0215021327085a9749642969276769498549254915421544372706261526052a961506185a9749642969276a465746561949564))).map Grid.toRows)
private def box36647_15_gram605_run8 : Option (Grid 11) := box36647_15_gram605_run8Rows.map Grid.ofRows
private theorem box36647_15_gram605_run8_eq : (box36647_15_gram605_run0.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a87496429692767694985492549154815421549562706261526052a342a96150614051a0215021327085a9749642969276769498549254915421544372706261526052a961506185a9749642969276a465746561949564)) = box36647_15_gram605_run8 := by decide +kernel

private def box36647_15_gram605_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram605_run8.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a87496429692767694985492549154815421549562706261526052a342a96150614051a0215021327085a9749642969276769498549254915421544372706261526052a9615061))).map Grid.toRows)
private def box36647_15_gram605_run16 : Option (Grid 11) := box36647_15_gram605_run16Rows.map Grid.ofRows
private theorem box36647_15_gram605_run16_eq : (box36647_15_gram605_run8.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a87496429692767694985492549154815421549562706261526052a342a96150614051a0215021327085a9749642969276769498549254915421544372706261526052a9615061)) = box36647_15_gram605_run16 := by decide +kernel

private def box36647_15_gram605_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram605_run16.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a87496429692767694985492549154815421549562706261526052a342a96150614051a0215021327085a9749642969276769498549254))).map Grid.toRows)
private def box36647_15_gram605_run24 : Option (Grid 11) := box36647_15_gram605_run24Rows.map Grid.ofRows
private theorem box36647_15_gram605_run24_eq : (box36647_15_gram605_run16.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a87496429692767694985492549154815421549562706261526052a342a96150614051a0215021327085a9749642969276769498549254)) = box36647_15_gram605_run24 := by decide +kernel

private def box36647_15_gram605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram605_run24.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a87496429692767694985492549154815421549562706261526052a342a96150614051a0215021))).map Grid.toRows)
private def box36647_15_gram605_run32 : Option (Grid 11) := box36647_15_gram605_run32Rows.map Grid.ofRows
private theorem box36647_15_gram605_run32_eq : (box36647_15_gram605_run24.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a87496429692767694985492549154815421549562706261526052a342a96150614051a0215021)) = box36647_15_gram605_run32 := by decide +kernel

private def box36647_15_gram605_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram605_run32.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a874964296927676949854925491548154215495627062))).map Grid.toRows)
private def box36647_15_gram605_run40 : Option (Grid 11) := box36647_15_gram605_run40Rows.map Grid.ofRows
private theorem box36647_15_gram605_run40_eq : (box36647_15_gram605_run32.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a874964296927676949854925491548154215495627062)) = box36647_15_gram605_run40 := by decide +kernel

private def box36647_15_gram605_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram605_run40.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a8749642969276))).map Grid.toRows)
private def box36647_15_gram605_run48 : Option (Grid 11) := box36647_15_gram605_run48Rows.map Grid.ofRows
private theorem box36647_15_gram605_run48_eq : (box36647_15_gram605_run40.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a8749642969276)) = box36647_15_gram605_run48 := by decide +kernel

private def box36647_15_gram605_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram605_run48.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a961))).map Grid.toRows)
private def box36647_15_gram605_run56 : Option (Grid 11) := box36647_15_gram605_run56Rows.map Grid.ofRows
private theorem box36647_15_gram605_run56_eq : (box36647_15_gram605_run48.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a961)) = box36647_15_gram605_run56 := by decide +kernel

private def box36647_15_gram605_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram605_run56.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154))).map Grid.toRows)
private def box36647_15_gram605_run64 : Option (Grid 11) := box36647_15_gram605_run64Rows.map Grid.ofRows
private theorem box36647_15_gram605_run64_eq : (box36647_15_gram605_run56.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154)) = box36647_15_gram605_run64 := by decide +kernel

private def box36647_15_gram605_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram605_run64.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a8))).map Grid.toRows)
private def box36647_15_gram605_run72 : Option (Grid 11) := box36647_15_gram605_run72Rows.map Grid.ofRows
private theorem box36647_15_gram605_run72_eq : (box36647_15_gram605_run64.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a8)) = box36647_15_gram605_run72 := by decide +kernel

private def box36647_15_gram605_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram605_run72.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081))).map Grid.toRows)
private def box36647_15_gram605_run80 : Option (Grid 11) := box36647_15_gram605_run80Rows.map Grid.ofRows
private theorem box36647_15_gram605_run80_eq : (box36647_15_gram605_run72.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081)) = box36647_15_gram605_run80 := by decide +kernel

private def box36647_15_gram605_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram605_run80.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054))).map Grid.toRows)
private def box36647_15_gram605_run88 : Option (Grid 11) := box36647_15_gram605_run88Rows.map Grid.ofRows
private theorem box36647_15_gram605_run88_eq : (box36647_15_gram605_run80.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054)) = box36647_15_gram605_run88 := by decide +kernel

private def box36647_15_gram605_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram605_run88.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a8639753974296))).map Grid.toRows)
private def box36647_15_gram605_run96 : Option (Grid 11) := box36647_15_gram605_run96Rows.map Grid.ofRows
private theorem box36647_15_gram605_run96_eq : (box36647_15_gram605_run88.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a8639753974296)) = box36647_15_gram605_run96 := by decide +kernel

private def box36647_15_gram605_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram605_run96.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240))).map Grid.toRows)
private def box36647_15_gram605_run104 : Option (Grid 11) := box36647_15_gram605_run104Rows.map Grid.ofRows
private theorem box36647_15_gram605_run104_eq : (box36647_15_gram605_run96.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240)) = box36647_15_gram605_run104 := by decide +kernel

private def box36647_15_gram605_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram605_run104.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083))).map Grid.toRows)
private def box36647_15_gram605_run112 : Option (Grid 11) := box36647_15_gram605_run112Rows.map Grid.ofRows
private theorem box36647_15_gram605_run112_eq : (box36647_15_gram605_run104.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083)) = box36647_15_gram605_run112 := by decide +kernel

private def box36647_15_gram605_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram605_run112.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a6))).map Grid.toRows)
private def box36647_15_gram605_run120 : Option (Grid 11) := box36647_15_gram605_run120Rows.map Grid.ofRows
private theorem box36647_15_gram605_run120_eq : (box36647_15_gram605_run112.bind (run row36647Orientation.signs 8 0x803232a1a25121a0328031608230a120321082a980a990a8639721a6)) = box36647_15_gram605_run120 := by decide +kernel

private def box36647_15_gram605_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram605_run120.bind (run row36647Orientation.signs 6 0x803232a1a25121a032803160))).map Grid.toRows)
private def box36647_15_gram605_run128 : Option (Grid 11) := box36647_15_gram605_run128Rows.map Grid.ofRows
private theorem box36647_15_gram605_run128_eq : (box36647_15_gram605_run120.bind (run row36647Orientation.signs 6 0x803232a1a25121a032803160)) = box36647_15_gram605_run128 := by decide +kernel

private theorem box36647_15_gram605_run : box36647_15_gram603_right.bind (run row36647Orientation.signs 134 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a87496429692767694985492549154815421549562706261526052a342a96150614051a0215021327085a9749642969276769498549254915421544372706261526052a961506185a9749642969276a465746561949564985476549254915421546152a9614251) = box36647_15_gram605_run128 :=
  run_from_eq row36647Orientation.signs 8 126 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a87496429692767694985492549154815421549562706261526052a342a96150614051a0215021327085a9749642969276769498549254915421544372706261526052a961506185a9749642969276a465746561949564985476549254915421546152a9614251 box36647_15_gram605_run0_eq (run_from_eq row36647Orientation.signs 8 118 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a87496429692767694985492549154815421549562706261526052a342a96150614051a0215021327085a9749642969276769498549254915421544372706261526052a961506185a9749642969276a465746561949564 box36647_15_gram605_run8_eq (run_from_eq row36647Orientation.signs 8 110 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a87496429692767694985492549154815421549562706261526052a342a96150614051a0215021327085a9749642969276769498549254915421544372706261526052a9615061 box36647_15_gram605_run16_eq (run_from_eq row36647Orientation.signs 8 102 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a87496429692767694985492549154815421549562706261526052a342a96150614051a0215021327085a9749642969276769498549254 box36647_15_gram605_run24_eq (run_from_eq row36647Orientation.signs 8 94 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a87496429692767694985492549154815421549562706261526052a342a96150614051a0215021 box36647_15_gram605_run32_eq (run_from_eq row36647Orientation.signs 8 86 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a874964296927676949854925491548154215495627062 box36647_15_gram605_run40_eq (run_from_eq row36647Orientation.signs 8 78 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a8749642969276 box36647_15_gram605_run48_eq (run_from_eq row36647Orientation.signs 8 70 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a961 box36647_15_gram605_run56_eq (run_from_eq row36647Orientation.signs 8 62 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154 box36647_15_gram605_run64_eq (run_from_eq row36647Orientation.signs 8 54 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a8 box36647_15_gram605_run72_eq (run_from_eq row36647Orientation.signs 8 46 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081 box36647_15_gram605_run80_eq (run_from_eq row36647Orientation.signs 8 38 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054 box36647_15_gram605_run88_eq (run_from_eq row36647Orientation.signs 8 30 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a8639753974296 box36647_15_gram605_run96_eq (run_from_eq row36647Orientation.signs 8 22 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240 box36647_15_gram605_run104_eq (run_from_eq row36647Orientation.signs 8 14 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083 box36647_15_gram605_run112_eq (run_from_eq row36647Orientation.signs 8 6 0x803232a1a25121a0328031608230a120321082a980a990a8639721a6 box36647_15_gram605_run120_eq (box36647_15_gram605_run128_eq))))))))))))))))

def box36647_15_gram605 : Tree 11 := .close 134 0x803232a1a25121a0328031608230a120321082a980a990a8639721a661a5318498546354325481542154a083a09290626052a3425341504131603240a120821085a993a843a863975397429692764085769463549254215490548054a083a09290626052a342504290a14081a961405150415021327085a993a843a874964296927676949854925481542154a0839562706261526052a3424081a96150618041327085a943a87496429692767694985492549154815421549562706261526052a342a96150614051a0215021327085a9749642969276769498549254915421544372706261526052a961506185a9749642969276a465746561949564985476549254915421546152a9614251
private theorem box36647_15_gram605_checked : box36647_15_gram605.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram603_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram605_run (by decide +kernel)

def box36647_15_gram603 : Tree 11 := .split 31 0x4296927681a97496765492542154429692769254a06261526052a9614251904121a97496426576946194a9649854915485a642a6a4657465a26595648654 4 5 (47612569446528) box36647_15_gram604 box36647_15_gram605
private theorem box36647_15_gram603_checked : box36647_15_gram603.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram595_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram603_run box36647_15_gram603_left_eq box36647_15_gram603_right_eq box36647_15_gram604_checked box36647_15_gram605_checked

def box36647_15_gram595 : Tree 11 := .split 5 0x619498649154a4969564 5 6 (139702372770378) box36647_15_gram596 box36647_15_gram603
private theorem box36647_15_gram595_checked : box36647_15_gram595.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram594_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram595_run box36647_15_gram595_left_eq box36647_15_gram595_right_eq box36647_15_gram596_checked box36647_15_gram603_checked

private def box36647_15_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram594_right.bind (run row36647Orientation.signs 7 0x21a661949154907242a698649564))).map Grid.toRows)
private def box36647_15_gram606_run0 : Option (Grid 11) := box36647_15_gram606_run0Rows.map Grid.ofRows
private theorem box36647_15_gram606_run0_eq : (box36647_15_gram594_right.bind (run row36647Orientation.signs 7 0x21a661949154907242a698649564)) = box36647_15_gram606_run0 := by decide +kernel

private theorem box36647_15_gram606_run : box36647_15_gram594_right.bind (run row36647Orientation.signs 7 0x21a661949154907242a698649564) = box36647_15_gram606_run0 :=
  box36647_15_gram606_run0_eq

private def box36647_15_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram606_run0 0 0 5 6 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram606_left : Option (Grid 11) := box36647_15_gram606_leftRows.map Grid.ofRows
private theorem box36647_15_gram606_left_eq : splitChild? row36647Orientation.signs box36647_15_gram606_run0 0 0 5 6 (139702372770378) false = box36647_15_gram606_left := by decide +kernel

private def box36647_15_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram606_run0 0 0 5 6 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram606_right : Option (Grid 11) := box36647_15_gram606_rightRows.map Grid.ofRows
private theorem box36647_15_gram606_right_eq : splitChild? row36647Orientation.signs box36647_15_gram606_run0 0 0 5 6 (139702372770378) true = box36647_15_gram606_right := by decide +kernel

private def box36647_15_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram606_left.bind (run row36647Orientation.signs 8 0x81a96152a96185a6a265a16521656154a06261526052))).map Grid.toRows)
private def box36647_15_gram607_run0 : Option (Grid 11) := box36647_15_gram607_run0Rows.map Grid.ofRows
private theorem box36647_15_gram607_run0_eq : (box36647_15_gram606_left.bind (run row36647Orientation.signs 8 0x81a96152a96185a6a265a16521656154a06261526052)) = box36647_15_gram607_run0 := by decide +kernel

private def box36647_15_gram607_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram607_run0.bind (run row36647Orientation.signs 3 0x81a96152a961))).map Grid.toRows)
private def box36647_15_gram607_run8 : Option (Grid 11) := box36647_15_gram607_run8Rows.map Grid.ofRows
private theorem box36647_15_gram607_run8_eq : (box36647_15_gram607_run0.bind (run row36647Orientation.signs 3 0x81a96152a961)) = box36647_15_gram607_run8 := by decide +kernel

private theorem box36647_15_gram607_run : box36647_15_gram606_left.bind (run row36647Orientation.signs 11 0x81a96152a96185a6a265a16521656154a06261526052) = box36647_15_gram607_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x81a96152a96185a6a265a16521656154a06261526052 box36647_15_gram607_run0_eq (box36647_15_gram607_run8_eq)

private def box36647_15_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram607_run8 0 0 4 5 (47612569446528) false).map Grid.toRows)
private def box36647_15_gram607_left : Option (Grid 11) := box36647_15_gram607_leftRows.map Grid.ofRows
private theorem box36647_15_gram607_left_eq : splitChild? row36647Orientation.signs box36647_15_gram607_run8 0 0 4 5 (47612569446528) false = box36647_15_gram607_left := by decide +kernel

private def box36647_15_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram607_run8 0 0 4 5 (47612569446528) true).map Grid.toRows)
private def box36647_15_gram607_right : Option (Grid 11) := box36647_15_gram607_rightRows.map Grid.ofRows
private theorem box36647_15_gram607_right_eq : splitChild? row36647Orientation.signs box36647_15_gram607_run8 0 0 4 5 (47612569446528) true = box36647_15_gram607_right := by decide +kernel

private def box36647_15_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram607_left.bind (run row36647Orientation.signs 8 0x504140a840855062854260a1408180418120821085a982a980a990a8a098a084985490a1a06140518041821085a9985481546052a961506140518041502185a992769854925491542154a4526052a96176514051502185a97195a4654265a16521659564915461544251))).map Grid.toRows)
private def box36647_15_gram608_run0 : Option (Grid 11) := box36647_15_gram608_run0Rows.map Grid.ofRows
private theorem box36647_15_gram608_run0_eq : (box36647_15_gram607_left.bind (run row36647Orientation.signs 8 0x504140a840855062854260a1408180418120821085a982a980a990a8a098a084985490a1a06140518041821085a9985481546052a961506140518041502185a992769854925491542154a4526052a96176514051502185a97195a4654265a16521659564915461544251)) = box36647_15_gram608_run0 := by decide +kernel

private def box36647_15_gram608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram608_run0.bind (run row36647Orientation.signs 8 0x504140a840855062854260a1408180418120821085a982a980a990a8a098a084985490a1a06140518041821085a9985481546052a961506140518041502185a992769854925491542154a4526052a96176514051502185a97195))).map Grid.toRows)
private def box36647_15_gram608_run8 : Option (Grid 11) := box36647_15_gram608_run8Rows.map Grid.ofRows
private theorem box36647_15_gram608_run8_eq : (box36647_15_gram608_run0.bind (run row36647Orientation.signs 8 0x504140a840855062854260a1408180418120821085a982a980a990a8a098a084985490a1a06140518041821085a9985481546052a961506140518041502185a992769854925491542154a4526052a96176514051502185a97195)) = box36647_15_gram608_run8 := by decide +kernel

private def box36647_15_gram608_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram608_run8.bind (run row36647Orientation.signs 8 0x504140a840855062854260a1408180418120821085a982a980a990a8a098a084985490a1a06140518041821085a9985481546052a961506140518041502185a992769854925491542154))).map Grid.toRows)
private def box36647_15_gram608_run16 : Option (Grid 11) := box36647_15_gram608_run16Rows.map Grid.ofRows
private theorem box36647_15_gram608_run16_eq : (box36647_15_gram608_run8.bind (run row36647Orientation.signs 8 0x504140a840855062854260a1408180418120821085a982a980a990a8a098a084985490a1a06140518041821085a9985481546052a961506140518041502185a992769854925491542154)) = box36647_15_gram608_run16 := by decide +kernel

private def box36647_15_gram608_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram608_run16.bind (run row36647Orientation.signs 8 0x504140a840855062854260a1408180418120821085a982a980a990a8a098a084985490a1a06140518041821085a9985481546052a96150614051))).map Grid.toRows)
private def box36647_15_gram608_run24 : Option (Grid 11) := box36647_15_gram608_run24Rows.map Grid.ofRows
private theorem box36647_15_gram608_run24_eq : (box36647_15_gram608_run16.bind (run row36647Orientation.signs 8 0x504140a840855062854260a1408180418120821085a982a980a990a8a098a084985490a1a06140518041821085a9985481546052a96150614051)) = box36647_15_gram608_run24 := by decide +kernel

private def box36647_15_gram608_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram608_run24.bind (run row36647Orientation.signs 8 0x504140a840855062854260a1408180418120821085a982a980a990a8a098a084985490a1a06140518041))).map Grid.toRows)
private def box36647_15_gram608_run32 : Option (Grid 11) := box36647_15_gram608_run32Rows.map Grid.ofRows
private theorem box36647_15_gram608_run32_eq : (box36647_15_gram608_run24.bind (run row36647Orientation.signs 8 0x504140a840855062854260a1408180418120821085a982a980a990a8a098a084985490a1a06140518041)) = box36647_15_gram608_run32 := by decide +kernel

private def box36647_15_gram608_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram608_run32.bind (run row36647Orientation.signs 8 0x504140a840855062854260a1408180418120821085a982a980a9))).map Grid.toRows)
private def box36647_15_gram608_run40 : Option (Grid 11) := box36647_15_gram608_run40Rows.map Grid.ofRows
private theorem box36647_15_gram608_run40_eq : (box36647_15_gram608_run32.bind (run row36647Orientation.signs 8 0x504140a840855062854260a1408180418120821085a982a980a9)) = box36647_15_gram608_run40 := by decide +kernel

private def box36647_15_gram608_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram608_run40.bind (run row36647Orientation.signs 5 0x504140a8408550628542))).map Grid.toRows)
private def box36647_15_gram608_run48 : Option (Grid 11) := box36647_15_gram608_run48Rows.map Grid.ofRows
private theorem box36647_15_gram608_run48_eq : (box36647_15_gram608_run40.bind (run row36647Orientation.signs 5 0x504140a8408550628542)) = box36647_15_gram608_run48 := by decide +kernel

private theorem box36647_15_gram608_run : box36647_15_gram607_left.bind (run row36647Orientation.signs 53 0x504140a840855062854260a1408180418120821085a982a980a990a8a098a084985490a1a06140518041821085a9985481546052a961506140518041502185a992769854925491542154a4526052a96176514051502185a97195a4654265a16521659564915461544251) = box36647_15_gram608_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x504140a840855062854260a1408180418120821085a982a980a990a8a098a084985490a1a06140518041821085a9985481546052a961506140518041502185a992769854925491542154a4526052a96176514051502185a97195a4654265a16521659564915461544251 box36647_15_gram608_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x504140a840855062854260a1408180418120821085a982a980a990a8a098a084985490a1a06140518041821085a9985481546052a961506140518041502185a992769854925491542154a4526052a96176514051502185a97195 box36647_15_gram608_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x504140a840855062854260a1408180418120821085a982a980a990a8a098a084985490a1a06140518041821085a9985481546052a961506140518041502185a992769854925491542154 box36647_15_gram608_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x504140a840855062854260a1408180418120821085a982a980a990a8a098a084985490a1a06140518041821085a9985481546052a96150614051 box36647_15_gram608_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x504140a840855062854260a1408180418120821085a982a980a990a8a098a084985490a1a06140518041 box36647_15_gram608_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x504140a840855062854260a1408180418120821085a982a980a9 box36647_15_gram608_run40_eq (box36647_15_gram608_run48_eq))))))

def box36647_15_gram608 : Tree 11 := .close 53 0x504140a840855062854260a1408180418120821085a982a980a990a8a098a084985490a1a06140518041821085a9985481546052a961506140518041502185a992769854925491542154a4526052a96176514051502185a97195a4654265a16521659564915461544251
private theorem box36647_15_gram608_checked : box36647_15_gram608.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram607_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram608_run (by decide +kernel)

private def box36647_15_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram607_right.bind (run row36647Orientation.signs 8 0x40a84085a065508340535062605260a14081506153978154a083a3425342804185a993a843a898548154a34285a943a8a452a961a36140515021a4654265a1652165956463549154615442513120))).map Grid.toRows)
private def box36647_15_gram609_run0 : Option (Grid 11) := box36647_15_gram609_run0Rows.map Grid.ofRows
private theorem box36647_15_gram609_run0_eq : (box36647_15_gram607_right.bind (run row36647Orientation.signs 8 0x40a84085a065508340535062605260a14081506153978154a083a3425342804185a993a843a898548154a34285a943a8a452a961a36140515021a4654265a1652165956463549154615442513120)) = box36647_15_gram609_run0 := by decide +kernel

private def box36647_15_gram609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram609_run0.bind (run row36647Orientation.signs 8 0x40a84085a065508340535062605260a14081506153978154a083a3425342804185a993a843a898548154a34285a943a8a452a961a36140515021a4654265))).map Grid.toRows)
private def box36647_15_gram609_run8 : Option (Grid 11) := box36647_15_gram609_run8Rows.map Grid.ofRows
private theorem box36647_15_gram609_run8_eq : (box36647_15_gram609_run0.bind (run row36647Orientation.signs 8 0x40a84085a065508340535062605260a14081506153978154a083a3425342804185a993a843a898548154a34285a943a8a452a961a36140515021a4654265)) = box36647_15_gram609_run8 := by decide +kernel

private def box36647_15_gram609_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram609_run8.bind (run row36647Orientation.signs 8 0x40a84085a065508340535062605260a14081506153978154a083a3425342804185a993a843a898548154a34285a9))).map Grid.toRows)
private def box36647_15_gram609_run16 : Option (Grid 11) := box36647_15_gram609_run16Rows.map Grid.ofRows
private theorem box36647_15_gram609_run16_eq : (box36647_15_gram609_run8.bind (run row36647Orientation.signs 8 0x40a84085a065508340535062605260a14081506153978154a083a3425342804185a993a843a898548154a34285a9)) = box36647_15_gram609_run16 := by decide +kernel

private def box36647_15_gram609_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram609_run16.bind (run row36647Orientation.signs 8 0x40a84085a065508340535062605260a14081506153978154a083a3425342))).map Grid.toRows)
private def box36647_15_gram609_run24 : Option (Grid 11) := box36647_15_gram609_run24Rows.map Grid.ofRows
private theorem box36647_15_gram609_run24_eq : (box36647_15_gram609_run16.bind (run row36647Orientation.signs 8 0x40a84085a065508340535062605260a14081506153978154a083a3425342)) = box36647_15_gram609_run24 := by decide +kernel

private def box36647_15_gram609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram609_run24.bind (run row36647Orientation.signs 7 0x40a84085a0655083405350626052))).map Grid.toRows)
private def box36647_15_gram609_run32 : Option (Grid 11) := box36647_15_gram609_run32Rows.map Grid.ofRows
private theorem box36647_15_gram609_run32_eq : (box36647_15_gram609_run24.bind (run row36647Orientation.signs 7 0x40a84085a0655083405350626052)) = box36647_15_gram609_run32 := by decide +kernel

private theorem box36647_15_gram609_run : box36647_15_gram607_right.bind (run row36647Orientation.signs 39 0x40a84085a065508340535062605260a14081506153978154a083a3425342804185a993a843a898548154a34285a943a8a452a961a36140515021a4654265a1652165956463549154615442513120) = box36647_15_gram609_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x40a84085a065508340535062605260a14081506153978154a083a3425342804185a993a843a898548154a34285a943a8a452a961a36140515021a4654265a1652165956463549154615442513120 box36647_15_gram609_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x40a84085a065508340535062605260a14081506153978154a083a3425342804185a993a843a898548154a34285a943a8a452a961a36140515021a4654265 box36647_15_gram609_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x40a84085a065508340535062605260a14081506153978154a083a3425342804185a993a843a898548154a34285a9 box36647_15_gram609_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x40a84085a065508340535062605260a14081506153978154a083a3425342 box36647_15_gram609_run24_eq (box36647_15_gram609_run32_eq))))

def box36647_15_gram609 : Tree 11 := .close 39 0x40a84085a065508340535062605260a14081506153978154a083a3425342804185a993a843a898548154a34285a943a8a452a961a36140515021a4654265a1652165956463549154615442513120
private theorem box36647_15_gram609_checked : box36647_15_gram609.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram607_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram609_run (by decide +kernel)

def box36647_15_gram607 : Tree 11 := .split 11 0x81a96152a96185a6a265a16521656154a06261526052 4 5 (47612569446528) box36647_15_gram608 box36647_15_gram609
private theorem box36647_15_gram607_checked : box36647_15_gram607.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram606_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram607_run box36647_15_gram607_left_eq box36647_15_gram607_right_eq box36647_15_gram608_checked box36647_15_gram609_checked

private def box36647_15_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram606_right.bind (run row36647Orientation.signs 8 0xa96185a981a9a16561546152a9616194a9649154215485a6426521659564a06261526052))).map Grid.toRows)
private def box36647_15_gram610_run0 : Option (Grid 11) := box36647_15_gram610_run0Rows.map Grid.ofRows
private theorem box36647_15_gram610_run0_eq : (box36647_15_gram606_right.bind (run row36647Orientation.signs 8 0xa96185a981a9a16561546152a9616194a9649154215485a6426521659564a06261526052)) = box36647_15_gram610_run0 := by decide +kernel

private def box36647_15_gram610_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram610_run0.bind (run row36647Orientation.signs 8 0xa96185a981a9a16561546152a9616194a9649154))).map Grid.toRows)
private def box36647_15_gram610_run8 : Option (Grid 11) := box36647_15_gram610_run8Rows.map Grid.ofRows
private theorem box36647_15_gram610_run8_eq : (box36647_15_gram610_run0.bind (run row36647Orientation.signs 8 0xa96185a981a9a16561546152a9616194a9649154)) = box36647_15_gram610_run8 := by decide +kernel

private def box36647_15_gram610_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram610_run8.bind (run row36647Orientation.signs 2 0xa96185a9))).map Grid.toRows)
private def box36647_15_gram610_run16 : Option (Grid 11) := box36647_15_gram610_run16Rows.map Grid.ofRows
private theorem box36647_15_gram610_run16_eq : (box36647_15_gram610_run8.bind (run row36647Orientation.signs 2 0xa96185a9)) = box36647_15_gram610_run16 := by decide +kernel

private theorem box36647_15_gram610_run : box36647_15_gram606_right.bind (run row36647Orientation.signs 18 0xa96185a981a9a16561546152a9616194a9649154215485a6426521659564a06261526052) = box36647_15_gram610_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0xa96185a981a9a16561546152a9616194a9649154215485a6426521659564a06261526052 box36647_15_gram610_run0_eq (run_from_eq row36647Orientation.signs 8 2 0xa96185a981a9a16561546152a9616194a9649154 box36647_15_gram610_run8_eq (box36647_15_gram610_run16_eq))

private def box36647_15_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram610_run16 0 0 4 5 (47612569446528) false).map Grid.toRows)
private def box36647_15_gram610_left : Option (Grid 11) := box36647_15_gram610_leftRows.map Grid.ofRows
private theorem box36647_15_gram610_left_eq : splitChild? row36647Orientation.signs box36647_15_gram610_run16 0 0 4 5 (47612569446528) false = box36647_15_gram610_left := by decide +kernel

private def box36647_15_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram610_run16 0 0 4 5 (47612569446528) true).map Grid.toRows)
private def box36647_15_gram610_right : Option (Grid 11) := box36647_15_gram610_rightRows.map Grid.ofRows
private theorem box36647_15_gram610_right_eq : splitChild? row36647Orientation.signs box36647_15_gram610_run16 0 0 4 5 (47612569446528) true = box36647_15_gram610_right := by decide +kernel

private def box36647_15_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram610_left.bind (run row36647Orientation.signs 8 0x2051504140a8408550844081a0615061804185a9985481546052a96150614051502185a9a465a16521659564985491546154))).map Grid.toRows)
private def box36647_15_gram611_run0 : Option (Grid 11) := box36647_15_gram611_run0Rows.map Grid.ofRows
private theorem box36647_15_gram611_run0_eq : (box36647_15_gram610_left.bind (run row36647Orientation.signs 8 0x2051504140a8408550844081a0615061804185a9985481546052a96150614051502185a9a465a16521659564985491546154)) = box36647_15_gram611_run0 := by decide +kernel

private def box36647_15_gram611_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram611_run0.bind (run row36647Orientation.signs 8 0x2051504140a8408550844081a0615061804185a9985481546052a961506140515021))).map Grid.toRows)
private def box36647_15_gram611_run8 : Option (Grid 11) := box36647_15_gram611_run8Rows.map Grid.ofRows
private theorem box36647_15_gram611_run8_eq : (box36647_15_gram611_run0.bind (run row36647Orientation.signs 8 0x2051504140a8408550844081a0615061804185a9985481546052a961506140515021)) = box36647_15_gram611_run8 := by decide +kernel

private def box36647_15_gram611_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram611_run8.bind (run row36647Orientation.signs 8 0x2051504140a8408550844081a06150618041))).map Grid.toRows)
private def box36647_15_gram611_run16 : Option (Grid 11) := box36647_15_gram611_run16Rows.map Grid.ofRows
private theorem box36647_15_gram611_run16_eq : (box36647_15_gram611_run8.bind (run row36647Orientation.signs 8 0x2051504140a8408550844081a06150618041)) = box36647_15_gram611_run16 := by decide +kernel

private def box36647_15_gram611_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram611_run16.bind (run row36647Orientation.signs 1 0x2051))).map Grid.toRows)
private def box36647_15_gram611_run24 : Option (Grid 11) := box36647_15_gram611_run24Rows.map Grid.ofRows
private theorem box36647_15_gram611_run24_eq : (box36647_15_gram611_run16.bind (run row36647Orientation.signs 1 0x2051)) = box36647_15_gram611_run24 := by decide +kernel

private theorem box36647_15_gram611_run : box36647_15_gram610_left.bind (run row36647Orientation.signs 25 0x2051504140a8408550844081a0615061804185a9985481546052a96150614051502185a9a465a16521659564985491546154) = box36647_15_gram611_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x2051504140a8408550844081a0615061804185a9985481546052a96150614051502185a9a465a16521659564985491546154 box36647_15_gram611_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x2051504140a8408550844081a0615061804185a9985481546052a961506140515021 box36647_15_gram611_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x2051504140a8408550844081a06150618041 box36647_15_gram611_run16_eq (box36647_15_gram611_run24_eq)))

def box36647_15_gram611 : Tree 11 := .close 25 0x2051504140a8408550844081a0615061804185a9985481546052a96150614051502185a9a465a16521659564985491546154
private theorem box36647_15_gram611_checked : box36647_15_gram611.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram610_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram611_run (by decide +kernel)

private def box36647_15_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram610_right.bind (run row36647Orientation.signs 8 0x5042504140a8408580544081a0615061804185a9a1659854815461526052a96150614051502185a9a46521659564985491546154))).map Grid.toRows)
private def box36647_15_gram612_run0 : Option (Grid 11) := box36647_15_gram612_run0Rows.map Grid.ofRows
private theorem box36647_15_gram612_run0_eq : (box36647_15_gram610_right.bind (run row36647Orientation.signs 8 0x5042504140a8408580544081a0615061804185a9a1659854815461526052a96150614051502185a9a46521659564985491546154)) = box36647_15_gram612_run0 := by decide +kernel

private def box36647_15_gram612_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram612_run0.bind (run row36647Orientation.signs 8 0x5042504140a8408580544081a0615061804185a9a1659854815461526052a96150614051))).map Grid.toRows)
private def box36647_15_gram612_run8 : Option (Grid 11) := box36647_15_gram612_run8Rows.map Grid.ofRows
private theorem box36647_15_gram612_run8_eq : (box36647_15_gram612_run0.bind (run row36647Orientation.signs 8 0x5042504140a8408580544081a0615061804185a9a1659854815461526052a96150614051)) = box36647_15_gram612_run8 := by decide +kernel

private def box36647_15_gram612_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram612_run8.bind (run row36647Orientation.signs 8 0x5042504140a8408580544081a0615061804185a9))).map Grid.toRows)
private def box36647_15_gram612_run16 : Option (Grid 11) := box36647_15_gram612_run16Rows.map Grid.ofRows
private theorem box36647_15_gram612_run16_eq : (box36647_15_gram612_run8.bind (run row36647Orientation.signs 8 0x5042504140a8408580544081a0615061804185a9)) = box36647_15_gram612_run16 := by decide +kernel

private def box36647_15_gram612_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram612_run16.bind (run row36647Orientation.signs 2 0x50425041))).map Grid.toRows)
private def box36647_15_gram612_run24 : Option (Grid 11) := box36647_15_gram612_run24Rows.map Grid.ofRows
private theorem box36647_15_gram612_run24_eq : (box36647_15_gram612_run16.bind (run row36647Orientation.signs 2 0x50425041)) = box36647_15_gram612_run24 := by decide +kernel

private theorem box36647_15_gram612_run : box36647_15_gram610_right.bind (run row36647Orientation.signs 26 0x5042504140a8408580544081a0615061804185a9a1659854815461526052a96150614051502185a9a46521659564985491546154) = box36647_15_gram612_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x5042504140a8408580544081a0615061804185a9a1659854815461526052a96150614051502185a9a46521659564985491546154 box36647_15_gram612_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x5042504140a8408580544081a0615061804185a9a1659854815461526052a96150614051 box36647_15_gram612_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x5042504140a8408580544081a0615061804185a9 box36647_15_gram612_run16_eq (box36647_15_gram612_run24_eq)))

def box36647_15_gram612 : Tree 11 := .close 26 0x5042504140a8408580544081a0615061804185a9a1659854815461526052a96150614051502185a9a46521659564985491546154
private theorem box36647_15_gram612_checked : box36647_15_gram612.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram610_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram612_run (by decide +kernel)

def box36647_15_gram610 : Tree 11 := .split 18 0xa96185a981a9a16561546152a9616194a9649154215485a6426521659564a06261526052 4 5 (47612569446528) box36647_15_gram611 box36647_15_gram612
private theorem box36647_15_gram610_checked : box36647_15_gram610.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram606_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram610_run box36647_15_gram610_left_eq box36647_15_gram610_right_eq box36647_15_gram611_checked box36647_15_gram612_checked

def box36647_15_gram606 : Tree 11 := .split 7 0x21a661949154907242a698649564 5 6 (139702372770378) box36647_15_gram607 box36647_15_gram610
private theorem box36647_15_gram606_checked : box36647_15_gram606.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram594_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram606_run box36647_15_gram606_left_eq box36647_15_gram606_right_eq box36647_15_gram607_checked box36647_15_gram610_checked

def box36647_15_gram594 : Tree 11 := .split 0 0x0 4 6 (-188816934543098) box36647_15_gram595 box36647_15_gram606
theorem box36647_15_gram594_checked : box36647_15_gram594.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram570_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram594_run box36647_15_gram594_left_eq box36647_15_gram594_right_eq box36647_15_gram595_checked box36647_15_gram606_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

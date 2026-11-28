module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

/-! # Gram checks for row 36647 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_4_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram314_right.bind (run row36647Orientation.signs 7 0x215091545041a451405195415041))).map Grid.toRows)
private def box36647_4_gram366_run0 : Option (Grid 11) := box36647_4_gram366_run0Rows.map Grid.ofRows
private theorem box36647_4_gram366_run0_eq : (box36647_4_gram314_right.bind (run row36647Orientation.signs 7 0x215091545041a451405195415041)) = box36647_4_gram366_run0 := by decide +kernel

private theorem box36647_4_gram366_run : box36647_4_gram314_right.bind (run row36647Orientation.signs 7 0x215091545041a451405195415041) = box36647_4_gram366_run0 :=
  box36647_4_gram366_run0_eq

private def box36647_4_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram366_run0 0 0 4 6 (-145103347932144) false).map Grid.toRows)
private def box36647_4_gram366_left : Option (Grid 11) := box36647_4_gram366_leftRows.map Grid.ofRows
private theorem box36647_4_gram366_left_eq : splitChild? row36647Orientation.signs box36647_4_gram366_run0 0 0 4 6 (-145103347932144) false = box36647_4_gram366_left := by decide +kernel

private def box36647_4_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram366_run0 0 0 4 6 (-145103347932144) true).map Grid.toRows)
private def box36647_4_gram366_right : Option (Grid 11) := box36647_4_gram366_rightRows.map Grid.ofRows
private theorem box36647_4_gram366_right_eq : splitChild? row36647Orientation.signs box36647_4_gram366_run0 0 0 4 6 (-145103347932144) true = box36647_4_gram366_right := by decide +kernel

private def box36647_4_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram366_left.bind (run row36647Orientation.signs 2 0xa49686a4))).map Grid.toRows)
private def box36647_4_gram367_run0 : Option (Grid 11) := box36647_4_gram367_run0Rows.map Grid.ofRows
private theorem box36647_4_gram367_run0_eq : (box36647_4_gram366_left.bind (run row36647Orientation.signs 2 0xa49686a4)) = box36647_4_gram367_run0 := by decide +kernel

private theorem box36647_4_gram367_run : box36647_4_gram366_left.bind (run row36647Orientation.signs 2 0xa49686a4) = box36647_4_gram367_run0 :=
  box36647_4_gram367_run0_eq

private def box36647_4_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram367_run0 0 0 5 6 (42575925275774) false).map Grid.toRows)
private def box36647_4_gram367_left : Option (Grid 11) := box36647_4_gram367_leftRows.map Grid.ofRows
private theorem box36647_4_gram367_left_eq : splitChild? row36647Orientation.signs box36647_4_gram367_run0 0 0 5 6 (42575925275774) false = box36647_4_gram367_left := by decide +kernel

private def box36647_4_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram367_run0 0 0 5 6 (42575925275774) true).map Grid.toRows)
private def box36647_4_gram367_right : Option (Grid 11) := box36647_4_gram367_rightRows.map Grid.ofRows
private theorem box36647_4_gram367_right_eq : splitChild? row36647Orientation.signs box36647_4_gram367_run0 0 0 5 6 (42575925275774) true = box36647_4_gram367_right := by decide +kernel

private def box36647_4_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram367_left.bind (run row36647Orientation.signs 7 0xa062a26565a261a5a26576526052))).map Grid.toRows)
private def box36647_4_gram368_run0 : Option (Grid 11) := box36647_4_gram368_run0Rows.map Grid.ofRows
private theorem box36647_4_gram368_run0_eq : (box36647_4_gram367_left.bind (run row36647Orientation.signs 7 0xa062a26565a261a5a26576526052)) = box36647_4_gram368_run0 := by decide +kernel

private theorem box36647_4_gram368_run : box36647_4_gram367_left.bind (run row36647Orientation.signs 7 0xa062a26565a261a5a26576526052) = box36647_4_gram368_run0 :=
  box36647_4_gram368_run0_eq

private def box36647_4_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram368_run0 0 0 4 5 (170735203596235) false).map Grid.toRows)
private def box36647_4_gram368_left : Option (Grid 11) := box36647_4_gram368_leftRows.map Grid.ofRows
private theorem box36647_4_gram368_left_eq : splitChild? row36647Orientation.signs box36647_4_gram368_run0 0 0 4 5 (170735203596235) false = box36647_4_gram368_left := by decide +kernel

private def box36647_4_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram368_run0 0 0 4 5 (170735203596235) true).map Grid.toRows)
private def box36647_4_gram368_right : Option (Grid 11) := box36647_4_gram368_rightRows.map Grid.ofRows
private theorem box36647_4_gram368_right_eq : splitChild? row36647Orientation.signs box36647_4_gram368_run0 0 0 4 5 (170735203596235) true = box36647_4_gram368_right := by decide +kernel

private def box36647_4_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram368_left.bind (run row36647Orientation.signs 3 0x745161949154))).map Grid.toRows)
private def box36647_4_gram369_run0 : Option (Grid 11) := box36647_4_gram369_run0Rows.map Grid.ofRows
private theorem box36647_4_gram369_run0_eq : (box36647_4_gram368_left.bind (run row36647Orientation.signs 3 0x745161949154)) = box36647_4_gram369_run0 := by decide +kernel

private theorem box36647_4_gram369_run : box36647_4_gram368_left.bind (run row36647Orientation.signs 3 0x745161949154) = box36647_4_gram369_run0 :=
  box36647_4_gram369_run0_eq

private def box36647_4_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram369_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram369_left : Option (Grid 11) := box36647_4_gram369_leftRows.map Grid.ofRows
private theorem box36647_4_gram369_left_eq : splitChild? row36647Orientation.signs box36647_4_gram369_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram369_left := by decide +kernel

private def box36647_4_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram369_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram369_right : Option (Grid 11) := box36647_4_gram369_rightRows.map Grid.ofRows
private theorem box36647_4_gram369_right_eq : splitChild? row36647Orientation.signs box36647_4_gram369_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram369_right := by decide +kernel

private def box36647_4_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram369_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a1a451425182a686a5a165216561847492a062605242518541504182a981a921a992a6749691a47694a964986442a6a496a46586a4))).map Grid.toRows)
private def box36647_4_gram370_run0 : Option (Grid 11) := box36647_4_gram370_run0Rows.map Grid.ofRows
private theorem box36647_4_gram370_run0_eq : (box36647_4_gram369_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a1a451425182a686a5a165216561847492a062605242518541504182a981a921a992a6749691a47694a964986442a6a496a46586a4)) = box36647_4_gram370_run0 := by decide +kernel

private def box36647_4_gram370_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram370_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a1a451425182a686a5a165216561847492a062605242518541504182a981a921a992a67496))).map Grid.toRows)
private def box36647_4_gram370_run8 : Option (Grid 11) := box36647_4_gram370_run8Rows.map Grid.ofRows
private theorem box36647_4_gram370_run8_eq : (box36647_4_gram370_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a1a451425182a686a5a165216561847492a062605242518541504182a981a921a992a67496)) = box36647_4_gram370_run8 := by decide +kernel

private def box36647_4_gram370_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram370_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a1a451425182a686a5a165216561847492a0626052))).map Grid.toRows)
private def box36647_4_gram370_run16 : Option (Grid 11) := box36647_4_gram370_run16Rows.map Grid.ofRows
private theorem box36647_4_gram370_run16_eq : (box36647_4_gram370_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a1a451425182a686a5a165216561847492a0626052)) = box36647_4_gram370_run16 := by decide +kernel

private def box36647_4_gram370_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram370_run16.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a1a4514251))).map Grid.toRows)
private def box36647_4_gram370_run24 : Option (Grid 11) := box36647_4_gram370_run24Rows.map Grid.ofRows
private theorem box36647_4_gram370_run24_eq : (box36647_4_gram370_run16.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a1a4514251)) = box36647_4_gram370_run24 := by decide +kernel

private def box36647_4_gram370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram370_run24.bind (run row36647Orientation.signs 1 0x40a8))).map Grid.toRows)
private def box36647_4_gram370_run32 : Option (Grid 11) := box36647_4_gram370_run32Rows.map Grid.ofRows
private theorem box36647_4_gram370_run32_eq : (box36647_4_gram370_run24.bind (run row36647Orientation.signs 1 0x40a8)) = box36647_4_gram370_run32 := by decide +kernel

private theorem box36647_4_gram370_run : box36647_4_gram369_left.bind (run row36647Orientation.signs 33 0x40a8a08480738742a042704240a1a451425182a686a5a165216561847492a062605242518541504182a981a921a992a6749691a47694a964986442a6a496a46586a4) = box36647_4_gram370_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x40a8a08480738742a042704240a1a451425182a686a5a165216561847492a062605242518541504182a981a921a992a6749691a47694a964986442a6a496a46586a4 box36647_4_gram370_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x40a8a08480738742a042704240a1a451425182a686a5a165216561847492a062605242518541504182a981a921a992a67496 box36647_4_gram370_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x40a8a08480738742a042704240a1a451425182a686a5a165216561847492a0626052 box36647_4_gram370_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x40a8a08480738742a042704240a1a4514251 box36647_4_gram370_run24_eq (box36647_4_gram370_run32_eq))))

def box36647_4_gram370 : Tree 11 := .close 33 0x40a8a08480738742a042704240a1a451425182a686a5a165216561847492a062605242518541504182a981a921a992a6749691a47694a964986442a6a496a46586a4
private theorem box36647_4_gram370_checked : box36647_4_gram370.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram369_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram370_run (by decide +kernel)

private def box36647_4_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram369_right.bind (run row36647Orientation.signs 4 0x6541615461949164))).map Grid.toRows)
private def box36647_4_gram371_run0 : Option (Grid 11) := box36647_4_gram371_run0Rows.map Grid.ofRows
private theorem box36647_4_gram371_run0_eq : (box36647_4_gram369_right.bind (run row36647Orientation.signs 4 0x6541615461949164)) = box36647_4_gram371_run0 := by decide +kernel

private theorem box36647_4_gram371_run : box36647_4_gram369_right.bind (run row36647Orientation.signs 4 0x6541615461949164) = box36647_4_gram371_run0 :=
  box36647_4_gram371_run0_eq

def box36647_4_gram371 : Tree 11 := .close 4 0x6541615461949164
private theorem box36647_4_gram371_checked : box36647_4_gram371.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram369_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram371_run (by decide +kernel)

def box36647_4_gram369 : Tree 11 := .split 3 0x745161949154 4 6 (-170735203596236) box36647_4_gram370 box36647_4_gram371
private theorem box36647_4_gram369_checked : box36647_4_gram369.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram368_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram369_run box36647_4_gram369_left_eq box36647_4_gram369_right_eq box36647_4_gram370_checked box36647_4_gram371_checked

private def box36647_4_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram368_right.bind (run row36647Orientation.signs 8 0x3120321032973197219792a671657691a9619320619792a6716591a490a4618440a17691a96181a9769461847154a0626052a96174519041504181a986a491a46194a964986486549154715440a1a45174519541))).map Grid.toRows)
private def box36647_4_gram372_run0 : Option (Grid 11) := box36647_4_gram372_run0Rows.map Grid.ofRows
private theorem box36647_4_gram372_run0_eq : (box36647_4_gram368_right.bind (run row36647Orientation.signs 8 0x3120321032973197219792a671657691a9619320619792a6716591a490a4618440a17691a96181a9769461847154a0626052a96174519041504181a986a491a46194a964986486549154715440a1a45174519541)) = box36647_4_gram372_run0 := by decide +kernel

private def box36647_4_gram372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram372_run0.bind (run row36647Orientation.signs 8 0x3120321032973197219792a671657691a9619320619792a6716591a490a4618440a17691a96181a9769461847154a0626052a96174519041504181a986a491a46194a964))).map Grid.toRows)
private def box36647_4_gram372_run8 : Option (Grid 11) := box36647_4_gram372_run8Rows.map Grid.ofRows
private theorem box36647_4_gram372_run8_eq : (box36647_4_gram372_run0.bind (run row36647Orientation.signs 8 0x3120321032973197219792a671657691a9619320619792a6716591a490a4618440a17691a96181a9769461847154a0626052a96174519041504181a986a491a46194a964)) = box36647_4_gram372_run8 := by decide +kernel

private def box36647_4_gram372_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram372_run8.bind (run row36647Orientation.signs 8 0x3120321032973197219792a671657691a9619320619792a6716591a490a4618440a17691a96181a9769461847154a0626052a961))).map Grid.toRows)
private def box36647_4_gram372_run16 : Option (Grid 11) := box36647_4_gram372_run16Rows.map Grid.ofRows
private theorem box36647_4_gram372_run16_eq : (box36647_4_gram372_run8.bind (run row36647Orientation.signs 8 0x3120321032973197219792a671657691a9619320619792a6716591a490a4618440a17691a96181a9769461847154a0626052a961)) = box36647_4_gram372_run16 := by decide +kernel

private def box36647_4_gram372_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram372_run16.bind (run row36647Orientation.signs 8 0x3120321032973197219792a671657691a9619320619792a6716591a490a4618440a17691))).map Grid.toRows)
private def box36647_4_gram372_run24 : Option (Grid 11) := box36647_4_gram372_run24Rows.map Grid.ofRows
private theorem box36647_4_gram372_run24_eq : (box36647_4_gram372_run16.bind (run row36647Orientation.signs 8 0x3120321032973197219792a671657691a9619320619792a6716591a490a4618440a17691)) = box36647_4_gram372_run24 := by decide +kernel

private def box36647_4_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram372_run24.bind (run row36647Orientation.signs 8 0x3120321032973197219792a671657691a9619320))).map Grid.toRows)
private def box36647_4_gram372_run32 : Option (Grid 11) := box36647_4_gram372_run32Rows.map Grid.ofRows
private theorem box36647_4_gram372_run32_eq : (box36647_4_gram372_run24.bind (run row36647Orientation.signs 8 0x3120321032973197219792a671657691a9619320)) = box36647_4_gram372_run32 := by decide +kernel

private def box36647_4_gram372_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram372_run32.bind (run row36647Orientation.signs 2 0x31203210))).map Grid.toRows)
private def box36647_4_gram372_run40 : Option (Grid 11) := box36647_4_gram372_run40Rows.map Grid.ofRows
private theorem box36647_4_gram372_run40_eq : (box36647_4_gram372_run32.bind (run row36647Orientation.signs 2 0x31203210)) = box36647_4_gram372_run40 := by decide +kernel

private theorem box36647_4_gram372_run : box36647_4_gram368_right.bind (run row36647Orientation.signs 42 0x3120321032973197219792a671657691a9619320619792a6716591a490a4618440a17691a96181a9769461847154a0626052a96174519041504181a986a491a46194a964986486549154715440a1a45174519541) = box36647_4_gram372_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x3120321032973197219792a671657691a9619320619792a6716591a490a4618440a17691a96181a9769461847154a0626052a96174519041504181a986a491a46194a964986486549154715440a1a45174519541 box36647_4_gram372_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x3120321032973197219792a671657691a9619320619792a6716591a490a4618440a17691a96181a9769461847154a0626052a96174519041504181a986a491a46194a964 box36647_4_gram372_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x3120321032973197219792a671657691a9619320619792a6716591a490a4618440a17691a96181a9769461847154a0626052a961 box36647_4_gram372_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x3120321032973197219792a671657691a9619320619792a6716591a490a4618440a17691 box36647_4_gram372_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x3120321032973197219792a671657691a9619320 box36647_4_gram372_run32_eq (box36647_4_gram372_run40_eq)))))

def box36647_4_gram372 : Tree 11 := .close 42 0x3120321032973197219792a671657691a9619320619792a6716591a490a4618440a17691a96181a9769461847154a0626052a96174519041504181a986a491a46194a964986486549154715440a1a45174519541
private theorem box36647_4_gram372_checked : box36647_4_gram372.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram368_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram372_run (by decide +kernel)

def box36647_4_gram368 : Tree 11 := .split 7 0xa062a26565a261a5a26576526052 4 5 (170735203596235) box36647_4_gram369 box36647_4_gram372
private theorem box36647_4_gram368_checked : box36647_4_gram368.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram367_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram368_run box36647_4_gram368_left_eq box36647_4_gram368_right_eq box36647_4_gram369_checked box36647_4_gram372_checked

private def box36647_4_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram367_right.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_4_gram373_run0 : Option (Grid 11) := box36647_4_gram373_run0Rows.map Grid.ofRows
private theorem box36647_4_gram373_run0_eq : (box36647_4_gram367_right.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_4_gram373_run0 := by decide +kernel

private theorem box36647_4_gram373_run : box36647_4_gram367_right.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_4_gram373_run0 :=
  box36647_4_gram373_run0_eq

private def box36647_4_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram373_run0 0 0 4 5 (170735203596235) false).map Grid.toRows)
private def box36647_4_gram373_left : Option (Grid 11) := box36647_4_gram373_leftRows.map Grid.ofRows
private theorem box36647_4_gram373_left_eq : splitChild? row36647Orientation.signs box36647_4_gram373_run0 0 0 4 5 (170735203596235) false = box36647_4_gram373_left := by decide +kernel

private def box36647_4_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram373_run0 0 0 4 5 (170735203596235) true).map Grid.toRows)
private def box36647_4_gram373_right : Option (Grid 11) := box36647_4_gram373_rightRows.map Grid.ofRows
private theorem box36647_4_gram373_right_eq : splitChild? row36647Orientation.signs box36647_4_gram373_run0 0 0 4 5 (170735203596235) true = box36647_4_gram373_right := by decide +kernel

private def box36647_4_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram373_left.bind (run row36647Orientation.signs 3 0x915471547451))).map Grid.toRows)
private def box36647_4_gram374_run0 : Option (Grid 11) := box36647_4_gram374_run0Rows.map Grid.ofRows
private theorem box36647_4_gram374_run0_eq : (box36647_4_gram373_left.bind (run row36647Orientation.signs 3 0x915471547451)) = box36647_4_gram374_run0 := by decide +kernel

private theorem box36647_4_gram374_run : box36647_4_gram373_left.bind (run row36647Orientation.signs 3 0x915471547451) = box36647_4_gram374_run0 :=
  box36647_4_gram374_run0_eq

private def box36647_4_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram374_run0 0 0 5 6 (68207780939866) false).map Grid.toRows)
private def box36647_4_gram374_left : Option (Grid 11) := box36647_4_gram374_leftRows.map Grid.ofRows
private theorem box36647_4_gram374_left_eq : splitChild? row36647Orientation.signs box36647_4_gram374_run0 0 0 5 6 (68207780939866) false = box36647_4_gram374_left := by decide +kernel

private def box36647_4_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram374_run0 0 0 5 6 (68207780939866) true).map Grid.toRows)
private def box36647_4_gram374_right : Option (Grid 11) := box36647_4_gram374_rightRows.map Grid.ofRows
private theorem box36647_4_gram374_right_eq : splitChild? row36647Orientation.signs box36647_4_gram374_run0 0 0 5 6 (68207780939866) true = box36647_4_gram374_right := by decide +kernel

private def box36647_4_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram374_left.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_4_gram375_run0 : Option (Grid 11) := box36647_4_gram375_run0Rows.map Grid.ofRows
private theorem box36647_4_gram375_run0_eq : (box36647_4_gram374_left.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_4_gram375_run0 := by decide +kernel

private theorem box36647_4_gram375_run : box36647_4_gram374_left.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_4_gram375_run0 :=
  box36647_4_gram375_run0_eq

private def box36647_4_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram375_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram375_left : Option (Grid 11) := box36647_4_gram375_leftRows.map Grid.ofRows
private theorem box36647_4_gram375_left_eq : splitChild? row36647Orientation.signs box36647_4_gram375_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram375_left := by decide +kernel

private def box36647_4_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram375_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram375_right : Option (Grid 11) := box36647_4_gram375_rightRows.map Grid.ofRows
private theorem box36647_4_gram375_right_eq : splitChild? row36647Orientation.signs box36647_4_gram375_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram375_right := by decide +kernel

private def box36647_4_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram375_left.bind (run row36647Orientation.signs 8 0x8732321087653184437276918541321081a93197716593a17691a96191a4715474923120321092a642a67496a475a765a7917691a9617451425131207165216561846152769181a921a691a46184a96481a982a6a49691a47694a96498648654))).map Grid.toRows)
private def box36647_4_gram376_run0 : Option (Grid 11) := box36647_4_gram376_run0Rows.map Grid.ofRows
private theorem box36647_4_gram376_run0_eq : (box36647_4_gram375_left.bind (run row36647Orientation.signs 8 0x8732321087653184437276918541321081a93197716593a17691a96191a4715474923120321092a642a67496a475a765a7917691a9617451425131207165216561846152769181a921a691a46184a96481a982a6a49691a47694a96498648654)) = box36647_4_gram376_run0 := by decide +kernel

private def box36647_4_gram376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram376_run0.bind (run row36647Orientation.signs 8 0x8732321087653184437276918541321081a93197716593a17691a96191a4715474923120321092a642a67496a475a765a7917691a9617451425131207165216561846152769181a921a691a46184a964))).map Grid.toRows)
private def box36647_4_gram376_run8 : Option (Grid 11) := box36647_4_gram376_run8Rows.map Grid.ofRows
private theorem box36647_4_gram376_run8_eq : (box36647_4_gram376_run0.bind (run row36647Orientation.signs 8 0x8732321087653184437276918541321081a93197716593a17691a96191a4715474923120321092a642a67496a475a765a7917691a9617451425131207165216561846152769181a921a691a46184a964)) = box36647_4_gram376_run8 := by decide +kernel

private def box36647_4_gram376_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram376_run8.bind (run row36647Orientation.signs 8 0x8732321087653184437276918541321081a93197716593a17691a96191a4715474923120321092a642a67496a475a765a7917691a96174514251312071652165))).map Grid.toRows)
private def box36647_4_gram376_run16 : Option (Grid 11) := box36647_4_gram376_run16Rows.map Grid.ofRows
private theorem box36647_4_gram376_run16_eq : (box36647_4_gram376_run8.bind (run row36647Orientation.signs 8 0x8732321087653184437276918541321081a93197716593a17691a96191a4715474923120321092a642a67496a475a765a7917691a96174514251312071652165)) = box36647_4_gram376_run16 := by decide +kernel

private def box36647_4_gram376_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram376_run16.bind (run row36647Orientation.signs 8 0x8732321087653184437276918541321081a93197716593a17691a96191a4715474923120321092a642a67496a475a765))).map Grid.toRows)
private def box36647_4_gram376_run24 : Option (Grid 11) := box36647_4_gram376_run24Rows.map Grid.ofRows
private theorem box36647_4_gram376_run24_eq : (box36647_4_gram376_run16.bind (run row36647Orientation.signs 8 0x8732321087653184437276918541321081a93197716593a17691a96191a4715474923120321092a642a67496a475a765)) = box36647_4_gram376_run24 := by decide +kernel

private def box36647_4_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram376_run24.bind (run row36647Orientation.signs 8 0x8732321087653184437276918541321081a93197716593a17691a96191a47154))).map Grid.toRows)
private def box36647_4_gram376_run32 : Option (Grid 11) := box36647_4_gram376_run32Rows.map Grid.ofRows
private theorem box36647_4_gram376_run32_eq : (box36647_4_gram376_run24.bind (run row36647Orientation.signs 8 0x8732321087653184437276918541321081a93197716593a17691a96191a47154)) = box36647_4_gram376_run32 := by decide +kernel

private def box36647_4_gram376_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram376_run32.bind (run row36647Orientation.signs 8 0x87323210876531844372769185413210))).map Grid.toRows)
private def box36647_4_gram376_run40 : Option (Grid 11) := box36647_4_gram376_run40Rows.map Grid.ofRows
private theorem box36647_4_gram376_run40_eq : (box36647_4_gram376_run32.bind (run row36647Orientation.signs 8 0x87323210876531844372769185413210)) = box36647_4_gram376_run40 := by decide +kernel

private theorem box36647_4_gram376_run : box36647_4_gram375_left.bind (run row36647Orientation.signs 48 0x8732321087653184437276918541321081a93197716593a17691a96191a4715474923120321092a642a67496a475a765a7917691a9617451425131207165216561846152769181a921a691a46184a96481a982a6a49691a47694a96498648654) = box36647_4_gram376_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x8732321087653184437276918541321081a93197716593a17691a96191a4715474923120321092a642a67496a475a765a7917691a9617451425131207165216561846152769181a921a691a46184a96481a982a6a49691a47694a96498648654 box36647_4_gram376_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x8732321087653184437276918541321081a93197716593a17691a96191a4715474923120321092a642a67496a475a765a7917691a9617451425131207165216561846152769181a921a691a46184a964 box36647_4_gram376_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x8732321087653184437276918541321081a93197716593a17691a96191a4715474923120321092a642a67496a475a765a7917691a96174514251312071652165 box36647_4_gram376_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x8732321087653184437276918541321081a93197716593a17691a96191a4715474923120321092a642a67496a475a765 box36647_4_gram376_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x8732321087653184437276918541321081a93197716593a17691a96191a47154 box36647_4_gram376_run32_eq (box36647_4_gram376_run40_eq)))))

def box36647_4_gram376 : Tree 11 := .close 48 0x8732321087653184437276918541321081a93197716593a17691a96191a4715474923120321092a642a67496a475a765a7917691a9617451425131207165216561846152769181a921a691a46184a96481a982a6a49691a47694a96498648654
private theorem box36647_4_gram376_checked : box36647_4_gram376.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram375_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram376_run (by decide +kernel)

private def box36647_4_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram375_right.bind (run row36647Orientation.signs 8 0x32515320312032105397319795a6716593a17691a96150213120321071652165916461527691312021a6618481a991a47694a9649864))).map Grid.toRows)
private def box36647_4_gram377_run0 : Option (Grid 11) := box36647_4_gram377_run0Rows.map Grid.ofRows
private theorem box36647_4_gram377_run0_eq : (box36647_4_gram375_right.bind (run row36647Orientation.signs 8 0x32515320312032105397319795a6716593a17691a96150213120321071652165916461527691312021a6618481a991a47694a9649864)) = box36647_4_gram377_run0 := by decide +kernel

private def box36647_4_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram377_run0.bind (run row36647Orientation.signs 8 0x32515320312032105397319795a6716593a17691a96150213120321071652165916461527691))).map Grid.toRows)
private def box36647_4_gram377_run8 : Option (Grid 11) := box36647_4_gram377_run8Rows.map Grid.ofRows
private theorem box36647_4_gram377_run8_eq : (box36647_4_gram377_run0.bind (run row36647Orientation.signs 8 0x32515320312032105397319795a6716593a17691a96150213120321071652165916461527691)) = box36647_4_gram377_run8 := by decide +kernel

private def box36647_4_gram377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram377_run8.bind (run row36647Orientation.signs 8 0x32515320312032105397319795a6716593a17691a961))).map Grid.toRows)
private def box36647_4_gram377_run16 : Option (Grid 11) := box36647_4_gram377_run16Rows.map Grid.ofRows
private theorem box36647_4_gram377_run16_eq : (box36647_4_gram377_run8.bind (run row36647Orientation.signs 8 0x32515320312032105397319795a6716593a17691a961)) = box36647_4_gram377_run16 := by decide +kernel

private def box36647_4_gram377_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram377_run16.bind (run row36647Orientation.signs 3 0x325153203120))).map Grid.toRows)
private def box36647_4_gram377_run24 : Option (Grid 11) := box36647_4_gram377_run24Rows.map Grid.ofRows
private theorem box36647_4_gram377_run24_eq : (box36647_4_gram377_run16.bind (run row36647Orientation.signs 3 0x325153203120)) = box36647_4_gram377_run24 := by decide +kernel

private theorem box36647_4_gram377_run : box36647_4_gram375_right.bind (run row36647Orientation.signs 27 0x32515320312032105397319795a6716593a17691a96150213120321071652165916461527691312021a6618481a991a47694a9649864) = box36647_4_gram377_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x32515320312032105397319795a6716593a17691a96150213120321071652165916461527691312021a6618481a991a47694a9649864 box36647_4_gram377_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x32515320312032105397319795a6716593a17691a96150213120321071652165916461527691 box36647_4_gram377_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x32515320312032105397319795a6716593a17691a961 box36647_4_gram377_run16_eq (box36647_4_gram377_run24_eq)))

def box36647_4_gram377 : Tree 11 := .close 27 0x32515320312032105397319795a6716593a17691a96150213120321071652165916461527691312021a6618481a991a47694a9649864
private theorem box36647_4_gram377_checked : box36647_4_gram377.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram375_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram377_run (by decide +kernel)

def box36647_4_gram375 : Tree 11 := .split 2 0xa2656152 4 6 (-170735203596236) box36647_4_gram376 box36647_4_gram377
private theorem box36647_4_gram375_checked : box36647_4_gram375.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram374_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram375_run box36647_4_gram375_left_eq box36647_4_gram375_right_eq box36647_4_gram376_checked box36647_4_gram377_checked

private def box36647_4_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram374_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_4_gram378_run0 : Option (Grid 11) := box36647_4_gram378_run0Rows.map Grid.ofRows
private theorem box36647_4_gram378_run0_eq : (box36647_4_gram374_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_4_gram378_run0 := by decide +kernel

private theorem box36647_4_gram378_run : box36647_4_gram374_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_4_gram378_run0 :=
  box36647_4_gram378_run0_eq

private def box36647_4_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram378_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram378_left : Option (Grid 11) := box36647_4_gram378_leftRows.map Grid.ofRows
private theorem box36647_4_gram378_left_eq : splitChild? row36647Orientation.signs box36647_4_gram378_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram378_left := by decide +kernel

private def box36647_4_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram378_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram378_right : Option (Grid 11) := box36647_4_gram378_rightRows.map Grid.ofRows
private theorem box36647_4_gram378_right_eq : splitChild? row36647Orientation.signs box36647_4_gram378_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram378_right := by decide +kernel

private def box36647_4_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram378_left.bind (run row36647Orientation.signs 8 0x749676a5a7857694748287323210317671546372769163a8749671547691a391a961854181a9749691a471549372769132107496927672a5a475a76582547154a7917691a961425131203210749621656184715461527691312081a921a6749691a476946184a964715481a982a6a496746591a4a96498648654))).map Grid.toRows)
private def box36647_4_gram379_run0 : Option (Grid 11) := box36647_4_gram379_run0Rows.map Grid.ofRows
private theorem box36647_4_gram379_run0_eq : (box36647_4_gram378_left.bind (run row36647Orientation.signs 8 0x749676a5a7857694748287323210317671546372769163a8749671547691a391a961854181a9749691a471549372769132107496927672a5a475a76582547154a7917691a961425131203210749621656184715461527691312081a921a6749691a476946184a964715481a982a6a496746591a4a96498648654)) = box36647_4_gram379_run0 := by decide +kernel

private def box36647_4_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram379_run0.bind (run row36647Orientation.signs 8 0x749676a5a7857694748287323210317671546372769163a8749671547691a391a961854181a9749691a471549372769132107496927672a5a475a76582547154a7917691a961425131203210749621656184715461527691312081a921a6749691a476946184a9647154))).map Grid.toRows)
private def box36647_4_gram379_run8 : Option (Grid 11) := box36647_4_gram379_run8Rows.map Grid.ofRows
private theorem box36647_4_gram379_run8_eq : (box36647_4_gram379_run0.bind (run row36647Orientation.signs 8 0x749676a5a7857694748287323210317671546372769163a8749671547691a391a961854181a9749691a471549372769132107496927672a5a475a76582547154a7917691a961425131203210749621656184715461527691312081a921a6749691a476946184a9647154)) = box36647_4_gram379_run8 := by decide +kernel

private def box36647_4_gram379_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram379_run8.bind (run row36647Orientation.signs 8 0x749676a5a7857694748287323210317671546372769163a8749671547691a391a961854181a9749691a471549372769132107496927672a5a475a76582547154a7917691a9614251312032107496216561847154615276913120))).map Grid.toRows)
private def box36647_4_gram379_run16 : Option (Grid 11) := box36647_4_gram379_run16Rows.map Grid.ofRows
private theorem box36647_4_gram379_run16_eq : (box36647_4_gram379_run8.bind (run row36647Orientation.signs 8 0x749676a5a7857694748287323210317671546372769163a8749671547691a391a961854181a9749691a471549372769132107496927672a5a475a76582547154a7917691a9614251312032107496216561847154615276913120)) = box36647_4_gram379_run16 := by decide +kernel

private def box36647_4_gram379_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram379_run16.bind (run row36647Orientation.signs 8 0x749676a5a7857694748287323210317671546372769163a8749671547691a391a961854181a9749691a471549372769132107496927672a5a475a76582547154a7917691a96142513120))).map Grid.toRows)
private def box36647_4_gram379_run24 : Option (Grid 11) := box36647_4_gram379_run24Rows.map Grid.ofRows
private theorem box36647_4_gram379_run24_eq : (box36647_4_gram379_run16.bind (run row36647Orientation.signs 8 0x749676a5a7857694748287323210317671546372769163a8749671547691a391a961854181a9749691a471549372769132107496927672a5a475a76582547154a7917691a96142513120)) = box36647_4_gram379_run24 := by decide +kernel

private def box36647_4_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram379_run24.bind (run row36647Orientation.signs 8 0x749676a5a7857694748287323210317671546372769163a8749671547691a391a961854181a9749691a471549372769132107496927672a5a475))).map Grid.toRows)
private def box36647_4_gram379_run32 : Option (Grid 11) := box36647_4_gram379_run32Rows.map Grid.ofRows
private theorem box36647_4_gram379_run32_eq : (box36647_4_gram379_run24.bind (run row36647Orientation.signs 8 0x749676a5a7857694748287323210317671546372769163a8749671547691a391a961854181a9749691a471549372769132107496927672a5a475)) = box36647_4_gram379_run32 := by decide +kernel

private def box36647_4_gram379_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram379_run32.bind (run row36647Orientation.signs 8 0x749676a5a7857694748287323210317671546372769163a8749671547691a391a961854181a9749691a4))).map Grid.toRows)
private def box36647_4_gram379_run40 : Option (Grid 11) := box36647_4_gram379_run40Rows.map Grid.ofRows
private theorem box36647_4_gram379_run40_eq : (box36647_4_gram379_run32.bind (run row36647Orientation.signs 8 0x749676a5a7857694748287323210317671546372769163a8749671547691a391a961854181a9749691a4)) = box36647_4_gram379_run40 := by decide +kernel

private def box36647_4_gram379_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram379_run40.bind (run row36647Orientation.signs 8 0x749676a5a7857694748287323210317671546372769163a87496))).map Grid.toRows)
private def box36647_4_gram379_run48 : Option (Grid 11) := box36647_4_gram379_run48Rows.map Grid.ofRows
private theorem box36647_4_gram379_run48_eq : (box36647_4_gram379_run40.bind (run row36647Orientation.signs 8 0x749676a5a7857694748287323210317671546372769163a87496)) = box36647_4_gram379_run48 := by decide +kernel

private def box36647_4_gram379_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram379_run48.bind (run row36647Orientation.signs 5 0x749676a5a78576947482))).map Grid.toRows)
private def box36647_4_gram379_run56 : Option (Grid 11) := box36647_4_gram379_run56Rows.map Grid.ofRows
private theorem box36647_4_gram379_run56_eq : (box36647_4_gram379_run48.bind (run row36647Orientation.signs 5 0x749676a5a78576947482)) = box36647_4_gram379_run56 := by decide +kernel

private theorem box36647_4_gram379_run : box36647_4_gram378_left.bind (run row36647Orientation.signs 61 0x749676a5a7857694748287323210317671546372769163a8749671547691a391a961854181a9749691a471549372769132107496927672a5a475a76582547154a7917691a961425131203210749621656184715461527691312081a921a6749691a476946184a964715481a982a6a496746591a4a96498648654) = box36647_4_gram379_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x749676a5a7857694748287323210317671546372769163a8749671547691a391a961854181a9749691a471549372769132107496927672a5a475a76582547154a7917691a961425131203210749621656184715461527691312081a921a6749691a476946184a964715481a982a6a496746591a4a96498648654 box36647_4_gram379_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x749676a5a7857694748287323210317671546372769163a8749671547691a391a961854181a9749691a471549372769132107496927672a5a475a76582547154a7917691a961425131203210749621656184715461527691312081a921a6749691a476946184a9647154 box36647_4_gram379_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x749676a5a7857694748287323210317671546372769163a8749671547691a391a961854181a9749691a471549372769132107496927672a5a475a76582547154a7917691a9614251312032107496216561847154615276913120 box36647_4_gram379_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x749676a5a7857694748287323210317671546372769163a8749671547691a391a961854181a9749691a471549372769132107496927672a5a475a76582547154a7917691a96142513120 box36647_4_gram379_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x749676a5a7857694748287323210317671546372769163a8749671547691a391a961854181a9749691a471549372769132107496927672a5a475 box36647_4_gram379_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x749676a5a7857694748287323210317671546372769163a8749671547691a391a961854181a9749691a4 box36647_4_gram379_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x749676a5a7857694748287323210317671546372769163a87496 box36647_4_gram379_run48_eq (box36647_4_gram379_run56_eq)))))))

def box36647_4_gram379 : Tree 11 := .close 61 0x749676a5a7857694748287323210317671546372769163a8749671547691a391a961854181a9749691a471549372769132107496927672a5a475a76582547154a7917691a961425131203210749621656184715461527691312081a921a6749691a476946184a964715481a982a6a496746591a4a96498648654
private theorem box36647_4_gram379_checked : box36647_4_gram379.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram378_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram379_run (by decide +kernel)

private def box36647_4_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram378_right.bind (run row36647Orientation.signs 8 0x32513120321053973297319795a69276716593a17691a9613120321072a5716591a4a7917691a961a4613120216561849164615281a921a9927691a476946194a9649864))).map Grid.toRows)
private def box36647_4_gram380_run0 : Option (Grid 11) := box36647_4_gram380_run0Rows.map Grid.ofRows
private theorem box36647_4_gram380_run0_eq : (box36647_4_gram378_right.bind (run row36647Orientation.signs 8 0x32513120321053973297319795a69276716593a17691a9613120321072a5716591a4a7917691a961a4613120216561849164615281a921a9927691a476946194a9649864)) = box36647_4_gram380_run0 := by decide +kernel

private def box36647_4_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram380_run0.bind (run row36647Orientation.signs 8 0x32513120321053973297319795a69276716593a17691a9613120321072a5716591a4a7917691a961a46131202165618491646152))).map Grid.toRows)
private def box36647_4_gram380_run8 : Option (Grid 11) := box36647_4_gram380_run8Rows.map Grid.ofRows
private theorem box36647_4_gram380_run8_eq : (box36647_4_gram380_run0.bind (run row36647Orientation.signs 8 0x32513120321053973297319795a69276716593a17691a9613120321072a5716591a4a7917691a961a46131202165618491646152)) = box36647_4_gram380_run8 := by decide +kernel

private def box36647_4_gram380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram380_run8.bind (run row36647Orientation.signs 8 0x32513120321053973297319795a69276716593a17691a9613120321072a5716591a4a791))).map Grid.toRows)
private def box36647_4_gram380_run16 : Option (Grid 11) := box36647_4_gram380_run16Rows.map Grid.ofRows
private theorem box36647_4_gram380_run16_eq : (box36647_4_gram380_run8.bind (run row36647Orientation.signs 8 0x32513120321053973297319795a69276716593a17691a9613120321072a5716591a4a791)) = box36647_4_gram380_run16 := by decide +kernel

private def box36647_4_gram380_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram380_run16.bind (run row36647Orientation.signs 8 0x32513120321053973297319795a69276716593a1))).map Grid.toRows)
private def box36647_4_gram380_run24 : Option (Grid 11) := box36647_4_gram380_run24Rows.map Grid.ofRows
private theorem box36647_4_gram380_run24_eq : (box36647_4_gram380_run16.bind (run row36647Orientation.signs 8 0x32513120321053973297319795a69276716593a1)) = box36647_4_gram380_run24 := by decide +kernel

private def box36647_4_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram380_run24.bind (run row36647Orientation.signs 2 0x32513120))).map Grid.toRows)
private def box36647_4_gram380_run32 : Option (Grid 11) := box36647_4_gram380_run32Rows.map Grid.ofRows
private theorem box36647_4_gram380_run32_eq : (box36647_4_gram380_run24.bind (run row36647Orientation.signs 2 0x32513120)) = box36647_4_gram380_run32 := by decide +kernel

private theorem box36647_4_gram380_run : box36647_4_gram378_right.bind (run row36647Orientation.signs 34 0x32513120321053973297319795a69276716593a17691a9613120321072a5716591a4a7917691a961a4613120216561849164615281a921a9927691a476946194a9649864) = box36647_4_gram380_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x32513120321053973297319795a69276716593a17691a9613120321072a5716591a4a7917691a961a4613120216561849164615281a921a9927691a476946194a9649864 box36647_4_gram380_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x32513120321053973297319795a69276716593a17691a9613120321072a5716591a4a7917691a961a46131202165618491646152 box36647_4_gram380_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x32513120321053973297319795a69276716593a17691a9613120321072a5716591a4a791 box36647_4_gram380_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x32513120321053973297319795a69276716593a1 box36647_4_gram380_run24_eq (box36647_4_gram380_run32_eq))))

def box36647_4_gram380 : Tree 11 := .close 34 0x32513120321053973297319795a69276716593a17691a9613120321072a5716591a4a7917691a961a4613120216561849164615281a921a9927691a476946194a9649864
private theorem box36647_4_gram380_checked : box36647_4_gram380.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram378_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram380_run (by decide +kernel)

def box36647_4_gram378 : Tree 11 := .split 1 0xa265 4 6 (-170735203596236) box36647_4_gram379 box36647_4_gram380
private theorem box36647_4_gram378_checked : box36647_4_gram378.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram374_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram378_run box36647_4_gram378_left_eq box36647_4_gram378_right_eq box36647_4_gram379_checked box36647_4_gram380_checked

def box36647_4_gram374 : Tree 11 := .split 3 0x915471547451 5 6 (68207780939866) box36647_4_gram375 box36647_4_gram378
private theorem box36647_4_gram374_checked : box36647_4_gram374.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram373_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram374_run box36647_4_gram374_left_eq box36647_4_gram374_right_eq box36647_4_gram375_checked box36647_4_gram378_checked

private def box36647_4_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram373_right.bind (run row36647Orientation.signs 8 0x749661847154769164a9749671547691a961745171547496769191a4618471546152a961745181a921a991a461847154a96181a9927691a476946184a961745181a982a691a46194a9649864865491547154a45174519541))).map Grid.toRows)
private def box36647_4_gram381_run0 : Option (Grid 11) := box36647_4_gram381_run0Rows.map Grid.ofRows
private theorem box36647_4_gram381_run0_eq : (box36647_4_gram373_right.bind (run row36647Orientation.signs 8 0x749661847154769164a9749671547691a961745171547496769191a4618471546152a961745181a921a991a461847154a96181a9927691a476946184a961745181a982a691a46194a9649864865491547154a45174519541)) = box36647_4_gram381_run0 := by decide +kernel

private def box36647_4_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram381_run0.bind (run row36647Orientation.signs 8 0x749661847154769164a9749671547691a961745171547496769191a4618471546152a961745181a921a991a461847154a96181a9927691a476946184a961745181a982a691a46194))).map Grid.toRows)
private def box36647_4_gram381_run8 : Option (Grid 11) := box36647_4_gram381_run8Rows.map Grid.ofRows
private theorem box36647_4_gram381_run8_eq : (box36647_4_gram381_run0.bind (run row36647Orientation.signs 8 0x749661847154769164a9749671547691a961745171547496769191a4618471546152a961745181a921a991a461847154a96181a9927691a476946184a961745181a982a691a46194)) = box36647_4_gram381_run8 := by decide +kernel

private def box36647_4_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram381_run8.bind (run row36647Orientation.signs 8 0x749661847154769164a9749671547691a961745171547496769191a4618471546152a961745181a921a991a461847154a96181a9927691a4))).map Grid.toRows)
private def box36647_4_gram381_run16 : Option (Grid 11) := box36647_4_gram381_run16Rows.map Grid.ofRows
private theorem box36647_4_gram381_run16_eq : (box36647_4_gram381_run8.bind (run row36647Orientation.signs 8 0x749661847154769164a9749671547691a961745171547496769191a4618471546152a961745181a921a991a461847154a96181a9927691a4)) = box36647_4_gram381_run16 := by decide +kernel

private def box36647_4_gram381_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram381_run16.bind (run row36647Orientation.signs 8 0x749661847154769164a9749671547691a961745171547496769191a4618471546152a961745181a9))).map Grid.toRows)
private def box36647_4_gram381_run24 : Option (Grid 11) := box36647_4_gram381_run24Rows.map Grid.ofRows
private theorem box36647_4_gram381_run24_eq : (box36647_4_gram381_run16.bind (run row36647Orientation.signs 8 0x749661847154769164a9749671547691a961745171547496769191a4618471546152a961745181a9)) = box36647_4_gram381_run24 := by decide +kernel

private def box36647_4_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram381_run24.bind (run row36647Orientation.signs 8 0x749661847154769164a9749671547691a961745171547496))).map Grid.toRows)
private def box36647_4_gram381_run32 : Option (Grid 11) := box36647_4_gram381_run32Rows.map Grid.ofRows
private theorem box36647_4_gram381_run32_eq : (box36647_4_gram381_run24.bind (run row36647Orientation.signs 8 0x749661847154769164a9749671547691a961745171547496)) = box36647_4_gram381_run32 := by decide +kernel

private def box36647_4_gram381_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram381_run32.bind (run row36647Orientation.signs 4 0x7496618471547691))).map Grid.toRows)
private def box36647_4_gram381_run40 : Option (Grid 11) := box36647_4_gram381_run40Rows.map Grid.ofRows
private theorem box36647_4_gram381_run40_eq : (box36647_4_gram381_run32.bind (run row36647Orientation.signs 4 0x7496618471547691)) = box36647_4_gram381_run40 := by decide +kernel

private theorem box36647_4_gram381_run : box36647_4_gram373_right.bind (run row36647Orientation.signs 44 0x749661847154769164a9749671547691a961745171547496769191a4618471546152a961745181a921a991a461847154a96181a9927691a476946184a961745181a982a691a46194a9649864865491547154a45174519541) = box36647_4_gram381_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x749661847154769164a9749671547691a961745171547496769191a4618471546152a961745181a921a991a461847154a96181a9927691a476946184a961745181a982a691a46194a9649864865491547154a45174519541 box36647_4_gram381_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x749661847154769164a9749671547691a961745171547496769191a4618471546152a961745181a921a991a461847154a96181a9927691a476946184a961745181a982a691a46194 box36647_4_gram381_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x749661847154769164a9749671547691a961745171547496769191a4618471546152a961745181a921a991a461847154a96181a9927691a4 box36647_4_gram381_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x749661847154769164a9749671547691a961745171547496769191a4618471546152a961745181a9 box36647_4_gram381_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x749661847154769164a9749671547691a961745171547496 box36647_4_gram381_run32_eq (box36647_4_gram381_run40_eq)))))

private def box36647_4_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram381_run40 0 0 5 6 (68207780939866) false).map Grid.toRows)
private def box36647_4_gram381_left : Option (Grid 11) := box36647_4_gram381_leftRows.map Grid.ofRows
private theorem box36647_4_gram381_left_eq : splitChild? row36647Orientation.signs box36647_4_gram381_run40 0 0 5 6 (68207780939866) false = box36647_4_gram381_left := by decide +kernel

private def box36647_4_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram381_run40 0 0 5 6 (68207780939866) true).map Grid.toRows)
private def box36647_4_gram381_right : Option (Grid 11) := box36647_4_gram381_rightRows.map Grid.ofRows
private theorem box36647_4_gram381_right_eq : splitChild? row36647Orientation.signs box36647_4_gram381_run40 0 0 5 6 (68207780939866) true = box36647_4_gram381_right := by decide +kernel

private def box36647_4_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram381_left.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691927174515041312064a9a4757165216591a47691a9617451a475716591a4618440a17691745164a992a6a475716591a46184a0627691a961745164a9a475716591a461847691745164a9a47571657691a9617451a265716561526052a7917691))).map Grid.toRows)
private def box36647_4_gram382_run0 : Option (Grid 11) := box36647_4_gram382_run0Rows.map Grid.ofRows
private theorem box36647_4_gram382_run0_eq : (box36647_4_gram381_left.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691927174515041312064a9a4757165216591a47691a9617451a475716591a4618440a17691745164a992a6a475716591a46184a0627691a961745164a9a475716591a461847691745164a9a47571657691a9617451a265716561526052a7917691)) = box36647_4_gram382_run0 := by decide +kernel

private def box36647_4_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram382_run0.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691927174515041312064a9a4757165216591a47691a9617451a475716591a4618440a17691745164a992a6a475716591a46184a0627691a961745164a9a475716591a461847691745164a9a47571657691))).map Grid.toRows)
private def box36647_4_gram382_run8 : Option (Grid 11) := box36647_4_gram382_run8Rows.map Grid.ofRows
private theorem box36647_4_gram382_run8_eq : (box36647_4_gram382_run0.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691927174515041312064a9a4757165216591a47691a9617451a475716591a4618440a17691745164a992a6a475716591a46184a0627691a961745164a9a475716591a461847691745164a9a47571657691)) = box36647_4_gram382_run8 := by decide +kernel

private def box36647_4_gram382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram382_run8.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691927174515041312064a9a4757165216591a47691a9617451a475716591a4618440a17691745164a992a6a475716591a46184a0627691a961745164a9a4757165))).map Grid.toRows)
private def box36647_4_gram382_run16 : Option (Grid 11) := box36647_4_gram382_run16Rows.map Grid.ofRows
private theorem box36647_4_gram382_run16_eq : (box36647_4_gram382_run8.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691927174515041312064a9a4757165216591a47691a9617451a475716591a4618440a17691745164a992a6a475716591a46184a0627691a961745164a9a4757165)) = box36647_4_gram382_run16 := by decide +kernel

private def box36647_4_gram382_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram382_run16.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691927174515041312064a9a4757165216591a47691a9617451a475716591a4618440a17691745164a992a6a475716591a4))).map Grid.toRows)
private def box36647_4_gram382_run24 : Option (Grid 11) := box36647_4_gram382_run24Rows.map Grid.ofRows
private theorem box36647_4_gram382_run24_eq : (box36647_4_gram382_run16.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691927174515041312064a9a4757165216591a47691a9617451a475716591a4618440a17691745164a992a6a475716591a4)) = box36647_4_gram382_run24 := by decide +kernel

private def box36647_4_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram382_run24.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691927174515041312064a9a4757165216591a47691a9617451a475716591a46184))).map Grid.toRows)
private def box36647_4_gram382_run32 : Option (Grid 11) := box36647_4_gram382_run32Rows.map Grid.ofRows
private theorem box36647_4_gram382_run32_eq : (box36647_4_gram382_run24.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691927174515041312064a9a4757165216591a47691a9617451a475716591a46184)) = box36647_4_gram382_run32 := by decide +kernel

private def box36647_4_gram382_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram382_run32.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691927174515041312064a9a47571652165))).map Grid.toRows)
private def box36647_4_gram382_run40 : Option (Grid 11) := box36647_4_gram382_run40Rows.map Grid.ofRows
private theorem box36647_4_gram382_run40_eq : (box36647_4_gram382_run32.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691927174515041312064a9a47571652165)) = box36647_4_gram382_run40 := by decide +kernel

private def box36647_4_gram382_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram382_run40.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691))).map Grid.toRows)
private def box36647_4_gram382_run48 : Option (Grid 11) := box36647_4_gram382_run48Rows.map Grid.ofRows
private theorem box36647_4_gram382_run48_eq : (box36647_4_gram382_run40.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691)) = box36647_4_gram382_run48 := by decide +kernel

private def box36647_4_gram382_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram382_run48.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165))).map Grid.toRows)
private def box36647_4_gram382_run56 : Option (Grid 11) := box36647_4_gram382_run56Rows.map Grid.ofRows
private theorem box36647_4_gram382_run56_eq : (box36647_4_gram382_run48.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165)) = box36647_4_gram382_run56 := by decide +kernel

private def box36647_4_gram382_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram382_run56.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a961745142513120))).map Grid.toRows)
private def box36647_4_gram382_run64 : Option (Grid 11) := box36647_4_gram382_run64Rows.map Grid.ofRows
private theorem box36647_4_gram382_run64_eq : (box36647_4_gram382_run56.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a961745142513120)) = box36647_4_gram382_run64 := by decide +kernel

private def box36647_4_gram382_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram382_run64.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184))).map Grid.toRows)
private def box36647_4_gram382_run72 : Option (Grid 11) := box36647_4_gram382_run72Rows.map Grid.ofRows
private theorem box36647_4_gram382_run72_eq : (box36647_4_gram382_run64.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184)) = box36647_4_gram382_run72 := by decide +kernel

private def box36647_4_gram382_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram382_run72.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a9))).map Grid.toRows)
private def box36647_4_gram382_run80 : Option (Grid 11) := box36647_4_gram382_run80Rows.map Grid.ofRows
private theorem box36647_4_gram382_run80_eq : (box36647_4_gram382_run72.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a9)) = box36647_4_gram382_run80 := by decide +kernel

private def box36647_4_gram382_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram382_run80.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a46184))).map Grid.toRows)
private def box36647_4_gram382_run88 : Option (Grid 11) := box36647_4_gram382_run88Rows.map Grid.ofRows
private theorem box36647_4_gram382_run88_eq : (box36647_4_gram382_run80.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a46184)) = box36647_4_gram382_run88 := by decide +kernel

private def box36647_4_gram382_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram382_run88.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a461848254637276913210))).map Grid.toRows)
private def box36647_4_gram382_run96 : Option (Grid 11) := box36647_4_gram382_run96Rows.map Grid.ofRows
private theorem box36647_4_gram382_run96_eq : (box36647_4_gram382_run88.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a63176638587657165216591a461848254637276913210)) = box36647_4_gram382_run96 := by decide +kernel

private def box36647_4_gram382_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram382_run96.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a6317663858765))).map Grid.toRows)
private def box36647_4_gram382_run104 : Option (Grid 11) := box36647_4_gram382_run104Rows.map Grid.ofRows
private theorem box36647_4_gram382_run104_eq : (box36647_4_gram382_run96.bind (run row36647Orientation.signs 8 0x9864649398734382937263724372873293613120321092a6317663858765)) = box36647_4_gram382_run104 := by decide +kernel

private def box36647_4_gram382_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram382_run104.bind (run row36647Orientation.signs 7 0x9864649398734382937263724372))).map Grid.toRows)
private def box36647_4_gram382_run112 : Option (Grid 11) := box36647_4_gram382_run112Rows.map Grid.ofRows
private theorem box36647_4_gram382_run112_eq : (box36647_4_gram382_run104.bind (run row36647Orientation.signs 7 0x9864649398734382937263724372)) = box36647_4_gram382_run112 := by decide +kernel

private theorem box36647_4_gram382_run : box36647_4_gram381_left.bind (run row36647Orientation.signs 119 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691927174515041312064a9a4757165216591a47691a9617451a475716591a4618440a17691745164a992a6a475716591a46184a0627691a961745164a9a475716591a461847691745164a9a47571657691a9617451a265716561526052a7917691) = box36647_4_gram382_run112 :=
  run_from_eq row36647Orientation.signs 8 111 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691927174515041312064a9a4757165216591a47691a9617451a475716591a4618440a17691745164a992a6a475716591a46184a0627691a961745164a9a475716591a461847691745164a9a47571657691a9617451a265716561526052a7917691 box36647_4_gram382_run0_eq (run_from_eq row36647Orientation.signs 8 103 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691927174515041312064a9a4757165216591a47691a9617451a475716591a4618440a17691745164a992a6a475716591a46184a0627691a961745164a9a475716591a461847691745164a9a47571657691 box36647_4_gram382_run8_eq (run_from_eq row36647Orientation.signs 8 95 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691927174515041312064a9a4757165216591a47691a9617451a475716591a4618440a17691745164a992a6a475716591a46184a0627691a961745164a9a4757165 box36647_4_gram382_run16_eq (run_from_eq row36647Orientation.signs 8 87 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691927174515041312064a9a4757165216591a47691a9617451a475716591a4618440a17691745164a992a6a475716591a4 box36647_4_gram382_run24_eq (run_from_eq row36647Orientation.signs 8 79 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691927174515041312064a9a4757165216591a47691a9617451a475716591a46184 box36647_4_gram382_run32_eq (run_from_eq row36647Orientation.signs 8 71 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691927174515041312064a9a47571652165 box36647_4_gram382_run40_eq (run_from_eq row36647Orientation.signs 8 63 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691 box36647_4_gram382_run48_eq (run_from_eq row36647Orientation.signs 8 55 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165 box36647_4_gram382_run56_eq (run_from_eq row36647Orientation.signs 8 47 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a961745142513120 box36647_4_gram382_run64_eq (run_from_eq row36647Orientation.signs 8 39 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184 box36647_4_gram382_run72_eq (run_from_eq row36647Orientation.signs 8 31 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a9 box36647_4_gram382_run80_eq (run_from_eq row36647Orientation.signs 8 23 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a46184 box36647_4_gram382_run88_eq (run_from_eq row36647Orientation.signs 8 15 0x9864649398734382937263724372873293613120321092a63176638587657165216591a461848254637276913210 box36647_4_gram382_run96_eq (run_from_eq row36647Orientation.signs 8 7 0x9864649398734382937263724372873293613120321092a6317663858765 box36647_4_gram382_run104_eq (box36647_4_gram382_run112_eq))))))))))))))

def box36647_4_gram382 : Tree 11 := .close 119 0x9864649398734382937263724372873293613120321092a63176638587657165216591a46184825463727691321064a953763176a4757165216591a4618463727691745142518541327064a981a963a872a5a475a7657165216591a46184704240a17691a391a96174514251312064a9539795a674964296a475a7657165216591a461849864a062605293a17691927174515041312064a9a4757165216591a47691a9617451a475716591a4618440a17691745164a992a6a475716591a46184a0627691a961745164a9a475716591a461847691745164a9a47571657691a9617451a265716561526052a7917691
private theorem box36647_4_gram382_checked : box36647_4_gram382.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram381_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram382_run (by decide +kernel)

private def box36647_4_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram381_right.bind (run row36647Orientation.signs 8 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251321064a963a874969276428561842184715493727691a391a961425185413120321064a981a921a974969276428591a46184986471547691a9618541312064a981a921a982a6749672a5a4757465a2659864865471546152a7917691a9617451))).map Grid.toRows)
private def box36647_4_gram383_run0 : Option (Grid 11) := box36647_4_gram383_run0Rows.map Grid.ofRows
private theorem box36647_4_gram383_run0_eq : (box36647_4_gram381_right.bind (run row36647Orientation.signs 8 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251321064a963a874969276428561842184715493727691a391a961425185413120321064a981a921a974969276428591a46184986471547691a9618541312064a981a921a982a6749672a5a4757465a2659864865471546152a7917691a9617451)) = box36647_4_gram383_run0 := by decide +kernel

private def box36647_4_gram383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram383_run0.bind (run row36647Orientation.signs 8 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251321064a963a874969276428561842184715493727691a391a961425185413120321064a981a921a974969276428591a46184986471547691a9618541312064a981a921a982a6749672a5a4757465a265))).map Grid.toRows)
private def box36647_4_gram383_run8 : Option (Grid 11) := box36647_4_gram383_run8Rows.map Grid.ofRows
private theorem box36647_4_gram383_run8_eq : (box36647_4_gram383_run0.bind (run row36647Orientation.signs 8 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251321064a963a874969276428561842184715493727691a391a961425185413120321064a981a921a974969276428591a46184986471547691a9618541312064a981a921a982a6749672a5a4757465a265)) = box36647_4_gram383_run8 := by decide +kernel

private def box36647_4_gram383_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram383_run8.bind (run row36647Orientation.signs 8 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251321064a963a874969276428561842184715493727691a391a961425185413120321064a981a921a974969276428591a46184986471547691a9618541312064a9))).map Grid.toRows)
private def box36647_4_gram383_run16 : Option (Grid 11) := box36647_4_gram383_run16Rows.map Grid.ofRows
private theorem box36647_4_gram383_run16_eq : (box36647_4_gram383_run8.bind (run row36647Orientation.signs 8 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251321064a963a874969276428561842184715493727691a391a961425185413120321064a981a921a974969276428591a46184986471547691a9618541312064a9)) = box36647_4_gram383_run16 := by decide +kernel

private def box36647_4_gram383_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram383_run16.bind (run row36647Orientation.signs 8 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251321064a963a874969276428561842184715493727691a391a961425185413120321064a981a921a974969276428591a4))).map Grid.toRows)
private def box36647_4_gram383_run24 : Option (Grid 11) := box36647_4_gram383_run24Rows.map Grid.ofRows
private theorem box36647_4_gram383_run24_eq : (box36647_4_gram383_run16.bind (run row36647Orientation.signs 8 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251321064a963a874969276428561842184715493727691a391a961425185413120321064a981a921a974969276428591a4)) = box36647_4_gram383_run24 := by decide +kernel

private def box36647_4_gram383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram383_run24.bind (run row36647Orientation.signs 8 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251321064a963a874969276428561842184715493727691a391a961425185413120))).map Grid.toRows)
private def box36647_4_gram383_run32 : Option (Grid 11) := box36647_4_gram383_run32Rows.map Grid.ofRows
private theorem box36647_4_gram383_run32_eq : (box36647_4_gram383_run24.bind (run row36647Orientation.signs 8 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251321064a963a874969276428561842184715493727691a391a961425185413120)) = box36647_4_gram383_run32 := by decide +kernel

private def box36647_4_gram383_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram383_run32.bind (run row36647Orientation.signs 8 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251321064a963a874969276428561842184))).map Grid.toRows)
private def box36647_4_gram383_run40 : Option (Grid 11) := box36647_4_gram383_run40Rows.map Grid.ofRows
private theorem box36647_4_gram383_run40_eq : (box36647_4_gram383_run32.bind (run row36647Orientation.signs 8 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251321064a963a874969276428561842184)) = box36647_4_gram383_run40 := by decide +kernel

private def box36647_4_gram383_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram383_run40.bind (run row36647Orientation.signs 8 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251))).map Grid.toRows)
private def box36647_4_gram383_run48 : Option (Grid 11) := box36647_4_gram383_run48Rows.map Grid.ofRows
private theorem box36647_4_gram383_run48_eq : (box36647_4_gram383_run40.bind (run row36647Orientation.signs 8 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251)) = box36647_4_gram383_run48 := by decide +kernel

private def box36647_4_gram383_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram383_run48.bind (run row36647Orientation.signs 8 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184))).map Grid.toRows)
private def box36647_4_gram383_run56 : Option (Grid 11) := box36647_4_gram383_run56Rows.map Grid.ofRows
private theorem box36647_4_gram383_run56_eq : (box36647_4_gram383_run48.bind (run row36647Orientation.signs 8 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184)) = box36647_4_gram383_run56 := by decide +kernel

private def box36647_4_gram383_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram383_run56.bind (run row36647Orientation.signs 8 0x64934382937263724372321063a831a4218482544382a391))).map Grid.toRows)
private def box36647_4_gram383_run64 : Option (Grid 11) := box36647_4_gram383_run64Rows.map Grid.ofRows
private theorem box36647_4_gram383_run64_eq : (box36647_4_gram383_run56.bind (run row36647Orientation.signs 8 0x64934382937263724372321063a831a4218482544382a391)) = box36647_4_gram383_run64 := by decide +kernel

private def box36647_4_gram383_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram383_run64.bind (run row36647Orientation.signs 4 0x6493438293726372))).map Grid.toRows)
private def box36647_4_gram383_run72 : Option (Grid 11) := box36647_4_gram383_run72Rows.map Grid.ofRows
private theorem box36647_4_gram383_run72_eq : (box36647_4_gram383_run64.bind (run row36647Orientation.signs 4 0x6493438293726372)) = box36647_4_gram383_run72 := by decide +kernel

private theorem box36647_4_gram383_run : box36647_4_gram381_right.bind (run row36647Orientation.signs 76 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251321064a963a874969276428561842184715493727691a391a961425185413120321064a981a921a974969276428591a46184986471547691a9618541312064a981a921a982a6749672a5a4757465a2659864865471546152a7917691a9617451) = box36647_4_gram383_run72 :=
  run_from_eq row36647Orientation.signs 8 68 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251321064a963a874969276428561842184715493727691a391a961425185413120321064a981a921a974969276428591a46184986471547691a9618541312064a981a921a982a6749672a5a4757465a2659864865471546152a7917691a9617451 box36647_4_gram383_run0_eq (run_from_eq row36647Orientation.signs 8 60 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251321064a963a874969276428561842184715493727691a391a961425185413120321064a981a921a974969276428591a46184986471547691a9618541312064a981a921a982a6749672a5a4757465a265 box36647_4_gram383_run8_eq (run_from_eq row36647Orientation.signs 8 52 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251321064a963a874969276428561842184715493727691a391a961425185413120321064a981a921a974969276428591a46184986471547691a9618541312064a9 box36647_4_gram383_run16_eq (run_from_eq row36647Orientation.signs 8 44 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251321064a963a874969276428561842184715493727691a391a961425185413120321064a981a921a974969276428591a4 box36647_4_gram383_run24_eq (run_from_eq row36647Orientation.signs 8 36 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251321064a963a874969276428561842184715493727691a391a961425185413120 box36647_4_gram383_run32_eq (run_from_eq row36647Orientation.signs 8 28 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251321064a963a874969276428561842184 box36647_4_gram383_run40_eq (run_from_eq row36647Orientation.signs 8 20 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251 box36647_4_gram383_run48_eq (run_from_eq row36647Orientation.signs 8 12 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184 box36647_4_gram383_run56_eq (run_from_eq row36647Orientation.signs 8 4 0x64934382937263724372321063a831a4218482544382a391 box36647_4_gram383_run64_eq (box36647_4_gram383_run72_eq)))))))))

def box36647_4_gram383 : Tree 11 := .close 76 0x64934382937263724372321063a831a4218482544382a391a961936142513120321043a831766184218482547154937263727691a3914251321064a963a874969276428561842184715493727691a391a961425185413120321064a981a921a974969276428591a46184986471547691a9618541312064a981a921a982a6749672a5a4757465a2659864865471546152a7917691a9617451
private theorem box36647_4_gram383_checked : box36647_4_gram383.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram381_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram383_run (by decide +kernel)

def box36647_4_gram381 : Tree 11 := .split 44 0x749661847154769164a9749671547691a961745171547496769191a4618471546152a961745181a921a991a461847154a96181a9927691a476946184a961745181a982a691a46194a9649864865491547154a45174519541 5 6 (68207780939866) box36647_4_gram382 box36647_4_gram383
private theorem box36647_4_gram381_checked : box36647_4_gram381.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram373_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram381_run box36647_4_gram381_left_eq box36647_4_gram381_right_eq box36647_4_gram382_checked box36647_4_gram383_checked

def box36647_4_gram373 : Tree 11 := .split 2 0xa2656152 4 5 (170735203596235) box36647_4_gram374 box36647_4_gram381
private theorem box36647_4_gram373_checked : box36647_4_gram373.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram367_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram373_run box36647_4_gram373_left_eq box36647_4_gram373_right_eq box36647_4_gram374_checked box36647_4_gram381_checked

def box36647_4_gram367 : Tree 11 := .split 2 0xa49686a4 5 6 (42575925275774) box36647_4_gram368 box36647_4_gram373
private theorem box36647_4_gram367_checked : box36647_4_gram367.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram366_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram367_run box36647_4_gram367_left_eq box36647_4_gram367_right_eq box36647_4_gram368_checked box36647_4_gram373_checked

private def box36647_4_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram366_right.bind (run row36647Orientation.signs 2 0x6194a964))).map Grid.toRows)
private def box36647_4_gram384_run0 : Option (Grid 11) := box36647_4_gram384_run0Rows.map Grid.ofRows
private theorem box36647_4_gram384_run0_eq : (box36647_4_gram366_right.bind (run row36647Orientation.signs 2 0x6194a964)) = box36647_4_gram384_run0 := by decide +kernel

private theorem box36647_4_gram384_run : box36647_4_gram366_right.bind (run row36647Orientation.signs 2 0x6194a964) = box36647_4_gram384_run0 :=
  box36647_4_gram384_run0_eq

private def box36647_4_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram384_run0 0 0 5 6 (42575925275774) false).map Grid.toRows)
private def box36647_4_gram384_left : Option (Grid 11) := box36647_4_gram384_leftRows.map Grid.ofRows
private theorem box36647_4_gram384_left_eq : splitChild? row36647Orientation.signs box36647_4_gram384_run0 0 0 5 6 (42575925275774) false = box36647_4_gram384_left := by decide +kernel

private def box36647_4_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram384_run0 0 0 5 6 (42575925275774) true).map Grid.toRows)
private def box36647_4_gram384_right : Option (Grid 11) := box36647_4_gram384_rightRows.map Grid.ofRows
private theorem box36647_4_gram384_right_eq : splitChild? row36647Orientation.signs box36647_4_gram384_run0 0 0 5 6 (42575925275774) true = box36647_4_gram384_right := by decide +kernel

private def box36647_4_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram384_left.bind (run row36647Orientation.signs 5 0x65a2a26565a261a5a265))).map Grid.toRows)
private def box36647_4_gram385_run0 : Option (Grid 11) := box36647_4_gram385_run0Rows.map Grid.ofRows
private theorem box36647_4_gram385_run0_eq : (box36647_4_gram384_left.bind (run row36647Orientation.signs 5 0x65a2a26565a261a5a265)) = box36647_4_gram385_run0 := by decide +kernel

private theorem box36647_4_gram385_run : box36647_4_gram384_left.bind (run row36647Orientation.signs 5 0x65a2a26565a261a5a265) = box36647_4_gram385_run0 :=
  box36647_4_gram385_run0_eq

private def box36647_4_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram385_run0 0 0 4 5 (170735203596235) false).map Grid.toRows)
private def box36647_4_gram385_left : Option (Grid 11) := box36647_4_gram385_leftRows.map Grid.ofRows
private theorem box36647_4_gram385_left_eq : splitChild? row36647Orientation.signs box36647_4_gram385_run0 0 0 4 5 (170735203596235) false = box36647_4_gram385_left := by decide +kernel

private def box36647_4_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram385_run0 0 0 4 5 (170735203596235) true).map Grid.toRows)
private def box36647_4_gram385_right : Option (Grid 11) := box36647_4_gram385_rightRows.map Grid.ofRows
private theorem box36647_4_gram385_right_eq : splitChild? row36647Orientation.signs box36647_4_gram385_run0 0 0 4 5 (170735203596235) true = box36647_4_gram385_right := by decide +kernel

private def box36647_4_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram385_left.bind (run row36647Orientation.signs 3 0x619491646154))).map Grid.toRows)
private def box36647_4_gram386_run0 : Option (Grid 11) := box36647_4_gram386_run0Rows.map Grid.ofRows
private theorem box36647_4_gram386_run0_eq : (box36647_4_gram385_left.bind (run row36647Orientation.signs 3 0x619491646154)) = box36647_4_gram386_run0 := by decide +kernel

private theorem box36647_4_gram386_run : box36647_4_gram385_left.bind (run row36647Orientation.signs 3 0x619491646154) = box36647_4_gram386_run0 :=
  box36647_4_gram386_run0_eq

def box36647_4_gram386 : Tree 11 := .close 3 0x619491646154
private theorem box36647_4_gram386_checked : box36647_4_gram386.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram385_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram386_run (by decide +kernel)

private def box36647_4_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram385_right.bind (run row36647Orientation.signs 8 0x654161a4a4616451a4656194916491549541))).map Grid.toRows)
private def box36647_4_gram387_run0 : Option (Grid 11) := box36647_4_gram387_run0Rows.map Grid.ofRows
private theorem box36647_4_gram387_run0_eq : (box36647_4_gram385_right.bind (run row36647Orientation.signs 8 0x654161a4a4616451a4656194916491549541)) = box36647_4_gram387_run0 := by decide +kernel

private def box36647_4_gram387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram387_run0.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_4_gram387_run8 : Option (Grid 11) := box36647_4_gram387_run8Rows.map Grid.ofRows
private theorem box36647_4_gram387_run8_eq : (box36647_4_gram387_run0.bind (run row36647Orientation.signs 1 0x6541)) = box36647_4_gram387_run8 := by decide +kernel

private theorem box36647_4_gram387_run : box36647_4_gram385_right.bind (run row36647Orientation.signs 9 0x654161a4a4616451a4656194916491549541) = box36647_4_gram387_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x654161a4a4616451a4656194916491549541 box36647_4_gram387_run0_eq (box36647_4_gram387_run8_eq)

def box36647_4_gram387 : Tree 11 := .close 9 0x654161a4a4616451a4656194916491549541
private theorem box36647_4_gram387_checked : box36647_4_gram387.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram385_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram387_run (by decide +kernel)

def box36647_4_gram385 : Tree 11 := .split 5 0x65a2a26565a261a5a265 4 5 (170735203596235) box36647_4_gram386 box36647_4_gram387
private theorem box36647_4_gram385_checked : box36647_4_gram385.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram384_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram385_run box36647_4_gram385_left_eq box36647_4_gram385_right_eq box36647_4_gram386_checked box36647_4_gram387_checked

private def box36647_4_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram384_right.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_4_gram388_run0 : Option (Grid 11) := box36647_4_gram388_run0Rows.map Grid.ofRows
private theorem box36647_4_gram388_run0_eq : (box36647_4_gram384_right.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_4_gram388_run0 := by decide +kernel

private theorem box36647_4_gram388_run : box36647_4_gram384_right.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_4_gram388_run0 :=
  box36647_4_gram388_run0_eq

private def box36647_4_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram388_run0 0 0 4 5 (170735203596235) false).map Grid.toRows)
private def box36647_4_gram388_left : Option (Grid 11) := box36647_4_gram388_leftRows.map Grid.ofRows
private theorem box36647_4_gram388_left_eq : splitChild? row36647Orientation.signs box36647_4_gram388_run0 0 0 4 5 (170735203596235) false = box36647_4_gram388_left := by decide +kernel

private def box36647_4_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram388_run0 0 0 4 5 (170735203596235) true).map Grid.toRows)
private def box36647_4_gram388_right : Option (Grid 11) := box36647_4_gram388_rightRows.map Grid.ofRows
private theorem box36647_4_gram388_right_eq : splitChild? row36647Orientation.signs box36647_4_gram388_run0 0 0 4 5 (170735203596235) true = box36647_4_gram388_right := by decide +kernel

private def box36647_4_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram388_left.bind (run row36647Orientation.signs 8 0x51646154546264526152654254616451425142962196927692a491a461a4a46261527691a961425191a4769461949164715421546152a9617451425121a661949154))).map Grid.toRows)
private def box36647_4_gram389_run0 : Option (Grid 11) := box36647_4_gram389_run0Rows.map Grid.ofRows
private theorem box36647_4_gram389_run0_eq : (box36647_4_gram388_left.bind (run row36647Orientation.signs 8 0x51646154546264526152654254616451425142962196927692a491a461a4a46261527691a961425191a4769461949164715421546152a9617451425121a661949154)) = box36647_4_gram389_run0 := by decide +kernel

private def box36647_4_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram389_run0.bind (run row36647Orientation.signs 8 0x51646154546264526152654254616451425142962196927692a491a461a4a46261527691a961425191a47694619491647154))).map Grid.toRows)
private def box36647_4_gram389_run8 : Option (Grid 11) := box36647_4_gram389_run8Rows.map Grid.ofRows
private theorem box36647_4_gram389_run8_eq : (box36647_4_gram389_run0.bind (run row36647Orientation.signs 8 0x51646154546264526152654254616451425142962196927692a491a461a4a46261527691a961425191a47694619491647154)) = box36647_4_gram389_run8 := by decide +kernel

private def box36647_4_gram389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram389_run8.bind (run row36647Orientation.signs 8 0x51646154546264526152654254616451425142962196927692a491a461a4a4626152))).map Grid.toRows)
private def box36647_4_gram389_run16 : Option (Grid 11) := box36647_4_gram389_run16Rows.map Grid.ofRows
private theorem box36647_4_gram389_run16_eq : (box36647_4_gram389_run8.bind (run row36647Orientation.signs 8 0x51646154546264526152654254616451425142962196927692a491a461a4a4626152)) = box36647_4_gram389_run16 := by decide +kernel

private def box36647_4_gram389_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram389_run16.bind (run row36647Orientation.signs 8 0x516461545462645261526542546164514251))).map Grid.toRows)
private def box36647_4_gram389_run24 : Option (Grid 11) := box36647_4_gram389_run24Rows.map Grid.ofRows
private theorem box36647_4_gram389_run24_eq : (box36647_4_gram389_run16.bind (run row36647Orientation.signs 8 0x516461545462645261526542546164514251)) = box36647_4_gram389_run24 := by decide +kernel

private def box36647_4_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram389_run24.bind (run row36647Orientation.signs 1 0x5164))).map Grid.toRows)
private def box36647_4_gram389_run32 : Option (Grid 11) := box36647_4_gram389_run32Rows.map Grid.ofRows
private theorem box36647_4_gram389_run32_eq : (box36647_4_gram389_run24.bind (run row36647Orientation.signs 1 0x5164)) = box36647_4_gram389_run32 := by decide +kernel

private theorem box36647_4_gram389_run : box36647_4_gram388_left.bind (run row36647Orientation.signs 33 0x51646154546264526152654254616451425142962196927692a491a461a4a46261527691a961425191a4769461949164715421546152a9617451425121a661949154) = box36647_4_gram389_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x51646154546264526152654254616451425142962196927692a491a461a4a46261527691a961425191a4769461949164715421546152a9617451425121a661949154 box36647_4_gram389_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x51646154546264526152654254616451425142962196927692a491a461a4a46261527691a961425191a47694619491647154 box36647_4_gram389_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x51646154546264526152654254616451425142962196927692a491a461a4a4626152 box36647_4_gram389_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x516461545462645261526542546164514251 box36647_4_gram389_run24_eq (box36647_4_gram389_run32_eq))))

def box36647_4_gram389 : Tree 11 := .close 33 0x51646154546264526152654254616451425142962196927692a491a461a4a46261527691a961425191a4769461949164715421546152a9617451425121a661949154
private theorem box36647_4_gram389_checked : box36647_4_gram389.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram388_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram389_run (by decide +kernel)

private def box36647_4_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram388_right.bind (run row36647Orientation.signs 8 0x93767685638563725372873293a17691a96185413120321063975397319795a682a681a621a6716586a491a461a493a17691a961a461312021a691a461a4619471546152a961745121a691a46194a96491547154a45174519541))).map Grid.toRows)
private def box36647_4_gram390_run0 : Option (Grid 11) := box36647_4_gram390_run0Rows.map Grid.ofRows
private theorem box36647_4_gram390_run0_eq : (box36647_4_gram388_right.bind (run row36647Orientation.signs 8 0x93767685638563725372873293a17691a96185413120321063975397319795a682a681a621a6716586a491a461a493a17691a961a461312021a691a461a4619471546152a961745121a691a46194a96491547154a45174519541)) = box36647_4_gram390_run0 := by decide +kernel

private def box36647_4_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram390_run0.bind (run row36647Orientation.signs 8 0x93767685638563725372873293a17691a96185413120321063975397319795a682a681a621a6716586a491a461a493a17691a961a461312021a691a461a4619471546152a961745121a6))).map Grid.toRows)
private def box36647_4_gram390_run8 : Option (Grid 11) := box36647_4_gram390_run8Rows.map Grid.ofRows
private theorem box36647_4_gram390_run8_eq : (box36647_4_gram390_run0.bind (run row36647Orientation.signs 8 0x93767685638563725372873293a17691a96185413120321063975397319795a682a681a621a6716586a491a461a493a17691a961a461312021a691a461a4619471546152a961745121a6)) = box36647_4_gram390_run8 := by decide +kernel

private def box36647_4_gram390_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram390_run8.bind (run row36647Orientation.signs 8 0x93767685638563725372873293a17691a96185413120321063975397319795a682a681a621a6716586a491a461a493a17691a961a461312021a6))).map Grid.toRows)
private def box36647_4_gram390_run16 : Option (Grid 11) := box36647_4_gram390_run16Rows.map Grid.ofRows
private theorem box36647_4_gram390_run16_eq : (box36647_4_gram390_run8.bind (run row36647Orientation.signs 8 0x93767685638563725372873293a17691a96185413120321063975397319795a682a681a621a6716586a491a461a493a17691a961a461312021a6)) = box36647_4_gram390_run16 := by decide +kernel

private def box36647_4_gram390_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram390_run16.bind (run row36647Orientation.signs 8 0x93767685638563725372873293a17691a96185413120321063975397319795a682a681a621a6716586a4))).map Grid.toRows)
private def box36647_4_gram390_run24 : Option (Grid 11) := box36647_4_gram390_run24Rows.map Grid.ofRows
private theorem box36647_4_gram390_run24_eq : (box36647_4_gram390_run16.bind (run row36647Orientation.signs 8 0x93767685638563725372873293a17691a96185413120321063975397319795a682a681a621a6716586a4)) = box36647_4_gram390_run24 := by decide +kernel

private def box36647_4_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram390_run24.bind (run row36647Orientation.signs 8 0x93767685638563725372873293a17691a9618541312032106397))).map Grid.toRows)
private def box36647_4_gram390_run32 : Option (Grid 11) := box36647_4_gram390_run32Rows.map Grid.ofRows
private theorem box36647_4_gram390_run32_eq : (box36647_4_gram390_run24.bind (run row36647Orientation.signs 8 0x93767685638563725372873293a17691a9618541312032106397)) = box36647_4_gram390_run32 := by decide +kernel

private def box36647_4_gram390_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram390_run32.bind (run row36647Orientation.signs 5 0x93767685638563725372))).map Grid.toRows)
private def box36647_4_gram390_run40 : Option (Grid 11) := box36647_4_gram390_run40Rows.map Grid.ofRows
private theorem box36647_4_gram390_run40_eq : (box36647_4_gram390_run32.bind (run row36647Orientation.signs 5 0x93767685638563725372)) = box36647_4_gram390_run40 := by decide +kernel

private theorem box36647_4_gram390_run : box36647_4_gram388_right.bind (run row36647Orientation.signs 45 0x93767685638563725372873293a17691a96185413120321063975397319795a682a681a621a6716586a491a461a493a17691a961a461312021a691a461a4619471546152a961745121a691a46194a96491547154a45174519541) = box36647_4_gram390_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x93767685638563725372873293a17691a96185413120321063975397319795a682a681a621a6716586a491a461a493a17691a961a461312021a691a461a4619471546152a961745121a691a46194a96491547154a45174519541 box36647_4_gram390_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x93767685638563725372873293a17691a96185413120321063975397319795a682a681a621a6716586a491a461a493a17691a961a461312021a691a461a4619471546152a961745121a6 box36647_4_gram390_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x93767685638563725372873293a17691a96185413120321063975397319795a682a681a621a6716586a491a461a493a17691a961a461312021a6 box36647_4_gram390_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x93767685638563725372873293a17691a96185413120321063975397319795a682a681a621a6716586a4 box36647_4_gram390_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x93767685638563725372873293a17691a9618541312032106397 box36647_4_gram390_run32_eq (box36647_4_gram390_run40_eq)))))

def box36647_4_gram390 : Tree 11 := .close 45 0x93767685638563725372873293a17691a96185413120321063975397319795a682a681a621a6716586a491a461a493a17691a961a461312021a691a461a4619471546152a961745121a691a46194a96491547154a45174519541
private theorem box36647_4_gram390_checked : box36647_4_gram390.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram388_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram390_run (by decide +kernel)

def box36647_4_gram388 : Tree 11 := .split 3 0x42a6a2656152 4 5 (170735203596235) box36647_4_gram389 box36647_4_gram390
private theorem box36647_4_gram388_checked : box36647_4_gram388.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram384_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram388_run box36647_4_gram388_left_eq box36647_4_gram388_right_eq box36647_4_gram389_checked box36647_4_gram390_checked

def box36647_4_gram384 : Tree 11 := .split 2 0x6194a964 5 6 (42575925275774) box36647_4_gram385 box36647_4_gram388
private theorem box36647_4_gram384_checked : box36647_4_gram384.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram366_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram384_run box36647_4_gram384_left_eq box36647_4_gram384_right_eq box36647_4_gram385_checked box36647_4_gram388_checked

def box36647_4_gram366 : Tree 11 := .split 7 0x215091545041a451405195415041 4 6 (-145103347932144) box36647_4_gram367 box36647_4_gram384
theorem box36647_4_gram366_checked : box36647_4_gram366.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram314_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram366_run box36647_4_gram366_left_eq box36647_4_gram366_right_eq box36647_4_gram367_checked box36647_4_gram384_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

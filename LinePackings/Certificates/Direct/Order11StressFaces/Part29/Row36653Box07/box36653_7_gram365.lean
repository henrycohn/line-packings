module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

/-! # Gram checks for row 36653 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_7_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram364_left.bind (run row36653Orientation.signs 2 0x21505320))).map Grid.toRows)
private def box36653_7_gram365_run0 : Option (Grid 11) := box36653_7_gram365_run0Rows.map Grid.ofRows
private theorem box36653_7_gram365_run0_eq : (box36653_7_gram364_left.bind (run row36653Orientation.signs 2 0x21505320)) = box36653_7_gram365_run0 := by decide +kernel

private theorem box36653_7_gram365_run : box36653_7_gram364_left.bind (run row36653Orientation.signs 2 0x21505320) = box36653_7_gram365_run0 :=
  box36653_7_gram365_run0_eq

private def box36653_7_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram365_run0 0 0 0 8 (146971197012409) false).map Grid.toRows)
private def box36653_7_gram365_left : Option (Grid 11) := box36653_7_gram365_leftRows.map Grid.ofRows
private theorem box36653_7_gram365_left_eq : splitChild? row36653Orientation.signs box36653_7_gram365_run0 0 0 0 8 (146971197012409) false = box36653_7_gram365_left := by decide +kernel

private def box36653_7_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram365_run0 0 0 0 8 (146971197012409) true).map Grid.toRows)
private def box36653_7_gram365_right : Option (Grid 11) := box36653_7_gram365_rightRows.map Grid.ofRows
private theorem box36653_7_gram365_right_eq : splitChild? row36653Orientation.signs box36653_7_gram365_run0 0 0 0 8 (146971197012409) true = box36653_7_gram365_right := by decide +kernel

private def box36653_7_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram365_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_7_gram366_run0 : Option (Grid 11) := box36653_7_gram366_run0Rows.map Grid.ofRows
private theorem box36653_7_gram366_run0_eq : (box36653_7_gram365_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_7_gram366_run0 := by decide +kernel

private theorem box36653_7_gram366_run : box36653_7_gram365_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_7_gram366_run0 :=
  box36653_7_gram366_run0_eq

private def box36653_7_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram366_run0 0 0 5 8 (-45600282120600) false).map Grid.toRows)
private def box36653_7_gram366_left : Option (Grid 11) := box36653_7_gram366_leftRows.map Grid.ofRows
private theorem box36653_7_gram366_left_eq : splitChild? row36653Orientation.signs box36653_7_gram366_run0 0 0 5 8 (-45600282120600) false = box36653_7_gram366_left := by decide +kernel

private def box36653_7_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram366_run0 0 0 5 8 (-45600282120600) true).map Grid.toRows)
private def box36653_7_gram366_right : Option (Grid 11) := box36653_7_gram366_rightRows.map Grid.ofRows
private theorem box36653_7_gram366_right_eq : splitChild? row36653Orientation.signs box36653_7_gram366_run0 0 0 5 8 (-45600282120600) true = box36653_7_gram366_right := by decide +kernel

private def box36653_7_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram366_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_7_gram367_run0 : Option (Grid 11) := box36653_7_gram367_run0Rows.map Grid.ofRows
private theorem box36653_7_gram367_run0_eq : (box36653_7_gram366_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_7_gram367_run0 := by decide +kernel

private theorem box36653_7_gram367_run : box36653_7_gram366_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_7_gram367_run0 :=
  box36653_7_gram367_run0_eq

private def box36653_7_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram367_run0 0 0 0 5 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram367_left : Option (Grid 11) := box36653_7_gram367_leftRows.map Grid.ofRows
private theorem box36653_7_gram367_left_eq : splitChild? row36653Orientation.signs box36653_7_gram367_run0 0 0 0 5 (121628468289456) false = box36653_7_gram367_left := by decide +kernel

private def box36653_7_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram367_run0 0 0 0 5 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram367_right : Option (Grid 11) := box36653_7_gram367_rightRows.map Grid.ofRows
private theorem box36653_7_gram367_right_eq : splitChild? row36653Orientation.signs box36653_7_gram367_run0 0 0 0 5 (121628468289456) true = box36653_7_gram367_right := by decide +kernel

private def box36653_7_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram367_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_7_gram368_run0 : Option (Grid 11) := box36653_7_gram368_run0Rows.map Grid.ofRows
private theorem box36653_7_gram368_run0_eq : (box36653_7_gram367_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_7_gram368_run0 := by decide +kernel

private theorem box36653_7_gram368_run : box36653_7_gram367_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_7_gram368_run0 :=
  box36653_7_gram368_run0_eq

private def box36653_7_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram368_run0 0 0 0 8 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram368_left : Option (Grid 11) := box36653_7_gram368_leftRows.map Grid.ofRows
private theorem box36653_7_gram368_left_eq : splitChild? row36653Orientation.signs box36653_7_gram368_run0 0 0 0 8 (121628468289456) false = box36653_7_gram368_left := by decide +kernel

private def box36653_7_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram368_run0 0 0 0 8 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram368_right : Option (Grid 11) := box36653_7_gram368_rightRows.map Grid.ofRows
private theorem box36653_7_gram368_right_eq : splitChild? row36653Orientation.signs box36653_7_gram368_run0 0 0 0 8 (121628468289456) true = box36653_7_gram368_right := by decide +kernel

private def box36653_7_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram368_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_7_gram369_run0 : Option (Grid 11) := box36653_7_gram369_run0Rows.map Grid.ofRows
private theorem box36653_7_gram369_run0_eq : (box36653_7_gram368_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_7_gram369_run0 := by decide +kernel

private theorem box36653_7_gram369_run : box36653_7_gram368_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_7_gram369_run0 :=
  box36653_7_gram369_run0_eq

private def box36653_7_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram369_run0 0 0 5 8 (-70943010843553) false).map Grid.toRows)
private def box36653_7_gram369_left : Option (Grid 11) := box36653_7_gram369_leftRows.map Grid.ofRows
private theorem box36653_7_gram369_left_eq : splitChild? row36653Orientation.signs box36653_7_gram369_run0 0 0 5 8 (-70943010843553) false = box36653_7_gram369_left := by decide +kernel

private def box36653_7_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram369_run0 0 0 5 8 (-70943010843553) true).map Grid.toRows)
private def box36653_7_gram369_right : Option (Grid 11) := box36653_7_gram369_rightRows.map Grid.ofRows
private theorem box36653_7_gram369_right_eq : splitChild? row36653Orientation.signs box36653_7_gram369_run0 0 0 5 8 (-70943010843553) true = box36653_7_gram369_right := by decide +kernel

private def box36653_7_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram369_left.bind (run row36653Orientation.signs 5 0x8053853053a8a3855380))).map Grid.toRows)
private def box36653_7_gram370_run0 : Option (Grid 11) := box36653_7_gram370_run0Rows.map Grid.ofRows
private theorem box36653_7_gram370_run0_eq : (box36653_7_gram369_left.bind (run row36653Orientation.signs 5 0x8053853053a8a3855380)) = box36653_7_gram370_run0 := by decide +kernel

private theorem box36653_7_gram370_run : box36653_7_gram369_left.bind (run row36653Orientation.signs 5 0x8053853053a8a3855380) = box36653_7_gram370_run0 :=
  box36653_7_gram370_run0_eq

def box36653_7_gram370 : Tree 11 := .close 5 0x8053853053a8a3855380
private theorem box36653_7_gram370_checked : box36653_7_gram370.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram369_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram370_run (by decide +kernel)

private def box36653_7_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram369_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_7_gram371_run0 : Option (Grid 11) := box36653_7_gram371_run0Rows.map Grid.ofRows
private theorem box36653_7_gram371_run0_eq : (box36653_7_gram369_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_7_gram371_run0 := by decide +kernel

private theorem box36653_7_gram371_run : box36653_7_gram369_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_7_gram371_run0 :=
  box36653_7_gram371_run0_eq

def box36653_7_gram371 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_7_gram371_checked : box36653_7_gram371.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram369_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram371_run (by decide +kernel)

def box36653_7_gram369 : Tree 11 := .split 3 0x531031808150 5 8 (-70943010843553) box36653_7_gram370 box36653_7_gram371
private theorem box36653_7_gram369_checked : box36653_7_gram369.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram368_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram369_run box36653_7_gram369_left_eq box36653_7_gram369_right_eq box36653_7_gram370_checked box36653_7_gram371_checked

private def box36653_7_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram368_right.bind (run row36653Orientation.signs 4 0x3260531060833180))).map Grid.toRows)
private def box36653_7_gram372_run0 : Option (Grid 11) := box36653_7_gram372_run0Rows.map Grid.ofRows
private theorem box36653_7_gram372_run0_eq : (box36653_7_gram368_right.bind (run row36653Orientation.signs 4 0x3260531060833180)) = box36653_7_gram372_run0 := by decide +kernel

private theorem box36653_7_gram372_run : box36653_7_gram368_right.bind (run row36653Orientation.signs 4 0x3260531060833180) = box36653_7_gram372_run0 :=
  box36653_7_gram372_run0_eq

private def box36653_7_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram372_run0 0 0 5 8 (-70943010843553) false).map Grid.toRows)
private def box36653_7_gram372_left : Option (Grid 11) := box36653_7_gram372_leftRows.map Grid.ofRows
private theorem box36653_7_gram372_left_eq : splitChild? row36653Orientation.signs box36653_7_gram372_run0 0 0 5 8 (-70943010843553) false = box36653_7_gram372_left := by decide +kernel

private def box36653_7_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram372_run0 0 0 5 8 (-70943010843553) true).map Grid.toRows)
private def box36653_7_gram372_right : Option (Grid 11) := box36653_7_gram372_rightRows.map Grid.ofRows
private theorem box36653_7_gram372_right_eq : splitChild? row36653Orientation.signs box36653_7_gram372_run0 0 0 5 8 (-70943010843553) true = box36653_7_gram372_right := by decide +kernel

private def box36653_7_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram372_left.bind (run row36653Orientation.signs 8 0x8350853053a85083a321538031808150215053a8a385a285508353805310821053a8a18531808150))).map Grid.toRows)
private def box36653_7_gram373_run0 : Option (Grid 11) := box36653_7_gram373_run0Rows.map Grid.ofRows
private theorem box36653_7_gram373_run0_eq : (box36653_7_gram372_left.bind (run row36653Orientation.signs 8 0x8350853053a85083a321538031808150215053a8a385a285508353805310821053a8a18531808150)) = box36653_7_gram373_run0 := by decide +kernel

private def box36653_7_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram373_run0.bind (run row36653Orientation.signs 8 0x8350853053a85083a321538031808150215053a8a385a285))).map Grid.toRows)
private def box36653_7_gram373_run8 : Option (Grid 11) := box36653_7_gram373_run8Rows.map Grid.ofRows
private theorem box36653_7_gram373_run8_eq : (box36653_7_gram373_run0.bind (run row36653Orientation.signs 8 0x8350853053a85083a321538031808150215053a8a385a285)) = box36653_7_gram373_run8 := by decide +kernel

private def box36653_7_gram373_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram373_run8.bind (run row36653Orientation.signs 4 0x8350853053a85083))).map Grid.toRows)
private def box36653_7_gram373_run16 : Option (Grid 11) := box36653_7_gram373_run16Rows.map Grid.ofRows
private theorem box36653_7_gram373_run16_eq : (box36653_7_gram373_run8.bind (run row36653Orientation.signs 4 0x8350853053a85083)) = box36653_7_gram373_run16 := by decide +kernel

private theorem box36653_7_gram373_run : box36653_7_gram372_left.bind (run row36653Orientation.signs 20 0x8350853053a85083a321538031808150215053a8a385a285508353805310821053a8a18531808150) = box36653_7_gram373_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x8350853053a85083a321538031808150215053a8a385a285508353805310821053a8a18531808150 box36653_7_gram373_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x8350853053a85083a321538031808150215053a8a385a285 box36653_7_gram373_run8_eq (box36653_7_gram373_run16_eq))

def box36653_7_gram373 : Tree 11 := .close 20 0x8350853053a85083a321538031808150215053a8a385a285508353805310821053a8a18531808150
private theorem box36653_7_gram373_checked : box36653_7_gram373.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram372_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram373_run (by decide +kernel)

private def box36653_7_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram372_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_7_gram374_run0 : Option (Grid 11) := box36653_7_gram374_run0Rows.map Grid.ofRows
private theorem box36653_7_gram374_run0_eq : (box36653_7_gram372_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_7_gram374_run0 := by decide +kernel

private theorem box36653_7_gram374_run : box36653_7_gram372_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_7_gram374_run0 :=
  box36653_7_gram374_run0_eq

def box36653_7_gram374 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_7_gram374_checked : box36653_7_gram374.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram372_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram374_run (by decide +kernel)

def box36653_7_gram372 : Tree 11 := .split 4 0x3260531060833180 5 8 (-70943010843553) box36653_7_gram373 box36653_7_gram374
private theorem box36653_7_gram372_checked : box36653_7_gram372.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram368_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram372_run box36653_7_gram372_left_eq box36653_7_gram372_right_eq box36653_7_gram373_checked box36653_7_gram374_checked

def box36653_7_gram368 : Tree 11 := .split 1 0x2150 0 8 (121628468289456) box36653_7_gram369 box36653_7_gram372
private theorem box36653_7_gram368_checked : box36653_7_gram368.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram367_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram368_run box36653_7_gram368_left_eq box36653_7_gram368_right_eq box36653_7_gram369_checked box36653_7_gram372_checked

private def box36653_7_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram367_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_7_gram375_run0 : Option (Grid 11) := box36653_7_gram375_run0Rows.map Grid.ofRows
private theorem box36653_7_gram375_run0_eq : (box36653_7_gram367_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_7_gram375_run0 := by decide +kernel

private theorem box36653_7_gram375_run : box36653_7_gram367_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_7_gram375_run0 :=
  box36653_7_gram375_run0_eq

private def box36653_7_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram375_run0 0 0 0 8 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram375_left : Option (Grid 11) := box36653_7_gram375_leftRows.map Grid.ofRows
private theorem box36653_7_gram375_left_eq : splitChild? row36653Orientation.signs box36653_7_gram375_run0 0 0 0 8 (121628468289456) false = box36653_7_gram375_left := by decide +kernel

private def box36653_7_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram375_run0 0 0 0 8 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram375_right : Option (Grid 11) := box36653_7_gram375_rightRows.map Grid.ofRows
private theorem box36653_7_gram375_right_eq : splitChild? row36653Orientation.signs box36653_7_gram375_run0 0 0 0 8 (121628468289456) true = box36653_7_gram375_right := by decide +kernel

private def box36653_7_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram375_left.bind (run row36653Orientation.signs 3 0xa083a3844380))).map Grid.toRows)
private def box36653_7_gram376_run0 : Option (Grid 11) := box36653_7_gram376_run0Rows.map Grid.ofRows
private theorem box36653_7_gram376_run0_eq : (box36653_7_gram375_left.bind (run row36653Orientation.signs 3 0xa083a3844380)) = box36653_7_gram376_run0 := by decide +kernel

private theorem box36653_7_gram376_run : box36653_7_gram375_left.bind (run row36653Orientation.signs 3 0xa083a3844380) = box36653_7_gram376_run0 :=
  box36653_7_gram376_run0_eq

private def box36653_7_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram376_run0 0 0 5 8 (-70943010843553) false).map Grid.toRows)
private def box36653_7_gram376_left : Option (Grid 11) := box36653_7_gram376_leftRows.map Grid.ofRows
private theorem box36653_7_gram376_left_eq : splitChild? row36653Orientation.signs box36653_7_gram376_run0 0 0 5 8 (-70943010843553) false = box36653_7_gram376_left := by decide +kernel

private def box36653_7_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram376_run0 0 0 5 8 (-70943010843553) true).map Grid.toRows)
private def box36653_7_gram376_right : Option (Grid 11) := box36653_7_gram376_rightRows.map Grid.ofRows
private theorem box36653_7_gram376_right_eq : splitChild? row36653Orientation.signs box36653_7_gram376_run0 0 0 5 8 (-70943010843553) true = box36653_7_gram376_right := by decide +kernel

private def box36653_7_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram376_left.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_7_gram377_run0 : Option (Grid 11) := box36653_7_gram377_run0Rows.map Grid.ofRows
private theorem box36653_7_gram377_run0_eq : (box36653_7_gram376_left.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_7_gram377_run0 := by decide +kernel

private theorem box36653_7_gram377_run : box36653_7_gram376_left.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_7_gram377_run0 :=
  box36653_7_gram377_run0_eq

private def box36653_7_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram377_run0 0 0 0 5 (134299832650932) false).map Grid.toRows)
private def box36653_7_gram377_left : Option (Grid 11) := box36653_7_gram377_leftRows.map Grid.ofRows
private theorem box36653_7_gram377_left_eq : splitChild? row36653Orientation.signs box36653_7_gram377_run0 0 0 0 5 (134299832650932) false = box36653_7_gram377_left := by decide +kernel

private def box36653_7_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram377_run0 0 0 0 5 (134299832650932) true).map Grid.toRows)
private def box36653_7_gram377_right : Option (Grid 11) := box36653_7_gram377_rightRows.map Grid.ofRows
private theorem box36653_7_gram377_right_eq : splitChild? row36653Orientation.signs box36653_7_gram377_run0 0 0 0 5 (134299832650932) true = box36653_7_gram377_right := by decide +kernel

private def box36653_7_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram377_left.bind (run row36653Orientation.signs 6 0xa083a340a085a05240818150))).map Grid.toRows)
private def box36653_7_gram378_run0 : Option (Grid 11) := box36653_7_gram378_run0Rows.map Grid.ofRows
private theorem box36653_7_gram378_run0_eq : (box36653_7_gram377_left.bind (run row36653Orientation.signs 6 0xa083a340a085a05240818150)) = box36653_7_gram378_run0 := by decide +kernel

private theorem box36653_7_gram378_run : box36653_7_gram377_left.bind (run row36653Orientation.signs 6 0xa083a340a085a05240818150) = box36653_7_gram378_run0 :=
  box36653_7_gram378_run0_eq

def box36653_7_gram378 : Tree 11 := .close 6 0xa083a340a085a05240818150
private theorem box36653_7_gram378_checked : box36653_7_gram378.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram377_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram378_run (by decide +kernel)

private def box36653_7_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram377_right.bind (run row36653Orientation.signs 5 0xa083a340a085a0524051))).map Grid.toRows)
private def box36653_7_gram379_run0 : Option (Grid 11) := box36653_7_gram379_run0Rows.map Grid.ofRows
private theorem box36653_7_gram379_run0_eq : (box36653_7_gram377_right.bind (run row36653Orientation.signs 5 0xa083a340a085a0524051)) = box36653_7_gram379_run0 := by decide +kernel

private theorem box36653_7_gram379_run : box36653_7_gram377_right.bind (run row36653Orientation.signs 5 0xa083a340a085a0524051) = box36653_7_gram379_run0 :=
  box36653_7_gram379_run0_eq

def box36653_7_gram379 : Tree 11 := .close 5 0xa083a340a085a0524051
private theorem box36653_7_gram379_checked : box36653_7_gram379.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram377_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram379_run (by decide +kernel)

def box36653_7_gram377 : Tree 11 := .split 2 0xa2858250 0 5 (134299832650932) box36653_7_gram378 box36653_7_gram379
private theorem box36653_7_gram377_checked : box36653_7_gram377.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram376_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram377_run box36653_7_gram377_left_eq box36653_7_gram377_right_eq box36653_7_gram378_checked box36653_7_gram379_checked

private def box36653_7_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram376_right.bind (run row36653Orientation.signs 8 0xa083a340a085a052a285408182508150))).map Grid.toRows)
private def box36653_7_gram380_run0 : Option (Grid 11) := box36653_7_gram380_run0Rows.map Grid.ofRows
private theorem box36653_7_gram380_run0_eq : (box36653_7_gram376_right.bind (run row36653Orientation.signs 8 0xa083a340a085a052a285408182508150)) = box36653_7_gram380_run0 := by decide +kernel

private theorem box36653_7_gram380_run : box36653_7_gram376_right.bind (run row36653Orientation.signs 8 0xa083a340a085a052a285408182508150) = box36653_7_gram380_run0 :=
  box36653_7_gram380_run0_eq

def box36653_7_gram380 : Tree 11 := .close 8 0xa083a340a085a052a285408182508150
private theorem box36653_7_gram380_checked : box36653_7_gram380.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram376_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram380_run (by decide +kernel)

def box36653_7_gram376 : Tree 11 := .split 3 0xa083a3844380 5 8 (-70943010843553) box36653_7_gram377 box36653_7_gram380
private theorem box36653_7_gram376_checked : box36653_7_gram376.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram375_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram376_run box36653_7_gram376_left_eq box36653_7_gram376_right_eq box36653_7_gram377_checked box36653_7_gram380_checked

private def box36653_7_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram375_right.bind (run row36653Orientation.signs 7 0x53a8a38464834380531040833180))).map Grid.toRows)
private def box36653_7_gram381_run0 : Option (Grid 11) := box36653_7_gram381_run0Rows.map Grid.ofRows
private theorem box36653_7_gram381_run0_eq : (box36653_7_gram375_right.bind (run row36653Orientation.signs 7 0x53a8a38464834380531040833180)) = box36653_7_gram381_run0 := by decide +kernel

private theorem box36653_7_gram381_run : box36653_7_gram375_right.bind (run row36653Orientation.signs 7 0x53a8a38464834380531040833180) = box36653_7_gram381_run0 :=
  box36653_7_gram381_run0_eq

private def box36653_7_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram381_run0 0 0 5 8 (-70943010843553) false).map Grid.toRows)
private def box36653_7_gram381_left : Option (Grid 11) := box36653_7_gram381_leftRows.map Grid.ofRows
private theorem box36653_7_gram381_left_eq : splitChild? row36653Orientation.signs box36653_7_gram381_run0 0 0 5 8 (-70943010843553) false = box36653_7_gram381_left := by decide +kernel

private def box36653_7_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram381_run0 0 0 5 8 (-70943010843553) true).map Grid.toRows)
private def box36653_7_gram381_right : Option (Grid 11) := box36653_7_gram381_rightRows.map Grid.ofRows
private theorem box36653_7_gram381_right_eq : splitChild? row36653Orientation.signs box36653_7_gram381_run0 0 0 5 8 (-70943010843553) true = box36653_7_gram381_right := by decide +kernel

private def box36653_7_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram381_left.bind (run row36653Orientation.signs 4 0x321053a831808150))).map Grid.toRows)
private def box36653_7_gram382_run0 : Option (Grid 11) := box36653_7_gram382_run0Rows.map Grid.ofRows
private theorem box36653_7_gram382_run0_eq : (box36653_7_gram381_left.bind (run row36653Orientation.signs 4 0x321053a831808150)) = box36653_7_gram382_run0 := by decide +kernel

private theorem box36653_7_gram382_run : box36653_7_gram381_left.bind (run row36653Orientation.signs 4 0x321053a831808150) = box36653_7_gram382_run0 :=
  box36653_7_gram382_run0_eq

private def box36653_7_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram382_run0 0 0 0 5 (134299832650932) false).map Grid.toRows)
private def box36653_7_gram382_left : Option (Grid 11) := box36653_7_gram382_leftRows.map Grid.ofRows
private theorem box36653_7_gram382_left_eq : splitChild? row36653Orientation.signs box36653_7_gram382_run0 0 0 0 5 (134299832650932) false = box36653_7_gram382_left := by decide +kernel

private def box36653_7_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram382_run0 0 0 0 5 (134299832650932) true).map Grid.toRows)
private def box36653_7_gram382_right : Option (Grid 11) := box36653_7_gram382_rightRows.map Grid.ofRows
private theorem box36653_7_gram382_right_eq : splitChild? row36653Orientation.signs box36653_7_gram382_run0 0 0 0 5 (134299832650932) true = box36653_7_gram382_right := by decide +kernel

private def box36653_7_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram382_left.bind (run row36653Orientation.signs 4 0x5083805353805320))).map Grid.toRows)
private def box36653_7_gram383_run0 : Option (Grid 11) := box36653_7_gram383_run0Rows.map Grid.ofRows
private theorem box36653_7_gram383_run0_eq : (box36653_7_gram382_left.bind (run row36653Orientation.signs 4 0x5083805353805320)) = box36653_7_gram383_run0 := by decide +kernel

private theorem box36653_7_gram383_run : box36653_7_gram382_left.bind (run row36653Orientation.signs 4 0x5083805353805320) = box36653_7_gram383_run0 :=
  box36653_7_gram383_run0_eq

def box36653_7_gram383 : Tree 11 := .close 4 0x5083805353805320
private theorem box36653_7_gram383_checked : box36653_7_gram383.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram382_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram383_run (by decide +kernel)

private def box36653_7_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram382_right.bind (run row36653Orientation.signs 8 0x853053a8a35454315380532054103210405131808150))).map Grid.toRows)
private def box36653_7_gram384_run0 : Option (Grid 11) := box36653_7_gram384_run0Rows.map Grid.ofRows
private theorem box36653_7_gram384_run0_eq : (box36653_7_gram382_right.bind (run row36653Orientation.signs 8 0x853053a8a35454315380532054103210405131808150)) = box36653_7_gram384_run0 := by decide +kernel

private def box36653_7_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram384_run0.bind (run row36653Orientation.signs 3 0x853053a8a354))).map Grid.toRows)
private def box36653_7_gram384_run8 : Option (Grid 11) := box36653_7_gram384_run8Rows.map Grid.ofRows
private theorem box36653_7_gram384_run8_eq : (box36653_7_gram384_run0.bind (run row36653Orientation.signs 3 0x853053a8a354)) = box36653_7_gram384_run8 := by decide +kernel

private theorem box36653_7_gram384_run : box36653_7_gram382_right.bind (run row36653Orientation.signs 11 0x853053a8a35454315380532054103210405131808150) = box36653_7_gram384_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x853053a8a35454315380532054103210405131808150 box36653_7_gram384_run0_eq (box36653_7_gram384_run8_eq)

def box36653_7_gram384 : Tree 11 := .close 11 0x853053a8a35454315380532054103210405131808150
private theorem box36653_7_gram384_checked : box36653_7_gram384.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram382_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram384_run (by decide +kernel)

def box36653_7_gram382 : Tree 11 := .split 4 0x321053a831808150 0 5 (134299832650932) box36653_7_gram383 box36653_7_gram384
private theorem box36653_7_gram382_checked : box36653_7_gram382.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram381_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram382_run box36653_7_gram382_left_eq box36653_7_gram382_right_eq box36653_7_gram383_checked box36653_7_gram384_checked

private def box36653_7_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram381_right.bind (run row36653Orientation.signs 8 0x8654546364536543658282415431423153804380318082508150215042104286508340838053825053a850835380))).map Grid.toRows)
private def box36653_7_gram385_run0 : Option (Grid 11) := box36653_7_gram385_run0Rows.map Grid.ofRows
private theorem box36653_7_gram385_run0_eq : (box36653_7_gram381_right.bind (run row36653Orientation.signs 8 0x8654546364536543658282415431423153804380318082508150215042104286508340838053825053a850835380)) = box36653_7_gram385_run0 := by decide +kernel

private def box36653_7_gram385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram385_run0.bind (run row36653Orientation.signs 8 0x865454636453654365828241543142315380438031808250815021504210))).map Grid.toRows)
private def box36653_7_gram385_run8 : Option (Grid 11) := box36653_7_gram385_run8Rows.map Grid.ofRows
private theorem box36653_7_gram385_run8_eq : (box36653_7_gram385_run0.bind (run row36653Orientation.signs 8 0x865454636453654365828241543142315380438031808250815021504210)) = box36653_7_gram385_run8 := by decide +kernel

private def box36653_7_gram385_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram385_run8.bind (run row36653Orientation.signs 7 0x8654546364536543658282415431))).map Grid.toRows)
private def box36653_7_gram385_run16 : Option (Grid 11) := box36653_7_gram385_run16Rows.map Grid.ofRows
private theorem box36653_7_gram385_run16_eq : (box36653_7_gram385_run8.bind (run row36653Orientation.signs 7 0x8654546364536543658282415431)) = box36653_7_gram385_run16 := by decide +kernel

private theorem box36653_7_gram385_run : box36653_7_gram381_right.bind (run row36653Orientation.signs 23 0x8654546364536543658282415431423153804380318082508150215042104286508340838053825053a850835380) = box36653_7_gram385_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x8654546364536543658282415431423153804380318082508150215042104286508340838053825053a850835380 box36653_7_gram385_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x865454636453654365828241543142315380438031808250815021504210 box36653_7_gram385_run8_eq (box36653_7_gram385_run16_eq))

def box36653_7_gram385 : Tree 11 := .close 23 0x8654546364536543658282415431423153804380318082508150215042104286508340838053825053a850835380
private theorem box36653_7_gram385_checked : box36653_7_gram385.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram381_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram385_run (by decide +kernel)

def box36653_7_gram381 : Tree 11 := .split 7 0x53a8a38464834380531040833180 5 8 (-70943010843553) box36653_7_gram382 box36653_7_gram385
private theorem box36653_7_gram381_checked : box36653_7_gram381.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram375_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram381_run box36653_7_gram381_left_eq box36653_7_gram381_right_eq box36653_7_gram382_checked box36653_7_gram385_checked

def box36653_7_gram375 : Tree 11 := .split 2 0x40512150 0 8 (121628468289456) box36653_7_gram376 box36653_7_gram381
private theorem box36653_7_gram375_checked : box36653_7_gram375.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram367_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram375_run box36653_7_gram375_left_eq box36653_7_gram375_right_eq box36653_7_gram376_checked box36653_7_gram381_checked

def box36653_7_gram367 : Tree 11 := .split 1 0x53a8 0 5 (121628468289456) box36653_7_gram368 box36653_7_gram375
private theorem box36653_7_gram367_checked : box36653_7_gram367.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram366_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram367_run box36653_7_gram367_left_eq box36653_7_gram367_right_eq box36653_7_gram368_checked box36653_7_gram375_checked

private theorem box36653_7_gram386_run : box36653_7_gram366_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram366_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram366_right

private def box36653_7_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram366_right 0 0 5 8 (-20257553397647) false).map Grid.toRows)
private def box36653_7_gram386_left : Option (Grid 11) := box36653_7_gram386_leftRows.map Grid.ofRows
private theorem box36653_7_gram386_left_eq : splitChild? row36653Orientation.signs box36653_7_gram366_right 0 0 5 8 (-20257553397647) false = box36653_7_gram386_left := by decide +kernel

private def box36653_7_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram366_right 0 0 5 8 (-20257553397647) true).map Grid.toRows)
private def box36653_7_gram386_right : Option (Grid 11) := box36653_7_gram386_rightRows.map Grid.ofRows
private theorem box36653_7_gram386_right_eq : splitChild? row36653Orientation.signs box36653_7_gram366_right 0 0 5 8 (-20257553397647) true = box36653_7_gram386_right := by decide +kernel

private theorem box36653_7_gram387_run : box36653_7_gram386_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram386_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram386_left

private def box36653_7_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram386_left 0 0 0 5 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram387_left : Option (Grid 11) := box36653_7_gram387_leftRows.map Grid.ofRows
private theorem box36653_7_gram387_left_eq : splitChild? row36653Orientation.signs box36653_7_gram386_left 0 0 0 5 (121628468289456) false = box36653_7_gram387_left := by decide +kernel

private def box36653_7_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram386_left 0 0 0 5 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram387_right : Option (Grid 11) := box36653_7_gram387_rightRows.map Grid.ofRows
private theorem box36653_7_gram387_right_eq : splitChild? row36653Orientation.signs box36653_7_gram386_left 0 0 0 5 (121628468289456) true = box36653_7_gram387_right := by decide +kernel

private def box36653_7_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram387_left.bind (run row36653Orientation.signs 7 0x53a8a38443804051548040515480))).map Grid.toRows)
private def box36653_7_gram388_run0 : Option (Grid 11) := box36653_7_gram388_run0Rows.map Grid.ofRows
private theorem box36653_7_gram388_run0_eq : (box36653_7_gram387_left.bind (run row36653Orientation.signs 7 0x53a8a38443804051548040515480)) = box36653_7_gram388_run0 := by decide +kernel

private theorem box36653_7_gram388_run : box36653_7_gram387_left.bind (run row36653Orientation.signs 7 0x53a8a38443804051548040515480) = box36653_7_gram388_run0 :=
  box36653_7_gram388_run0_eq

private def box36653_7_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram388_run0 0 0 0 8 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram388_left : Option (Grid 11) := box36653_7_gram388_leftRows.map Grid.ofRows
private theorem box36653_7_gram388_left_eq : splitChild? row36653Orientation.signs box36653_7_gram388_run0 0 0 0 8 (121628468289456) false = box36653_7_gram388_left := by decide +kernel

private def box36653_7_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram388_run0 0 0 0 8 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram388_right : Option (Grid 11) := box36653_7_gram388_rightRows.map Grid.ofRows
private theorem box36653_7_gram388_right_eq : splitChild? row36653Orientation.signs box36653_7_gram388_run0 0 0 0 8 (121628468289456) true = box36653_7_gram388_right := by decide +kernel

private def box36653_7_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram388_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_7_gram389_run0 : Option (Grid 11) := box36653_7_gram389_run0Rows.map Grid.ofRows
private theorem box36653_7_gram389_run0_eq : (box36653_7_gram388_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_7_gram389_run0 := by decide +kernel

private theorem box36653_7_gram389_run : box36653_7_gram388_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_7_gram389_run0 :=
  box36653_7_gram389_run0_eq

def box36653_7_gram389 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_7_gram389_checked : box36653_7_gram389.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram388_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram389_run (by decide +kernel)

private def box36653_7_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram388_right.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_7_gram390_run0 : Option (Grid 11) := box36653_7_gram390_run0Rows.map Grid.ofRows
private theorem box36653_7_gram390_run0_eq : (box36653_7_gram388_right.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_7_gram390_run0 := by decide +kernel

private theorem box36653_7_gram390_run : box36653_7_gram388_right.bind (run row36653Orientation.signs 2 0x80535380) = box36653_7_gram390_run0 :=
  box36653_7_gram390_run0_eq

def box36653_7_gram390 : Tree 11 := .close 2 0x80535380
private theorem box36653_7_gram390_checked : box36653_7_gram390.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram388_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram390_run (by decide +kernel)

def box36653_7_gram388 : Tree 11 := .split 7 0x53a8a38443804051548040515480 0 8 (121628468289456) box36653_7_gram389 box36653_7_gram390
private theorem box36653_7_gram388_checked : box36653_7_gram388.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram387_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram388_run box36653_7_gram388_left_eq box36653_7_gram388_right_eq box36653_7_gram389_checked box36653_7_gram390_checked

private def box36653_7_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram387_right.bind (run row36653Orientation.signs 3 0xa052a2854051))).map Grid.toRows)
private def box36653_7_gram391_run0 : Option (Grid 11) := box36653_7_gram391_run0Rows.map Grid.ofRows
private theorem box36653_7_gram391_run0_eq : (box36653_7_gram387_right.bind (run row36653Orientation.signs 3 0xa052a2854051)) = box36653_7_gram391_run0 := by decide +kernel

private theorem box36653_7_gram391_run : box36653_7_gram387_right.bind (run row36653Orientation.signs 3 0xa052a2854051) = box36653_7_gram391_run0 :=
  box36653_7_gram391_run0_eq

private def box36653_7_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram391_run0 0 0 0 8 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram391_left : Option (Grid 11) := box36653_7_gram391_leftRows.map Grid.ofRows
private theorem box36653_7_gram391_left_eq : splitChild? row36653Orientation.signs box36653_7_gram391_run0 0 0 0 8 (121628468289456) false = box36653_7_gram391_left := by decide +kernel

private def box36653_7_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram391_run0 0 0 0 8 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram391_right : Option (Grid 11) := box36653_7_gram391_rightRows.map Grid.ofRows
private theorem box36653_7_gram391_right_eq : splitChild? row36653Orientation.signs box36653_7_gram391_run0 0 0 0 8 (121628468289456) true = box36653_7_gram391_right := by decide +kernel

private def box36653_7_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram391_left.bind (run row36653Orientation.signs 8 0xa085a08350838053a34053a8a3854051548053804380))).map Grid.toRows)
private def box36653_7_gram392_run0 : Option (Grid 11) := box36653_7_gram392_run0Rows.map Grid.ofRows
private theorem box36653_7_gram392_run0_eq : (box36653_7_gram391_left.bind (run row36653Orientation.signs 8 0xa085a08350838053a34053a8a3854051548053804380)) = box36653_7_gram392_run0 := by decide +kernel

private def box36653_7_gram392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram392_run0.bind (run row36653Orientation.signs 3 0xa085a0835083))).map Grid.toRows)
private def box36653_7_gram392_run8 : Option (Grid 11) := box36653_7_gram392_run8Rows.map Grid.ofRows
private theorem box36653_7_gram392_run8_eq : (box36653_7_gram392_run0.bind (run row36653Orientation.signs 3 0xa085a0835083)) = box36653_7_gram392_run8 := by decide +kernel

private theorem box36653_7_gram392_run : box36653_7_gram391_left.bind (run row36653Orientation.signs 11 0xa085a08350838053a34053a8a3854051548053804380) = box36653_7_gram392_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa085a08350838053a34053a8a3854051548053804380 box36653_7_gram392_run0_eq (box36653_7_gram392_run8_eq)

def box36653_7_gram392 : Tree 11 := .close 11 0xa085a08350838053a34053a8a3854051548053804380
private theorem box36653_7_gram392_checked : box36653_7_gram392.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram391_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram392_run (by decide +kernel)

private def box36653_7_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram391_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_7_gram393_run0 : Option (Grid 11) := box36653_7_gram393_run0Rows.map Grid.ofRows
private theorem box36653_7_gram393_run0_eq : (box36653_7_gram391_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_7_gram393_run0 := by decide +kernel

private theorem box36653_7_gram393_run : box36653_7_gram391_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_7_gram393_run0 :=
  box36653_7_gram393_run0_eq

def box36653_7_gram393 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_7_gram393_checked : box36653_7_gram393.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram391_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram393_run (by decide +kernel)

def box36653_7_gram391 : Tree 11 := .split 3 0xa052a2854051 0 8 (121628468289456) box36653_7_gram392 box36653_7_gram393
private theorem box36653_7_gram391_checked : box36653_7_gram391.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram387_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram391_run box36653_7_gram391_left_eq box36653_7_gram391_right_eq box36653_7_gram392_checked box36653_7_gram393_checked

def box36653_7_gram387 : Tree 11 := .split 0 0x0 0 5 (121628468289456) box36653_7_gram388 box36653_7_gram391
private theorem box36653_7_gram387_checked : box36653_7_gram387.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram386_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram387_run box36653_7_gram387_left_eq box36653_7_gram387_right_eq box36653_7_gram388_checked box36653_7_gram391_checked

private def box36653_7_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram386_right.bind (run row36653Orientation.signs 8 0x6432425143602160615021503240652054205410618442634063506260523240428664858265658460434251405164a054a065204385a0836043603254a1405154a03260a3404385a185a083604354a1538043808150a34053408140a154a0524051438054a853a8a28540515480))).map Grid.toRows)
private def box36653_7_gram394_run0 : Option (Grid 11) := box36653_7_gram394_run0Rows.map Grid.ofRows
private theorem box36653_7_gram394_run0_eq : (box36653_7_gram386_right.bind (run row36653Orientation.signs 8 0x6432425143602160615021503240652054205410618442634063506260523240428664858265658460434251405164a054a065204385a0836043603254a1405154a03260a3404385a185a083604354a1538043808150a34053408140a154a0524051438054a853a8a28540515480)) = box36653_7_gram394_run0 := by decide +kernel

private def box36653_7_gram394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram394_run0.bind (run row36653Orientation.signs 8 0x6432425143602160615021503240652054205410618442634063506260523240428664858265658460434251405164a054a065204385a0836043603254a1405154a03260a3404385a185a083604354a1538043808150a34053408140a154))).map Grid.toRows)
private def box36653_7_gram394_run8 : Option (Grid 11) := box36653_7_gram394_run8Rows.map Grid.ofRows
private theorem box36653_7_gram394_run8_eq : (box36653_7_gram394_run0.bind (run row36653Orientation.signs 8 0x6432425143602160615021503240652054205410618442634063506260523240428664858265658460434251405164a054a065204385a0836043603254a1405154a03260a3404385a185a083604354a1538043808150a34053408140a154)) = box36653_7_gram394_run8 := by decide +kernel

private def box36653_7_gram394_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram394_run8.bind (run row36653Orientation.signs 8 0x6432425143602160615021503240652054205410618442634063506260523240428664858265658460434251405164a054a065204385a0836043603254a1405154a03260a3404385a185a0836043))).map Grid.toRows)
private def box36653_7_gram394_run16 : Option (Grid 11) := box36653_7_gram394_run16Rows.map Grid.ofRows
private theorem box36653_7_gram394_run16_eq : (box36653_7_gram394_run8.bind (run row36653Orientation.signs 8 0x6432425143602160615021503240652054205410618442634063506260523240428664858265658460434251405164a054a065204385a0836043603254a1405154a03260a3404385a185a0836043)) = box36653_7_gram394_run16 := by decide +kernel

private def box36653_7_gram394_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram394_run16.bind (run row36653Orientation.signs 8 0x6432425143602160615021503240652054205410618442634063506260523240428664858265658460434251405164a054a065204385a0836043603254a1))).map Grid.toRows)
private def box36653_7_gram394_run24 : Option (Grid 11) := box36653_7_gram394_run24Rows.map Grid.ofRows
private theorem box36653_7_gram394_run24_eq : (box36653_7_gram394_run16.bind (run row36653Orientation.signs 8 0x6432425143602160615021503240652054205410618442634063506260523240428664858265658460434251405164a054a065204385a0836043603254a1)) = box36653_7_gram394_run24 := by decide +kernel

private def box36653_7_gram394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram394_run24.bind (run row36653Orientation.signs 8 0x64324251436021606150215032406520542054106184426340635062605232404286648582656584604342514051))).map Grid.toRows)
private def box36653_7_gram394_run32 : Option (Grid 11) := box36653_7_gram394_run32Rows.map Grid.ofRows
private theorem box36653_7_gram394_run32_eq : (box36653_7_gram394_run24.bind (run row36653Orientation.signs 8 0x64324251436021606150215032406520542054106184426340635062605232404286648582656584604342514051)) = box36653_7_gram394_run32 := by decide +kernel

private def box36653_7_gram394_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram394_run32.bind (run row36653Orientation.signs 8 0x643242514360216061502150324065205420541061844263406350626052))).map Grid.toRows)
private def box36653_7_gram394_run40 : Option (Grid 11) := box36653_7_gram394_run40Rows.map Grid.ofRows
private theorem box36653_7_gram394_run40_eq : (box36653_7_gram394_run32.bind (run row36653Orientation.signs 8 0x643242514360216061502150324065205420541061844263406350626052)) = box36653_7_gram394_run40 := by decide +kernel

private def box36653_7_gram394_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram394_run40.bind (run row36653Orientation.signs 7 0x6432425143602160615021503240))).map Grid.toRows)
private def box36653_7_gram394_run48 : Option (Grid 11) := box36653_7_gram394_run48Rows.map Grid.ofRows
private theorem box36653_7_gram394_run48_eq : (box36653_7_gram394_run40.bind (run row36653Orientation.signs 7 0x6432425143602160615021503240)) = box36653_7_gram394_run48 := by decide +kernel

private theorem box36653_7_gram394_run : box36653_7_gram386_right.bind (run row36653Orientation.signs 55 0x6432425143602160615021503240652054205410618442634063506260523240428664858265658460434251405164a054a065204385a0836043603254a1405154a03260a3404385a185a083604354a1538043808150a34053408140a154a0524051438054a853a8a28540515480) = box36653_7_gram394_run48 :=
  run_from_eq row36653Orientation.signs 8 47 0x6432425143602160615021503240652054205410618442634063506260523240428664858265658460434251405164a054a065204385a0836043603254a1405154a03260a3404385a185a083604354a1538043808150a34053408140a154a0524051438054a853a8a28540515480 box36653_7_gram394_run0_eq (run_from_eq row36653Orientation.signs 8 39 0x6432425143602160615021503240652054205410618442634063506260523240428664858265658460434251405164a054a065204385a0836043603254a1405154a03260a3404385a185a083604354a1538043808150a34053408140a154 box36653_7_gram394_run8_eq (run_from_eq row36653Orientation.signs 8 31 0x6432425143602160615021503240652054205410618442634063506260523240428664858265658460434251405164a054a065204385a0836043603254a1405154a03260a3404385a185a0836043 box36653_7_gram394_run16_eq (run_from_eq row36653Orientation.signs 8 23 0x6432425143602160615021503240652054205410618442634063506260523240428664858265658460434251405164a054a065204385a0836043603254a1 box36653_7_gram394_run24_eq (run_from_eq row36653Orientation.signs 8 15 0x64324251436021606150215032406520542054106184426340635062605232404286648582656584604342514051 box36653_7_gram394_run32_eq (run_from_eq row36653Orientation.signs 8 7 0x643242514360216061502150324065205420541061844263406350626052 box36653_7_gram394_run40_eq (box36653_7_gram394_run48_eq))))))

def box36653_7_gram394 : Tree 11 := .close 55 0x6432425143602160615021503240652054205410618442634063506260523240428664858265658460434251405164a054a065204385a0836043603254a1405154a03260a3404385a185a083604354a1538043808150a34053408140a154a0524051438054a853a8a28540515480
private theorem box36653_7_gram394_checked : box36653_7_gram394.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram386_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram394_run (by decide +kernel)

def box36653_7_gram386 : Tree 11 := .split 0 0x0 5 8 (-20257553397647) box36653_7_gram387 box36653_7_gram394
private theorem box36653_7_gram386_checked : box36653_7_gram386.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram366_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram386_run box36653_7_gram386_left_eq box36653_7_gram386_right_eq box36653_7_gram387_checked box36653_7_gram394_checked

def box36653_7_gram366 : Tree 11 := .split 1 0xa083 5 8 (-45600282120600) box36653_7_gram367 box36653_7_gram386
private theorem box36653_7_gram366_checked : box36653_7_gram366.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram365_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram366_run box36653_7_gram366_left_eq box36653_7_gram366_right_eq box36653_7_gram367_checked box36653_7_gram386_checked

private def box36653_7_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram365_right.bind (run row36653Orientation.signs 3 0x408360838130))).map Grid.toRows)
private def box36653_7_gram395_run0 : Option (Grid 11) := box36653_7_gram395_run0Rows.map Grid.ofRows
private theorem box36653_7_gram395_run0_eq : (box36653_7_gram365_right.bind (run row36653Orientation.signs 3 0x408360838130)) = box36653_7_gram395_run0 := by decide +kernel

private theorem box36653_7_gram395_run : box36653_7_gram365_right.bind (run row36653Orientation.signs 3 0x408360838130) = box36653_7_gram395_run0 :=
  box36653_7_gram395_run0_eq

private def box36653_7_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram395_run0 0 0 5 8 (-45600282120600) false).map Grid.toRows)
private def box36653_7_gram395_left : Option (Grid 11) := box36653_7_gram395_leftRows.map Grid.ofRows
private theorem box36653_7_gram395_left_eq : splitChild? row36653Orientation.signs box36653_7_gram395_run0 0 0 5 8 (-45600282120600) false = box36653_7_gram395_left := by decide +kernel

private def box36653_7_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram395_run0 0 0 5 8 (-45600282120600) true).map Grid.toRows)
private def box36653_7_gram395_right : Option (Grid 11) := box36653_7_gram395_rightRows.map Grid.ofRows
private theorem box36653_7_gram395_right_eq : splitChild? row36653Orientation.signs box36653_7_gram395_run0 0 0 5 8 (-45600282120600) true = box36653_7_gram395_right := by decide +kernel

private theorem box36653_7_gram396_run : box36653_7_gram395_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram395_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram395_left

private def box36653_7_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram395_left 0 0 0 8 (172313925735362) false).map Grid.toRows)
private def box36653_7_gram396_left : Option (Grid 11) := box36653_7_gram396_leftRows.map Grid.ofRows
private theorem box36653_7_gram396_left_eq : splitChild? row36653Orientation.signs box36653_7_gram395_left 0 0 0 8 (172313925735362) false = box36653_7_gram396_left := by decide +kernel

private def box36653_7_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram395_left 0 0 0 8 (172313925735362) true).map Grid.toRows)
private def box36653_7_gram396_right : Option (Grid 11) := box36653_7_gram396_rightRows.map Grid.ofRows
private theorem box36653_7_gram396_right_eq : splitChild? row36653Orientation.signs box36653_7_gram395_left 0 0 0 8 (172313925735362) true = box36653_7_gram396_right := by decide +kernel

private def box36653_7_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram396_left.bind (run row36653Orientation.signs 5 0x53a8a384408343803180))).map Grid.toRows)
private def box36653_7_gram397_run0 : Option (Grid 11) := box36653_7_gram397_run0Rows.map Grid.ofRows
private theorem box36653_7_gram397_run0_eq : (box36653_7_gram396_left.bind (run row36653Orientation.signs 5 0x53a8a384408343803180)) = box36653_7_gram397_run0 := by decide +kernel

private theorem box36653_7_gram397_run : box36653_7_gram396_left.bind (run row36653Orientation.signs 5 0x53a8a384408343803180) = box36653_7_gram397_run0 :=
  box36653_7_gram397_run0_eq

private def box36653_7_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram397_run0 0 0 0 5 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram397_left : Option (Grid 11) := box36653_7_gram397_leftRows.map Grid.ofRows
private theorem box36653_7_gram397_left_eq : splitChild? row36653Orientation.signs box36653_7_gram397_run0 0 0 0 5 (121628468289456) false = box36653_7_gram397_left := by decide +kernel

private def box36653_7_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram397_run0 0 0 0 5 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram397_right : Option (Grid 11) := box36653_7_gram397_rightRows.map Grid.ofRows
private theorem box36653_7_gram397_right_eq : splitChild? row36653Orientation.signs box36653_7_gram397_run0 0 0 0 5 (121628468289456) true = box36653_7_gram397_right := by decide +kernel

private def box36653_7_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram397_left.bind (run row36653Orientation.signs 4 0x5310815282102150))).map Grid.toRows)
private def box36653_7_gram398_run0 : Option (Grid 11) := box36653_7_gram398_run0Rows.map Grid.ofRows
private theorem box36653_7_gram398_run0_eq : (box36653_7_gram397_left.bind (run row36653Orientation.signs 4 0x5310815282102150)) = box36653_7_gram398_run0 := by decide +kernel

private theorem box36653_7_gram398_run : box36653_7_gram397_left.bind (run row36653Orientation.signs 4 0x5310815282102150) = box36653_7_gram398_run0 :=
  box36653_7_gram398_run0_eq

private def box36653_7_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram398_run0 0 0 5 8 (-70943010843553) false).map Grid.toRows)
private def box36653_7_gram398_left : Option (Grid 11) := box36653_7_gram398_leftRows.map Grid.ofRows
private theorem box36653_7_gram398_left_eq : splitChild? row36653Orientation.signs box36653_7_gram398_run0 0 0 5 8 (-70943010843553) false = box36653_7_gram398_left := by decide +kernel

private def box36653_7_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram398_run0 0 0 5 8 (-70943010843553) true).map Grid.toRows)
private def box36653_7_gram398_right : Option (Grid 11) := box36653_7_gram398_rightRows.map Grid.ofRows
private theorem box36653_7_gram398_right_eq : splitChild? row36653Orientation.signs box36653_7_gram398_run0 0 0 5 8 (-70943010843553) true = box36653_7_gram398_right := by decide +kernel

private def box36653_7_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram398_left.bind (run row36653Orientation.signs 8 0x83a5a385a3545431538053603150531053a831808150))).map Grid.toRows)
private def box36653_7_gram399_run0 : Option (Grid 11) := box36653_7_gram399_run0Rows.map Grid.ofRows
private theorem box36653_7_gram399_run0_eq : (box36653_7_gram398_left.bind (run row36653Orientation.signs 8 0x83a5a385a3545431538053603150531053a831808150)) = box36653_7_gram399_run0 := by decide +kernel

private def box36653_7_gram399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram399_run0.bind (run row36653Orientation.signs 3 0x83a5a385a354))).map Grid.toRows)
private def box36653_7_gram399_run8 : Option (Grid 11) := box36653_7_gram399_run8Rows.map Grid.ofRows
private theorem box36653_7_gram399_run8_eq : (box36653_7_gram399_run0.bind (run row36653Orientation.signs 3 0x83a5a385a354)) = box36653_7_gram399_run8 := by decide +kernel

private theorem box36653_7_gram399_run : box36653_7_gram398_left.bind (run row36653Orientation.signs 11 0x83a5a385a3545431538053603150531053a831808150) = box36653_7_gram399_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x83a5a385a3545431538053603150531053a831808150 box36653_7_gram399_run0_eq (box36653_7_gram399_run8_eq)

def box36653_7_gram399 : Tree 11 := .close 11 0x83a5a385a3545431538053603150531053a831808150
private theorem box36653_7_gram399_checked : box36653_7_gram399.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram398_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram399_run (by decide +kernel)

private def box36653_7_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram398_right.bind (run row36653Orientation.signs 3 0x853053a85380))).map Grid.toRows)
private def box36653_7_gram400_run0 : Option (Grid 11) := box36653_7_gram400_run0Rows.map Grid.ofRows
private theorem box36653_7_gram400_run0_eq : (box36653_7_gram398_right.bind (run row36653Orientation.signs 3 0x853053a85380)) = box36653_7_gram400_run0 := by decide +kernel

private theorem box36653_7_gram400_run : box36653_7_gram398_right.bind (run row36653Orientation.signs 3 0x853053a85380) = box36653_7_gram400_run0 :=
  box36653_7_gram400_run0_eq

def box36653_7_gram400 : Tree 11 := .close 3 0x853053a85380
private theorem box36653_7_gram400_checked : box36653_7_gram400.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram398_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram400_run (by decide +kernel)

def box36653_7_gram398 : Tree 11 := .split 4 0x5310815282102150 5 8 (-70943010843553) box36653_7_gram399 box36653_7_gram400
private theorem box36653_7_gram398_checked : box36653_7_gram398.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram397_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram398_run box36653_7_gram398_left_eq box36653_7_gram398_right_eq box36653_7_gram399_checked box36653_7_gram400_checked

private def box36653_7_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram397_right.bind (run row36653Orientation.signs 8 0x31643154546364536153654354315360436031506520532053a8a35440636052325154313150653053a8a354654360525431438053a8a3544083654343805340541040512150))).map Grid.toRows)
private def box36653_7_gram401_run0 : Option (Grid 11) := box36653_7_gram401_run0Rows.map Grid.ofRows
private theorem box36653_7_gram401_run0_eq : (box36653_7_gram397_right.bind (run row36653Orientation.signs 8 0x31643154546364536153654354315360436031506520532053a8a35440636052325154313150653053a8a354654360525431438053a8a3544083654343805340541040512150)) = box36653_7_gram401_run0 := by decide +kernel

private def box36653_7_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram401_run0.bind (run row36653Orientation.signs 8 0x31643154546364536153654354315360436031506520532053a8a35440636052325154313150653053a8a354654360525431438053a8))).map Grid.toRows)
private def box36653_7_gram401_run8 : Option (Grid 11) := box36653_7_gram401_run8Rows.map Grid.ofRows
private theorem box36653_7_gram401_run8_eq : (box36653_7_gram401_run0.bind (run row36653Orientation.signs 8 0x31643154546364536153654354315360436031506520532053a8a35440636052325154313150653053a8a354654360525431438053a8)) = box36653_7_gram401_run8 := by decide +kernel

private def box36653_7_gram401_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram401_run8.bind (run row36653Orientation.signs 8 0x31643154546364536153654354315360436031506520532053a8a35440636052325154313150))).map Grid.toRows)
private def box36653_7_gram401_run16 : Option (Grid 11) := box36653_7_gram401_run16Rows.map Grid.ofRows
private theorem box36653_7_gram401_run16_eq : (box36653_7_gram401_run8.bind (run row36653Orientation.signs 8 0x31643154546364536153654354315360436031506520532053a8a35440636052325154313150)) = box36653_7_gram401_run16 := by decide +kernel

private def box36653_7_gram401_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram401_run16.bind (run row36653Orientation.signs 8 0x31643154546364536153654354315360436031506520))).map Grid.toRows)
private def box36653_7_gram401_run24 : Option (Grid 11) := box36653_7_gram401_run24Rows.map Grid.ofRows
private theorem box36653_7_gram401_run24_eq : (box36653_7_gram401_run16.bind (run row36653Orientation.signs 8 0x31643154546364536153654354315360436031506520)) = box36653_7_gram401_run24 := by decide +kernel

private def box36653_7_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram401_run24.bind (run row36653Orientation.signs 3 0x316431545463))).map Grid.toRows)
private def box36653_7_gram401_run32 : Option (Grid 11) := box36653_7_gram401_run32Rows.map Grid.ofRows
private theorem box36653_7_gram401_run32_eq : (box36653_7_gram401_run24.bind (run row36653Orientation.signs 3 0x316431545463)) = box36653_7_gram401_run32 := by decide +kernel

private theorem box36653_7_gram401_run : box36653_7_gram397_right.bind (run row36653Orientation.signs 35 0x31643154546364536153654354315360436031506520532053a8a35440636052325154313150653053a8a354654360525431438053a8a3544083654343805340541040512150) = box36653_7_gram401_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x31643154546364536153654354315360436031506520532053a8a35440636052325154313150653053a8a354654360525431438053a8a3544083654343805340541040512150 box36653_7_gram401_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x31643154546364536153654354315360436031506520532053a8a35440636052325154313150653053a8a354654360525431438053a8 box36653_7_gram401_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x31643154546364536153654354315360436031506520532053a8a35440636052325154313150 box36653_7_gram401_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x31643154546364536153654354315360436031506520 box36653_7_gram401_run24_eq (box36653_7_gram401_run32_eq))))

def box36653_7_gram401 : Tree 11 := .close 35 0x31643154546364536153654354315360436031506520532053a8a35440636052325154313150653053a8a354654360525431438053a8a3544083654343805340541040512150
private theorem box36653_7_gram401_checked : box36653_7_gram401.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram397_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram401_run (by decide +kernel)

def box36653_7_gram397 : Tree 11 := .split 5 0x53a8a384408343803180 0 5 (121628468289456) box36653_7_gram398 box36653_7_gram401
private theorem box36653_7_gram397_checked : box36653_7_gram397.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram396_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram397_run box36653_7_gram397_left_eq box36653_7_gram397_right_eq box36653_7_gram398_checked box36653_7_gram401_checked

private def box36653_7_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram396_right.bind (run row36653Orientation.signs 8 0x43a5438553a4543131605320612032a84385a2546143605254314380326031606530823032a84286a2856184a3544063645360525431653082305320421053a832a8a3546543543143805360532053a832a8a35453a8a354408354314380541053a8a38440834380326061205310a2856083408365824380318081308210))).map Grid.toRows)
private def box36653_7_gram402_run0 : Option (Grid 11) := box36653_7_gram402_run0Rows.map Grid.ofRows
private theorem box36653_7_gram402_run0_eq : (box36653_7_gram396_right.bind (run row36653Orientation.signs 8 0x43a5438553a4543131605320612032a84385a2546143605254314380326031606530823032a84286a2856184a3544063645360525431653082305320421053a832a8a3546543543143805360532053a832a8a35453a8a354408354314380541053a8a38440834380326061205310a2856083408365824380318081308210)) = box36653_7_gram402_run0 := by decide +kernel

private def box36653_7_gram402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram402_run0.bind (run row36653Orientation.signs 8 0x43a5438553a4543131605320612032a84385a2546143605254314380326031606530823032a84286a2856184a3544063645360525431653082305320421053a832a8a3546543543143805360532053a832a8a35453a8a354408354314380541053a8a38440834380326061205310))).map Grid.toRows)
private def box36653_7_gram402_run8 : Option (Grid 11) := box36653_7_gram402_run8Rows.map Grid.ofRows
private theorem box36653_7_gram402_run8_eq : (box36653_7_gram402_run0.bind (run row36653Orientation.signs 8 0x43a5438553a4543131605320612032a84385a2546143605254314380326031606530823032a84286a2856184a3544063645360525431653082305320421053a832a8a3546543543143805360532053a832a8a35453a8a354408354314380541053a8a38440834380326061205310)) = box36653_7_gram402_run8 := by decide +kernel

private def box36653_7_gram402_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram402_run8.bind (run row36653Orientation.signs 8 0x43a5438553a4543131605320612032a84385a2546143605254314380326031606530823032a84286a2856184a3544063645360525431653082305320421053a832a8a3546543543143805360532053a832a8a35453a8a354408354314380))).map Grid.toRows)
private def box36653_7_gram402_run16 : Option (Grid 11) := box36653_7_gram402_run16Rows.map Grid.ofRows
private theorem box36653_7_gram402_run16_eq : (box36653_7_gram402_run8.bind (run row36653Orientation.signs 8 0x43a5438553a4543131605320612032a84385a2546143605254314380326031606530823032a84286a2856184a3544063645360525431653082305320421053a832a8a3546543543143805360532053a832a8a35453a8a354408354314380)) = box36653_7_gram402_run16 := by decide +kernel

private def box36653_7_gram402_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram402_run16.bind (run row36653Orientation.signs 8 0x43a5438553a4543131605320612032a84385a2546143605254314380326031606530823032a84286a2856184a3544063645360525431653082305320421053a832a8a35465435431438053605320))).map Grid.toRows)
private def box36653_7_gram402_run24 : Option (Grid 11) := box36653_7_gram402_run24Rows.map Grid.ofRows
private theorem box36653_7_gram402_run24_eq : (box36653_7_gram402_run16.bind (run row36653Orientation.signs 8 0x43a5438553a4543131605320612032a84385a2546143605254314380326031606530823032a84286a2856184a3544063645360525431653082305320421053a832a8a35465435431438053605320)) = box36653_7_gram402_run24 := by decide +kernel

private def box36653_7_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram402_run24.bind (run row36653Orientation.signs 8 0x43a5438553a4543131605320612032a84385a2546143605254314380326031606530823032a84286a2856184a35440636453605254316530823053204210))).map Grid.toRows)
private def box36653_7_gram402_run32 : Option (Grid 11) := box36653_7_gram402_run32Rows.map Grid.ofRows
private theorem box36653_7_gram402_run32_eq : (box36653_7_gram402_run24.bind (run row36653Orientation.signs 8 0x43a5438553a4543131605320612032a84385a2546143605254314380326031606530823032a84286a2856184a35440636453605254316530823053204210)) = box36653_7_gram402_run32 := by decide +kernel

private def box36653_7_gram402_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram402_run32.bind (run row36653Orientation.signs 8 0x43a5438553a4543131605320612032a84385a2546143605254314380326031606530823032a84286a2856184a354))).map Grid.toRows)
private def box36653_7_gram402_run40 : Option (Grid 11) := box36653_7_gram402_run40Rows.map Grid.ofRows
private theorem box36653_7_gram402_run40_eq : (box36653_7_gram402_run32.bind (run row36653Orientation.signs 8 0x43a5438553a4543131605320612032a84385a2546143605254314380326031606530823032a84286a2856184a354)) = box36653_7_gram402_run40 := by decide +kernel

private def box36653_7_gram402_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram402_run40.bind (run row36653Orientation.signs 8 0x43a5438553a4543131605320612032a84385a25461436052543143803260))).map Grid.toRows)
private def box36653_7_gram402_run48 : Option (Grid 11) := box36653_7_gram402_run48Rows.map Grid.ofRows
private theorem box36653_7_gram402_run48_eq : (box36653_7_gram402_run40.bind (run row36653Orientation.signs 8 0x43a5438553a4543131605320612032a84385a25461436052543143803260)) = box36653_7_gram402_run48 := by decide +kernel

private def box36653_7_gram402_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram402_run48.bind (run row36653Orientation.signs 7 0x43a5438553a45431316053206120))).map Grid.toRows)
private def box36653_7_gram402_run56 : Option (Grid 11) := box36653_7_gram402_run56Rows.map Grid.ofRows
private theorem box36653_7_gram402_run56_eq : (box36653_7_gram402_run48.bind (run row36653Orientation.signs 7 0x43a5438553a45431316053206120)) = box36653_7_gram402_run56 := by decide +kernel

private theorem box36653_7_gram402_run : box36653_7_gram396_right.bind (run row36653Orientation.signs 63 0x43a5438553a4543131605320612032a84385a2546143605254314380326031606530823032a84286a2856184a3544063645360525431653082305320421053a832a8a3546543543143805360532053a832a8a35453a8a354408354314380541053a8a38440834380326061205310a2856083408365824380318081308210) = box36653_7_gram402_run56 :=
  run_from_eq row36653Orientation.signs 8 55 0x43a5438553a4543131605320612032a84385a2546143605254314380326031606530823032a84286a2856184a3544063645360525431653082305320421053a832a8a3546543543143805360532053a832a8a35453a8a354408354314380541053a8a38440834380326061205310a2856083408365824380318081308210 box36653_7_gram402_run0_eq (run_from_eq row36653Orientation.signs 8 47 0x43a5438553a4543131605320612032a84385a2546143605254314380326031606530823032a84286a2856184a3544063645360525431653082305320421053a832a8a3546543543143805360532053a832a8a35453a8a354408354314380541053a8a38440834380326061205310 box36653_7_gram402_run8_eq (run_from_eq row36653Orientation.signs 8 39 0x43a5438553a4543131605320612032a84385a2546143605254314380326031606530823032a84286a2856184a3544063645360525431653082305320421053a832a8a3546543543143805360532053a832a8a35453a8a354408354314380 box36653_7_gram402_run16_eq (run_from_eq row36653Orientation.signs 8 31 0x43a5438553a4543131605320612032a84385a2546143605254314380326031606530823032a84286a2856184a3544063645360525431653082305320421053a832a8a35465435431438053605320 box36653_7_gram402_run24_eq (run_from_eq row36653Orientation.signs 8 23 0x43a5438553a4543131605320612032a84385a2546143605254314380326031606530823032a84286a2856184a35440636453605254316530823053204210 box36653_7_gram402_run32_eq (run_from_eq row36653Orientation.signs 8 15 0x43a5438553a4543131605320612032a84385a2546143605254314380326031606530823032a84286a2856184a354 box36653_7_gram402_run40_eq (run_from_eq row36653Orientation.signs 8 7 0x43a5438553a4543131605320612032a84385a25461436052543143803260 box36653_7_gram402_run48_eq (box36653_7_gram402_run56_eq)))))))

def box36653_7_gram402 : Tree 11 := .close 63 0x43a5438553a4543131605320612032a84385a2546143605254314380326031606530823032a84286a2856184a3544063645360525431653082305320421053a832a8a3546543543143805360532053a832a8a35453a8a354408354314380541053a8a38440834380326061205310a2856083408365824380318081308210
private theorem box36653_7_gram402_checked : box36653_7_gram402.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram396_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram402_run (by decide +kernel)

def box36653_7_gram396 : Tree 11 := .split 0 0x0 0 8 (172313925735362) box36653_7_gram397 box36653_7_gram402
private theorem box36653_7_gram396_checked : box36653_7_gram396.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram395_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram396_run box36653_7_gram396_left_eq box36653_7_gram396_right_eq box36653_7_gram397_checked box36653_7_gram402_checked

private def box36653_7_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram395_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_7_gram403_run0 : Option (Grid 11) := box36653_7_gram403_run0Rows.map Grid.ofRows
private theorem box36653_7_gram403_run0_eq : (box36653_7_gram395_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_7_gram403_run0 := by decide +kernel

private theorem box36653_7_gram403_run : box36653_7_gram395_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_7_gram403_run0 :=
  box36653_7_gram403_run0_eq

private def box36653_7_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram403_run0 0 0 0 8 (172313925735362) false).map Grid.toRows)
private def box36653_7_gram403_left : Option (Grid 11) := box36653_7_gram403_leftRows.map Grid.ofRows
private theorem box36653_7_gram403_left_eq : splitChild? row36653Orientation.signs box36653_7_gram403_run0 0 0 0 8 (172313925735362) false = box36653_7_gram403_left := by decide +kernel

private def box36653_7_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram403_run0 0 0 0 8 (172313925735362) true).map Grid.toRows)
private def box36653_7_gram403_right : Option (Grid 11) := box36653_7_gram403_rightRows.map Grid.ofRows
private theorem box36653_7_gram403_right_eq : splitChild? row36653Orientation.signs box36653_7_gram403_run0 0 0 0 8 (172313925735362) true = box36653_7_gram403_right := by decide +kernel

private def box36653_7_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram403_left.bind (run row36653Orientation.signs 5 0x5310a384408343803180))).map Grid.toRows)
private def box36653_7_gram404_run0 : Option (Grid 11) := box36653_7_gram404_run0Rows.map Grid.ofRows
private theorem box36653_7_gram404_run0_eq : (box36653_7_gram403_left.bind (run row36653Orientation.signs 5 0x5310a384408343803180)) = box36653_7_gram404_run0 := by decide +kernel

private theorem box36653_7_gram404_run : box36653_7_gram403_left.bind (run row36653Orientation.signs 5 0x5310a384408343803180) = box36653_7_gram404_run0 :=
  box36653_7_gram404_run0_eq

private def box36653_7_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram404_run0 0 0 5 8 (-20257553397647) false).map Grid.toRows)
private def box36653_7_gram404_left : Option (Grid 11) := box36653_7_gram404_leftRows.map Grid.ofRows
private theorem box36653_7_gram404_left_eq : splitChild? row36653Orientation.signs box36653_7_gram404_run0 0 0 5 8 (-20257553397647) false = box36653_7_gram404_left := by decide +kernel

private def box36653_7_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram404_run0 0 0 5 8 (-20257553397647) true).map Grid.toRows)
private def box36653_7_gram404_right : Option (Grid 11) := box36653_7_gram404_rightRows.map Grid.ofRows
private theorem box36653_7_gram404_right_eq : splitChild? row36653Orientation.signs box36653_7_gram404_run0 0 0 5 8 (-20257553397647) true = box36653_7_gram404_right := by decide +kernel

private def box36653_7_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram404_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_7_gram405_run0 : Option (Grid 11) := box36653_7_gram405_run0Rows.map Grid.ofRows
private theorem box36653_7_gram405_run0_eq : (box36653_7_gram404_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_7_gram405_run0 := by decide +kernel

private theorem box36653_7_gram405_run : box36653_7_gram404_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_7_gram405_run0 :=
  box36653_7_gram405_run0_eq

private def box36653_7_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram405_run0 0 0 0 5 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram405_left : Option (Grid 11) := box36653_7_gram405_leftRows.map Grid.ofRows
private theorem box36653_7_gram405_left_eq : splitChild? row36653Orientation.signs box36653_7_gram405_run0 0 0 0 5 (121628468289456) false = box36653_7_gram405_left := by decide +kernel

private def box36653_7_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram405_run0 0 0 0 5 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram405_right : Option (Grid 11) := box36653_7_gram405_rightRows.map Grid.ofRows
private theorem box36653_7_gram405_right_eq : splitChild? row36653Orientation.signs box36653_7_gram405_run0 0 0 0 5 (121628468289456) true = box36653_7_gram405_right := by decide +kernel

private def box36653_7_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram405_left.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_7_gram406_run0 : Option (Grid 11) := box36653_7_gram406_run0Rows.map Grid.ofRows
private theorem box36653_7_gram406_run0_eq : (box36653_7_gram405_left.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_7_gram406_run0 := by decide +kernel

private theorem box36653_7_gram406_run : box36653_7_gram405_left.bind (run row36653Orientation.signs 2 0x80535380) = box36653_7_gram406_run0 :=
  box36653_7_gram406_run0_eq

def box36653_7_gram406 : Tree 11 := .close 2 0x80535380
private theorem box36653_7_gram406_checked : box36653_7_gram406.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram405_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram406_run (by decide +kernel)

private def box36653_7_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram405_right.bind (run row36653Orientation.signs 8 0x83a5a385a35453808530541053a8a385438550835380))).map Grid.toRows)
private def box36653_7_gram407_run0 : Option (Grid 11) := box36653_7_gram407_run0Rows.map Grid.ofRows
private theorem box36653_7_gram407_run0_eq : (box36653_7_gram405_right.bind (run row36653Orientation.signs 8 0x83a5a385a35453808530541053a8a385438550835380)) = box36653_7_gram407_run0 := by decide +kernel

private def box36653_7_gram407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram407_run0.bind (run row36653Orientation.signs 3 0x83a5a385a354))).map Grid.toRows)
private def box36653_7_gram407_run8 : Option (Grid 11) := box36653_7_gram407_run8Rows.map Grid.ofRows
private theorem box36653_7_gram407_run8_eq : (box36653_7_gram407_run0.bind (run row36653Orientation.signs 3 0x83a5a385a354)) = box36653_7_gram407_run8 := by decide +kernel

private theorem box36653_7_gram407_run : box36653_7_gram405_right.bind (run row36653Orientation.signs 11 0x83a5a385a35453808530541053a8a385438550835380) = box36653_7_gram407_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x83a5a385a35453808530541053a8a385438550835380 box36653_7_gram407_run0_eq (box36653_7_gram407_run8_eq)

def box36653_7_gram407 : Tree 11 := .close 11 0x83a5a385a35453808530541053a8a385438550835380
private theorem box36653_7_gram407_checked : box36653_7_gram407.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram405_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram407_run (by decide +kernel)

def box36653_7_gram405 : Tree 11 := .split 1 0x53a8 0 5 (121628468289456) box36653_7_gram406 box36653_7_gram407
private theorem box36653_7_gram405_checked : box36653_7_gram405.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram404_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram405_run box36653_7_gram405_left_eq box36653_7_gram405_right_eq box36653_7_gram406_checked box36653_7_gram407_checked

private def box36653_7_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram404_right.bind (run row36653Orientation.signs 8 0xa054a043a052405150414380541054a8a385a285405154805380))).map Grid.toRows)
private def box36653_7_gram408_run0 : Option (Grid 11) := box36653_7_gram408_run0Rows.map Grid.ofRows
private theorem box36653_7_gram408_run0_eq : (box36653_7_gram404_right.bind (run row36653Orientation.signs 8 0xa054a043a052405150414380541054a8a385a285405154805380)) = box36653_7_gram408_run0 := by decide +kernel

private def box36653_7_gram408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram408_run0.bind (run row36653Orientation.signs 5 0xa054a043a05240515041))).map Grid.toRows)
private def box36653_7_gram408_run8 : Option (Grid 11) := box36653_7_gram408_run8Rows.map Grid.ofRows
private theorem box36653_7_gram408_run8_eq : (box36653_7_gram408_run0.bind (run row36653Orientation.signs 5 0xa054a043a05240515041)) = box36653_7_gram408_run8 := by decide +kernel

private theorem box36653_7_gram408_run : box36653_7_gram404_right.bind (run row36653Orientation.signs 13 0xa054a043a052405150414380541054a8a385a285405154805380) = box36653_7_gram408_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa054a043a052405150414380541054a8a385a285405154805380 box36653_7_gram408_run0_eq (box36653_7_gram408_run8_eq)

def box36653_7_gram408 : Tree 11 := .close 13 0xa054a043a052405150414380541054a8a385a285405154805380
private theorem box36653_7_gram408_checked : box36653_7_gram408.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram404_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram408_run (by decide +kernel)

def box36653_7_gram404 : Tree 11 := .split 5 0x5310a384408343803180 5 8 (-20257553397647) box36653_7_gram405 box36653_7_gram408
private theorem box36653_7_gram404_checked : box36653_7_gram404.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram403_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram404_run box36653_7_gram404_left_eq box36653_7_gram404_right_eq box36653_7_gram405_checked box36653_7_gram408_checked

private def box36653_7_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram403_right.bind (run row36653Orientation.signs 8 0x43854083541043854083438053603260541053106083408365824380318081308210))).map Grid.toRows)
private def box36653_7_gram409_run0 : Option (Grid 11) := box36653_7_gram409_run0Rows.map Grid.ofRows
private theorem box36653_7_gram409_run0_eq : (box36653_7_gram403_right.bind (run row36653Orientation.signs 8 0x43854083541043854083438053603260541053106083408365824380318081308210)) = box36653_7_gram409_run0 := by decide +kernel

private def box36653_7_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram409_run0.bind (run row36653Orientation.signs 8 0x438540835410438540834380536032605410))).map Grid.toRows)
private def box36653_7_gram409_run8 : Option (Grid 11) := box36653_7_gram409_run8Rows.map Grid.ofRows
private theorem box36653_7_gram409_run8_eq : (box36653_7_gram409_run0.bind (run row36653Orientation.signs 8 0x438540835410438540834380536032605410)) = box36653_7_gram409_run8 := by decide +kernel

private def box36653_7_gram409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram409_run8.bind (run row36653Orientation.signs 1 0x4385))).map Grid.toRows)
private def box36653_7_gram409_run16 : Option (Grid 11) := box36653_7_gram409_run16Rows.map Grid.ofRows
private theorem box36653_7_gram409_run16_eq : (box36653_7_gram409_run8.bind (run row36653Orientation.signs 1 0x4385)) = box36653_7_gram409_run16 := by decide +kernel

private theorem box36653_7_gram409_run : box36653_7_gram403_right.bind (run row36653Orientation.signs 17 0x43854083541043854083438053603260541053106083408365824380318081308210) = box36653_7_gram409_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x43854083541043854083438053603260541053106083408365824380318081308210 box36653_7_gram409_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x438540835410438540834380536032605410 box36653_7_gram409_run8_eq (box36653_7_gram409_run16_eq))

private def box36653_7_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram409_run16 0 0 5 8 (-20257553397647) false).map Grid.toRows)
private def box36653_7_gram409_left : Option (Grid 11) := box36653_7_gram409_leftRows.map Grid.ofRows
private theorem box36653_7_gram409_left_eq : splitChild? row36653Orientation.signs box36653_7_gram409_run16 0 0 5 8 (-20257553397647) false = box36653_7_gram409_left := by decide +kernel

private def box36653_7_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram409_run16 0 0 5 8 (-20257553397647) true).map Grid.toRows)
private def box36653_7_gram409_right : Option (Grid 11) := box36653_7_gram409_rightRows.map Grid.ofRows
private theorem box36653_7_gram409_right_eq : splitChild? row36653Orientation.signs box36653_7_gram409_run16 0 0 5 8 (-20257553397647) true = box36653_7_gram409_right := by decide +kernel

private def box36653_7_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram409_left.bind (run row36653Orientation.signs 8 0x108481545463816340638153614365826152605240515431315065308230532053a8438532856584a35450836453543153a84385a38453805410))).map Grid.toRows)
private def box36653_7_gram410_run0 : Option (Grid 11) := box36653_7_gram410_run0Rows.map Grid.ofRows
private theorem box36653_7_gram410_run0_eq : (box36653_7_gram409_left.bind (run row36653Orientation.signs 8 0x108481545463816340638153614365826152605240515431315065308230532053a8438532856584a35450836453543153a84385a38453805410)) = box36653_7_gram410_run0 := by decide +kernel

private def box36653_7_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram410_run0.bind (run row36653Orientation.signs 8 0x108481545463816340638153614365826152605240515431315065308230532053a8438532856584a354))).map Grid.toRows)
private def box36653_7_gram410_run8 : Option (Grid 11) := box36653_7_gram410_run8Rows.map Grid.ofRows
private theorem box36653_7_gram410_run8_eq : (box36653_7_gram410_run0.bind (run row36653Orientation.signs 8 0x108481545463816340638153614365826152605240515431315065308230532053a8438532856584a354)) = box36653_7_gram410_run8 := by decide +kernel

private def box36653_7_gram410_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram410_run8.bind (run row36653Orientation.signs 8 0x1084815454638163406381536143658261526052405154313150))).map Grid.toRows)
private def box36653_7_gram410_run16 : Option (Grid 11) := box36653_7_gram410_run16Rows.map Grid.ofRows
private theorem box36653_7_gram410_run16_eq : (box36653_7_gram410_run8.bind (run row36653Orientation.signs 8 0x1084815454638163406381536143658261526052405154313150)) = box36653_7_gram410_run16 := by decide +kernel

private def box36653_7_gram410_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram410_run16.bind (run row36653Orientation.signs 5 0x10848154546381634063))).map Grid.toRows)
private def box36653_7_gram410_run24 : Option (Grid 11) := box36653_7_gram410_run24Rows.map Grid.ofRows
private theorem box36653_7_gram410_run24_eq : (box36653_7_gram410_run16.bind (run row36653Orientation.signs 5 0x10848154546381634063)) = box36653_7_gram410_run24 := by decide +kernel

private theorem box36653_7_gram410_run : box36653_7_gram409_left.bind (run row36653Orientation.signs 29 0x108481545463816340638153614365826152605240515431315065308230532053a8438532856584a35450836453543153a84385a38453805410) = box36653_7_gram410_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x108481545463816340638153614365826152605240515431315065308230532053a8438532856584a35450836453543153a84385a38453805410 box36653_7_gram410_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x108481545463816340638153614365826152605240515431315065308230532053a8438532856584a354 box36653_7_gram410_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x1084815454638163406381536143658261526052405154313150 box36653_7_gram410_run16_eq (box36653_7_gram410_run24_eq)))

def box36653_7_gram410 : Tree 11 := .close 29 0x108481545463816340638153614365826152605240515431315065308230532053a8438532856584a35450836453543153a84385a38453805410
private theorem box36653_7_gram410_checked : box36653_7_gram410.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram409_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram410_run (by decide +kernel)

private def box36653_7_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram409_right.bind (run row36653Orientation.signs 8 0x4053405150415431318054a853a8438581525380))).map Grid.toRows)
private def box36653_7_gram411_run0 : Option (Grid 11) := box36653_7_gram411_run0Rows.map Grid.ofRows
private theorem box36653_7_gram411_run0_eq : (box36653_7_gram409_right.bind (run row36653Orientation.signs 8 0x4053405150415431318054a853a8438581525380)) = box36653_7_gram411_run0 := by decide +kernel

private def box36653_7_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram411_run0.bind (run row36653Orientation.signs 2 0x40534051))).map Grid.toRows)
private def box36653_7_gram411_run8 : Option (Grid 11) := box36653_7_gram411_run8Rows.map Grid.ofRows
private theorem box36653_7_gram411_run8_eq : (box36653_7_gram411_run0.bind (run row36653Orientation.signs 2 0x40534051)) = box36653_7_gram411_run8 := by decide +kernel

private theorem box36653_7_gram411_run : box36653_7_gram409_right.bind (run row36653Orientation.signs 10 0x4053405150415431318054a853a8438581525380) = box36653_7_gram411_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4053405150415431318054a853a8438581525380 box36653_7_gram411_run0_eq (box36653_7_gram411_run8_eq)

def box36653_7_gram411 : Tree 11 := .close 10 0x4053405150415431318054a853a8438581525380
private theorem box36653_7_gram411_checked : box36653_7_gram411.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram409_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram411_run (by decide +kernel)

def box36653_7_gram409 : Tree 11 := .split 17 0x43854083541043854083438053603260541053106083408365824380318081308210 5 8 (-20257553397647) box36653_7_gram410 box36653_7_gram411
private theorem box36653_7_gram409_checked : box36653_7_gram409.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram403_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram409_run box36653_7_gram409_left_eq box36653_7_gram409_right_eq box36653_7_gram410_checked box36653_7_gram411_checked

def box36653_7_gram403 : Tree 11 := .split 1 0x53a8 0 8 (172313925735362) box36653_7_gram404 box36653_7_gram409
private theorem box36653_7_gram403_checked : box36653_7_gram403.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram395_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram403_run box36653_7_gram403_left_eq box36653_7_gram403_right_eq box36653_7_gram404_checked box36653_7_gram409_checked

def box36653_7_gram395 : Tree 11 := .split 3 0x408360838130 5 8 (-45600282120600) box36653_7_gram396 box36653_7_gram403
private theorem box36653_7_gram395_checked : box36653_7_gram395.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram365_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram395_run box36653_7_gram395_left_eq box36653_7_gram395_right_eq box36653_7_gram396_checked box36653_7_gram403_checked

def box36653_7_gram365 : Tree 11 := .split 2 0x21505320 0 8 (146971197012409) box36653_7_gram366 box36653_7_gram395
theorem box36653_7_gram365_checked : box36653_7_gram365.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram364_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram365_run box36653_7_gram365_left_eq box36653_7_gram365_right_eq box36653_7_gram366_checked box36653_7_gram395_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

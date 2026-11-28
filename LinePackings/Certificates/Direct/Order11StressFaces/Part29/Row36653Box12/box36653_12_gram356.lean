module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

/-! # Gram checks for row 36653 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_12_gram356_run : box36653_12_gram340_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram340_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram340_right

private def box36653_12_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram340_right 0 0 0 5 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram356_left : Option (Grid 11) := box36653_12_gram356_leftRows.map Grid.ofRows
private theorem box36653_12_gram356_left_eq : splitChild? row36653Orientation.signs box36653_12_gram340_right 0 0 0 5 (174951694146125) false = box36653_12_gram356_left := by decide +kernel

private def box36653_12_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram340_right 0 0 0 5 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram356_right : Option (Grid 11) := box36653_12_gram356_rightRows.map Grid.ofRows
private theorem box36653_12_gram356_right_eq : splitChild? row36653Orientation.signs box36653_12_gram340_right 0 0 0 5 (174951694146125) true = box36653_12_gram356_right := by decide +kernel

private theorem box36653_12_gram357_run : box36653_12_gram356_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram356_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram356_left

private def box36653_12_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram356_left 0 0 0 8 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram357_left : Option (Grid 11) := box36653_12_gram357_leftRows.map Grid.ofRows
private theorem box36653_12_gram357_left_eq : splitChild? row36653Orientation.signs box36653_12_gram356_left 0 0 0 8 (75534551577465) false = box36653_12_gram357_left := by decide +kernel

private def box36653_12_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram356_left 0 0 0 8 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram357_right : Option (Grid 11) := box36653_12_gram357_rightRows.map Grid.ofRows
private theorem box36653_12_gram357_right_eq : splitChild? row36653Orientation.signs box36653_12_gram356_left 0 0 0 8 (75534551577465) true = box36653_12_gram357_right := by decide +kernel

private def box36653_12_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram357_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_12_gram358_run0 : Option (Grid 11) := box36653_12_gram358_run0Rows.map Grid.ofRows
private theorem box36653_12_gram358_run0_eq : (box36653_12_gram357_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_12_gram358_run0 := by decide +kernel

private theorem box36653_12_gram358_run : box36653_12_gram357_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_12_gram358_run0 :=
  box36653_12_gram358_run0_eq

private def box36653_12_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram358_run0 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram358_left : Option (Grid 11) := box36653_12_gram358_leftRows.map Grid.ofRows
private theorem box36653_12_gram358_left_eq : splitChild? row36653Orientation.signs box36653_12_gram358_run0 0 0 5 8 (-75534551577466) false = box36653_12_gram358_left := by decide +kernel

private def box36653_12_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram358_run0 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram358_right : Option (Grid 11) := box36653_12_gram358_rightRows.map Grid.ofRows
private theorem box36653_12_gram358_right_eq : splitChild? row36653Orientation.signs box36653_12_gram358_run0 0 0 5 8 (-75534551577466) true = box36653_12_gram358_right := by decide +kernel

private def box36653_12_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram358_left.bind (run row36653Orientation.signs 3 0xa052a2858250))).map Grid.toRows)
private def box36653_12_gram359_run0 : Option (Grid 11) := box36653_12_gram359_run0Rows.map Grid.ofRows
private theorem box36653_12_gram359_run0_eq : (box36653_12_gram358_left.bind (run row36653Orientation.signs 3 0xa052a2858250)) = box36653_12_gram359_run0 := by decide +kernel

private theorem box36653_12_gram359_run : box36653_12_gram358_left.bind (run row36653Orientation.signs 3 0xa052a2858250) = box36653_12_gram359_run0 :=
  box36653_12_gram359_run0_eq

private def box36653_12_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram359_run0 0 0 0 5 (162524551325042) false).map Grid.toRows)
private def box36653_12_gram359_left : Option (Grid 11) := box36653_12_gram359_leftRows.map Grid.ofRows
private theorem box36653_12_gram359_left_eq : splitChild? row36653Orientation.signs box36653_12_gram359_run0 0 0 0 5 (162524551325042) false = box36653_12_gram359_left := by decide +kernel

private def box36653_12_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram359_run0 0 0 0 5 (162524551325042) true).map Grid.toRows)
private def box36653_12_gram359_right : Option (Grid 11) := box36653_12_gram359_rightRows.map Grid.ofRows
private theorem box36653_12_gram359_right_eq : splitChild? row36653Orientation.signs box36653_12_gram359_run0 0 0 0 5 (162524551325042) true = box36653_12_gram359_right := by decide +kernel

private def box36653_12_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram359_left.bind (run row36653Orientation.signs 8 0x853053a8a36553a8a386a685658253808250))).map Grid.toRows)
private def box36653_12_gram360_run0 : Option (Grid 11) := box36653_12_gram360_run0Rows.map Grid.ofRows
private theorem box36653_12_gram360_run0_eq : (box36653_12_gram359_left.bind (run row36653Orientation.signs 8 0x853053a8a36553a8a386a685658253808250)) = box36653_12_gram360_run0 := by decide +kernel

private def box36653_12_gram360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram360_run0.bind (run row36653Orientation.signs 1 0x8530))).map Grid.toRows)
private def box36653_12_gram360_run8 : Option (Grid 11) := box36653_12_gram360_run8Rows.map Grid.ofRows
private theorem box36653_12_gram360_run8_eq : (box36653_12_gram360_run0.bind (run row36653Orientation.signs 1 0x8530)) = box36653_12_gram360_run8 := by decide +kernel

private theorem box36653_12_gram360_run : box36653_12_gram359_left.bind (run row36653Orientation.signs 9 0x853053a8a36553a8a386a685658253808250) = box36653_12_gram360_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x853053a8a36553a8a386a685658253808250 box36653_12_gram360_run0_eq (box36653_12_gram360_run8_eq)

def box36653_12_gram360 : Tree 11 := .close 9 0x853053a8a36553a8a386a685658253808250
private theorem box36653_12_gram360_checked : box36653_12_gram360.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram359_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram360_run (by decide +kernel)

private def box36653_12_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram359_right.bind (run row36653Orientation.signs 8 0x321031623261612060a46184a0836453653253a8a36543803210a685a0856582408153803180825081502150))).map Grid.toRows)
private def box36653_12_gram361_run0 : Option (Grid 11) := box36653_12_gram361_run0Rows.map Grid.ofRows
private theorem box36653_12_gram361_run0_eq : (box36653_12_gram359_right.bind (run row36653Orientation.signs 8 0x321031623261612060a46184a0836453653253a8a36543803210a685a0856582408153803180825081502150)) = box36653_12_gram361_run0 := by decide +kernel

private def box36653_12_gram361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram361_run0.bind (run row36653Orientation.signs 8 0x321031623261612060a46184a0836453653253a8a36543803210a685))).map Grid.toRows)
private def box36653_12_gram361_run8 : Option (Grid 11) := box36653_12_gram361_run8Rows.map Grid.ofRows
private theorem box36653_12_gram361_run8_eq : (box36653_12_gram361_run0.bind (run row36653Orientation.signs 8 0x321031623261612060a46184a0836453653253a8a36543803210a685)) = box36653_12_gram361_run8 := by decide +kernel

private def box36653_12_gram361_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram361_run8.bind (run row36653Orientation.signs 6 0x321031623261612060a46184))).map Grid.toRows)
private def box36653_12_gram361_run16 : Option (Grid 11) := box36653_12_gram361_run16Rows.map Grid.ofRows
private theorem box36653_12_gram361_run16_eq : (box36653_12_gram361_run8.bind (run row36653Orientation.signs 6 0x321031623261612060a46184)) = box36653_12_gram361_run16 := by decide +kernel

private theorem box36653_12_gram361_run : box36653_12_gram359_right.bind (run row36653Orientation.signs 22 0x321031623261612060a46184a0836453653253a8a36543803210a685a0856582408153803180825081502150) = box36653_12_gram361_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x321031623261612060a46184a0836453653253a8a36543803210a685a0856582408153803180825081502150 box36653_12_gram361_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x321031623261612060a46184a0836453653253a8a36543803210a685 box36653_12_gram361_run8_eq (box36653_12_gram361_run16_eq))

def box36653_12_gram361 : Tree 11 := .close 22 0x321031623261612060a46184a0836453653253a8a36543803210a685a0856582408153803180825081502150
private theorem box36653_12_gram361_checked : box36653_12_gram361.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram359_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram361_run (by decide +kernel)

def box36653_12_gram359 : Tree 11 := .split 3 0xa052a2858250 0 5 (162524551325042) box36653_12_gram360 box36653_12_gram361
private theorem box36653_12_gram359_checked : box36653_12_gram359.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram358_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram359_run box36653_12_gram359_left_eq box36653_12_gram359_right_eq box36653_12_gram360_checked box36653_12_gram361_checked

private def box36653_12_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram358_right.bind (run row36653Orientation.signs 8 0x4086608464536052652065a853a8a64360434380a340a052405154804380a2854051548053808250))).map Grid.toRows)
private def box36653_12_gram362_run0 : Option (Grid 11) := box36653_12_gram362_run0Rows.map Grid.ofRows
private theorem box36653_12_gram362_run0_eq : (box36653_12_gram358_right.bind (run row36653Orientation.signs 8 0x4086608464536052652065a853a8a64360434380a340a052405154804380a2854051548053808250)) = box36653_12_gram362_run0 := by decide +kernel

private def box36653_12_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram362_run0.bind (run row36653Orientation.signs 8 0x4086608464536052652065a853a8a64360434380a340a052))).map Grid.toRows)
private def box36653_12_gram362_run8 : Option (Grid 11) := box36653_12_gram362_run8Rows.map Grid.ofRows
private theorem box36653_12_gram362_run8_eq : (box36653_12_gram362_run0.bind (run row36653Orientation.signs 8 0x4086608464536052652065a853a8a64360434380a340a052)) = box36653_12_gram362_run8 := by decide +kernel

private def box36653_12_gram362_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram362_run8.bind (run row36653Orientation.signs 4 0x4086608464536052))).map Grid.toRows)
private def box36653_12_gram362_run16 : Option (Grid 11) := box36653_12_gram362_run16Rows.map Grid.ofRows
private theorem box36653_12_gram362_run16_eq : (box36653_12_gram362_run8.bind (run row36653Orientation.signs 4 0x4086608464536052)) = box36653_12_gram362_run16 := by decide +kernel

private theorem box36653_12_gram362_run : box36653_12_gram358_right.bind (run row36653Orientation.signs 20 0x4086608464536052652065a853a8a64360434380a340a052405154804380a2854051548053808250) = box36653_12_gram362_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x4086608464536052652065a853a8a64360434380a340a052405154804380a2854051548053808250 box36653_12_gram362_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x4086608464536052652065a853a8a64360434380a340a052 box36653_12_gram362_run8_eq (box36653_12_gram362_run16_eq))

def box36653_12_gram362 : Tree 11 := .close 20 0x4086608464536052652065a853a8a64360434380a340a052405154804380a2854051548053808250
private theorem box36653_12_gram362_checked : box36653_12_gram362.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram358_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram362_run (by decide +kernel)

def box36653_12_gram358 : Tree 11 := .split 3 0x531031808150 5 8 (-75534551577466) box36653_12_gram359 box36653_12_gram362
private theorem box36653_12_gram358_checked : box36653_12_gram358.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram357_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram358_run box36653_12_gram358_left_eq box36653_12_gram358_right_eq box36653_12_gram359_checked box36653_12_gram362_checked

private def box36653_12_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram357_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_12_gram363_run0 : Option (Grid 11) := box36653_12_gram363_run0Rows.map Grid.ofRows
private theorem box36653_12_gram363_run0_eq : (box36653_12_gram357_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_12_gram363_run0 := by decide +kernel

private theorem box36653_12_gram363_run : box36653_12_gram357_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_12_gram363_run0 :=
  box36653_12_gram363_run0_eq

private def box36653_12_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram363_run0 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram363_left : Option (Grid 11) := box36653_12_gram363_leftRows.map Grid.ofRows
private theorem box36653_12_gram363_left_eq : splitChild? row36653Orientation.signs box36653_12_gram363_run0 0 0 5 8 (-75534551577466) false = box36653_12_gram363_left := by decide +kernel

private def box36653_12_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram363_run0 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram363_right : Option (Grid 11) := box36653_12_gram363_rightRows.map Grid.ofRows
private theorem box36653_12_gram363_right_eq : splitChild? row36653Orientation.signs box36653_12_gram363_run0 0 0 5 8 (-75534551577466) true = box36653_12_gram363_right := by decide +kernel

private def box36653_12_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram363_left.bind (run row36653Orientation.signs 2 0x31808150))).map Grid.toRows)
private def box36653_12_gram364_run0 : Option (Grid 11) := box36653_12_gram364_run0Rows.map Grid.ofRows
private theorem box36653_12_gram364_run0_eq : (box36653_12_gram363_left.bind (run row36653Orientation.signs 2 0x31808150)) = box36653_12_gram364_run0 := by decide +kernel

private theorem box36653_12_gram364_run : box36653_12_gram363_left.bind (run row36653Orientation.signs 2 0x31808150) = box36653_12_gram364_run0 :=
  box36653_12_gram364_run0_eq

private def box36653_12_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram364_run0 0 0 0 5 (162524551325042) false).map Grid.toRows)
private def box36653_12_gram364_left : Option (Grid 11) := box36653_12_gram364_leftRows.map Grid.ofRows
private theorem box36653_12_gram364_left_eq : splitChild? row36653Orientation.signs box36653_12_gram364_run0 0 0 0 5 (162524551325042) false = box36653_12_gram364_left := by decide +kernel

private def box36653_12_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram364_run0 0 0 0 5 (162524551325042) true).map Grid.toRows)
private def box36653_12_gram364_right : Option (Grid 11) := box36653_12_gram364_rightRows.map Grid.ofRows
private theorem box36653_12_gram364_right_eq : splitChild? row36653Orientation.signs box36653_12_gram364_run0 0 0 0 5 (162524551325042) true = box36653_12_gram364_right := by decide +kernel

private def box36653_12_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram364_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a384a0524380a285408182508150))).map Grid.toRows)
private def box36653_12_gram365_run0 : Option (Grid 11) := box36653_12_gram365_run0Rows.map Grid.ofRows
private theorem box36653_12_gram365_run0_eq : (box36653_12_gram364_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a384a0524380a285408182508150)) = box36653_12_gram365_run0 := by decide +kernel

private def box36653_12_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram365_run0.bind (run row36653Orientation.signs 3 0x80a5a083a340))).map Grid.toRows)
private def box36653_12_gram365_run8 : Option (Grid 11) := box36653_12_gram365_run8Rows.map Grid.ofRows
private theorem box36653_12_gram365_run8_eq : (box36653_12_gram365_run0.bind (run row36653Orientation.signs 3 0x80a5a083a340)) = box36653_12_gram365_run8 := by decide +kernel

private theorem box36653_12_gram365_run : box36653_12_gram364_left.bind (run row36653Orientation.signs 11 0x80a5a083a340a085a384a0524380a285408182508150) = box36653_12_gram365_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a340a085a384a0524380a285408182508150 box36653_12_gram365_run0_eq (box36653_12_gram365_run8_eq)

def box36653_12_gram365 : Tree 11 := .close 11 0x80a5a083a340a085a384a0524380a285408182508150
private theorem box36653_12_gram365_checked : box36653_12_gram365.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram364_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram365_run (by decide +kernel)

private def box36653_12_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram364_right.bind (run row36653Orientation.signs 6 0xa052a2854251825021505310))).map Grid.toRows)
private def box36653_12_gram366_run0 : Option (Grid 11) := box36653_12_gram366_run0Rows.map Grid.ofRows
private theorem box36653_12_gram366_run0_eq : (box36653_12_gram364_right.bind (run row36653Orientation.signs 6 0xa052a2854251825021505310)) = box36653_12_gram366_run0 := by decide +kernel

private theorem box36653_12_gram366_run : box36653_12_gram364_right.bind (run row36653Orientation.signs 6 0xa052a2854251825021505310) = box36653_12_gram366_run0 :=
  box36653_12_gram366_run0_eq

private def box36653_12_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram366_run0 0 0 0 8 (87961694398547) false).map Grid.toRows)
private def box36653_12_gram366_left : Option (Grid 11) := box36653_12_gram366_leftRows.map Grid.ofRows
private theorem box36653_12_gram366_left_eq : splitChild? row36653Orientation.signs box36653_12_gram366_run0 0 0 0 8 (87961694398547) false = box36653_12_gram366_left := by decide +kernel

private def box36653_12_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram366_run0 0 0 0 8 (87961694398547) true).map Grid.toRows)
private def box36653_12_gram366_right : Option (Grid 11) := box36653_12_gram366_rightRows.map Grid.ofRows
private theorem box36653_12_gram366_right_eq : splitChild? row36653Orientation.signs box36653_12_gram366_run0 0 0 0 8 (87961694398547) true = box36653_12_gram366_right := by decide +kernel

private def box36653_12_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram366_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085408143808150))).map Grid.toRows)
private def box36653_12_gram367_run0 : Option (Grid 11) := box36653_12_gram367_run0Rows.map Grid.ofRows
private theorem box36653_12_gram367_run0_eq : (box36653_12_gram366_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085408143808150)) = box36653_12_gram367_run0 := by decide +kernel

private theorem box36653_12_gram367_run : box36653_12_gram366_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085408143808150) = box36653_12_gram367_run0 :=
  box36653_12_gram367_run0_eq

def box36653_12_gram367 : Tree 11 := .close 7 0x80a5a083a340a085408143808150
private theorem box36653_12_gram367_checked : box36653_12_gram367.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram366_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram367_run (by decide +kernel)

private def box36653_12_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram366_right.bind (run row36653Orientation.signs 8 0x50425431432153a8428664a2a34282414231438032104286a685a28564536582408153804380318082508150))).map Grid.toRows)
private def box36653_12_gram368_run0 : Option (Grid 11) := box36653_12_gram368_run0Rows.map Grid.ofRows
private theorem box36653_12_gram368_run0_eq : (box36653_12_gram366_right.bind (run row36653Orientation.signs 8 0x50425431432153a8428664a2a34282414231438032104286a685a28564536582408153804380318082508150)) = box36653_12_gram368_run0 := by decide +kernel

private def box36653_12_gram368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram368_run0.bind (run row36653Orientation.signs 8 0x50425431432153a8428664a2a34282414231438032104286a685a285))).map Grid.toRows)
private def box36653_12_gram368_run8 : Option (Grid 11) := box36653_12_gram368_run8Rows.map Grid.ofRows
private theorem box36653_12_gram368_run8_eq : (box36653_12_gram368_run0.bind (run row36653Orientation.signs 8 0x50425431432153a8428664a2a34282414231438032104286a685a285)) = box36653_12_gram368_run8 := by decide +kernel

private def box36653_12_gram368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram368_run8.bind (run row36653Orientation.signs 6 0x50425431432153a8428664a2))).map Grid.toRows)
private def box36653_12_gram368_run16 : Option (Grid 11) := box36653_12_gram368_run16Rows.map Grid.ofRows
private theorem box36653_12_gram368_run16_eq : (box36653_12_gram368_run8.bind (run row36653Orientation.signs 6 0x50425431432153a8428664a2)) = box36653_12_gram368_run16 := by decide +kernel

private theorem box36653_12_gram368_run : box36653_12_gram366_right.bind (run row36653Orientation.signs 22 0x50425431432153a8428664a2a34282414231438032104286a685a28564536582408153804380318082508150) = box36653_12_gram368_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x50425431432153a8428664a2a34282414231438032104286a685a28564536582408153804380318082508150 box36653_12_gram368_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x50425431432153a8428664a2a34282414231438032104286a685a285 box36653_12_gram368_run8_eq (box36653_12_gram368_run16_eq))

def box36653_12_gram368 : Tree 11 := .close 22 0x50425431432153a8428664a2a34282414231438032104286a685a28564536582408153804380318082508150
private theorem box36653_12_gram368_checked : box36653_12_gram368.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram366_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram368_run (by decide +kernel)

def box36653_12_gram366 : Tree 11 := .split 6 0xa052a2854251825021505310 0 8 (87961694398547) box36653_12_gram367 box36653_12_gram368
private theorem box36653_12_gram366_checked : box36653_12_gram366.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram364_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram366_run box36653_12_gram366_left_eq box36653_12_gram366_right_eq box36653_12_gram367_checked box36653_12_gram368_checked

def box36653_12_gram364 : Tree 11 := .split 2 0x31808150 0 5 (162524551325042) box36653_12_gram365 box36653_12_gram366
private theorem box36653_12_gram364_checked : box36653_12_gram364.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram363_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram364_run box36653_12_gram364_left_eq box36653_12_gram364_right_eq box36653_12_gram365_checked box36653_12_gram366_checked

private def box36653_12_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram363_right.bind (run row36653Orientation.signs 3 0x4380a2858250))).map Grid.toRows)
private def box36653_12_gram369_run0 : Option (Grid 11) := box36653_12_gram369_run0Rows.map Grid.ofRows
private theorem box36653_12_gram369_run0_eq : (box36653_12_gram363_right.bind (run row36653Orientation.signs 3 0x4380a2858250)) = box36653_12_gram369_run0 := by decide +kernel

private theorem box36653_12_gram369_run : box36653_12_gram363_right.bind (run row36653Orientation.signs 3 0x4380a2858250) = box36653_12_gram369_run0 :=
  box36653_12_gram369_run0_eq

private def box36653_12_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram369_run0 0 0 0 5 (162524551325042) false).map Grid.toRows)
private def box36653_12_gram369_left : Option (Grid 11) := box36653_12_gram369_leftRows.map Grid.ofRows
private theorem box36653_12_gram369_left_eq : splitChild? row36653Orientation.signs box36653_12_gram369_run0 0 0 0 5 (162524551325042) false = box36653_12_gram369_left := by decide +kernel

private def box36653_12_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram369_run0 0 0 0 5 (162524551325042) true).map Grid.toRows)
private def box36653_12_gram369_right : Option (Grid 11) := box36653_12_gram369_rightRows.map Grid.ofRows
private theorem box36653_12_gram369_right_eq : splitChild? row36653Orientation.signs box36653_12_gram369_run0 0 0 0 5 (162524551325042) true = box36653_12_gram369_right := by decide +kernel

private def box36653_12_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram369_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a05240515480))).map Grid.toRows)
private def box36653_12_gram370_run0 : Option (Grid 11) := box36653_12_gram370_run0Rows.map Grid.ofRows
private theorem box36653_12_gram370_run0_eq : (box36653_12_gram369_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a05240515480)) = box36653_12_gram370_run0 := by decide +kernel

private theorem box36653_12_gram370_run : box36653_12_gram369_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a05240515480) = box36653_12_gram370_run0 :=
  box36653_12_gram370_run0_eq

def box36653_12_gram370 : Tree 11 := .close 7 0x80a5a083a340a085a05240515480
private theorem box36653_12_gram370_checked : box36653_12_gram370.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram369_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram370_run (by decide +kernel)

private def box36653_12_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram369_right.bind (run row36653Orientation.signs 8 0x10a5a085a14242a1a241423185a0a480a18031808150428680a5a08364536582a380538053a880a5a083a340a085a05243805310a285408142513180825081502150))).map Grid.toRows)
private def box36653_12_gram371_run0 : Option (Grid 11) := box36653_12_gram371_run0Rows.map Grid.ofRows
private theorem box36653_12_gram371_run0_eq : (box36653_12_gram369_right.bind (run row36653Orientation.signs 8 0x10a5a085a14242a1a241423185a0a480a18031808150428680a5a08364536582a380538053a880a5a083a340a085a05243805310a285408142513180825081502150)) = box36653_12_gram371_run0 := by decide +kernel

private def box36653_12_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram371_run0.bind (run row36653Orientation.signs 8 0x10a5a085a14242a1a241423185a0a480a18031808150428680a5a08364536582a380538053a880a5a083a340a085a0524380))).map Grid.toRows)
private def box36653_12_gram371_run8 : Option (Grid 11) := box36653_12_gram371_run8Rows.map Grid.ofRows
private theorem box36653_12_gram371_run8_eq : (box36653_12_gram371_run0.bind (run row36653Orientation.signs 8 0x10a5a085a14242a1a241423185a0a480a18031808150428680a5a08364536582a380538053a880a5a083a340a085a0524380)) = box36653_12_gram371_run8 := by decide +kernel

private def box36653_12_gram371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram371_run8.bind (run row36653Orientation.signs 8 0x10a5a085a14242a1a241423185a0a480a18031808150428680a5a08364536582a380))).map Grid.toRows)
private def box36653_12_gram371_run16 : Option (Grid 11) := box36653_12_gram371_run16Rows.map Grid.ofRows
private theorem box36653_12_gram371_run16_eq : (box36653_12_gram371_run8.bind (run row36653Orientation.signs 8 0x10a5a085a14242a1a241423185a0a480a18031808150428680a5a08364536582a380)) = box36653_12_gram371_run16 := by decide +kernel

private def box36653_12_gram371_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram371_run16.bind (run row36653Orientation.signs 8 0x10a5a085a14242a1a241423185a0a480a180))).map Grid.toRows)
private def box36653_12_gram371_run24 : Option (Grid 11) := box36653_12_gram371_run24Rows.map Grid.ofRows
private theorem box36653_12_gram371_run24_eq : (box36653_12_gram371_run16.bind (run row36653Orientation.signs 8 0x10a5a085a14242a1a241423185a0a480a180)) = box36653_12_gram371_run24 := by decide +kernel

private def box36653_12_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram371_run24.bind (run row36653Orientation.signs 1 0x10a5))).map Grid.toRows)
private def box36653_12_gram371_run32 : Option (Grid 11) := box36653_12_gram371_run32Rows.map Grid.ofRows
private theorem box36653_12_gram371_run32_eq : (box36653_12_gram371_run24.bind (run row36653Orientation.signs 1 0x10a5)) = box36653_12_gram371_run32 := by decide +kernel

private theorem box36653_12_gram371_run : box36653_12_gram369_right.bind (run row36653Orientation.signs 33 0x10a5a085a14242a1a241423185a0a480a18031808150428680a5a08364536582a380538053a880a5a083a340a085a05243805310a285408142513180825081502150) = box36653_12_gram371_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x10a5a085a14242a1a241423185a0a480a18031808150428680a5a08364536582a380538053a880a5a083a340a085a05243805310a285408142513180825081502150 box36653_12_gram371_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x10a5a085a14242a1a241423185a0a480a18031808150428680a5a08364536582a380538053a880a5a083a340a085a0524380 box36653_12_gram371_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x10a5a085a14242a1a241423185a0a480a18031808150428680a5a08364536582a380 box36653_12_gram371_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x10a5a085a14242a1a241423185a0a480a180 box36653_12_gram371_run24_eq (box36653_12_gram371_run32_eq))))

def box36653_12_gram371 : Tree 11 := .close 33 0x10a5a085a14242a1a241423185a0a480a18031808150428680a5a08364536582a380538053a880a5a083a340a085a05243805310a285408142513180825081502150
private theorem box36653_12_gram371_checked : box36653_12_gram371.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram369_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram371_run (by decide +kernel)

def box36653_12_gram369 : Tree 11 := .split 3 0x4380a2858250 0 5 (162524551325042) box36653_12_gram370 box36653_12_gram371
private theorem box36653_12_gram369_checked : box36653_12_gram369.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram363_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram369_run box36653_12_gram369_left_eq box36653_12_gram369_right_eq box36653_12_gram370_checked box36653_12_gram371_checked

def box36653_12_gram363 : Tree 11 := .split 1 0xa083 5 8 (-75534551577466) box36653_12_gram364 box36653_12_gram369
private theorem box36653_12_gram363_checked : box36653_12_gram363.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram357_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram363_run box36653_12_gram363_left_eq box36653_12_gram363_right_eq box36653_12_gram364_checked box36653_12_gram369_checked

def box36653_12_gram357 : Tree 11 := .split 0 0x0 0 8 (75534551577465) box36653_12_gram358 box36653_12_gram363
private theorem box36653_12_gram357_checked : box36653_12_gram357.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram356_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram357_run box36653_12_gram357_left_eq box36653_12_gram357_right_eq box36653_12_gram358_checked box36653_12_gram363_checked

private theorem box36653_12_gram372_run : box36653_12_gram356_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram356_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram356_right

private def box36653_12_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram356_right 0 0 0 8 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram372_left : Option (Grid 11) := box36653_12_gram372_leftRows.map Grid.ofRows
private theorem box36653_12_gram372_left_eq : splitChild? row36653Orientation.signs box36653_12_gram356_right 0 0 0 8 (75534551577465) false = box36653_12_gram372_left := by decide +kernel

private def box36653_12_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram356_right 0 0 0 8 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram372_right : Option (Grid 11) := box36653_12_gram372_rightRows.map Grid.ofRows
private theorem box36653_12_gram372_right_eq : splitChild? row36653Orientation.signs box36653_12_gram356_right 0 0 0 8 (75534551577465) true = box36653_12_gram372_right := by decide +kernel

private def box36653_12_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram372_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_12_gram373_run0 : Option (Grid 11) := box36653_12_gram373_run0Rows.map Grid.ofRows
private theorem box36653_12_gram373_run0_eq : (box36653_12_gram372_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_12_gram373_run0 := by decide +kernel

private theorem box36653_12_gram373_run : box36653_12_gram372_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_12_gram373_run0 :=
  box36653_12_gram373_run0_eq

private def box36653_12_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram373_run0 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram373_left : Option (Grid 11) := box36653_12_gram373_leftRows.map Grid.ofRows
private theorem box36653_12_gram373_left_eq : splitChild? row36653Orientation.signs box36653_12_gram373_run0 0 0 5 8 (-75534551577466) false = box36653_12_gram373_left := by decide +kernel

private def box36653_12_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram373_run0 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram373_right : Option (Grid 11) := box36653_12_gram373_rightRows.map Grid.ofRows
private theorem box36653_12_gram373_right_eq : splitChild? row36653Orientation.signs box36653_12_gram373_run0 0 0 5 8 (-75534551577466) true = box36653_12_gram373_right := by decide +kernel

private theorem box36653_12_gram374_run : box36653_12_gram373_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram373_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram373_left

private def box36653_12_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram373_left 0 0 0 5 (187378836967208) false).map Grid.toRows)
private def box36653_12_gram374_left : Option (Grid 11) := box36653_12_gram374_leftRows.map Grid.ofRows
private theorem box36653_12_gram374_left_eq : splitChild? row36653Orientation.signs box36653_12_gram373_left 0 0 0 5 (187378836967208) false = box36653_12_gram374_left := by decide +kernel

private def box36653_12_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram373_left 0 0 0 5 (187378836967208) true).map Grid.toRows)
private def box36653_12_gram374_right : Option (Grid 11) := box36653_12_gram374_rightRows.map Grid.ofRows
private theorem box36653_12_gram374_right_eq : splitChild? row36653Orientation.signs box36653_12_gram373_left 0 0 0 5 (187378836967208) true = box36653_12_gram374_right := by decide +kernel

private def box36653_12_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram374_left.bind (run row36653Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box36653_12_gram375_run0 : Option (Grid 11) := box36653_12_gram375_run0Rows.map Grid.ofRows
private theorem box36653_12_gram375_run0_eq : (box36653_12_gram374_left.bind (run row36653Orientation.signs 2 0x61202150)) = box36653_12_gram375_run0 := by decide +kernel

private theorem box36653_12_gram375_run : box36653_12_gram374_left.bind (run row36653Orientation.signs 2 0x61202150) = box36653_12_gram375_run0 :=
  box36653_12_gram375_run0_eq

private def box36653_12_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram375_run0 0 0 0 8 (63107408756382) false).map Grid.toRows)
private def box36653_12_gram375_left : Option (Grid 11) := box36653_12_gram375_leftRows.map Grid.ofRows
private theorem box36653_12_gram375_left_eq : splitChild? row36653Orientation.signs box36653_12_gram375_run0 0 0 0 8 (63107408756382) false = box36653_12_gram375_left := by decide +kernel

private def box36653_12_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram375_run0 0 0 0 8 (63107408756382) true).map Grid.toRows)
private def box36653_12_gram375_right : Option (Grid 11) := box36653_12_gram375_rightRows.map Grid.ofRows
private theorem box36653_12_gram375_right_eq : splitChild? row36653Orientation.signs box36653_12_gram375_run0 0 0 0 8 (63107408756382) true = box36653_12_gram375_right := by decide +kernel

private def box36653_12_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram375_left.bind (run row36653Orientation.signs 8 0x32102163316261523261321061846453658253804380318082508150))).map Grid.toRows)
private def box36653_12_gram376_run0 : Option (Grid 11) := box36653_12_gram376_run0Rows.map Grid.ofRows
private theorem box36653_12_gram376_run0_eq : (box36653_12_gram375_left.bind (run row36653Orientation.signs 8 0x32102163316261523261321061846453658253804380318082508150)) = box36653_12_gram376_run0 := by decide +kernel

private def box36653_12_gram376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram376_run0.bind (run row36653Orientation.signs 6 0x321021633162615232613210))).map Grid.toRows)
private def box36653_12_gram376_run8 : Option (Grid 11) := box36653_12_gram376_run8Rows.map Grid.ofRows
private theorem box36653_12_gram376_run8_eq : (box36653_12_gram376_run0.bind (run row36653Orientation.signs 6 0x321021633162615232613210)) = box36653_12_gram376_run8 := by decide +kernel

private theorem box36653_12_gram376_run : box36653_12_gram375_left.bind (run row36653Orientation.signs 14 0x32102163316261523261321061846453658253804380318082508150) = box36653_12_gram376_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x32102163316261523261321061846453658253804380318082508150 box36653_12_gram376_run0_eq (box36653_12_gram376_run8_eq)

def box36653_12_gram376 : Tree 11 := .close 14 0x32102163316261523261321061846453658253804380318082508150
private theorem box36653_12_gram376_checked : box36653_12_gram376.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram375_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram376_run (by decide +kernel)

private def box36653_12_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram375_right.bind (run row36653Orientation.signs 8 0x43214210321042866453316261523261548043803210618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_12_gram377_run0 : Option (Grid 11) := box36653_12_gram377_run0Rows.map Grid.ofRows
private theorem box36653_12_gram377_run0_eq : (box36653_12_gram375_right.bind (run row36653Orientation.signs 8 0x43214210321042866453316261523261548043803210618464536582408153804380318082508150)) = box36653_12_gram377_run0 := by decide +kernel

private def box36653_12_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram377_run0.bind (run row36653Orientation.signs 8 0x432142103210428664533162615232615480438032106184))).map Grid.toRows)
private def box36653_12_gram377_run8 : Option (Grid 11) := box36653_12_gram377_run8Rows.map Grid.ofRows
private theorem box36653_12_gram377_run8_eq : (box36653_12_gram377_run0.bind (run row36653Orientation.signs 8 0x432142103210428664533162615232615480438032106184)) = box36653_12_gram377_run8 := by decide +kernel

private def box36653_12_gram377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram377_run8.bind (run row36653Orientation.signs 4 0x4321421032104286))).map Grid.toRows)
private def box36653_12_gram377_run16 : Option (Grid 11) := box36653_12_gram377_run16Rows.map Grid.ofRows
private theorem box36653_12_gram377_run16_eq : (box36653_12_gram377_run8.bind (run row36653Orientation.signs 4 0x4321421032104286)) = box36653_12_gram377_run16 := by decide +kernel

private theorem box36653_12_gram377_run : box36653_12_gram375_right.bind (run row36653Orientation.signs 20 0x43214210321042866453316261523261548043803210618464536582408153804380318082508150) = box36653_12_gram377_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x43214210321042866453316261523261548043803210618464536582408153804380318082508150 box36653_12_gram377_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x432142103210428664533162615232615480438032106184 box36653_12_gram377_run8_eq (box36653_12_gram377_run16_eq))

def box36653_12_gram377 : Tree 11 := .close 20 0x43214210321042866453316261523261548043803210618464536582408153804380318082508150
private theorem box36653_12_gram377_checked : box36653_12_gram377.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram375_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram377_run (by decide +kernel)

def box36653_12_gram375 : Tree 11 := .split 2 0x61202150 0 8 (63107408756382) box36653_12_gram376 box36653_12_gram377
private theorem box36653_12_gram375_checked : box36653_12_gram375.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram374_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram375_run box36653_12_gram375_left_eq box36653_12_gram375_right_eq box36653_12_gram376_checked box36653_12_gram377_checked

private def box36653_12_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram374_right.bind (run row36653Orientation.signs 2 0x42512150))).map Grid.toRows)
private def box36653_12_gram378_run0 : Option (Grid 11) := box36653_12_gram378_run0Rows.map Grid.ofRows
private theorem box36653_12_gram378_run0_eq : (box36653_12_gram374_right.bind (run row36653Orientation.signs 2 0x42512150)) = box36653_12_gram378_run0 := by decide +kernel

private theorem box36653_12_gram378_run : box36653_12_gram374_right.bind (run row36653Orientation.signs 2 0x42512150) = box36653_12_gram378_run0 :=
  box36653_12_gram378_run0_eq

private def box36653_12_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram378_run0 0 0 0 8 (63107408756382) false).map Grid.toRows)
private def box36653_12_gram378_left : Option (Grid 11) := box36653_12_gram378_leftRows.map Grid.ofRows
private theorem box36653_12_gram378_left_eq : splitChild? row36653Orientation.signs box36653_12_gram378_run0 0 0 0 8 (63107408756382) false = box36653_12_gram378_left := by decide +kernel

private def box36653_12_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram378_run0 0 0 0 8 (63107408756382) true).map Grid.toRows)
private def box36653_12_gram378_right : Option (Grid 11) := box36653_12_gram378_rightRows.map Grid.ofRows
private theorem box36653_12_gram378_right_eq : splitChild? row36653Orientation.signs box36653_12_gram378_run0 0 0 0 8 (63107408756382) true = box36653_12_gram378_right := by decide +kernel

private def box36653_12_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram378_left.bind (run row36653Orientation.signs 8 0x106331626132603232616120321061846453316260323261438061203210618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_12_gram379_run0 : Option (Grid 11) := box36653_12_gram379_run0Rows.map Grid.ofRows
private theorem box36653_12_gram379_run0_eq : (box36653_12_gram378_left.bind (run row36653Orientation.signs 8 0x106331626132603232616120321061846453316260323261438061203210618464536582408153804380318082508150)) = box36653_12_gram379_run0 := by decide +kernel

private def box36653_12_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram379_run0.bind (run row36653Orientation.signs 8 0x1063316261326032326161203210618464533162603232614380612032106184))).map Grid.toRows)
private def box36653_12_gram379_run8 : Option (Grid 11) := box36653_12_gram379_run8Rows.map Grid.ofRows
private theorem box36653_12_gram379_run8_eq : (box36653_12_gram379_run0.bind (run row36653Orientation.signs 8 0x1063316261326032326161203210618464533162603232614380612032106184)) = box36653_12_gram379_run8 := by decide +kernel

private def box36653_12_gram379_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram379_run8.bind (run row36653Orientation.signs 8 0x10633162613260323261612032106184))).map Grid.toRows)
private def box36653_12_gram379_run16 : Option (Grid 11) := box36653_12_gram379_run16Rows.map Grid.ofRows
private theorem box36653_12_gram379_run16_eq : (box36653_12_gram379_run8.bind (run row36653Orientation.signs 8 0x10633162613260323261612032106184)) = box36653_12_gram379_run16 := by decide +kernel

private theorem box36653_12_gram379_run : box36653_12_gram378_left.bind (run row36653Orientation.signs 24 0x106331626132603232616120321061846453316260323261438061203210618464536582408153804380318082508150) = box36653_12_gram379_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x106331626132603232616120321061846453316260323261438061203210618464536582408153804380318082508150 box36653_12_gram379_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x1063316261326032326161203210618464533162603232614380612032106184 box36653_12_gram379_run8_eq (box36653_12_gram379_run16_eq))

def box36653_12_gram379 : Tree 11 := .close 24 0x106331626132603232616120321061846453316260323261438061203210618464536582408153804380318082508150
private theorem box36653_12_gram379_checked : box36653_12_gram379.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram378_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram379_run (by decide +kernel)

private def box36653_12_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram378_right.bind (run row36653Orientation.signs 4 0x6120438040818150))).map Grid.toRows)
private def box36653_12_gram380_run0 : Option (Grid 11) := box36653_12_gram380_run0Rows.map Grid.ofRows
private theorem box36653_12_gram380_run0_eq : (box36653_12_gram378_right.bind (run row36653Orientation.signs 4 0x6120438040818150)) = box36653_12_gram380_run0 := by decide +kernel

private theorem box36653_12_gram380_run : box36653_12_gram378_right.bind (run row36653Orientation.signs 4 0x6120438040818150) = box36653_12_gram380_run0 :=
  box36653_12_gram380_run0_eq

private def box36653_12_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram380_run0 0 0 5 8 (-87961694398549) false).map Grid.toRows)
private def box36653_12_gram380_left : Option (Grid 11) := box36653_12_gram380_leftRows.map Grid.ofRows
private theorem box36653_12_gram380_left_eq : splitChild? row36653Orientation.signs box36653_12_gram380_run0 0 0 5 8 (-87961694398549) false = box36653_12_gram380_left := by decide +kernel

private def box36653_12_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram380_run0 0 0 5 8 (-87961694398549) true).map Grid.toRows)
private def box36653_12_gram380_right : Option (Grid 11) := box36653_12_gram380_rightRows.map Grid.ofRows
private theorem box36653_12_gram380_right_eq : splitChild? row36653Orientation.signs box36653_12_gram380_run0 0 0 5 8 (-87961694398549) true = box36653_12_gram380_right := by decide +kernel

private def box36653_12_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram380_left.bind (run row36653Orientation.signs 8 0x803282613261824142314380321042866184645361536582408154805380318082508150))).map Grid.toRows)
private def box36653_12_gram381_run0 : Option (Grid 11) := box36653_12_gram381_run0Rows.map Grid.ofRows
private theorem box36653_12_gram381_run0_eq : (box36653_12_gram380_left.bind (run row36653Orientation.signs 8 0x803282613261824142314380321042866184645361536582408154805380318082508150)) = box36653_12_gram381_run0 := by decide +kernel

private def box36653_12_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram381_run0.bind (run row36653Orientation.signs 8 0x8032826132618241423143803210428661846453))).map Grid.toRows)
private def box36653_12_gram381_run8 : Option (Grid 11) := box36653_12_gram381_run8Rows.map Grid.ofRows
private theorem box36653_12_gram381_run8_eq : (box36653_12_gram381_run0.bind (run row36653Orientation.signs 8 0x8032826132618241423143803210428661846453)) = box36653_12_gram381_run8 := by decide +kernel

private def box36653_12_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram381_run8.bind (run row36653Orientation.signs 2 0x80328261))).map Grid.toRows)
private def box36653_12_gram381_run16 : Option (Grid 11) := box36653_12_gram381_run16Rows.map Grid.ofRows
private theorem box36653_12_gram381_run16_eq : (box36653_12_gram381_run8.bind (run row36653Orientation.signs 2 0x80328261)) = box36653_12_gram381_run16 := by decide +kernel

private theorem box36653_12_gram381_run : box36653_12_gram380_left.bind (run row36653Orientation.signs 18 0x803282613261824142314380321042866184645361536582408154805380318082508150) = box36653_12_gram381_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x803282613261824142314380321042866184645361536582408154805380318082508150 box36653_12_gram381_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x8032826132618241423143803210428661846453 box36653_12_gram381_run8_eq (box36653_12_gram381_run16_eq))

def box36653_12_gram381 : Tree 11 := .close 18 0x803282613261824142314380321042866184645361536582408154805380318082508150
private theorem box36653_12_gram381_checked : box36653_12_gram381.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram380_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram381_run (by decide +kernel)

private def box36653_12_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram380_right.bind (run row36653Orientation.signs 8 0x4032425140513241432143805420321043a64286a68554636453658240815380318082508150))).map Grid.toRows)
private def box36653_12_gram382_run0 : Option (Grid 11) := box36653_12_gram382_run0Rows.map Grid.ofRows
private theorem box36653_12_gram382_run0_eq : (box36653_12_gram380_right.bind (run row36653Orientation.signs 8 0x4032425140513241432143805420321043a64286a68554636453658240815380318082508150)) = box36653_12_gram382_run0 := by decide +kernel

private def box36653_12_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram382_run0.bind (run row36653Orientation.signs 8 0x4032425140513241432143805420321043a64286a685))).map Grid.toRows)
private def box36653_12_gram382_run8 : Option (Grid 11) := box36653_12_gram382_run8Rows.map Grid.ofRows
private theorem box36653_12_gram382_run8_eq : (box36653_12_gram382_run0.bind (run row36653Orientation.signs 8 0x4032425140513241432143805420321043a64286a685)) = box36653_12_gram382_run8 := by decide +kernel

private def box36653_12_gram382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram382_run8.bind (run row36653Orientation.signs 3 0x403242514051))).map Grid.toRows)
private def box36653_12_gram382_run16 : Option (Grid 11) := box36653_12_gram382_run16Rows.map Grid.ofRows
private theorem box36653_12_gram382_run16_eq : (box36653_12_gram382_run8.bind (run row36653Orientation.signs 3 0x403242514051)) = box36653_12_gram382_run16 := by decide +kernel

private theorem box36653_12_gram382_run : box36653_12_gram380_right.bind (run row36653Orientation.signs 19 0x4032425140513241432143805420321043a64286a68554636453658240815380318082508150) = box36653_12_gram382_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4032425140513241432143805420321043a64286a68554636453658240815380318082508150 box36653_12_gram382_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x4032425140513241432143805420321043a64286a685 box36653_12_gram382_run8_eq (box36653_12_gram382_run16_eq))

def box36653_12_gram382 : Tree 11 := .close 19 0x4032425140513241432143805420321043a64286a68554636453658240815380318082508150
private theorem box36653_12_gram382_checked : box36653_12_gram382.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram380_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram382_run (by decide +kernel)

def box36653_12_gram380 : Tree 11 := .split 4 0x6120438040818150 5 8 (-87961694398549) box36653_12_gram381 box36653_12_gram382
private theorem box36653_12_gram380_checked : box36653_12_gram380.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram378_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram380_run box36653_12_gram380_left_eq box36653_12_gram380_right_eq box36653_12_gram381_checked box36653_12_gram382_checked

def box36653_12_gram378 : Tree 11 := .split 2 0x42512150 0 8 (63107408756382) box36653_12_gram379 box36653_12_gram380
private theorem box36653_12_gram378_checked : box36653_12_gram378.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram374_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram378_run box36653_12_gram378_left_eq box36653_12_gram378_right_eq box36653_12_gram379_checked box36653_12_gram380_checked

def box36653_12_gram374 : Tree 11 := .split 0 0x0 0 5 (187378836967208) box36653_12_gram375 box36653_12_gram378
private theorem box36653_12_gram374_checked : box36653_12_gram374.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram373_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram374_run box36653_12_gram374_left_eq box36653_12_gram374_right_eq box36653_12_gram375_checked box36653_12_gram378_checked

private def box36653_12_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram373_right.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_12_gram383_run0 : Option (Grid 11) := box36653_12_gram383_run0Rows.map Grid.ofRows
private theorem box36653_12_gram383_run0_eq : (box36653_12_gram373_right.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_12_gram383_run0 := by decide +kernel

private theorem box36653_12_gram383_run : box36653_12_gram373_right.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_12_gram383_run0 :=
  box36653_12_gram383_run0_eq

private def box36653_12_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram383_run0 0 0 0 5 (187378836967208) false).map Grid.toRows)
private def box36653_12_gram383_left : Option (Grid 11) := box36653_12_gram383_leftRows.map Grid.ofRows
private theorem box36653_12_gram383_left_eq : splitChild? row36653Orientation.signs box36653_12_gram383_run0 0 0 0 5 (187378836967208) false = box36653_12_gram383_left := by decide +kernel

private def box36653_12_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram383_run0 0 0 0 5 (187378836967208) true).map Grid.toRows)
private def box36653_12_gram383_right : Option (Grid 11) := box36653_12_gram383_rightRows.map Grid.ofRows
private theorem box36653_12_gram383_right_eq : splitChild? row36653Orientation.signs box36653_12_gram383_run0 0 0 0 5 (187378836967208) true = box36653_12_gram383_right := by decide +kernel

private def box36653_12_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram383_left.bind (run row36653Orientation.signs 8 0x218682658165216561848154546364536543653261324321321053a84286316264a04380a340612061846084a083405164a054804380a34060524051548043803210a685a0856582a052408153803180825081502150))).map Grid.toRows)
private def box36653_12_gram384_run0 : Option (Grid 11) := box36653_12_gram384_run0Rows.map Grid.ofRows
private theorem box36653_12_gram384_run0_eq : (box36653_12_gram383_left.bind (run row36653Orientation.signs 8 0x218682658165216561848154546364536543653261324321321053a84286316264a04380a340612061846084a083405164a054804380a34060524051548043803210a685a0856582a052408153803180825081502150)) = box36653_12_gram384_run0 := by decide +kernel

private def box36653_12_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram384_run0.bind (run row36653Orientation.signs 8 0x218682658165216561848154546364536543653261324321321053a84286316264a04380a340612061846084a083405164a054804380a34060524051548043803210a685a085))).map Grid.toRows)
private def box36653_12_gram384_run8 : Option (Grid 11) := box36653_12_gram384_run8Rows.map Grid.ofRows
private theorem box36653_12_gram384_run8_eq : (box36653_12_gram384_run0.bind (run row36653Orientation.signs 8 0x218682658165216561848154546364536543653261324321321053a84286316264a04380a340612061846084a083405164a054804380a34060524051548043803210a685a085)) = box36653_12_gram384_run8 := by decide +kernel

private def box36653_12_gram384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram384_run8.bind (run row36653Orientation.signs 8 0x218682658165216561848154546364536543653261324321321053a84286316264a04380a340612061846084a083405164a054804380))).map Grid.toRows)
private def box36653_12_gram384_run16 : Option (Grid 11) := box36653_12_gram384_run16Rows.map Grid.ofRows
private theorem box36653_12_gram384_run16_eq : (box36653_12_gram384_run8.bind (run row36653Orientation.signs 8 0x218682658165216561848154546364536543653261324321321053a84286316264a04380a340612061846084a083405164a054804380)) = box36653_12_gram384_run16 := by decide +kernel

private def box36653_12_gram384_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram384_run16.bind (run row36653Orientation.signs 8 0x218682658165216561848154546364536543653261324321321053a84286316264a04380a340))).map Grid.toRows)
private def box36653_12_gram384_run24 : Option (Grid 11) := box36653_12_gram384_run24Rows.map Grid.ofRows
private theorem box36653_12_gram384_run24_eq : (box36653_12_gram384_run16.bind (run row36653Orientation.signs 8 0x218682658165216561848154546364536543653261324321321053a84286316264a04380a340)) = box36653_12_gram384_run24 := by decide +kernel

private def box36653_12_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram384_run24.bind (run row36653Orientation.signs 8 0x21868265816521656184815454636453654365326132))).map Grid.toRows)
private def box36653_12_gram384_run32 : Option (Grid 11) := box36653_12_gram384_run32Rows.map Grid.ofRows
private theorem box36653_12_gram384_run32_eq : (box36653_12_gram384_run24.bind (run row36653Orientation.signs 8 0x21868265816521656184815454636453654365326132)) = box36653_12_gram384_run32 := by decide +kernel

private def box36653_12_gram384_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram384_run32.bind (run row36653Orientation.signs 3 0x218682658165))).map Grid.toRows)
private def box36653_12_gram384_run40 : Option (Grid 11) := box36653_12_gram384_run40Rows.map Grid.ofRows
private theorem box36653_12_gram384_run40_eq : (box36653_12_gram384_run32.bind (run row36653Orientation.signs 3 0x218682658165)) = box36653_12_gram384_run40 := by decide +kernel

private theorem box36653_12_gram384_run : box36653_12_gram383_left.bind (run row36653Orientation.signs 43 0x218682658165216561848154546364536543653261324321321053a84286316264a04380a340612061846084a083405164a054804380a34060524051548043803210a685a0856582a052408153803180825081502150) = box36653_12_gram384_run40 :=
  run_from_eq row36653Orientation.signs 8 35 0x218682658165216561848154546364536543653261324321321053a84286316264a04380a340612061846084a083405164a054804380a34060524051548043803210a685a0856582a052408153803180825081502150 box36653_12_gram384_run0_eq (run_from_eq row36653Orientation.signs 8 27 0x218682658165216561848154546364536543653261324321321053a84286316264a04380a340612061846084a083405164a054804380a34060524051548043803210a685a085 box36653_12_gram384_run8_eq (run_from_eq row36653Orientation.signs 8 19 0x218682658165216561848154546364536543653261324321321053a84286316264a04380a340612061846084a083405164a054804380 box36653_12_gram384_run16_eq (run_from_eq row36653Orientation.signs 8 11 0x218682658165216561848154546364536543653261324321321053a84286316264a04380a340 box36653_12_gram384_run24_eq (run_from_eq row36653Orientation.signs 8 3 0x21868265816521656184815454636453654365326132 box36653_12_gram384_run32_eq (box36653_12_gram384_run40_eq)))))

def box36653_12_gram384 : Tree 11 := .close 43 0x218682658165216561848154546364536543653261324321321053a84286316264a04380a340612061846084a083405164a054804380a34060524051548043803210a685a0856582a052408153803180825081502150
private theorem box36653_12_gram384_checked : box36653_12_gram384.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram383_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram384_run (by decide +kernel)

private def box36653_12_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram383_right.bind (run row36653Orientation.signs 6 0x615265824081825081502150))).map Grid.toRows)
private def box36653_12_gram385_run0 : Option (Grid 11) := box36653_12_gram385_run0Rows.map Grid.ofRows
private theorem box36653_12_gram385_run0_eq : (box36653_12_gram383_right.bind (run row36653Orientation.signs 6 0x615265824081825081502150)) = box36653_12_gram385_run0 := by decide +kernel

private theorem box36653_12_gram385_run : box36653_12_gram383_right.bind (run row36653Orientation.signs 6 0x615265824081825081502150) = box36653_12_gram385_run0 :=
  box36653_12_gram385_run0_eq

private def box36653_12_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram385_run0 0 0 0 8 (63107408756382) false).map Grid.toRows)
private def box36653_12_gram385_left : Option (Grid 11) := box36653_12_gram385_leftRows.map Grid.ofRows
private theorem box36653_12_gram385_left_eq : splitChild? row36653Orientation.signs box36653_12_gram385_run0 0 0 0 8 (63107408756382) false = box36653_12_gram385_left := by decide +kernel

private def box36653_12_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram385_run0 0 0 0 8 (63107408756382) true).map Grid.toRows)
private def box36653_12_gram385_right : Option (Grid 11) := box36653_12_gram385_rightRows.map Grid.ofRows
private theorem box36653_12_gram385_right_eq : splitChild? row36653Orientation.signs box36653_12_gram385_run0 0 0 0 8 (63107408756382) true = box36653_12_gram385_right := by decide +kernel

private def box36653_12_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram385_left.bind (run row36653Orientation.signs 8 0x63213210618464533162653261326120531032106184608464536582408153804380318082508150))).map Grid.toRows)
private def box36653_12_gram386_run0 : Option (Grid 11) := box36653_12_gram386_run0Rows.map Grid.ofRows
private theorem box36653_12_gram386_run0_eq : (box36653_12_gram385_left.bind (run row36653Orientation.signs 8 0x63213210618464533162653261326120531032106184608464536582408153804380318082508150)) = box36653_12_gram386_run0 := by decide +kernel

private def box36653_12_gram386_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram386_run0.bind (run row36653Orientation.signs 8 0x632132106184645331626532613261205310321061846084))).map Grid.toRows)
private def box36653_12_gram386_run8 : Option (Grid 11) := box36653_12_gram386_run8Rows.map Grid.ofRows
private theorem box36653_12_gram386_run8_eq : (box36653_12_gram386_run0.bind (run row36653Orientation.signs 8 0x632132106184645331626532613261205310321061846084)) = box36653_12_gram386_run8 := by decide +kernel

private def box36653_12_gram386_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram386_run8.bind (run row36653Orientation.signs 4 0x6321321061846453))).map Grid.toRows)
private def box36653_12_gram386_run16 : Option (Grid 11) := box36653_12_gram386_run16Rows.map Grid.ofRows
private theorem box36653_12_gram386_run16_eq : (box36653_12_gram386_run8.bind (run row36653Orientation.signs 4 0x6321321061846453)) = box36653_12_gram386_run16 := by decide +kernel

private theorem box36653_12_gram386_run : box36653_12_gram385_left.bind (run row36653Orientation.signs 20 0x63213210618464533162653261326120531032106184608464536582408153804380318082508150) = box36653_12_gram386_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x63213210618464533162653261326120531032106184608464536582408153804380318082508150 box36653_12_gram386_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x632132106184645331626532613261205310321061846084 box36653_12_gram386_run8_eq (box36653_12_gram386_run16_eq))

def box36653_12_gram386 : Tree 11 := .close 20 0x63213210618464533162653261326120531032106184608464536582408153804380318082508150
private theorem box36653_12_gram386_checked : box36653_12_gram386.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram385_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram386_run (by decide +kernel)

private def box36653_12_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram385_right.bind (run row36653Orientation.signs 8 0x3261324143213120321042866453316261523261438042103210618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_12_gram387_run0 : Option (Grid 11) := box36653_12_gram387_run0Rows.map Grid.ofRows
private theorem box36653_12_gram387_run0_eq : (box36653_12_gram385_right.bind (run row36653Orientation.signs 8 0x3261324143213120321042866453316261523261438042103210618464536582408153804380318082508150)) = box36653_12_gram387_run0 := by decide +kernel

private def box36653_12_gram387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram387_run0.bind (run row36653Orientation.signs 8 0x32613241432131203210428664533162615232614380421032106184))).map Grid.toRows)
private def box36653_12_gram387_run8 : Option (Grid 11) := box36653_12_gram387_run8Rows.map Grid.ofRows
private theorem box36653_12_gram387_run8_eq : (box36653_12_gram387_run0.bind (run row36653Orientation.signs 8 0x32613241432131203210428664533162615232614380421032106184)) = box36653_12_gram387_run8 := by decide +kernel

private def box36653_12_gram387_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram387_run8.bind (run row36653Orientation.signs 6 0x326132414321312032104286))).map Grid.toRows)
private def box36653_12_gram387_run16 : Option (Grid 11) := box36653_12_gram387_run16Rows.map Grid.ofRows
private theorem box36653_12_gram387_run16_eq : (box36653_12_gram387_run8.bind (run row36653Orientation.signs 6 0x326132414321312032104286)) = box36653_12_gram387_run16 := by decide +kernel

private theorem box36653_12_gram387_run : box36653_12_gram385_right.bind (run row36653Orientation.signs 22 0x3261324143213120321042866453316261523261438042103210618464536582408153804380318082508150) = box36653_12_gram387_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x3261324143213120321042866453316261523261438042103210618464536582408153804380318082508150 box36653_12_gram387_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x32613241432131203210428664533162615232614380421032106184 box36653_12_gram387_run8_eq (box36653_12_gram387_run16_eq))

def box36653_12_gram387 : Tree 11 := .close 22 0x3261324143213120321042866453316261523261438042103210618464536582408153804380318082508150
private theorem box36653_12_gram387_checked : box36653_12_gram387.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram385_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram387_run (by decide +kernel)

def box36653_12_gram385 : Tree 11 := .split 6 0x615265824081825081502150 0 8 (63107408756382) box36653_12_gram386 box36653_12_gram387
private theorem box36653_12_gram385_checked : box36653_12_gram385.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram383_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram385_run box36653_12_gram385_left_eq box36653_12_gram385_right_eq box36653_12_gram386_checked box36653_12_gram387_checked

def box36653_12_gram383 : Tree 11 := .split 2 0xa2858250 0 5 (187378836967208) box36653_12_gram384 box36653_12_gram385
private theorem box36653_12_gram383_checked : box36653_12_gram383.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram373_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram383_run box36653_12_gram383_left_eq box36653_12_gram383_right_eq box36653_12_gram384_checked box36653_12_gram385_checked

def box36653_12_gram373 : Tree 11 := .split 3 0x531031808150 5 8 (-75534551577466) box36653_12_gram374 box36653_12_gram383
private theorem box36653_12_gram373_checked : box36653_12_gram373.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram372_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram373_run box36653_12_gram373_left_eq box36653_12_gram373_right_eq box36653_12_gram374_checked box36653_12_gram383_checked

private theorem box36653_12_gram388_run : box36653_12_gram372_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram372_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram372_right

private def box36653_12_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram372_right 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram388_left : Option (Grid 11) := box36653_12_gram388_leftRows.map Grid.ofRows
private theorem box36653_12_gram388_left_eq : splitChild? row36653Orientation.signs box36653_12_gram372_right 0 0 5 8 (-75534551577466) false = box36653_12_gram388_left := by decide +kernel

private def box36653_12_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram372_right 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram388_right : Option (Grid 11) := box36653_12_gram388_rightRows.map Grid.ofRows
private theorem box36653_12_gram388_right_eq : splitChild? row36653Orientation.signs box36653_12_gram372_right 0 0 5 8 (-75534551577466) true = box36653_12_gram388_right := by decide +kernel

private theorem box36653_12_gram389_run : box36653_12_gram388_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram388_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram388_left

private def box36653_12_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram388_left 0 0 0 5 (187378836967208) false).map Grid.toRows)
private def box36653_12_gram389_left : Option (Grid 11) := box36653_12_gram389_leftRows.map Grid.ofRows
private theorem box36653_12_gram389_left_eq : splitChild? row36653Orientation.signs box36653_12_gram388_left 0 0 0 5 (187378836967208) false = box36653_12_gram389_left := by decide +kernel

private def box36653_12_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram388_left 0 0 0 5 (187378836967208) true).map Grid.toRows)
private def box36653_12_gram389_right : Option (Grid 11) := box36653_12_gram389_rightRows.map Grid.ofRows
private theorem box36653_12_gram389_right_eq : splitChild? row36653Orientation.signs box36653_12_gram388_left 0 0 0 5 (187378836967208) true = box36653_12_gram389_right := by decide +kernel

private def box36653_12_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram389_left.bind (run row36653Orientation.signs 8 0x61206032425153103210318081502150))).map Grid.toRows)
private def box36653_12_gram390_run0 : Option (Grid 11) := box36653_12_gram390_run0Rows.map Grid.ofRows
private theorem box36653_12_gram390_run0_eq : (box36653_12_gram389_left.bind (run row36653Orientation.signs 8 0x61206032425153103210318081502150)) = box36653_12_gram390_run0 := by decide +kernel

private theorem box36653_12_gram390_run : box36653_12_gram389_left.bind (run row36653Orientation.signs 8 0x61206032425153103210318081502150) = box36653_12_gram390_run0 :=
  box36653_12_gram390_run0_eq

private def box36653_12_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram390_run0 0 0 0 8 (87961694398547) false).map Grid.toRows)
private def box36653_12_gram390_left : Option (Grid 11) := box36653_12_gram390_leftRows.map Grid.ofRows
private theorem box36653_12_gram390_left_eq : splitChild? row36653Orientation.signs box36653_12_gram390_run0 0 0 0 8 (87961694398547) false = box36653_12_gram390_left := by decide +kernel

private def box36653_12_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram390_run0 0 0 0 8 (87961694398547) true).map Grid.toRows)
private def box36653_12_gram390_right : Option (Grid 11) := box36653_12_gram390_rightRows.map Grid.ofRows
private theorem box36653_12_gram390_right_eq : splitChild? row36653Orientation.signs box36653_12_gram390_run0 0 0 0 8 (87961694398547) true = box36653_12_gram390_right := by decide +kernel

private def box36653_12_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram390_left.bind (run row36653Orientation.signs 8 0x615361436582856231623142824165314231432182306120312053a84286618460323261824164314231a34061204286a0856184a05260323261643143803210a285618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_12_gram391_run0 : Option (Grid 11) := box36653_12_gram391_run0Rows.map Grid.ofRows
private theorem box36653_12_gram391_run0_eq : (box36653_12_gram390_left.bind (run row36653Orientation.signs 8 0x615361436582856231623142824165314231432182306120312053a84286618460323261824164314231a34061204286a0856184a05260323261643143803210a285618464536582408153804380318082508150)) = box36653_12_gram391_run0 := by decide +kernel

private def box36653_12_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram391_run0.bind (run row36653Orientation.signs 8 0x615361436582856231623142824165314231432182306120312053a84286618460323261824164314231a34061204286a0856184a05260323261643143803210a2856184))).map Grid.toRows)
private def box36653_12_gram391_run8 : Option (Grid 11) := box36653_12_gram391_run8Rows.map Grid.ofRows
private theorem box36653_12_gram391_run8_eq : (box36653_12_gram391_run0.bind (run row36653Orientation.signs 8 0x615361436582856231623142824165314231432182306120312053a84286618460323261824164314231a34061204286a0856184a05260323261643143803210a2856184)) = box36653_12_gram391_run8 := by decide +kernel

private def box36653_12_gram391_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram391_run8.bind (run row36653Orientation.signs 8 0x615361436582856231623142824165314231432182306120312053a84286618460323261824164314231a34061204286a0856184))).map Grid.toRows)
private def box36653_12_gram391_run16 : Option (Grid 11) := box36653_12_gram391_run16Rows.map Grid.ofRows
private theorem box36653_12_gram391_run16_eq : (box36653_12_gram391_run8.bind (run row36653Orientation.signs 8 0x615361436582856231623142824165314231432182306120312053a84286618460323261824164314231a34061204286a0856184)) = box36653_12_gram391_run16 := by decide +kernel

private def box36653_12_gram391_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram391_run16.bind (run row36653Orientation.signs 8 0x615361436582856231623142824165314231432182306120312053a84286618460323261))).map Grid.toRows)
private def box36653_12_gram391_run24 : Option (Grid 11) := box36653_12_gram391_run24Rows.map Grid.ofRows
private theorem box36653_12_gram391_run24_eq : (box36653_12_gram391_run16.bind (run row36653Orientation.signs 8 0x615361436582856231623142824165314231432182306120312053a84286618460323261)) = box36653_12_gram391_run24 := by decide +kernel

private def box36653_12_gram391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram391_run24.bind (run row36653Orientation.signs 8 0x6153614365828562316231428241653142314321))).map Grid.toRows)
private def box36653_12_gram391_run32 : Option (Grid 11) := box36653_12_gram391_run32Rows.map Grid.ofRows
private theorem box36653_12_gram391_run32_eq : (box36653_12_gram391_run24.bind (run row36653Orientation.signs 8 0x6153614365828562316231428241653142314321)) = box36653_12_gram391_run32 := by decide +kernel

private def box36653_12_gram391_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram391_run32.bind (run row36653Orientation.signs 2 0x61536143))).map Grid.toRows)
private def box36653_12_gram391_run40 : Option (Grid 11) := box36653_12_gram391_run40Rows.map Grid.ofRows
private theorem box36653_12_gram391_run40_eq : (box36653_12_gram391_run32.bind (run row36653Orientation.signs 2 0x61536143)) = box36653_12_gram391_run40 := by decide +kernel

private theorem box36653_12_gram391_run : box36653_12_gram390_left.bind (run row36653Orientation.signs 42 0x615361436582856231623142824165314231432182306120312053a84286618460323261824164314231a34061204286a0856184a05260323261643143803210a285618464536582408153804380318082508150) = box36653_12_gram391_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x615361436582856231623142824165314231432182306120312053a84286618460323261824164314231a34061204286a0856184a05260323261643143803210a285618464536582408153804380318082508150 box36653_12_gram391_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x615361436582856231623142824165314231432182306120312053a84286618460323261824164314231a34061204286a0856184a05260323261643143803210a2856184 box36653_12_gram391_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x615361436582856231623142824165314231432182306120312053a84286618460323261824164314231a34061204286a0856184 box36653_12_gram391_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x615361436582856231623142824165314231432182306120312053a84286618460323261 box36653_12_gram391_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x6153614365828562316231428241653142314321 box36653_12_gram391_run32_eq (box36653_12_gram391_run40_eq)))))

def box36653_12_gram391 : Tree 11 := .close 42 0x615361436582856231623142824165314231432182306120312053a84286618460323261824164314231a34061204286a0856184a05260323261643143803210a285618464536582408153804380318082508150
private theorem box36653_12_gram391_checked : box36653_12_gram391.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram390_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram391_run (by decide +kernel)

private def box36653_12_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram390_right.bind (run row36653Orientation.signs 8 0x504240515421541042104286408382416431432142866184643142313210618464834380318082508150))).map Grid.toRows)
private def box36653_12_gram392_run0 : Option (Grid 11) := box36653_12_gram392_run0Rows.map Grid.ofRows
private theorem box36653_12_gram392_run0_eq : (box36653_12_gram390_right.bind (run row36653Orientation.signs 8 0x504240515421541042104286408382416431432142866184643142313210618464834380318082508150)) = box36653_12_gram392_run0 := by decide +kernel

private def box36653_12_gram392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram392_run0.bind (run row36653Orientation.signs 8 0x5042405154215410421042864083824164314321428661846431))).map Grid.toRows)
private def box36653_12_gram392_run8 : Option (Grid 11) := box36653_12_gram392_run8Rows.map Grid.ofRows
private theorem box36653_12_gram392_run8_eq : (box36653_12_gram392_run0.bind (run row36653Orientation.signs 8 0x5042405154215410421042864083824164314321428661846431)) = box36653_12_gram392_run8 := by decide +kernel

private def box36653_12_gram392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram392_run8.bind (run row36653Orientation.signs 5 0x50424051542154104210))).map Grid.toRows)
private def box36653_12_gram392_run16 : Option (Grid 11) := box36653_12_gram392_run16Rows.map Grid.ofRows
private theorem box36653_12_gram392_run16_eq : (box36653_12_gram392_run8.bind (run row36653Orientation.signs 5 0x50424051542154104210)) = box36653_12_gram392_run16 := by decide +kernel

private theorem box36653_12_gram392_run : box36653_12_gram390_right.bind (run row36653Orientation.signs 21 0x504240515421541042104286408382416431432142866184643142313210618464834380318082508150) = box36653_12_gram392_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x504240515421541042104286408382416431432142866184643142313210618464834380318082508150 box36653_12_gram392_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x5042405154215410421042864083824164314321428661846431 box36653_12_gram392_run8_eq (box36653_12_gram392_run16_eq))

def box36653_12_gram392 : Tree 11 := .close 21 0x504240515421541042104286408382416431432142866184643142313210618464834380318082508150
private theorem box36653_12_gram392_checked : box36653_12_gram392.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram390_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram392_run (by decide +kernel)

def box36653_12_gram390 : Tree 11 := .split 8 0x61206032425153103210318081502150 0 8 (87961694398547) box36653_12_gram391 box36653_12_gram392
private theorem box36653_12_gram390_checked : box36653_12_gram390.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram389_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram390_run box36653_12_gram390_left_eq box36653_12_gram390_right_eq box36653_12_gram391_checked box36653_12_gram392_checked

private def box36653_12_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram389_right.bind (run row36653Orientation.signs 3 0x612042512150))).map Grid.toRows)
private def box36653_12_gram393_run0 : Option (Grid 11) := box36653_12_gram393_run0Rows.map Grid.ofRows
private theorem box36653_12_gram393_run0_eq : (box36653_12_gram389_right.bind (run row36653Orientation.signs 3 0x612042512150)) = box36653_12_gram393_run0 := by decide +kernel

private theorem box36653_12_gram393_run : box36653_12_gram389_right.bind (run row36653Orientation.signs 3 0x612042512150) = box36653_12_gram393_run0 :=
  box36653_12_gram393_run0_eq

private def box36653_12_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram393_run0 0 0 0 8 (87961694398547) false).map Grid.toRows)
private def box36653_12_gram393_left : Option (Grid 11) := box36653_12_gram393_leftRows.map Grid.ofRows
private theorem box36653_12_gram393_left_eq : splitChild? row36653Orientation.signs box36653_12_gram393_run0 0 0 0 8 (87961694398547) false = box36653_12_gram393_left := by decide +kernel

private def box36653_12_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram393_run0 0 0 0 8 (87961694398547) true).map Grid.toRows)
private def box36653_12_gram393_right : Option (Grid 11) := box36653_12_gram393_rightRows.map Grid.ofRows
private theorem box36653_12_gram393_right_eq : splitChild? row36653Orientation.signs box36653_12_gram393_run0 0 0 0 8 (87961694398547) true = box36653_12_gram393_right := by decide +kernel

private def box36653_12_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram393_left.bind (run row36653Orientation.signs 5 0x5310a384438031808150))).map Grid.toRows)
private def box36653_12_gram394_run0 : Option (Grid 11) := box36653_12_gram394_run0Rows.map Grid.ofRows
private theorem box36653_12_gram394_run0_eq : (box36653_12_gram393_left.bind (run row36653Orientation.signs 5 0x5310a384438031808150)) = box36653_12_gram394_run0 := by decide +kernel

private theorem box36653_12_gram394_run : box36653_12_gram393_left.bind (run row36653Orientation.signs 5 0x5310a384438031808150) = box36653_12_gram394_run0 :=
  box36653_12_gram394_run0_eq

private def box36653_12_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram394_run0 0 0 5 8 (-87961694398549) false).map Grid.toRows)
private def box36653_12_gram394_left : Option (Grid 11) := box36653_12_gram394_leftRows.map Grid.ofRows
private theorem box36653_12_gram394_left_eq : splitChild? row36653Orientation.signs box36653_12_gram394_run0 0 0 5 8 (-87961694398549) false = box36653_12_gram394_left := by decide +kernel

private def box36653_12_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram394_run0 0 0 5 8 (-87961694398549) true).map Grid.toRows)
private def box36653_12_gram394_right : Option (Grid 11) := box36653_12_gram394_rightRows.map Grid.ofRows
private theorem box36653_12_gram394_right_eq : splitChild? row36653Orientation.signs box36653_12_gram394_run0 0 0 5 8 (-87961694398549) true = box36653_12_gram394_right := by decide +kernel

private def box36653_12_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram394_left.bind (run row36653Orientation.signs 8 0x856282416531423153a842866184a3546453658254315380318082508150))).map Grid.toRows)
private def box36653_12_gram395_run0 : Option (Grid 11) := box36653_12_gram395_run0Rows.map Grid.ofRows
private theorem box36653_12_gram395_run0_eq : (box36653_12_gram394_left.bind (run row36653Orientation.signs 8 0x856282416531423153a842866184a3546453658254315380318082508150)) = box36653_12_gram395_run0 := by decide +kernel

private def box36653_12_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram395_run0.bind (run row36653Orientation.signs 7 0x856282416531423153a842866184))).map Grid.toRows)
private def box36653_12_gram395_run8 : Option (Grid 11) := box36653_12_gram395_run8Rows.map Grid.ofRows
private theorem box36653_12_gram395_run8_eq : (box36653_12_gram395_run0.bind (run row36653Orientation.signs 7 0x856282416531423153a842866184)) = box36653_12_gram395_run8 := by decide +kernel

private theorem box36653_12_gram395_run : box36653_12_gram394_left.bind (run row36653Orientation.signs 15 0x856282416531423153a842866184a3546453658254315380318082508150) = box36653_12_gram395_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x856282416531423153a842866184a3546453658254315380318082508150 box36653_12_gram395_run0_eq (box36653_12_gram395_run8_eq)

def box36653_12_gram395 : Tree 11 := .close 15 0x856282416531423153a842866184a3546453658254315380318082508150
private theorem box36653_12_gram395_checked : box36653_12_gram395.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram394_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram395_run (by decide +kernel)

private def box36653_12_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram394_right.bind (run row36653Orientation.signs 8 0x4032405132414321438054204286645365824081543142315380318082508150))).map Grid.toRows)
private def box36653_12_gram396_run0 : Option (Grid 11) := box36653_12_gram396_run0Rows.map Grid.ofRows
private theorem box36653_12_gram396_run0_eq : (box36653_12_gram394_right.bind (run row36653Orientation.signs 8 0x4032405132414321438054204286645365824081543142315380318082508150)) = box36653_12_gram396_run0 := by decide +kernel

private def box36653_12_gram396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram396_run0.bind (run row36653Orientation.signs 8 0x40324051324143214380542042866453))).map Grid.toRows)
private def box36653_12_gram396_run8 : Option (Grid 11) := box36653_12_gram396_run8Rows.map Grid.ofRows
private theorem box36653_12_gram396_run8_eq : (box36653_12_gram396_run0.bind (run row36653Orientation.signs 8 0x40324051324143214380542042866453)) = box36653_12_gram396_run8 := by decide +kernel

private theorem box36653_12_gram396_run : box36653_12_gram394_right.bind (run row36653Orientation.signs 16 0x4032405132414321438054204286645365824081543142315380318082508150) = box36653_12_gram396_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x4032405132414321438054204286645365824081543142315380318082508150 box36653_12_gram396_run0_eq (box36653_12_gram396_run8_eq)

def box36653_12_gram396 : Tree 11 := .close 16 0x4032405132414321438054204286645365824081543142315380318082508150
private theorem box36653_12_gram396_checked : box36653_12_gram396.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram394_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram396_run (by decide +kernel)

def box36653_12_gram394 : Tree 11 := .split 5 0x5310a384438031808150 5 8 (-87961694398549) box36653_12_gram395 box36653_12_gram396
private theorem box36653_12_gram394_checked : box36653_12_gram394.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram393_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram394_run box36653_12_gram394_left_eq box36653_12_gram394_right_eq box36653_12_gram395_checked box36653_12_gram396_checked

private def box36653_12_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram393_right.bind (run row36653Orientation.signs 8 0x40866084406364536052653143806520612053a86184a35460524051653164315431432143806520612053a842866184a3546032405164315431423153804380532032104085a384618464834380318082508150))).map Grid.toRows)
private def box36653_12_gram397_run0 : Option (Grid 11) := box36653_12_gram397_run0Rows.map Grid.ofRows
private theorem box36653_12_gram397_run0_eq : (box36653_12_gram393_right.bind (run row36653Orientation.signs 8 0x40866084406364536052653143806520612053a86184a35460524051653164315431432143806520612053a842866184a3546032405164315431423153804380532032104085a384618464834380318082508150)) = box36653_12_gram397_run0 := by decide +kernel

private def box36653_12_gram397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram397_run0.bind (run row36653Orientation.signs 8 0x40866084406364536052653143806520612053a86184a35460524051653164315431432143806520612053a842866184a354603240516431543142315380438053203210))).map Grid.toRows)
private def box36653_12_gram397_run8 : Option (Grid 11) := box36653_12_gram397_run8Rows.map Grid.ofRows
private theorem box36653_12_gram397_run8_eq : (box36653_12_gram397_run0.bind (run row36653Orientation.signs 8 0x40866084406364536052653143806520612053a86184a35460524051653164315431432143806520612053a842866184a354603240516431543142315380438053203210)) = box36653_12_gram397_run8 := by decide +kernel

private def box36653_12_gram397_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram397_run8.bind (run row36653Orientation.signs 8 0x40866084406364536052653143806520612053a86184a35460524051653164315431432143806520612053a842866184a3546032))).map Grid.toRows)
private def box36653_12_gram397_run16 : Option (Grid 11) := box36653_12_gram397_run16Rows.map Grid.ofRows
private theorem box36653_12_gram397_run16_eq : (box36653_12_gram397_run8.bind (run row36653Orientation.signs 8 0x40866084406364536052653143806520612053a86184a35460524051653164315431432143806520612053a842866184a3546032)) = box36653_12_gram397_run16 := by decide +kernel

private def box36653_12_gram397_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram397_run16.bind (run row36653Orientation.signs 8 0x40866084406364536052653143806520612053a86184a354605240516531643154314321))).map Grid.toRows)
private def box36653_12_gram397_run24 : Option (Grid 11) := box36653_12_gram397_run24Rows.map Grid.ofRows
private theorem box36653_12_gram397_run24_eq : (box36653_12_gram397_run16.bind (run row36653Orientation.signs 8 0x40866084406364536052653143806520612053a86184a354605240516531643154314321)) = box36653_12_gram397_run24 := by decide +kernel

private def box36653_12_gram397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram397_run24.bind (run row36653Orientation.signs 8 0x40866084406364536052653143806520612053a8))).map Grid.toRows)
private def box36653_12_gram397_run32 : Option (Grid 11) := box36653_12_gram397_run32Rows.map Grid.ofRows
private theorem box36653_12_gram397_run32_eq : (box36653_12_gram397_run24.bind (run row36653Orientation.signs 8 0x40866084406364536052653143806520612053a8)) = box36653_12_gram397_run32 := by decide +kernel

private def box36653_12_gram397_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram397_run32.bind (run row36653Orientation.signs 2 0x40866084))).map Grid.toRows)
private def box36653_12_gram397_run40 : Option (Grid 11) := box36653_12_gram397_run40Rows.map Grid.ofRows
private theorem box36653_12_gram397_run40_eq : (box36653_12_gram397_run32.bind (run row36653Orientation.signs 2 0x40866084)) = box36653_12_gram397_run40 := by decide +kernel

private theorem box36653_12_gram397_run : box36653_12_gram393_right.bind (run row36653Orientation.signs 42 0x40866084406364536052653143806520612053a86184a35460524051653164315431432143806520612053a842866184a3546032405164315431423153804380532032104085a384618464834380318082508150) = box36653_12_gram397_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x40866084406364536052653143806520612053a86184a35460524051653164315431432143806520612053a842866184a3546032405164315431423153804380532032104085a384618464834380318082508150 box36653_12_gram397_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x40866084406364536052653143806520612053a86184a35460524051653164315431432143806520612053a842866184a354603240516431543142315380438053203210 box36653_12_gram397_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x40866084406364536052653143806520612053a86184a35460524051653164315431432143806520612053a842866184a3546032 box36653_12_gram397_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x40866084406364536052653143806520612053a86184a354605240516531643154314321 box36653_12_gram397_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x40866084406364536052653143806520612053a8 box36653_12_gram397_run32_eq (box36653_12_gram397_run40_eq)))))

def box36653_12_gram397 : Tree 11 := .close 42 0x40866084406364536052653143806520612053a86184a35460524051653164315431432143806520612053a842866184a3546032405164315431423153804380532032104085a384618464834380318082508150
private theorem box36653_12_gram397_checked : box36653_12_gram397.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram393_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram397_run (by decide +kernel)

def box36653_12_gram393 : Tree 11 := .split 3 0x612042512150 0 8 (87961694398547) box36653_12_gram394 box36653_12_gram397
private theorem box36653_12_gram393_checked : box36653_12_gram393.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram389_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram393_run box36653_12_gram393_left_eq box36653_12_gram393_right_eq box36653_12_gram394_checked box36653_12_gram397_checked

def box36653_12_gram389 : Tree 11 := .split 0 0x0 0 5 (187378836967208) box36653_12_gram390 box36653_12_gram393
private theorem box36653_12_gram389_checked : box36653_12_gram389.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram388_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram389_run box36653_12_gram389_left_eq box36653_12_gram389_right_eq box36653_12_gram390_checked box36653_12_gram393_checked

private theorem box36653_12_gram398_run : box36653_12_gram388_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram388_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram388_right

private def box36653_12_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram388_right 0 0 0 5 (187378836967208) false).map Grid.toRows)
private def box36653_12_gram398_left : Option (Grid 11) := box36653_12_gram398_leftRows.map Grid.ofRows
private theorem box36653_12_gram398_left_eq : splitChild? row36653Orientation.signs box36653_12_gram388_right 0 0 0 5 (187378836967208) false = box36653_12_gram398_left := by decide +kernel

private def box36653_12_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram388_right 0 0 0 5 (187378836967208) true).map Grid.toRows)
private def box36653_12_gram398_right : Option (Grid 11) := box36653_12_gram398_rightRows.map Grid.ofRows
private theorem box36653_12_gram398_right_eq : splitChild? row36653Orientation.signs box36653_12_gram388_right 0 0 0 5 (187378836967208) true = box36653_12_gram398_right := by decide +kernel

private def box36653_12_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram398_left.bind (run row36653Orientation.signs 8 0x42514051a05254a15310a285a1853180825081502150))).map Grid.toRows)
private def box36653_12_gram399_run0 : Option (Grid 11) := box36653_12_gram399_run0Rows.map Grid.ofRows
private theorem box36653_12_gram399_run0_eq : (box36653_12_gram398_left.bind (run row36653Orientation.signs 8 0x42514051a05254a15310a285a1853180825081502150)) = box36653_12_gram399_run0 := by decide +kernel

private def box36653_12_gram399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram399_run0.bind (run row36653Orientation.signs 3 0x42514051a052))).map Grid.toRows)
private def box36653_12_gram399_run8 : Option (Grid 11) := box36653_12_gram399_run8Rows.map Grid.ofRows
private theorem box36653_12_gram399_run8_eq : (box36653_12_gram399_run0.bind (run row36653Orientation.signs 3 0x42514051a052)) = box36653_12_gram399_run8 := by decide +kernel

private theorem box36653_12_gram399_run : box36653_12_gram398_left.bind (run row36653Orientation.signs 11 0x42514051a05254a15310a285a1853180825081502150) = box36653_12_gram399_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x42514051a05254a15310a285a1853180825081502150 box36653_12_gram399_run0_eq (box36653_12_gram399_run8_eq)

private def box36653_12_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram399_run8 0 0 0 8 (87961694398547) false).map Grid.toRows)
private def box36653_12_gram399_left : Option (Grid 11) := box36653_12_gram399_leftRows.map Grid.ofRows
private theorem box36653_12_gram399_left_eq : splitChild? row36653Orientation.signs box36653_12_gram399_run8 0 0 0 8 (87961694398547) false = box36653_12_gram399_left := by decide +kernel

private def box36653_12_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram399_run8 0 0 0 8 (87961694398547) true).map Grid.toRows)
private def box36653_12_gram399_right : Option (Grid 11) := box36653_12_gram399_rightRows.map Grid.ofRows
private theorem box36653_12_gram399_right_eq : splitChild? row36653Orientation.signs box36653_12_gram399_run8 0 0 0 8 (87961694398547) true = box36653_12_gram399_right := by decide +kernel

private def box36653_12_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram399_left.bind (run row36653Orientation.signs 8 0x612060a46184a083216364536582316261526032326140518241423143806150a3405420612032104286a685a0856184546364536582408153804380318082508150))).map Grid.toRows)
private def box36653_12_gram400_run0 : Option (Grid 11) := box36653_12_gram400_run0Rows.map Grid.ofRows
private theorem box36653_12_gram400_run0_eq : (box36653_12_gram399_left.bind (run row36653Orientation.signs 8 0x612060a46184a083216364536582316261526032326140518241423143806150a3405420612032104286a685a0856184546364536582408153804380318082508150)) = box36653_12_gram400_run0 := by decide +kernel

private def box36653_12_gram400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram400_run0.bind (run row36653Orientation.signs 8 0x612060a46184a083216364536582316261526032326140518241423143806150a3405420612032104286a685a08561845463))).map Grid.toRows)
private def box36653_12_gram400_run8 : Option (Grid 11) := box36653_12_gram400_run8Rows.map Grid.ofRows
private theorem box36653_12_gram400_run8_eq : (box36653_12_gram400_run0.bind (run row36653Orientation.signs 8 0x612060a46184a083216364536582316261526032326140518241423143806150a3405420612032104286a685a08561845463)) = box36653_12_gram400_run8 := by decide +kernel

private def box36653_12_gram400_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram400_run8.bind (run row36653Orientation.signs 8 0x612060a46184a083216364536582316261526032326140518241423143806150a340))).map Grid.toRows)
private def box36653_12_gram400_run16 : Option (Grid 11) := box36653_12_gram400_run16Rows.map Grid.ofRows
private theorem box36653_12_gram400_run16_eq : (box36653_12_gram400_run8.bind (run row36653Orientation.signs 8 0x612060a46184a083216364536582316261526032326140518241423143806150a340)) = box36653_12_gram400_run16 := by decide +kernel

private def box36653_12_gram400_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram400_run16.bind (run row36653Orientation.signs 8 0x612060a46184a08321636453658231626152))).map Grid.toRows)
private def box36653_12_gram400_run24 : Option (Grid 11) := box36653_12_gram400_run24Rows.map Grid.ofRows
private theorem box36653_12_gram400_run24_eq : (box36653_12_gram400_run16.bind (run row36653Orientation.signs 8 0x612060a46184a08321636453658231626152)) = box36653_12_gram400_run24 := by decide +kernel

private def box36653_12_gram400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram400_run24.bind (run row36653Orientation.signs 1 0x6120))).map Grid.toRows)
private def box36653_12_gram400_run32 : Option (Grid 11) := box36653_12_gram400_run32Rows.map Grid.ofRows
private theorem box36653_12_gram400_run32_eq : (box36653_12_gram400_run24.bind (run row36653Orientation.signs 1 0x6120)) = box36653_12_gram400_run32 := by decide +kernel

private theorem box36653_12_gram400_run : box36653_12_gram399_left.bind (run row36653Orientation.signs 33 0x612060a46184a083216364536582316261526032326140518241423143806150a3405420612032104286a685a0856184546364536582408153804380318082508150) = box36653_12_gram400_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x612060a46184a083216364536582316261526032326140518241423143806150a3405420612032104286a685a0856184546364536582408153804380318082508150 box36653_12_gram400_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x612060a46184a083216364536582316261526032326140518241423143806150a3405420612032104286a685a08561845463 box36653_12_gram400_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x612060a46184a083216364536582316261526032326140518241423143806150a340 box36653_12_gram400_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x612060a46184a08321636453658231626152 box36653_12_gram400_run24_eq (box36653_12_gram400_run32_eq))))

def box36653_12_gram400 : Tree 11 := .close 33 0x612060a46184a083216364536582316261526032326140518241423143806150a3405420612032104286a685a0856184546364536582408153804380318082508150
private theorem box36653_12_gram400_checked : box36653_12_gram400.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram399_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram400_run (by decide +kernel)

private def box36653_12_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram399_right.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464538253a6436582a142824132414231438032104286a28564536582408153804380318082508150))).map Grid.toRows)
private def box36653_12_gram401_run0 : Option (Grid 11) := box36653_12_gram401_run0Rows.map Grid.ofRows
private theorem box36653_12_gram401_run0_eq : (box36653_12_gram399_right.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464538253a6436582a142824132414231438032104286a28564536582408153804380318082508150)) = box36653_12_gram401_run0 := by decide +kernel

private def box36653_12_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram401_run0.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464538253a6436582a142824132414231438032104286a285))).map Grid.toRows)
private def box36653_12_gram401_run8 : Option (Grid 11) := box36653_12_gram401_run8Rows.map Grid.ofRows
private theorem box36653_12_gram401_run8_eq : (box36653_12_gram401_run0.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464538253a6436582a142824132414231438032104286a285)) = box36653_12_gram401_run8 := by decide +kernel

private def box36653_12_gram401_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram401_run8.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464538253a6436582))).map Grid.toRows)
private def box36653_12_gram401_run16 : Option (Grid 11) := box36653_12_gram401_run16Rows.map Grid.ofRows
private theorem box36653_12_gram401_run16_eq : (box36653_12_gram401_run8.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464538253a6436582)) = box36653_12_gram401_run16 := by decide +kernel

private def box36653_12_gram401_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram401_run16.bind (run row36653Orientation.signs 3 0x218681a561a5))).map Grid.toRows)
private def box36653_12_gram401_run24 : Option (Grid 11) := box36653_12_gram401_run24Rows.map Grid.ofRows
private theorem box36653_12_gram401_run24_eq : (box36653_12_gram401_run16.bind (run row36653Orientation.signs 3 0x218681a561a5)) = box36653_12_gram401_run24 := by decide +kernel

private theorem box36653_12_gram401_run : box36653_12_gram399_right.bind (run row36653Orientation.signs 27 0x218681a561a521a5a685a285618464538253a6436582a142824132414231438032104286a28564536582408153804380318082508150) = box36653_12_gram401_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x218681a561a521a5a685a285618464538253a6436582a142824132414231438032104286a28564536582408153804380318082508150 box36653_12_gram401_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x218681a561a521a5a685a285618464538253a6436582a142824132414231438032104286a285 box36653_12_gram401_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x218681a561a521a5a685a285618464538253a6436582 box36653_12_gram401_run16_eq (box36653_12_gram401_run24_eq)))

def box36653_12_gram401 : Tree 11 := .close 27 0x218681a561a521a5a685a285618464538253a6436582a142824132414231438032104286a28564536582408153804380318082508150
private theorem box36653_12_gram401_checked : box36653_12_gram401.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram399_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram401_run (by decide +kernel)

def box36653_12_gram399 : Tree 11 := .split 11 0x42514051a05254a15310a285a1853180825081502150 0 8 (87961694398547) box36653_12_gram400 box36653_12_gram401
private theorem box36653_12_gram399_checked : box36653_12_gram399.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram398_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram399_run box36653_12_gram399_left_eq box36653_12_gram399_right_eq box36653_12_gram400_checked box36653_12_gram401_checked

private def box36653_12_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram398_right.bind (run row36653Orientation.signs 6 0x425161205310318081502150))).map Grid.toRows)
private def box36653_12_gram402_run0 : Option (Grid 11) := box36653_12_gram402_run0Rows.map Grid.ofRows
private theorem box36653_12_gram402_run0_eq : (box36653_12_gram398_right.bind (run row36653Orientation.signs 6 0x425161205310318081502150)) = box36653_12_gram402_run0 := by decide +kernel

private theorem box36653_12_gram402_run : box36653_12_gram398_right.bind (run row36653Orientation.signs 6 0x425161205310318081502150) = box36653_12_gram402_run0 :=
  box36653_12_gram402_run0_eq

private def box36653_12_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram402_run0 0 0 0 8 (87961694398547) false).map Grid.toRows)
private def box36653_12_gram402_left : Option (Grid 11) := box36653_12_gram402_leftRows.map Grid.ofRows
private theorem box36653_12_gram402_left_eq : splitChild? row36653Orientation.signs box36653_12_gram402_run0 0 0 0 8 (87961694398547) false = box36653_12_gram402_left := by decide +kernel

private def box36653_12_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram402_run0 0 0 0 8 (87961694398547) true).map Grid.toRows)
private def box36653_12_gram402_right : Option (Grid 11) := box36653_12_gram402_rightRows.map Grid.ofRows
private theorem box36653_12_gram402_right_eq : splitChild? row36653Orientation.signs box36653_12_gram402_run0 0 0 0 8 (87961694398547) true = box36653_12_gram402_right := by decide +kernel

private def box36653_12_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram402_left.bind (run row36653Orientation.signs 8 0x432143803240312042866453825365824051824132414231428654636453326143804210618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_12_gram403_run0 : Option (Grid 11) := box36653_12_gram403_run0Rows.map Grid.ofRows
private theorem box36653_12_gram403_run0_eq : (box36653_12_gram402_left.bind (run row36653Orientation.signs 8 0x432143803240312042866453825365824051824132414231428654636453326143804210618464536582408153804380318082508150)) = box36653_12_gram403_run0 := by decide +kernel

private def box36653_12_gram403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram403_run0.bind (run row36653Orientation.signs 8 0x4321438032403120428664538253658240518241324142314286546364533261438042106184))).map Grid.toRows)
private def box36653_12_gram403_run8 : Option (Grid 11) := box36653_12_gram403_run8Rows.map Grid.ofRows
private theorem box36653_12_gram403_run8_eq : (box36653_12_gram403_run0.bind (run row36653Orientation.signs 8 0x4321438032403120428664538253658240518241324142314286546364533261438042106184)) = box36653_12_gram403_run8 := by decide +kernel

private def box36653_12_gram403_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram403_run8.bind (run row36653Orientation.signs 8 0x43214380324031204286645382536582405182413241))).map Grid.toRows)
private def box36653_12_gram403_run16 : Option (Grid 11) := box36653_12_gram403_run16Rows.map Grid.ofRows
private theorem box36653_12_gram403_run16_eq : (box36653_12_gram403_run8.bind (run row36653Orientation.signs 8 0x43214380324031204286645382536582405182413241)) = box36653_12_gram403_run16 := by decide +kernel

private def box36653_12_gram403_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram403_run16.bind (run row36653Orientation.signs 3 0x432143803240))).map Grid.toRows)
private def box36653_12_gram403_run24 : Option (Grid 11) := box36653_12_gram403_run24Rows.map Grid.ofRows
private theorem box36653_12_gram403_run24_eq : (box36653_12_gram403_run16.bind (run row36653Orientation.signs 3 0x432143803240)) = box36653_12_gram403_run24 := by decide +kernel

private theorem box36653_12_gram403_run : box36653_12_gram402_left.bind (run row36653Orientation.signs 27 0x432143803240312042866453825365824051824132414231428654636453326143804210618464536582408153804380318082508150) = box36653_12_gram403_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x432143803240312042866453825365824051824132414231428654636453326143804210618464536582408153804380318082508150 box36653_12_gram403_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x4321438032403120428664538253658240518241324142314286546364533261438042106184 box36653_12_gram403_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x43214380324031204286645382536582405182413241 box36653_12_gram403_run16_eq (box36653_12_gram403_run24_eq)))

def box36653_12_gram403 : Tree 11 := .close 27 0x432143803240312042866453825365824051824132414231428654636453326143804210618464536582408153804380318082508150
private theorem box36653_12_gram403_checked : box36653_12_gram403.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram402_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram403_run (by decide +kernel)

private def box36653_12_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram402_right.bind (run row36653Orientation.signs 8 0x42515431432132803180428681a5546364536582a14282414286a28564536582824142314286645354a143803210a185658240815380318082508150))).map Grid.toRows)
private def box36653_12_gram404_run0 : Option (Grid 11) := box36653_12_gram404_run0Rows.map Grid.ofRows
private theorem box36653_12_gram404_run0_eq : (box36653_12_gram402_right.bind (run row36653Orientation.signs 8 0x42515431432132803180428681a5546364536582a14282414286a28564536582824142314286645354a143803210a185658240815380318082508150)) = box36653_12_gram404_run0 := by decide +kernel

private def box36653_12_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram404_run0.bind (run row36653Orientation.signs 8 0x42515431432132803180428681a5546364536582a14282414286a28564536582824142314286645354a14380))).map Grid.toRows)
private def box36653_12_gram404_run8 : Option (Grid 11) := box36653_12_gram404_run8Rows.map Grid.ofRows
private theorem box36653_12_gram404_run8_eq : (box36653_12_gram404_run0.bind (run row36653Orientation.signs 8 0x42515431432132803180428681a5546364536582a14282414286a28564536582824142314286645354a14380)) = box36653_12_gram404_run8 := by decide +kernel

private def box36653_12_gram404_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram404_run8.bind (run row36653Orientation.signs 8 0x42515431432132803180428681a5546364536582a14282414286a285))).map Grid.toRows)
private def box36653_12_gram404_run16 : Option (Grid 11) := box36653_12_gram404_run16Rows.map Grid.ofRows
private theorem box36653_12_gram404_run16_eq : (box36653_12_gram404_run8.bind (run row36653Orientation.signs 8 0x42515431432132803180428681a5546364536582a14282414286a285)) = box36653_12_gram404_run16 := by decide +kernel

private def box36653_12_gram404_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram404_run16.bind (run row36653Orientation.signs 6 0x425154314321328031804286))).map Grid.toRows)
private def box36653_12_gram404_run24 : Option (Grid 11) := box36653_12_gram404_run24Rows.map Grid.ofRows
private theorem box36653_12_gram404_run24_eq : (box36653_12_gram404_run16.bind (run row36653Orientation.signs 6 0x425154314321328031804286)) = box36653_12_gram404_run24 := by decide +kernel

private theorem box36653_12_gram404_run : box36653_12_gram402_right.bind (run row36653Orientation.signs 30 0x42515431432132803180428681a5546364536582a14282414286a28564536582824142314286645354a143803210a185658240815380318082508150) = box36653_12_gram404_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x42515431432132803180428681a5546364536582a14282414286a28564536582824142314286645354a143803210a185658240815380318082508150 box36653_12_gram404_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x42515431432132803180428681a5546364536582a14282414286a28564536582824142314286645354a14380 box36653_12_gram404_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x42515431432132803180428681a5546364536582a14282414286a285 box36653_12_gram404_run16_eq (box36653_12_gram404_run24_eq)))

def box36653_12_gram404 : Tree 11 := .close 30 0x42515431432132803180428681a5546364536582a14282414286a28564536582824142314286645354a143803210a185658240815380318082508150
private theorem box36653_12_gram404_checked : box36653_12_gram404.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram402_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram404_run (by decide +kernel)

def box36653_12_gram402 : Tree 11 := .split 6 0x425161205310318081502150 0 8 (87961694398547) box36653_12_gram403 box36653_12_gram404
private theorem box36653_12_gram402_checked : box36653_12_gram402.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram398_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram402_run box36653_12_gram402_left_eq box36653_12_gram402_right_eq box36653_12_gram403_checked box36653_12_gram404_checked

def box36653_12_gram398 : Tree 11 := .split 0 0x0 0 5 (187378836967208) box36653_12_gram399 box36653_12_gram402
private theorem box36653_12_gram398_checked : box36653_12_gram398.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram388_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram398_run box36653_12_gram398_left_eq box36653_12_gram398_right_eq box36653_12_gram399_checked box36653_12_gram402_checked

def box36653_12_gram388 : Tree 11 := .split 0 0x0 5 8 (-75534551577466) box36653_12_gram389 box36653_12_gram398
private theorem box36653_12_gram388_checked : box36653_12_gram388.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram372_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram388_run box36653_12_gram388_left_eq box36653_12_gram388_right_eq box36653_12_gram389_checked box36653_12_gram398_checked

def box36653_12_gram372 : Tree 11 := .split 0 0x0 0 8 (75534551577465) box36653_12_gram373 box36653_12_gram388
private theorem box36653_12_gram372_checked : box36653_12_gram372.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram356_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram372_run box36653_12_gram372_left_eq box36653_12_gram372_right_eq box36653_12_gram373_checked box36653_12_gram388_checked

def box36653_12_gram356 : Tree 11 := .split 0 0x0 0 5 (174951694146125) box36653_12_gram357 box36653_12_gram372
theorem box36653_12_gram356_checked : box36653_12_gram356.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram340_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram356_run box36653_12_gram356_left_eq box36653_12_gram356_right_eq box36653_12_gram357_checked box36653_12_gram372_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

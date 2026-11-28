module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

/-! # Gram checks for row 36653 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_11_gram354_run : box36653_11_gram353_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram353_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram353_left

private def box36653_11_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram353_left 0 0 0 5 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram354_left : Option (Grid 11) := box36653_11_gram354_leftRows.map Grid.ofRows
private theorem box36653_11_gram354_left_eq : splitChild? row36653Orientation.signs box36653_11_gram353_left 0 0 0 5 (174423483979417) false = box36653_11_gram354_left := by decide +kernel

private def box36653_11_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram353_left 0 0 0 5 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram354_right : Option (Grid 11) := box36653_11_gram354_rightRows.map Grid.ofRows
private theorem box36653_11_gram354_right_eq : splitChild? row36653Orientation.signs box36653_11_gram353_left 0 0 0 5 (174423483979417) true = box36653_11_gram354_right := by decide +kernel

private def box36653_11_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram354_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram355_run0 : Option (Grid 11) := box36653_11_gram355_run0Rows.map Grid.ofRows
private theorem box36653_11_gram355_run0_eq : (box36653_11_gram354_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram355_run0 := by decide +kernel

private theorem box36653_11_gram355_run : box36653_11_gram354_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram355_run0 :=
  box36653_11_gram355_run0_eq

private def box36653_11_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram355_run0 0 0 0 8 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram355_left : Option (Grid 11) := box36653_11_gram355_leftRows.map Grid.ofRows
private theorem box36653_11_gram355_left_eq : splitChild? row36653Orientation.signs box36653_11_gram355_run0 0 0 0 8 (74612961007904) false = box36653_11_gram355_left := by decide +kernel

private def box36653_11_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram355_run0 0 0 0 8 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram355_right : Option (Grid 11) := box36653_11_gram355_rightRows.map Grid.ofRows
private theorem box36653_11_gram355_right_eq : splitChild? row36653Orientation.signs box36653_11_gram355_run0 0 0 0 8 (74612961007904) true = box36653_11_gram355_right := by decide +kernel

private def box36653_11_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram355_left.bind (run row36653Orientation.signs 4 0x4051531031808150))).map Grid.toRows)
private def box36653_11_gram356_run0 : Option (Grid 11) := box36653_11_gram356_run0Rows.map Grid.ofRows
private theorem box36653_11_gram356_run0_eq : (box36653_11_gram355_left.bind (run row36653Orientation.signs 4 0x4051531031808150)) = box36653_11_gram356_run0 := by decide +kernel

private theorem box36653_11_gram356_run : box36653_11_gram355_left.bind (run row36653Orientation.signs 4 0x4051531031808150) = box36653_11_gram356_run0 :=
  box36653_11_gram356_run0_eq

private def box36653_11_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram356_run0 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram356_left : Option (Grid 11) := box36653_11_gram356_leftRows.map Grid.ofRows
private theorem box36653_11_gram356_left_eq : splitChild? row36653Orientation.signs box36653_11_gram356_run0 0 0 5 8 (-74612961007905) false = box36653_11_gram356_left := by decide +kernel

private def box36653_11_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram356_run0 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram356_right : Option (Grid 11) := box36653_11_gram356_rightRows.map Grid.ofRows
private theorem box36653_11_gram356_right_eq : splitChild? row36653Orientation.signs box36653_11_gram356_run0 0 0 5 8 (-74612961007905) true = box36653_11_gram356_right := by decide +kernel

private def box36653_11_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram356_left.bind (run row36653Orientation.signs 3 0xa052a2858250))).map Grid.toRows)
private def box36653_11_gram357_run0 : Option (Grid 11) := box36653_11_gram357_run0Rows.map Grid.ofRows
private theorem box36653_11_gram357_run0_eq : (box36653_11_gram356_left.bind (run row36653Orientation.signs 3 0xa052a2858250)) = box36653_11_gram357_run0 := by decide +kernel

private theorem box36653_11_gram357_run : box36653_11_gram356_left.bind (run row36653Orientation.signs 3 0xa052a2858250) = box36653_11_gram357_run0 :=
  box36653_11_gram357_run0_eq

private def box36653_11_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram357_run0 0 0 0 5 (161947168607978) false).map Grid.toRows)
private def box36653_11_gram357_left : Option (Grid 11) := box36653_11_gram357_leftRows.map Grid.ofRows
private theorem box36653_11_gram357_left_eq : splitChild? row36653Orientation.signs box36653_11_gram357_run0 0 0 0 5 (161947168607978) false = box36653_11_gram357_left := by decide +kernel

private def box36653_11_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram357_run0 0 0 0 5 (161947168607978) true).map Grid.toRows)
private def box36653_11_gram357_right : Option (Grid 11) := box36653_11_gram357_rightRows.map Grid.ofRows
private theorem box36653_11_gram357_right_eq : splitChild? row36653Orientation.signs box36653_11_gram357_run0 0 0 0 5 (161947168607978) true = box36653_11_gram357_right := by decide +kernel

private def box36653_11_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram357_left.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250))).map Grid.toRows)
private def box36653_11_gram358_run0 : Option (Grid 11) := box36653_11_gram358_run0Rows.map Grid.ofRows
private theorem box36653_11_gram358_run0_eq : (box36653_11_gram357_left.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250)) = box36653_11_gram358_run0 := by decide +kernel

private theorem box36653_11_gram358_run : box36653_11_gram357_left.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250) = box36653_11_gram358_run0 :=
  box36653_11_gram358_run0_eq

def box36653_11_gram358 : Tree 11 := .close 7 0x853053a8a365a685658253808250
private theorem box36653_11_gram358_checked : box36653_11_gram358.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram357_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram358_run (by decide +kernel)

private def box36653_11_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram357_right.bind (run row36653Orientation.signs 8 0x632132506120321053a8a385a36560a46184a083645353a8a3654380a6856582408153803180825081502150))).map Grid.toRows)
private def box36653_11_gram359_run0 : Option (Grid 11) := box36653_11_gram359_run0Rows.map Grid.ofRows
private theorem box36653_11_gram359_run0_eq : (box36653_11_gram357_right.bind (run row36653Orientation.signs 8 0x632132506120321053a8a385a36560a46184a083645353a8a3654380a6856582408153803180825081502150)) = box36653_11_gram359_run0 := by decide +kernel

private def box36653_11_gram359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram359_run0.bind (run row36653Orientation.signs 8 0x632132506120321053a8a385a36560a46184a083645353a8a3654380))).map Grid.toRows)
private def box36653_11_gram359_run8 : Option (Grid 11) := box36653_11_gram359_run8Rows.map Grid.ofRows
private theorem box36653_11_gram359_run8_eq : (box36653_11_gram359_run0.bind (run row36653Orientation.signs 8 0x632132506120321053a8a385a36560a46184a083645353a8a3654380)) = box36653_11_gram359_run8 := by decide +kernel

private def box36653_11_gram359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram359_run8.bind (run row36653Orientation.signs 6 0x632132506120321053a8a385))).map Grid.toRows)
private def box36653_11_gram359_run16 : Option (Grid 11) := box36653_11_gram359_run16Rows.map Grid.ofRows
private theorem box36653_11_gram359_run16_eq : (box36653_11_gram359_run8.bind (run row36653Orientation.signs 6 0x632132506120321053a8a385)) = box36653_11_gram359_run16 := by decide +kernel

private theorem box36653_11_gram359_run : box36653_11_gram357_right.bind (run row36653Orientation.signs 22 0x632132506120321053a8a385a36560a46184a083645353a8a3654380a6856582408153803180825081502150) = box36653_11_gram359_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x632132506120321053a8a385a36560a46184a083645353a8a3654380a6856582408153803180825081502150 box36653_11_gram359_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x632132506120321053a8a385a36560a46184a083645353a8a3654380 box36653_11_gram359_run8_eq (box36653_11_gram359_run16_eq))

def box36653_11_gram359 : Tree 11 := .close 22 0x632132506120321053a8a385a36560a46184a083645353a8a3654380a6856582408153803180825081502150
private theorem box36653_11_gram359_checked : box36653_11_gram359.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram357_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram359_run (by decide +kernel)

def box36653_11_gram357 : Tree 11 := .split 3 0xa052a2858250 0 5 (161947168607978) box36653_11_gram358 box36653_11_gram359
private theorem box36653_11_gram357_checked : box36653_11_gram357.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram356_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram357_run box36653_11_gram357_left_eq box36653_11_gram357_right_eq box36653_11_gram358_checked box36653_11_gram359_checked

private def box36653_11_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram356_right.bind (run row36653Orientation.signs 8 0x80644063645360526532324065a853a842866453a6434380a3406520421053a8a3846043a052405154804380a2854051548053808250))).map Grid.toRows)
private def box36653_11_gram360_run0 : Option (Grid 11) := box36653_11_gram360_run0Rows.map Grid.ofRows
private theorem box36653_11_gram360_run0_eq : (box36653_11_gram356_right.bind (run row36653Orientation.signs 8 0x80644063645360526532324065a853a842866453a6434380a3406520421053a8a3846043a052405154804380a2854051548053808250)) = box36653_11_gram360_run0 := by decide +kernel

private def box36653_11_gram360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram360_run0.bind (run row36653Orientation.signs 8 0x80644063645360526532324065a853a842866453a6434380a3406520421053a8a3846043a052))).map Grid.toRows)
private def box36653_11_gram360_run8 : Option (Grid 11) := box36653_11_gram360_run8Rows.map Grid.ofRows
private theorem box36653_11_gram360_run8_eq : (box36653_11_gram360_run0.bind (run row36653Orientation.signs 8 0x80644063645360526532324065a853a842866453a6434380a3406520421053a8a3846043a052)) = box36653_11_gram360_run8 := by decide +kernel

private def box36653_11_gram360_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram360_run8.bind (run row36653Orientation.signs 8 0x80644063645360526532324065a853a842866453a643))).map Grid.toRows)
private def box36653_11_gram360_run16 : Option (Grid 11) := box36653_11_gram360_run16Rows.map Grid.ofRows
private theorem box36653_11_gram360_run16_eq : (box36653_11_gram360_run8.bind (run row36653Orientation.signs 8 0x80644063645360526532324065a853a842866453a643)) = box36653_11_gram360_run16 := by decide +kernel

private def box36653_11_gram360_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram360_run16.bind (run row36653Orientation.signs 3 0x806440636453))).map Grid.toRows)
private def box36653_11_gram360_run24 : Option (Grid 11) := box36653_11_gram360_run24Rows.map Grid.ofRows
private theorem box36653_11_gram360_run24_eq : (box36653_11_gram360_run16.bind (run row36653Orientation.signs 3 0x806440636453)) = box36653_11_gram360_run24 := by decide +kernel

private theorem box36653_11_gram360_run : box36653_11_gram356_right.bind (run row36653Orientation.signs 27 0x80644063645360526532324065a853a842866453a6434380a3406520421053a8a3846043a052405154804380a2854051548053808250) = box36653_11_gram360_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x80644063645360526532324065a853a842866453a6434380a3406520421053a8a3846043a052405154804380a2854051548053808250 box36653_11_gram360_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x80644063645360526532324065a853a842866453a6434380a3406520421053a8a3846043a052 box36653_11_gram360_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x80644063645360526532324065a853a842866453a643 box36653_11_gram360_run16_eq (box36653_11_gram360_run24_eq)))

def box36653_11_gram360 : Tree 11 := .close 27 0x80644063645360526532324065a853a842866453a6434380a3406520421053a8a3846043a052405154804380a2854051548053808250
private theorem box36653_11_gram360_checked : box36653_11_gram360.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram356_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram360_run (by decide +kernel)

def box36653_11_gram356 : Tree 11 := .split 4 0x4051531031808150 5 8 (-74612961007905) box36653_11_gram357 box36653_11_gram360
private theorem box36653_11_gram356_checked : box36653_11_gram356.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram355_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram356_run box36653_11_gram356_left_eq box36653_11_gram356_right_eq box36653_11_gram357_checked box36653_11_gram360_checked

private def box36653_11_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram355_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_11_gram361_run0 : Option (Grid 11) := box36653_11_gram361_run0Rows.map Grid.ofRows
private theorem box36653_11_gram361_run0_eq : (box36653_11_gram355_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_11_gram361_run0 := by decide +kernel

private theorem box36653_11_gram361_run : box36653_11_gram355_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_11_gram361_run0 :=
  box36653_11_gram361_run0_eq

private def box36653_11_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram361_run0 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram361_left : Option (Grid 11) := box36653_11_gram361_leftRows.map Grid.ofRows
private theorem box36653_11_gram361_left_eq : splitChild? row36653Orientation.signs box36653_11_gram361_run0 0 0 5 8 (-74612961007905) false = box36653_11_gram361_left := by decide +kernel

private def box36653_11_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram361_run0 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram361_right : Option (Grid 11) := box36653_11_gram361_rightRows.map Grid.ofRows
private theorem box36653_11_gram361_right_eq : splitChild? row36653Orientation.signs box36653_11_gram361_run0 0 0 5 8 (-74612961007905) true = box36653_11_gram361_right := by decide +kernel

private theorem box36653_11_gram362_run : box36653_11_gram361_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram361_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram361_left

private def box36653_11_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram361_left 0 0 0 8 (87089276379343) false).map Grid.toRows)
private def box36653_11_gram362_left : Option (Grid 11) := box36653_11_gram362_leftRows.map Grid.ofRows
private theorem box36653_11_gram362_left_eq : splitChild? row36653Orientation.signs box36653_11_gram361_left 0 0 0 8 (87089276379343) false = box36653_11_gram362_left := by decide +kernel

private def box36653_11_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram361_left 0 0 0 8 (87089276379343) true).map Grid.toRows)
private def box36653_11_gram362_right : Option (Grid 11) := box36653_11_gram362_rightRows.map Grid.ofRows
private theorem box36653_11_gram362_right_eq : splitChild? row36653Orientation.signs box36653_11_gram361_left 0 0 0 8 (87089276379343) true = box36653_11_gram362_right := by decide +kernel

private def box36653_11_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram362_left.bind (run row36653Orientation.signs 4 0x53a8a38443804051))).map Grid.toRows)
private def box36653_11_gram363_run0 : Option (Grid 11) := box36653_11_gram363_run0Rows.map Grid.ofRows
private theorem box36653_11_gram363_run0_eq : (box36653_11_gram362_left.bind (run row36653Orientation.signs 4 0x53a8a38443804051)) = box36653_11_gram363_run0 := by decide +kernel

private theorem box36653_11_gram363_run : box36653_11_gram362_left.bind (run row36653Orientation.signs 4 0x53a8a38443804051) = box36653_11_gram363_run0 :=
  box36653_11_gram363_run0_eq

private def box36653_11_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram363_run0 0 0 0 5 (161947168607978) false).map Grid.toRows)
private def box36653_11_gram363_left : Option (Grid 11) := box36653_11_gram363_leftRows.map Grid.ofRows
private theorem box36653_11_gram363_left_eq : splitChild? row36653Orientation.signs box36653_11_gram363_run0 0 0 0 5 (161947168607978) false = box36653_11_gram363_left := by decide +kernel

private def box36653_11_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram363_run0 0 0 0 5 (161947168607978) true).map Grid.toRows)
private def box36653_11_gram363_right : Option (Grid 11) := box36653_11_gram363_rightRows.map Grid.ofRows
private theorem box36653_11_gram363_right_eq : splitChild? row36653Orientation.signs box36653_11_gram363_run0 0 0 0 5 (161947168607978) true = box36653_11_gram363_right := by decide +kernel

private def box36653_11_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram363_left.bind (run row36653Orientation.signs 8 0x31626132324143806120321043a64286a685618464536582408153803180825081502150))).map Grid.toRows)
private def box36653_11_gram364_run0 : Option (Grid 11) := box36653_11_gram364_run0Rows.map Grid.ofRows
private theorem box36653_11_gram364_run0_eq : (box36653_11_gram363_left.bind (run row36653Orientation.signs 8 0x31626132324143806120321043a64286a685618464536582408153803180825081502150)) = box36653_11_gram364_run0 := by decide +kernel

private def box36653_11_gram364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram364_run0.bind (run row36653Orientation.signs 8 0x31626132324143806120321043a64286a6856184))).map Grid.toRows)
private def box36653_11_gram364_run8 : Option (Grid 11) := box36653_11_gram364_run8Rows.map Grid.ofRows
private theorem box36653_11_gram364_run8_eq : (box36653_11_gram364_run0.bind (run row36653Orientation.signs 8 0x31626132324143806120321043a64286a6856184)) = box36653_11_gram364_run8 := by decide +kernel

private def box36653_11_gram364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram364_run8.bind (run row36653Orientation.signs 2 0x31626132))).map Grid.toRows)
private def box36653_11_gram364_run16 : Option (Grid 11) := box36653_11_gram364_run16Rows.map Grid.ofRows
private theorem box36653_11_gram364_run16_eq : (box36653_11_gram364_run8.bind (run row36653Orientation.signs 2 0x31626132)) = box36653_11_gram364_run16 := by decide +kernel

private theorem box36653_11_gram364_run : box36653_11_gram363_left.bind (run row36653Orientation.signs 18 0x31626132324143806120321043a64286a685618464536582408153803180825081502150) = box36653_11_gram364_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x31626132324143806120321043a64286a685618464536582408153803180825081502150 box36653_11_gram364_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x31626132324143806120321043a64286a6856184 box36653_11_gram364_run8_eq (box36653_11_gram364_run16_eq))

def box36653_11_gram364 : Tree 11 := .close 18 0x31626132324143806120321043a64286a685618464536582408153803180825081502150
private theorem box36653_11_gram364_checked : box36653_11_gram364.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram363_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram364_run (by decide +kernel)

private def box36653_11_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram363_right.bind (run row36653Orientation.signs 8 0x31626132324143806120321043a64286a685618464536582408153803180825081502150))).map Grid.toRows)
private def box36653_11_gram365_run0 : Option (Grid 11) := box36653_11_gram365_run0Rows.map Grid.ofRows
private theorem box36653_11_gram365_run0_eq : (box36653_11_gram363_right.bind (run row36653Orientation.signs 8 0x31626132324143806120321043a64286a685618464536582408153803180825081502150)) = box36653_11_gram365_run0 := by decide +kernel

private def box36653_11_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram365_run0.bind (run row36653Orientation.signs 8 0x31626132324143806120321043a64286a6856184))).map Grid.toRows)
private def box36653_11_gram365_run8 : Option (Grid 11) := box36653_11_gram365_run8Rows.map Grid.ofRows
private theorem box36653_11_gram365_run8_eq : (box36653_11_gram365_run0.bind (run row36653Orientation.signs 8 0x31626132324143806120321043a64286a6856184)) = box36653_11_gram365_run8 := by decide +kernel

private def box36653_11_gram365_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram365_run8.bind (run row36653Orientation.signs 2 0x31626132))).map Grid.toRows)
private def box36653_11_gram365_run16 : Option (Grid 11) := box36653_11_gram365_run16Rows.map Grid.ofRows
private theorem box36653_11_gram365_run16_eq : (box36653_11_gram365_run8.bind (run row36653Orientation.signs 2 0x31626132)) = box36653_11_gram365_run16 := by decide +kernel

private theorem box36653_11_gram365_run : box36653_11_gram363_right.bind (run row36653Orientation.signs 18 0x31626132324143806120321043a64286a685618464536582408153803180825081502150) = box36653_11_gram365_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x31626132324143806120321043a64286a685618464536582408153803180825081502150 box36653_11_gram365_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x31626132324143806120321043a64286a6856184 box36653_11_gram365_run8_eq (box36653_11_gram365_run16_eq))

def box36653_11_gram365 : Tree 11 := .close 18 0x31626132324143806120321043a64286a685618464536582408153803180825081502150
private theorem box36653_11_gram365_checked : box36653_11_gram365.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram363_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram365_run (by decide +kernel)

def box36653_11_gram363 : Tree 11 := .split 4 0x53a8a38443804051 0 5 (161947168607978) box36653_11_gram364 box36653_11_gram365
private theorem box36653_11_gram363_checked : box36653_11_gram363.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram362_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram363_run box36653_11_gram363_left_eq box36653_11_gram363_right_eq box36653_11_gram364_checked box36653_11_gram365_checked

private def box36653_11_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram362_right.bind (run row36653Orientation.signs 6 0xa08353a8a384438042104051))).map Grid.toRows)
private def box36653_11_gram366_run0 : Option (Grid 11) := box36653_11_gram366_run0Rows.map Grid.ofRows
private theorem box36653_11_gram366_run0_eq : (box36653_11_gram362_right.bind (run row36653Orientation.signs 6 0xa08353a8a384438042104051)) = box36653_11_gram366_run0 := by decide +kernel

private theorem box36653_11_gram366_run : box36653_11_gram362_right.bind (run row36653Orientation.signs 6 0xa08353a8a384438042104051) = box36653_11_gram366_run0 :=
  box36653_11_gram366_run0_eq

private def box36653_11_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram366_run0 0 0 0 5 (161947168607978) false).map Grid.toRows)
private def box36653_11_gram366_left : Option (Grid 11) := box36653_11_gram366_leftRows.map Grid.ofRows
private theorem box36653_11_gram366_left_eq : splitChild? row36653Orientation.signs box36653_11_gram366_run0 0 0 0 5 (161947168607978) false = box36653_11_gram366_left := by decide +kernel

private def box36653_11_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram366_run0 0 0 0 5 (161947168607978) true).map Grid.toRows)
private def box36653_11_gram366_right : Option (Grid 11) := box36653_11_gram366_rightRows.map Grid.ofRows
private theorem box36653_11_gram366_right_eq : splitChild? row36653Orientation.signs box36653_11_gram366_run0 0 0 0 5 (161947168607978) true = box36653_11_gram366_right := by decide +kernel

private def box36653_11_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram366_left.bind (run row36653Orientation.signs 8 0x403232414231432143803210428664536582408153803180825081502150))).map Grid.toRows)
private def box36653_11_gram367_run0 : Option (Grid 11) := box36653_11_gram367_run0Rows.map Grid.ofRows
private theorem box36653_11_gram367_run0_eq : (box36653_11_gram366_left.bind (run row36653Orientation.signs 8 0x403232414231432143803210428664536582408153803180825081502150)) = box36653_11_gram367_run0 := by decide +kernel

private def box36653_11_gram367_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram367_run0.bind (run row36653Orientation.signs 7 0x4032324142314321438032104286))).map Grid.toRows)
private def box36653_11_gram367_run8 : Option (Grid 11) := box36653_11_gram367_run8Rows.map Grid.ofRows
private theorem box36653_11_gram367_run8_eq : (box36653_11_gram367_run0.bind (run row36653Orientation.signs 7 0x4032324142314321438032104286)) = box36653_11_gram367_run8 := by decide +kernel

private theorem box36653_11_gram367_run : box36653_11_gram366_left.bind (run row36653Orientation.signs 15 0x403232414231432143803210428664536582408153803180825081502150) = box36653_11_gram367_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x403232414231432143803210428664536582408153803180825081502150 box36653_11_gram367_run0_eq (box36653_11_gram367_run8_eq)

def box36653_11_gram367 : Tree 11 := .close 15 0x403232414231432143803210428664536582408153803180825081502150
private theorem box36653_11_gram367_checked : box36653_11_gram367.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram366_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram367_run (by decide +kernel)

private def box36653_11_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram366_right.bind (run row36653Orientation.signs 8 0x816464536153814365828162314261328241324154314231432143806120321060a84286a6856184645365824081423153803180825081502150))).map Grid.toRows)
private def box36653_11_gram368_run0 : Option (Grid 11) := box36653_11_gram368_run0Rows.map Grid.ofRows
private theorem box36653_11_gram368_run0_eq : (box36653_11_gram366_right.bind (run row36653Orientation.signs 8 0x816464536153814365828162314261328241324154314231432143806120321060a84286a6856184645365824081423153803180825081502150)) = box36653_11_gram368_run0 := by decide +kernel

private def box36653_11_gram368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram368_run0.bind (run row36653Orientation.signs 8 0x816464536153814365828162314261328241324154314231432143806120321060a84286a68561846453))).map Grid.toRows)
private def box36653_11_gram368_run8 : Option (Grid 11) := box36653_11_gram368_run8Rows.map Grid.ofRows
private theorem box36653_11_gram368_run8_eq : (box36653_11_gram368_run0.bind (run row36653Orientation.signs 8 0x816464536153814365828162314261328241324154314231432143806120321060a84286a68561846453)) = box36653_11_gram368_run8 := by decide +kernel

private def box36653_11_gram368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram368_run8.bind (run row36653Orientation.signs 8 0x8164645361538143658281623142613282413241543142314321))).map Grid.toRows)
private def box36653_11_gram368_run16 : Option (Grid 11) := box36653_11_gram368_run16Rows.map Grid.ofRows
private theorem box36653_11_gram368_run16_eq : (box36653_11_gram368_run8.bind (run row36653Orientation.signs 8 0x8164645361538143658281623142613282413241543142314321)) = box36653_11_gram368_run16 := by decide +kernel

private def box36653_11_gram368_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram368_run16.bind (run row36653Orientation.signs 5 0x81646453615381436582))).map Grid.toRows)
private def box36653_11_gram368_run24 : Option (Grid 11) := box36653_11_gram368_run24Rows.map Grid.ofRows
private theorem box36653_11_gram368_run24_eq : (box36653_11_gram368_run16.bind (run row36653Orientation.signs 5 0x81646453615381436582)) = box36653_11_gram368_run24 := by decide +kernel

private theorem box36653_11_gram368_run : box36653_11_gram366_right.bind (run row36653Orientation.signs 29 0x816464536153814365828162314261328241324154314231432143806120321060a84286a6856184645365824081423153803180825081502150) = box36653_11_gram368_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x816464536153814365828162314261328241324154314231432143806120321060a84286a6856184645365824081423153803180825081502150 box36653_11_gram368_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x816464536153814365828162314261328241324154314231432143806120321060a84286a68561846453 box36653_11_gram368_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x8164645361538143658281623142613282413241543142314321 box36653_11_gram368_run16_eq (box36653_11_gram368_run24_eq)))

def box36653_11_gram368 : Tree 11 := .close 29 0x816464536153814365828162314261328241324154314231432143806120321060a84286a6856184645365824081423153803180825081502150
private theorem box36653_11_gram368_checked : box36653_11_gram368.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram366_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram368_run (by decide +kernel)

def box36653_11_gram366 : Tree 11 := .split 6 0xa08353a8a384438042104051 0 5 (161947168607978) box36653_11_gram367 box36653_11_gram368
private theorem box36653_11_gram366_checked : box36653_11_gram366.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram362_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram366_run box36653_11_gram366_left_eq box36653_11_gram366_right_eq box36653_11_gram367_checked box36653_11_gram368_checked

def box36653_11_gram362 : Tree 11 := .split 0 0x0 0 8 (87089276379343) box36653_11_gram363 box36653_11_gram366
private theorem box36653_11_gram362_checked : box36653_11_gram362.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram361_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram362_run box36653_11_gram362_left_eq box36653_11_gram362_right_eq box36653_11_gram363_checked box36653_11_gram366_checked

private def box36653_11_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram361_right.bind (run row36653Orientation.signs 4 0x4051a052a2858250))).map Grid.toRows)
private def box36653_11_gram369_run0 : Option (Grid 11) := box36653_11_gram369_run0Rows.map Grid.ofRows
private theorem box36653_11_gram369_run0_eq : (box36653_11_gram361_right.bind (run row36653Orientation.signs 4 0x4051a052a2858250)) = box36653_11_gram369_run0 := by decide +kernel

private theorem box36653_11_gram369_run : box36653_11_gram361_right.bind (run row36653Orientation.signs 4 0x4051a052a2858250) = box36653_11_gram369_run0 :=
  box36653_11_gram369_run0_eq

private def box36653_11_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram369_run0 0 0 0 8 (87089276379343) false).map Grid.toRows)
private def box36653_11_gram369_left : Option (Grid 11) := box36653_11_gram369_leftRows.map Grid.ofRows
private theorem box36653_11_gram369_left_eq : splitChild? row36653Orientation.signs box36653_11_gram369_run0 0 0 0 8 (87089276379343) false = box36653_11_gram369_left := by decide +kernel

private def box36653_11_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram369_run0 0 0 0 8 (87089276379343) true).map Grid.toRows)
private def box36653_11_gram369_right : Option (Grid 11) := box36653_11_gram369_rightRows.map Grid.ofRows
private theorem box36653_11_gram369_right_eq : splitChild? row36653Orientation.signs box36653_11_gram369_run0 0 0 0 8 (87089276379343) true = box36653_11_gram369_right := by decide +kernel

private def box36653_11_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram369_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085405154804380))).map Grid.toRows)
private def box36653_11_gram370_run0 : Option (Grid 11) := box36653_11_gram370_run0Rows.map Grid.ofRows
private theorem box36653_11_gram370_run0_eq : (box36653_11_gram369_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085405154804380)) = box36653_11_gram370_run0 := by decide +kernel

private theorem box36653_11_gram370_run : box36653_11_gram369_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085405154804380) = box36653_11_gram370_run0 :=
  box36653_11_gram370_run0_eq

def box36653_11_gram370 : Tree 11 := .close 7 0x80a5a083a340a085405154804380
private theorem box36653_11_gram370_checked : box36653_11_gram370.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram369_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram370_run (by decide +kernel)

private def box36653_11_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram369_right.bind (run row36653Orientation.signs 4 0x53a8a38443804210))).map Grid.toRows)
private def box36653_11_gram371_run0 : Option (Grid 11) := box36653_11_gram371_run0Rows.map Grid.ofRows
private theorem box36653_11_gram371_run0_eq : (box36653_11_gram369_right.bind (run row36653Orientation.signs 4 0x53a8a38443804210)) = box36653_11_gram371_run0 := by decide +kernel

private theorem box36653_11_gram371_run : box36653_11_gram369_right.bind (run row36653Orientation.signs 4 0x53a8a38443804210) = box36653_11_gram371_run0 :=
  box36653_11_gram371_run0_eq

private def box36653_11_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram371_run0 0 0 0 5 (161947168607978) false).map Grid.toRows)
private def box36653_11_gram371_left : Option (Grid 11) := box36653_11_gram371_leftRows.map Grid.ofRows
private theorem box36653_11_gram371_left_eq : splitChild? row36653Orientation.signs box36653_11_gram371_run0 0 0 0 5 (161947168607978) false = box36653_11_gram371_left := by decide +kernel

private def box36653_11_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram371_run0 0 0 0 5 (161947168607978) true).map Grid.toRows)
private def box36653_11_gram371_right : Option (Grid 11) := box36653_11_gram371_rightRows.map Grid.ofRows
private theorem box36653_11_gram371_right_eq : splitChild? row36653Orientation.signs box36653_11_gram371_run0 0 0 0 5 (161947168607978) true = box36653_11_gram371_right := by decide +kernel

private def box36653_11_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram371_left.bind (run row36653Orientation.signs 8 0x4321438032104286645365824051548053803180825081502150))).map Grid.toRows)
private def box36653_11_gram372_run0 : Option (Grid 11) := box36653_11_gram372_run0Rows.map Grid.ofRows
private theorem box36653_11_gram372_run0_eq : (box36653_11_gram371_left.bind (run row36653Orientation.signs 8 0x4321438032104286645365824051548053803180825081502150)) = box36653_11_gram372_run0 := by decide +kernel

private def box36653_11_gram372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram372_run0.bind (run row36653Orientation.signs 5 0x43214380321042866453))).map Grid.toRows)
private def box36653_11_gram372_run8 : Option (Grid 11) := box36653_11_gram372_run8Rows.map Grid.ofRows
private theorem box36653_11_gram372_run8_eq : (box36653_11_gram372_run0.bind (run row36653Orientation.signs 5 0x43214380321042866453)) = box36653_11_gram372_run8 := by decide +kernel

private theorem box36653_11_gram372_run : box36653_11_gram371_left.bind (run row36653Orientation.signs 13 0x4321438032104286645365824051548053803180825081502150) = box36653_11_gram372_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x4321438032104286645365824051548053803180825081502150 box36653_11_gram372_run0_eq (box36653_11_gram372_run8_eq)

def box36653_11_gram372 : Tree 11 := .close 13 0x4321438032104286645365824051548053803180825081502150
private theorem box36653_11_gram372_checked : box36653_11_gram372.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram371_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram372_run (by decide +kernel)

private def box36653_11_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram371_right.bind (run row36653Orientation.signs 8 0x3241432143803210428664536582408153803180825081502150))).map Grid.toRows)
private def box36653_11_gram373_run0 : Option (Grid 11) := box36653_11_gram373_run0Rows.map Grid.ofRows
private theorem box36653_11_gram373_run0_eq : (box36653_11_gram371_right.bind (run row36653Orientation.signs 8 0x3241432143803210428664536582408153803180825081502150)) = box36653_11_gram373_run0 := by decide +kernel

private def box36653_11_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram373_run0.bind (run row36653Orientation.signs 5 0x32414321438032104286))).map Grid.toRows)
private def box36653_11_gram373_run8 : Option (Grid 11) := box36653_11_gram373_run8Rows.map Grid.ofRows
private theorem box36653_11_gram373_run8_eq : (box36653_11_gram373_run0.bind (run row36653Orientation.signs 5 0x32414321438032104286)) = box36653_11_gram373_run8 := by decide +kernel

private theorem box36653_11_gram373_run : box36653_11_gram371_right.bind (run row36653Orientation.signs 13 0x3241432143803210428664536582408153803180825081502150) = box36653_11_gram373_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x3241432143803210428664536582408153803180825081502150 box36653_11_gram373_run0_eq (box36653_11_gram373_run8_eq)

def box36653_11_gram373 : Tree 11 := .close 13 0x3241432143803210428664536582408153803180825081502150
private theorem box36653_11_gram373_checked : box36653_11_gram373.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram371_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram373_run (by decide +kernel)

def box36653_11_gram371 : Tree 11 := .split 4 0x53a8a38443804210 0 5 (161947168607978) box36653_11_gram372 box36653_11_gram373
private theorem box36653_11_gram371_checked : box36653_11_gram371.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram369_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram371_run box36653_11_gram371_left_eq box36653_11_gram371_right_eq box36653_11_gram372_checked box36653_11_gram373_checked

def box36653_11_gram369 : Tree 11 := .split 4 0x4051a052a2858250 0 8 (87089276379343) box36653_11_gram370 box36653_11_gram371
private theorem box36653_11_gram369_checked : box36653_11_gram369.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram361_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram369_run box36653_11_gram369_left_eq box36653_11_gram369_right_eq box36653_11_gram370_checked box36653_11_gram371_checked

def box36653_11_gram361 : Tree 11 := .split 3 0x531031808150 5 8 (-74612961007905) box36653_11_gram362 box36653_11_gram369
private theorem box36653_11_gram361_checked : box36653_11_gram361.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram355_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram361_run box36653_11_gram361_left_eq box36653_11_gram361_right_eq box36653_11_gram362_checked box36653_11_gram369_checked

def box36653_11_gram355 : Tree 11 := .split 1 0x2150 0 8 (74612961007904) box36653_11_gram356 box36653_11_gram361
private theorem box36653_11_gram355_checked : box36653_11_gram355.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram354_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram355_run box36653_11_gram355_left_eq box36653_11_gram355_right_eq box36653_11_gram356_checked box36653_11_gram361_checked

private theorem box36653_11_gram374_run : box36653_11_gram354_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram354_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram354_right

private def box36653_11_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram354_right 0 0 0 8 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram374_left : Option (Grid 11) := box36653_11_gram374_leftRows.map Grid.ofRows
private theorem box36653_11_gram374_left_eq : splitChild? row36653Orientation.signs box36653_11_gram354_right 0 0 0 8 (74612961007904) false = box36653_11_gram374_left := by decide +kernel

private def box36653_11_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram354_right 0 0 0 8 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram374_right : Option (Grid 11) := box36653_11_gram374_rightRows.map Grid.ofRows
private theorem box36653_11_gram374_right_eq : splitChild? row36653Orientation.signs box36653_11_gram354_right 0 0 0 8 (74612961007904) true = box36653_11_gram374_right := by decide +kernel

private theorem box36653_11_gram375_run : box36653_11_gram374_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram374_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram374_left

private def box36653_11_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram374_left 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram375_left : Option (Grid 11) := box36653_11_gram375_leftRows.map Grid.ofRows
private theorem box36653_11_gram375_left_eq : splitChild? row36653Orientation.signs box36653_11_gram374_left 0 0 5 8 (-74612961007905) false = box36653_11_gram375_left := by decide +kernel

private def box36653_11_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram374_left 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram375_right : Option (Grid 11) := box36653_11_gram375_rightRows.map Grid.ofRows
private theorem box36653_11_gram375_right_eq : splitChild? row36653Orientation.signs box36653_11_gram374_left 0 0 5 8 (-74612961007905) true = box36653_11_gram375_right := by decide +kernel

private theorem box36653_11_gram376_run : box36653_11_gram375_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram375_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram375_left

private def box36653_11_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram375_left 0 0 0 5 (186899799350856) false).map Grid.toRows)
private def box36653_11_gram376_left : Option (Grid 11) := box36653_11_gram376_leftRows.map Grid.ofRows
private theorem box36653_11_gram376_left_eq : splitChild? row36653Orientation.signs box36653_11_gram375_left 0 0 0 5 (186899799350856) false = box36653_11_gram376_left := by decide +kernel

private def box36653_11_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram375_left 0 0 0 5 (186899799350856) true).map Grid.toRows)
private def box36653_11_gram376_right : Option (Grid 11) := box36653_11_gram376_rightRows.map Grid.ofRows
private theorem box36653_11_gram376_right_eq : splitChild? row36653Orientation.signs box36653_11_gram375_left 0 0 0 5 (186899799350856) true = box36653_11_gram376_right := by decide +kernel

private def box36653_11_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram376_left.bind (run row36653Orientation.signs 6 0x612053104081318081502150))).map Grid.toRows)
private def box36653_11_gram377_run0 : Option (Grid 11) := box36653_11_gram377_run0Rows.map Grid.ofRows
private theorem box36653_11_gram377_run0_eq : (box36653_11_gram376_left.bind (run row36653Orientation.signs 6 0x612053104081318081502150)) = box36653_11_gram377_run0 := by decide +kernel

private theorem box36653_11_gram377_run : box36653_11_gram376_left.bind (run row36653Orientation.signs 6 0x612053104081318081502150) = box36653_11_gram377_run0 :=
  box36653_11_gram377_run0_eq

private def box36653_11_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram377_run0 0 0 0 8 (62136645636465) false).map Grid.toRows)
private def box36653_11_gram377_left : Option (Grid 11) := box36653_11_gram377_leftRows.map Grid.ofRows
private theorem box36653_11_gram377_left_eq : splitChild? row36653Orientation.signs box36653_11_gram377_run0 0 0 0 8 (62136645636465) false = box36653_11_gram377_left := by decide +kernel

private def box36653_11_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram377_run0 0 0 0 8 (62136645636465) true).map Grid.toRows)
private def box36653_11_gram377_right : Option (Grid 11) := box36653_11_gram377_rightRows.map Grid.ofRows
private theorem box36653_11_gram377_right_eq : splitChild? row36653Orientation.signs box36653_11_gram377_run0 0 0 0 8 (62136645636465) true = box36653_11_gram377_right := by decide +kernel

private def box36653_11_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram377_left.bind (run row36653Orientation.signs 8 0x316261323261612032106184608464536582408153804380318082508150))).map Grid.toRows)
private def box36653_11_gram378_run0 : Option (Grid 11) := box36653_11_gram378_run0Rows.map Grid.ofRows
private theorem box36653_11_gram378_run0_eq : (box36653_11_gram377_left.bind (run row36653Orientation.signs 8 0x316261323261612032106184608464536582408153804380318082508150)) = box36653_11_gram378_run0 := by decide +kernel

private def box36653_11_gram378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram378_run0.bind (run row36653Orientation.signs 7 0x3162613232616120321061846084))).map Grid.toRows)
private def box36653_11_gram378_run8 : Option (Grid 11) := box36653_11_gram378_run8Rows.map Grid.ofRows
private theorem box36653_11_gram378_run8_eq : (box36653_11_gram378_run0.bind (run row36653Orientation.signs 7 0x3162613232616120321061846084)) = box36653_11_gram378_run8 := by decide +kernel

private theorem box36653_11_gram378_run : box36653_11_gram377_left.bind (run row36653Orientation.signs 15 0x316261323261612032106184608464536582408153804380318082508150) = box36653_11_gram378_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x316261323261612032106184608464536582408153804380318082508150 box36653_11_gram378_run0_eq (box36653_11_gram378_run8_eq)

def box36653_11_gram378 : Tree 11 := .close 15 0x316261323261612032106184608464536582408153804380318082508150
private theorem box36653_11_gram378_checked : box36653_11_gram378.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram377_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram378_run (by decide +kernel)

private def box36653_11_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram377_right.bind (run row36653Orientation.signs 8 0x32102163316261523261321061846453658253804380318082508150))).map Grid.toRows)
private def box36653_11_gram379_run0 : Option (Grid 11) := box36653_11_gram379_run0Rows.map Grid.ofRows
private theorem box36653_11_gram379_run0_eq : (box36653_11_gram377_right.bind (run row36653Orientation.signs 8 0x32102163316261523261321061846453658253804380318082508150)) = box36653_11_gram379_run0 := by decide +kernel

private def box36653_11_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram379_run0.bind (run row36653Orientation.signs 6 0x321021633162615232613210))).map Grid.toRows)
private def box36653_11_gram379_run8 : Option (Grid 11) := box36653_11_gram379_run8Rows.map Grid.ofRows
private theorem box36653_11_gram379_run8_eq : (box36653_11_gram379_run0.bind (run row36653Orientation.signs 6 0x321021633162615232613210)) = box36653_11_gram379_run8 := by decide +kernel

private theorem box36653_11_gram379_run : box36653_11_gram377_right.bind (run row36653Orientation.signs 14 0x32102163316261523261321061846453658253804380318082508150) = box36653_11_gram379_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x32102163316261523261321061846453658253804380318082508150 box36653_11_gram379_run0_eq (box36653_11_gram379_run8_eq)

def box36653_11_gram379 : Tree 11 := .close 14 0x32102163316261523261321061846453658253804380318082508150
private theorem box36653_11_gram379_checked : box36653_11_gram379.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram377_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram379_run (by decide +kernel)

def box36653_11_gram377 : Tree 11 := .split 6 0x612053104081318081502150 0 8 (62136645636465) box36653_11_gram378 box36653_11_gram379
private theorem box36653_11_gram377_checked : box36653_11_gram377.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram376_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram377_run box36653_11_gram377_left_eq box36653_11_gram377_right_eq box36653_11_gram378_checked box36653_11_gram379_checked

private def box36653_11_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram376_right.bind (run row36653Orientation.signs 6 0x421040515310318081502150))).map Grid.toRows)
private def box36653_11_gram380_run0 : Option (Grid 11) := box36653_11_gram380_run0Rows.map Grid.ofRows
private theorem box36653_11_gram380_run0_eq : (box36653_11_gram376_right.bind (run row36653Orientation.signs 6 0x421040515310318081502150)) = box36653_11_gram380_run0 := by decide +kernel

private theorem box36653_11_gram380_run : box36653_11_gram376_right.bind (run row36653Orientation.signs 6 0x421040515310318081502150) = box36653_11_gram380_run0 :=
  box36653_11_gram380_run0_eq

private def box36653_11_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram380_run0 0 0 0 8 (62136645636465) false).map Grid.toRows)
private def box36653_11_gram380_left : Option (Grid 11) := box36653_11_gram380_leftRows.map Grid.ofRows
private theorem box36653_11_gram380_left_eq : splitChild? row36653Orientation.signs box36653_11_gram380_run0 0 0 0 8 (62136645636465) false = box36653_11_gram380_left := by decide +kernel

private def box36653_11_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram380_run0 0 0 0 8 (62136645636465) true).map Grid.toRows)
private def box36653_11_gram380_right : Option (Grid 11) := box36653_11_gram380_rightRows.map Grid.ofRows
private theorem box36653_11_gram380_right_eq : splitChild? row36653Orientation.signs box36653_11_gram380_run0 0 0 0 8 (62136645636465) true = box36653_11_gram380_right := by decide +kernel

private def box36653_11_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram380_left.bind (run row36653Orientation.signs 8 0x6321316061203210618460846453316260323261438061203210618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_11_gram381_run0 : Option (Grid 11) := box36653_11_gram381_run0Rows.map Grid.ofRows
private theorem box36653_11_gram381_run0_eq : (box36653_11_gram380_left.bind (run row36653Orientation.signs 8 0x6321316061203210618460846453316260323261438061203210618464536582408153804380318082508150)) = box36653_11_gram381_run0 := by decide +kernel

private def box36653_11_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram381_run0.bind (run row36653Orientation.signs 8 0x63213160612032106184608464533162603232614380612032106184))).map Grid.toRows)
private def box36653_11_gram381_run8 : Option (Grid 11) := box36653_11_gram381_run8Rows.map Grid.ofRows
private theorem box36653_11_gram381_run8_eq : (box36653_11_gram381_run0.bind (run row36653Orientation.signs 8 0x63213160612032106184608464533162603232614380612032106184)) = box36653_11_gram381_run8 := by decide +kernel

private def box36653_11_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram381_run8.bind (run row36653Orientation.signs 6 0x632131606120321061846084))).map Grid.toRows)
private def box36653_11_gram381_run16 : Option (Grid 11) := box36653_11_gram381_run16Rows.map Grid.ofRows
private theorem box36653_11_gram381_run16_eq : (box36653_11_gram381_run8.bind (run row36653Orientation.signs 6 0x632131606120321061846084)) = box36653_11_gram381_run16 := by decide +kernel

private theorem box36653_11_gram381_run : box36653_11_gram380_left.bind (run row36653Orientation.signs 22 0x6321316061203210618460846453316260323261438061203210618464536582408153804380318082508150) = box36653_11_gram381_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x6321316061203210618460846453316260323261438061203210618464536582408153804380318082508150 box36653_11_gram381_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x63213160612032106184608464533162603232614380612032106184 box36653_11_gram381_run8_eq (box36653_11_gram381_run16_eq))

def box36653_11_gram381 : Tree 11 := .close 22 0x6321316061203210618460846453316260323261438061203210618464536582408153804380318082508150
private theorem box36653_11_gram381_checked : box36653_11_gram381.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram380_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram381_run (by decide +kernel)

private def box36653_11_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram380_right.bind (run row36653Orientation.signs 8 0x814381623162314261323261824142314321612031204286618481626032326164314231326082306120312061846032326164316120618460323261643161206184603232616431326061206184603232616431612061846032326164316120618460323261643132606120603232616120618464534380658240815380318082508150))).map Grid.toRows)
private def box36653_11_gram382_run0 : Option (Grid 11) := box36653_11_gram382_run0Rows.map Grid.ofRows
private theorem box36653_11_gram382_run0_eq : (box36653_11_gram380_right.bind (run row36653Orientation.signs 8 0x814381623162314261323261824142314321612031204286618481626032326164314231326082306120312061846032326164316120618460323261643161206184603232616431326061206184603232616431612061846032326164316120618460323261643132606120603232616120618464534380658240815380318082508150)) = box36653_11_gram382_run0 := by decide +kernel

private def box36653_11_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram382_run0.bind (run row36653Orientation.signs 8 0x8143816231623142613232618241423143216120312042866184816260323261643142313260823061203120618460323261643161206184603232616431612061846032326164313260612061846032326164316120618460323261643161206184603232616431326061206032326161206184))).map Grid.toRows)
private def box36653_11_gram382_run8 : Option (Grid 11) := box36653_11_gram382_run8Rows.map Grid.ofRows
private theorem box36653_11_gram382_run8_eq : (box36653_11_gram382_run0.bind (run row36653Orientation.signs 8 0x8143816231623142613232618241423143216120312042866184816260323261643142313260823061203120618460323261643161206184603232616431612061846032326164313260612061846032326164316120618460323261643161206184603232616431326061206032326161206184)) = box36653_11_gram382_run8 := by decide +kernel

private def box36653_11_gram382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram382_run8.bind (run row36653Orientation.signs 8 0x81438162316231426132326182414231432161203120428661848162603232616431423132608230612031206184603232616431612061846032326164316120618460323261643132606120618460323261643161206184603232616431612061846032))).map Grid.toRows)
private def box36653_11_gram382_run16 : Option (Grid 11) := box36653_11_gram382_run16Rows.map Grid.ofRows
private theorem box36653_11_gram382_run16_eq : (box36653_11_gram382_run8.bind (run row36653Orientation.signs 8 0x81438162316231426132326182414231432161203120428661848162603232616431423132608230612031206184603232616431612061846032326164316120618460323261643132606120618460323261643161206184603232616431612061846032)) = box36653_11_gram382_run16 := by decide +kernel

private def box36653_11_gram382_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram382_run16.bind (run row36653Orientation.signs 8 0x814381623162314261323261824142314321612031204286618481626032326164314231326082306120312061846032326164316120618460323261643161206184603232616431326061206184603232616431))).map Grid.toRows)
private def box36653_11_gram382_run24 : Option (Grid 11) := box36653_11_gram382_run24Rows.map Grid.ofRows
private theorem box36653_11_gram382_run24_eq : (box36653_11_gram382_run16.bind (run row36653Orientation.signs 8 0x814381623162314261323261824142314321612031204286618481626032326164314231326082306120312061846032326164316120618460323261643161206184603232616431326061206184603232616431)) = box36653_11_gram382_run24 := by decide +kernel

private def box36653_11_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram382_run24.bind (run row36653Orientation.signs 8 0x8143816231623142613232618241423143216120312042866184816260323261643142313260823061203120618460323261643161206184603232616431612061846032))).map Grid.toRows)
private def box36653_11_gram382_run32 : Option (Grid 11) := box36653_11_gram382_run32Rows.map Grid.ofRows
private theorem box36653_11_gram382_run32_eq : (box36653_11_gram382_run24.bind (run row36653Orientation.signs 8 0x8143816231623142613232618241423143216120312042866184816260323261643142313260823061203120618460323261643161206184603232616431612061846032)) = box36653_11_gram382_run32 := by decide +kernel

private def box36653_11_gram382_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram382_run32.bind (run row36653Orientation.signs 8 0x81438162316231426132326182414231432161203120428661848162603232616431423132608230612031206184603232616431))).map Grid.toRows)
private def box36653_11_gram382_run40 : Option (Grid 11) := box36653_11_gram382_run40Rows.map Grid.ofRows
private theorem box36653_11_gram382_run40_eq : (box36653_11_gram382_run32.bind (run row36653Orientation.signs 8 0x81438162316231426132326182414231432161203120428661848162603232616431423132608230612031206184603232616431)) = box36653_11_gram382_run40 := by decide +kernel

private def box36653_11_gram382_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram382_run40.bind (run row36653Orientation.signs 8 0x814381623162314261323261824142314321612031204286618481626032326164314231))).map Grid.toRows)
private def box36653_11_gram382_run48 : Option (Grid 11) := box36653_11_gram382_run48Rows.map Grid.ofRows
private theorem box36653_11_gram382_run48_eq : (box36653_11_gram382_run40.bind (run row36653Orientation.signs 8 0x814381623162314261323261824142314321612031204286618481626032326164314231)) = box36653_11_gram382_run48 := by decide +kernel

private def box36653_11_gram382_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram382_run48.bind (run row36653Orientation.signs 8 0x8143816231623142613232618241423143216120))).map Grid.toRows)
private def box36653_11_gram382_run56 : Option (Grid 11) := box36653_11_gram382_run56Rows.map Grid.ofRows
private theorem box36653_11_gram382_run56_eq : (box36653_11_gram382_run48.bind (run row36653Orientation.signs 8 0x8143816231623142613232618241423143216120)) = box36653_11_gram382_run56 := by decide +kernel

private def box36653_11_gram382_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram382_run56.bind (run row36653Orientation.signs 2 0x81438162))).map Grid.toRows)
private def box36653_11_gram382_run64 : Option (Grid 11) := box36653_11_gram382_run64Rows.map Grid.ofRows
private theorem box36653_11_gram382_run64_eq : (box36653_11_gram382_run56.bind (run row36653Orientation.signs 2 0x81438162)) = box36653_11_gram382_run64 := by decide +kernel

private theorem box36653_11_gram382_run : box36653_11_gram380_right.bind (run row36653Orientation.signs 66 0x814381623162314261323261824142314321612031204286618481626032326164314231326082306120312061846032326164316120618460323261643161206184603232616431326061206184603232616431612061846032326164316120618460323261643132606120603232616120618464534380658240815380318082508150) = box36653_11_gram382_run64 :=
  run_from_eq row36653Orientation.signs 8 58 0x814381623162314261323261824142314321612031204286618481626032326164314231326082306120312061846032326164316120618460323261643161206184603232616431326061206184603232616431612061846032326164316120618460323261643132606120603232616120618464534380658240815380318082508150 box36653_11_gram382_run0_eq (run_from_eq row36653Orientation.signs 8 50 0x8143816231623142613232618241423143216120312042866184816260323261643142313260823061203120618460323261643161206184603232616431612061846032326164313260612061846032326164316120618460323261643161206184603232616431326061206032326161206184 box36653_11_gram382_run8_eq (run_from_eq row36653Orientation.signs 8 42 0x81438162316231426132326182414231432161203120428661848162603232616431423132608230612031206184603232616431612061846032326164316120618460323261643132606120618460323261643161206184603232616431612061846032 box36653_11_gram382_run16_eq (run_from_eq row36653Orientation.signs 8 34 0x814381623162314261323261824142314321612031204286618481626032326164314231326082306120312061846032326164316120618460323261643161206184603232616431326061206184603232616431 box36653_11_gram382_run24_eq (run_from_eq row36653Orientation.signs 8 26 0x8143816231623142613232618241423143216120312042866184816260323261643142313260823061203120618460323261643161206184603232616431612061846032 box36653_11_gram382_run32_eq (run_from_eq row36653Orientation.signs 8 18 0x81438162316231426132326182414231432161203120428661848162603232616431423132608230612031206184603232616431 box36653_11_gram382_run40_eq (run_from_eq row36653Orientation.signs 8 10 0x814381623162314261323261824142314321612031204286618481626032326164314231 box36653_11_gram382_run48_eq (run_from_eq row36653Orientation.signs 8 2 0x8143816231623142613232618241423143216120 box36653_11_gram382_run56_eq (box36653_11_gram382_run64_eq))))))))

def box36653_11_gram382 : Tree 11 := .close 66 0x814381623162314261323261824142314321612031204286618481626032326164314231326082306120312061846032326164316120618460323261643161206184603232616431326061206184603232616431612061846032326164316120618460323261643132606120603232616120618464534380658240815380318082508150
private theorem box36653_11_gram382_checked : box36653_11_gram382.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram380_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram382_run (by decide +kernel)

def box36653_11_gram380 : Tree 11 := .split 6 0x421040515310318081502150 0 8 (62136645636465) box36653_11_gram381 box36653_11_gram382
private theorem box36653_11_gram380_checked : box36653_11_gram380.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram376_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram380_run box36653_11_gram380_left_eq box36653_11_gram380_right_eq box36653_11_gram381_checked box36653_11_gram382_checked

def box36653_11_gram376 : Tree 11 := .split 0 0x0 0 5 (186899799350856) box36653_11_gram377 box36653_11_gram380
private theorem box36653_11_gram376_checked : box36653_11_gram376.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram375_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram376_run box36653_11_gram376_left_eq box36653_11_gram376_right_eq box36653_11_gram377_checked box36653_11_gram380_checked

private def box36653_11_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram375_right.bind (run row36653Orientation.signs 3 0x4051a2858250))).map Grid.toRows)
private def box36653_11_gram383_run0 : Option (Grid 11) := box36653_11_gram383_run0Rows.map Grid.ofRows
private theorem box36653_11_gram383_run0_eq : (box36653_11_gram375_right.bind (run row36653Orientation.signs 3 0x4051a2858250)) = box36653_11_gram383_run0 := by decide +kernel

private theorem box36653_11_gram383_run : box36653_11_gram375_right.bind (run row36653Orientation.signs 3 0x4051a2858250) = box36653_11_gram383_run0 :=
  box36653_11_gram383_run0_eq

private def box36653_11_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram383_run0 0 0 0 5 (186899799350856) false).map Grid.toRows)
private def box36653_11_gram383_left : Option (Grid 11) := box36653_11_gram383_leftRows.map Grid.ofRows
private theorem box36653_11_gram383_left_eq : splitChild? row36653Orientation.signs box36653_11_gram383_run0 0 0 0 5 (186899799350856) false = box36653_11_gram383_left := by decide +kernel

private def box36653_11_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram383_run0 0 0 0 5 (186899799350856) true).map Grid.toRows)
private def box36653_11_gram383_right : Option (Grid 11) := box36653_11_gram383_rightRows.map Grid.ofRows
private theorem box36653_11_gram383_right_eq : splitChild? row36653Orientation.signs box36653_11_gram383_run0 0 0 0 5 (186899799350856) true = box36653_11_gram383_right := by decide +kernel

private def box36653_11_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram383_left.bind (run row36653Orientation.signs 8 0x21a6a286a685a2858265a16561846453a6436543653243214380a180321053a8428631626132405164a05480a340612060a46184405164a05480438053103210a685a0856582a052405154803180825081502150))).map Grid.toRows)
private def box36653_11_gram384_run0 : Option (Grid 11) := box36653_11_gram384_run0Rows.map Grid.ofRows
private theorem box36653_11_gram384_run0_eq : (box36653_11_gram383_left.bind (run row36653Orientation.signs 8 0x21a6a286a685a2858265a16561846453a6436543653243214380a180321053a8428631626132405164a05480a340612060a46184405164a05480438053103210a685a0856582a052405154803180825081502150)) = box36653_11_gram384_run0 := by decide +kernel

private def box36653_11_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram384_run0.bind (run row36653Orientation.signs 8 0x21a6a286a685a2858265a16561846453a6436543653243214380a180321053a8428631626132405164a05480a340612060a46184405164a05480438053103210a685a085))).map Grid.toRows)
private def box36653_11_gram384_run8 : Option (Grid 11) := box36653_11_gram384_run8Rows.map Grid.ofRows
private theorem box36653_11_gram384_run8_eq : (box36653_11_gram384_run0.bind (run row36653Orientation.signs 8 0x21a6a286a685a2858265a16561846453a6436543653243214380a180321053a8428631626132405164a05480a340612060a46184405164a05480438053103210a685a085)) = box36653_11_gram384_run8 := by decide +kernel

private def box36653_11_gram384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram384_run8.bind (run row36653Orientation.signs 8 0x21a6a286a685a2858265a16561846453a6436543653243214380a180321053a8428631626132405164a05480a340612060a46184))).map Grid.toRows)
private def box36653_11_gram384_run16 : Option (Grid 11) := box36653_11_gram384_run16Rows.map Grid.ofRows
private theorem box36653_11_gram384_run16_eq : (box36653_11_gram384_run8.bind (run row36653Orientation.signs 8 0x21a6a286a685a2858265a16561846453a6436543653243214380a180321053a8428631626132405164a05480a340612060a46184)) = box36653_11_gram384_run16 := by decide +kernel

private def box36653_11_gram384_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram384_run16.bind (run row36653Orientation.signs 8 0x21a6a286a685a2858265a16561846453a6436543653243214380a180321053a842863162))).map Grid.toRows)
private def box36653_11_gram384_run24 : Option (Grid 11) := box36653_11_gram384_run24Rows.map Grid.ofRows
private theorem box36653_11_gram384_run24_eq : (box36653_11_gram384_run16.bind (run row36653Orientation.signs 8 0x21a6a286a685a2858265a16561846453a6436543653243214380a180321053a842863162)) = box36653_11_gram384_run24 := by decide +kernel

private def box36653_11_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram384_run24.bind (run row36653Orientation.signs 8 0x21a6a286a685a2858265a16561846453a6436543))).map Grid.toRows)
private def box36653_11_gram384_run32 : Option (Grid 11) := box36653_11_gram384_run32Rows.map Grid.ofRows
private theorem box36653_11_gram384_run32_eq : (box36653_11_gram384_run24.bind (run row36653Orientation.signs 8 0x21a6a286a685a2858265a16561846453a6436543)) = box36653_11_gram384_run32 := by decide +kernel

private def box36653_11_gram384_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram384_run32.bind (run row36653Orientation.signs 2 0x21a6a286))).map Grid.toRows)
private def box36653_11_gram384_run40 : Option (Grid 11) := box36653_11_gram384_run40Rows.map Grid.ofRows
private theorem box36653_11_gram384_run40_eq : (box36653_11_gram384_run32.bind (run row36653Orientation.signs 2 0x21a6a286)) = box36653_11_gram384_run40 := by decide +kernel

private theorem box36653_11_gram384_run : box36653_11_gram383_left.bind (run row36653Orientation.signs 42 0x21a6a286a685a2858265a16561846453a6436543653243214380a180321053a8428631626132405164a05480a340612060a46184405164a05480438053103210a685a0856582a052405154803180825081502150) = box36653_11_gram384_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x21a6a286a685a2858265a16561846453a6436543653243214380a180321053a8428631626132405164a05480a340612060a46184405164a05480438053103210a685a0856582a052405154803180825081502150 box36653_11_gram384_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x21a6a286a685a2858265a16561846453a6436543653243214380a180321053a8428631626132405164a05480a340612060a46184405164a05480438053103210a685a085 box36653_11_gram384_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x21a6a286a685a2858265a16561846453a6436543653243214380a180321053a8428631626132405164a05480a340612060a46184 box36653_11_gram384_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x21a6a286a685a2858265a16561846453a6436543653243214380a180321053a842863162 box36653_11_gram384_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x21a6a286a685a2858265a16561846453a6436543 box36653_11_gram384_run32_eq (box36653_11_gram384_run40_eq)))))

def box36653_11_gram384 : Tree 11 := .close 42 0x21a6a286a685a2858265a16561846453a6436543653243214380a180321053a8428631626132405164a05480a340612060a46184405164a05480438053103210a685a0856582a052405154803180825081502150
private theorem box36653_11_gram384_checked : box36653_11_gram384.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram383_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram384_run (by decide +kernel)

private def box36653_11_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram383_right.bind (run row36653Orientation.signs 8 0x60525310a185658240813180825081502150))).map Grid.toRows)
private def box36653_11_gram385_run0 : Option (Grid 11) := box36653_11_gram385_run0Rows.map Grid.ofRows
private theorem box36653_11_gram385_run0_eq : (box36653_11_gram383_right.bind (run row36653Orientation.signs 8 0x60525310a185658240813180825081502150)) = box36653_11_gram385_run0 := by decide +kernel

private def box36653_11_gram385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram385_run0.bind (run row36653Orientation.signs 1 0x6052))).map Grid.toRows)
private def box36653_11_gram385_run8 : Option (Grid 11) := box36653_11_gram385_run8Rows.map Grid.ofRows
private theorem box36653_11_gram385_run8_eq : (box36653_11_gram385_run0.bind (run row36653Orientation.signs 1 0x6052)) = box36653_11_gram385_run8 := by decide +kernel

private theorem box36653_11_gram385_run : box36653_11_gram383_right.bind (run row36653Orientation.signs 9 0x60525310a185658240813180825081502150) = box36653_11_gram385_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x60525310a185658240813180825081502150 box36653_11_gram385_run0_eq (box36653_11_gram385_run8_eq)

private def box36653_11_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram385_run8 0 0 0 8 (62136645636465) false).map Grid.toRows)
private def box36653_11_gram385_left : Option (Grid 11) := box36653_11_gram385_leftRows.map Grid.ofRows
private theorem box36653_11_gram385_left_eq : splitChild? row36653Orientation.signs box36653_11_gram385_run8 0 0 0 8 (62136645636465) false = box36653_11_gram385_left := by decide +kernel

private def box36653_11_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram385_run8 0 0 0 8 (62136645636465) true).map Grid.toRows)
private def box36653_11_gram385_right : Option (Grid 11) := box36653_11_gram385_rightRows.map Grid.ofRows
private theorem box36653_11_gram385_right_eq : splitChild? row36653Orientation.signs box36653_11_gram385_run8 0 0 0 8 (62136645636465) true = box36653_11_gram385_right := by decide +kernel

private def box36653_11_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram385_left.bind (run row36653Orientation.signs 8 0x6321321061846453316265206120321061846084645365824051548053804380318082508150))).map Grid.toRows)
private def box36653_11_gram386_run0 : Option (Grid 11) := box36653_11_gram386_run0Rows.map Grid.ofRows
private theorem box36653_11_gram386_run0_eq : (box36653_11_gram385_left.bind (run row36653Orientation.signs 8 0x6321321061846453316265206120321061846084645365824051548053804380318082508150)) = box36653_11_gram386_run0 := by decide +kernel

private def box36653_11_gram386_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram386_run0.bind (run row36653Orientation.signs 8 0x63213210618464533162652061203210618460846453))).map Grid.toRows)
private def box36653_11_gram386_run8 : Option (Grid 11) := box36653_11_gram386_run8Rows.map Grid.ofRows
private theorem box36653_11_gram386_run8_eq : (box36653_11_gram386_run0.bind (run row36653Orientation.signs 8 0x63213210618464533162652061203210618460846453)) = box36653_11_gram386_run8 := by decide +kernel

private def box36653_11_gram386_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram386_run8.bind (run row36653Orientation.signs 3 0x632132106184))).map Grid.toRows)
private def box36653_11_gram386_run16 : Option (Grid 11) := box36653_11_gram386_run16Rows.map Grid.ofRows
private theorem box36653_11_gram386_run16_eq : (box36653_11_gram386_run8.bind (run row36653Orientation.signs 3 0x632132106184)) = box36653_11_gram386_run16 := by decide +kernel

private theorem box36653_11_gram386_run : box36653_11_gram385_left.bind (run row36653Orientation.signs 19 0x6321321061846453316265206120321061846084645365824051548053804380318082508150) = box36653_11_gram386_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x6321321061846453316265206120321061846084645365824051548053804380318082508150 box36653_11_gram386_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x63213210618464533162652061203210618460846453 box36653_11_gram386_run8_eq (box36653_11_gram386_run16_eq))

def box36653_11_gram386 : Tree 11 := .close 19 0x6321321061846453316265206120321061846084645365824051548053804380318082508150
private theorem box36653_11_gram386_checked : box36653_11_gram386.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram385_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram386_run (by decide +kernel)

private def box36653_11_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram385_right.bind (run row36653Orientation.signs 8 0x40866084406364536032326140514380612032106184608454636453658254a1408153804380318082508150))).map Grid.toRows)
private def box36653_11_gram387_run0 : Option (Grid 11) := box36653_11_gram387_run0Rows.map Grid.ofRows
private theorem box36653_11_gram387_run0_eq : (box36653_11_gram385_right.bind (run row36653Orientation.signs 8 0x40866084406364536032326140514380612032106184608454636453658254a1408153804380318082508150)) = box36653_11_gram387_run0 := by decide +kernel

private def box36653_11_gram387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram387_run0.bind (run row36653Orientation.signs 8 0x40866084406364536032326140514380612032106184608454636453))).map Grid.toRows)
private def box36653_11_gram387_run8 : Option (Grid 11) := box36653_11_gram387_run8Rows.map Grid.ofRows
private theorem box36653_11_gram387_run8_eq : (box36653_11_gram387_run0.bind (run row36653Orientation.signs 8 0x40866084406364536032326140514380612032106184608454636453)) = box36653_11_gram387_run8 := by decide +kernel

private def box36653_11_gram387_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram387_run8.bind (run row36653Orientation.signs 6 0x408660844063645360323261))).map Grid.toRows)
private def box36653_11_gram387_run16 : Option (Grid 11) := box36653_11_gram387_run16Rows.map Grid.ofRows
private theorem box36653_11_gram387_run16_eq : (box36653_11_gram387_run8.bind (run row36653Orientation.signs 6 0x408660844063645360323261)) = box36653_11_gram387_run16 := by decide +kernel

private theorem box36653_11_gram387_run : box36653_11_gram385_right.bind (run row36653Orientation.signs 22 0x40866084406364536032326140514380612032106184608454636453658254a1408153804380318082508150) = box36653_11_gram387_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x40866084406364536032326140514380612032106184608454636453658254a1408153804380318082508150 box36653_11_gram387_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x40866084406364536032326140514380612032106184608454636453 box36653_11_gram387_run8_eq (box36653_11_gram387_run16_eq))

def box36653_11_gram387 : Tree 11 := .close 22 0x40866084406364536032326140514380612032106184608454636453658254a1408153804380318082508150
private theorem box36653_11_gram387_checked : box36653_11_gram387.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram385_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram387_run (by decide +kernel)

def box36653_11_gram385 : Tree 11 := .split 9 0x60525310a185658240813180825081502150 0 8 (62136645636465) box36653_11_gram386 box36653_11_gram387
private theorem box36653_11_gram385_checked : box36653_11_gram385.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram383_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram385_run box36653_11_gram385_left_eq box36653_11_gram385_right_eq box36653_11_gram386_checked box36653_11_gram387_checked

def box36653_11_gram383 : Tree 11 := .split 3 0x4051a2858250 0 5 (186899799350856) box36653_11_gram384 box36653_11_gram385
private theorem box36653_11_gram383_checked : box36653_11_gram383.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram375_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram383_run box36653_11_gram383_left_eq box36653_11_gram383_right_eq box36653_11_gram384_checked box36653_11_gram385_checked

def box36653_11_gram375 : Tree 11 := .split 0 0x0 5 8 (-74612961007905) box36653_11_gram376 box36653_11_gram383
private theorem box36653_11_gram375_checked : box36653_11_gram375.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram374_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram375_run box36653_11_gram375_left_eq box36653_11_gram375_right_eq box36653_11_gram376_checked box36653_11_gram383_checked

private theorem box36653_11_gram388_run : box36653_11_gram374_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram374_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram374_right

private def box36653_11_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram374_right 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram388_left : Option (Grid 11) := box36653_11_gram388_leftRows.map Grid.ofRows
private theorem box36653_11_gram388_left_eq : splitChild? row36653Orientation.signs box36653_11_gram374_right 0 0 5 8 (-74612961007905) false = box36653_11_gram388_left := by decide +kernel

private def box36653_11_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram374_right 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram388_right : Option (Grid 11) := box36653_11_gram388_rightRows.map Grid.ofRows
private theorem box36653_11_gram388_right_eq : splitChild? row36653Orientation.signs box36653_11_gram374_right 0 0 5 8 (-74612961007905) true = box36653_11_gram388_right := by decide +kernel

private theorem box36653_11_gram389_run : box36653_11_gram388_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram388_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram388_left

private def box36653_11_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram388_left 0 0 0 5 (186899799350856) false).map Grid.toRows)
private def box36653_11_gram389_left : Option (Grid 11) := box36653_11_gram389_leftRows.map Grid.ofRows
private theorem box36653_11_gram389_left_eq : splitChild? row36653Orientation.signs box36653_11_gram388_left 0 0 0 5 (186899799350856) false = box36653_11_gram389_left := by decide +kernel

private def box36653_11_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram388_left 0 0 0 5 (186899799350856) true).map Grid.toRows)
private def box36653_11_gram389_right : Option (Grid 11) := box36653_11_gram389_rightRows.map Grid.ofRows
private theorem box36653_11_gram389_right_eq : splitChild? row36653Orientation.signs box36653_11_gram388_left 0 0 0 5 (186899799350856) true = box36653_11_gram389_right := by decide +kernel

private def box36653_11_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram389_left.bind (run row36653Orientation.signs 8 0x612042106032405153103210318081502150))).map Grid.toRows)
private def box36653_11_gram390_run0 : Option (Grid 11) := box36653_11_gram390_run0Rows.map Grid.ofRows
private theorem box36653_11_gram390_run0_eq : (box36653_11_gram389_left.bind (run row36653Orientation.signs 8 0x612042106032405153103210318081502150)) = box36653_11_gram390_run0 := by decide +kernel

private def box36653_11_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram390_run0.bind (run row36653Orientation.signs 1 0x6120))).map Grid.toRows)
private def box36653_11_gram390_run8 : Option (Grid 11) := box36653_11_gram390_run8Rows.map Grid.ofRows
private theorem box36653_11_gram390_run8_eq : (box36653_11_gram390_run0.bind (run row36653Orientation.signs 1 0x6120)) = box36653_11_gram390_run8 := by decide +kernel

private theorem box36653_11_gram390_run : box36653_11_gram389_left.bind (run row36653Orientation.signs 9 0x612042106032405153103210318081502150) = box36653_11_gram390_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x612042106032405153103210318081502150 box36653_11_gram390_run0_eq (box36653_11_gram390_run8_eq)

private def box36653_11_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram390_run8 0 0 0 8 (87089276379343) false).map Grid.toRows)
private def box36653_11_gram390_left : Option (Grid 11) := box36653_11_gram390_leftRows.map Grid.ofRows
private theorem box36653_11_gram390_left_eq : splitChild? row36653Orientation.signs box36653_11_gram390_run8 0 0 0 8 (87089276379343) false = box36653_11_gram390_left := by decide +kernel

private def box36653_11_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram390_run8 0 0 0 8 (87089276379343) true).map Grid.toRows)
private def box36653_11_gram390_right : Option (Grid 11) := box36653_11_gram390_rightRows.map Grid.ofRows
private theorem box36653_11_gram390_right_eq : splitChild? row36653Orientation.signs box36653_11_gram390_run8 0 0 0 8 (87089276379343) true = box36653_11_gram390_right := by decide +kernel

private def box36653_11_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram390_left.bind (run row36653Orientation.signs 8 0x8143816231623142613232618241432161204286618464a2603232614231438032104286a685a285618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_11_gram391_run0 : Option (Grid 11) := box36653_11_gram391_run0Rows.map Grid.ofRows
private theorem box36653_11_gram391_run0_eq : (box36653_11_gram390_left.bind (run row36653Orientation.signs 8 0x8143816231623142613232618241432161204286618464a2603232614231438032104286a685a285618464536582408153804380318082508150)) = box36653_11_gram391_run0 := by decide +kernel

private def box36653_11_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram391_run0.bind (run row36653Orientation.signs 8 0x8143816231623142613232618241432161204286618464a2603232614231438032104286a685a2856184))).map Grid.toRows)
private def box36653_11_gram391_run8 : Option (Grid 11) := box36653_11_gram391_run8Rows.map Grid.ofRows
private theorem box36653_11_gram391_run8_eq : (box36653_11_gram391_run0.bind (run row36653Orientation.signs 8 0x8143816231623142613232618241432161204286618464a2603232614231438032104286a685a2856184)) = box36653_11_gram391_run8 := by decide +kernel

private def box36653_11_gram391_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram391_run8.bind (run row36653Orientation.signs 8 0x8143816231623142613232618241432161204286618464a26032))).map Grid.toRows)
private def box36653_11_gram391_run16 : Option (Grid 11) := box36653_11_gram391_run16Rows.map Grid.ofRows
private theorem box36653_11_gram391_run16_eq : (box36653_11_gram391_run8.bind (run row36653Orientation.signs 8 0x8143816231623142613232618241432161204286618464a26032)) = box36653_11_gram391_run16 := by decide +kernel

private def box36653_11_gram391_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram391_run16.bind (run row36653Orientation.signs 5 0x81438162316231426132))).map Grid.toRows)
private def box36653_11_gram391_run24 : Option (Grid 11) := box36653_11_gram391_run24Rows.map Grid.ofRows
private theorem box36653_11_gram391_run24_eq : (box36653_11_gram391_run16.bind (run row36653Orientation.signs 5 0x81438162316231426132)) = box36653_11_gram391_run24 := by decide +kernel

private theorem box36653_11_gram391_run : box36653_11_gram390_left.bind (run row36653Orientation.signs 29 0x8143816231623142613232618241432161204286618464a2603232614231438032104286a685a285618464536582408153804380318082508150) = box36653_11_gram391_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x8143816231623142613232618241432161204286618464a2603232614231438032104286a685a285618464536582408153804380318082508150 box36653_11_gram391_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x8143816231623142613232618241432161204286618464a2603232614231438032104286a685a2856184 box36653_11_gram391_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x8143816231623142613232618241432161204286618464a26032 box36653_11_gram391_run16_eq (box36653_11_gram391_run24_eq)))

def box36653_11_gram391 : Tree 11 := .close 29 0x8143816231623142613232618241432161204286618464a2603232614231438032104286a685a285618464536582408153804380318082508150
private theorem box36653_11_gram391_checked : box36653_11_gram391.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram390_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram391_run (by decide +kernel)

private def box36653_11_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram390_right.bind (run row36653Orientation.signs 8 0x504154204210428640835463658282416431432132606120428661846032643142314380321061846483408153804380318082508150))).map Grid.toRows)
private def box36653_11_gram392_run0 : Option (Grid 11) := box36653_11_gram392_run0Rows.map Grid.ofRows
private theorem box36653_11_gram392_run0_eq : (box36653_11_gram390_right.bind (run row36653Orientation.signs 8 0x504154204210428640835463658282416431432132606120428661846032643142314380321061846483408153804380318082508150)) = box36653_11_gram392_run0 := by decide +kernel

private def box36653_11_gram392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram392_run0.bind (run row36653Orientation.signs 8 0x5041542042104286408354636582824164314321326061204286618460326431423143803210))).map Grid.toRows)
private def box36653_11_gram392_run8 : Option (Grid 11) := box36653_11_gram392_run8Rows.map Grid.ofRows
private theorem box36653_11_gram392_run8_eq : (box36653_11_gram392_run0.bind (run row36653Orientation.signs 8 0x5041542042104286408354636582824164314321326061204286618460326431423143803210)) = box36653_11_gram392_run8 := by decide +kernel

private def box36653_11_gram392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram392_run8.bind (run row36653Orientation.signs 8 0x50415420421042864083546365828241643143213260))).map Grid.toRows)
private def box36653_11_gram392_run16 : Option (Grid 11) := box36653_11_gram392_run16Rows.map Grid.ofRows
private theorem box36653_11_gram392_run16_eq : (box36653_11_gram392_run8.bind (run row36653Orientation.signs 8 0x50415420421042864083546365828241643143213260)) = box36653_11_gram392_run16 := by decide +kernel

private def box36653_11_gram392_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram392_run16.bind (run row36653Orientation.signs 3 0x504154204210))).map Grid.toRows)
private def box36653_11_gram392_run24 : Option (Grid 11) := box36653_11_gram392_run24Rows.map Grid.ofRows
private theorem box36653_11_gram392_run24_eq : (box36653_11_gram392_run16.bind (run row36653Orientation.signs 3 0x504154204210)) = box36653_11_gram392_run24 := by decide +kernel

private theorem box36653_11_gram392_run : box36653_11_gram390_right.bind (run row36653Orientation.signs 27 0x504154204210428640835463658282416431432132606120428661846032643142314380321061846483408153804380318082508150) = box36653_11_gram392_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x504154204210428640835463658282416431432132606120428661846032643142314380321061846483408153804380318082508150 box36653_11_gram392_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x5041542042104286408354636582824164314321326061204286618460326431423143803210 box36653_11_gram392_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x50415420421042864083546365828241643143213260 box36653_11_gram392_run16_eq (box36653_11_gram392_run24_eq)))

def box36653_11_gram392 : Tree 11 := .close 27 0x504154204210428640835463658282416431432132606120428661846032643142314380321061846483408153804380318082508150
private theorem box36653_11_gram392_checked : box36653_11_gram392.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram390_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram392_run (by decide +kernel)

def box36653_11_gram390 : Tree 11 := .split 9 0x612042106032405153103210318081502150 0 8 (87089276379343) box36653_11_gram391 box36653_11_gram392
private theorem box36653_11_gram390_checked : box36653_11_gram390.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram389_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram390_run box36653_11_gram390_left_eq box36653_11_gram390_right_eq box36653_11_gram391_checked box36653_11_gram392_checked

private def box36653_11_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram389_right.bind (run row36653Orientation.signs 7 0x5310405161204251318081502150))).map Grid.toRows)
private def box36653_11_gram393_run0 : Option (Grid 11) := box36653_11_gram393_run0Rows.map Grid.ofRows
private theorem box36653_11_gram393_run0_eq : (box36653_11_gram389_right.bind (run row36653Orientation.signs 7 0x5310405161204251318081502150)) = box36653_11_gram393_run0 := by decide +kernel

private theorem box36653_11_gram393_run : box36653_11_gram389_right.bind (run row36653Orientation.signs 7 0x5310405161204251318081502150) = box36653_11_gram393_run0 :=
  box36653_11_gram393_run0_eq

private def box36653_11_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram393_run0 0 0 0 8 (87089276379343) false).map Grid.toRows)
private def box36653_11_gram393_left : Option (Grid 11) := box36653_11_gram393_leftRows.map Grid.ofRows
private theorem box36653_11_gram393_left_eq : splitChild? row36653Orientation.signs box36653_11_gram393_run0 0 0 0 8 (87089276379343) false = box36653_11_gram393_left := by decide +kernel

private def box36653_11_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram393_run0 0 0 0 8 (87089276379343) true).map Grid.toRows)
private def box36653_11_gram393_right : Option (Grid 11) := box36653_11_gram393_rightRows.map Grid.ofRows
private theorem box36653_11_gram393_right_eq : splitChild? row36653Orientation.signs box36653_11_gram393_run0 0 0 0 8 (87089276379343) true = box36653_11_gram393_right := by decide +kernel

private def box36653_11_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram393_left.bind (run row36653Orientation.signs 3 0x531043803180))).map Grid.toRows)
private def box36653_11_gram394_run0 : Option (Grid 11) := box36653_11_gram394_run0Rows.map Grid.ofRows
private theorem box36653_11_gram394_run0_eq : (box36653_11_gram393_left.bind (run row36653Orientation.signs 3 0x531043803180)) = box36653_11_gram394_run0 := by decide +kernel

private theorem box36653_11_gram394_run : box36653_11_gram393_left.bind (run row36653Orientation.signs 3 0x531043803180) = box36653_11_gram394_run0 :=
  box36653_11_gram394_run0_eq

private def box36653_11_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram394_run0 0 0 5 8 (-87089276379344) false).map Grid.toRows)
private def box36653_11_gram394_left : Option (Grid 11) := box36653_11_gram394_leftRows.map Grid.ofRows
private theorem box36653_11_gram394_left_eq : splitChild? row36653Orientation.signs box36653_11_gram394_run0 0 0 5 8 (-87089276379344) false = box36653_11_gram394_left := by decide +kernel

private def box36653_11_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram394_run0 0 0 5 8 (-87089276379344) true).map Grid.toRows)
private def box36653_11_gram394_right : Option (Grid 11) := box36653_11_gram394_rightRows.map Grid.ofRows
private theorem box36653_11_gram394_right_eq : splitChild? row36653Orientation.signs box36653_11_gram394_run0 0 0 5 8 (-87089276379344) true = box36653_11_gram394_right := by decide +kernel

private def box36653_11_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram394_left.bind (run row36653Orientation.signs 8 0x80328261326182414231438042866184645361536582408154315380318082508150))).map Grid.toRows)
private def box36653_11_gram395_run0 : Option (Grid 11) := box36653_11_gram395_run0Rows.map Grid.ofRows
private theorem box36653_11_gram395_run0_eq : (box36653_11_gram394_left.bind (run row36653Orientation.signs 8 0x80328261326182414231438042866184645361536582408154315380318082508150)) = box36653_11_gram395_run0 := by decide +kernel

private def box36653_11_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram395_run0.bind (run row36653Orientation.signs 8 0x803282613261824142314380428661846453))).map Grid.toRows)
private def box36653_11_gram395_run8 : Option (Grid 11) := box36653_11_gram395_run8Rows.map Grid.ofRows
private theorem box36653_11_gram395_run8_eq : (box36653_11_gram395_run0.bind (run row36653Orientation.signs 8 0x803282613261824142314380428661846453)) = box36653_11_gram395_run8 := by decide +kernel

private def box36653_11_gram395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram395_run8.bind (run row36653Orientation.signs 1 0x8032))).map Grid.toRows)
private def box36653_11_gram395_run16 : Option (Grid 11) := box36653_11_gram395_run16Rows.map Grid.ofRows
private theorem box36653_11_gram395_run16_eq : (box36653_11_gram395_run8.bind (run row36653Orientation.signs 1 0x8032)) = box36653_11_gram395_run16 := by decide +kernel

private theorem box36653_11_gram395_run : box36653_11_gram394_left.bind (run row36653Orientation.signs 17 0x80328261326182414231438042866184645361536582408154315380318082508150) = box36653_11_gram395_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x80328261326182414231438042866184645361536582408154315380318082508150 box36653_11_gram395_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x803282613261824142314380428661846453 box36653_11_gram395_run8_eq (box36653_11_gram395_run16_eq))

def box36653_11_gram395 : Tree 11 := .close 17 0x80328261326182414231438042866184645361536582408154315380318082508150
private theorem box36653_11_gram395_checked : box36653_11_gram395.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram394_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram395_run (by decide +kernel)

private def box36653_11_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram394_right.bind (run row36653Orientation.signs 8 0x403242514051324154314321438043a64286a685546364536582408154315380318082508150))).map Grid.toRows)
private def box36653_11_gram396_run0 : Option (Grid 11) := box36653_11_gram396_run0Rows.map Grid.ofRows
private theorem box36653_11_gram396_run0_eq : (box36653_11_gram394_right.bind (run row36653Orientation.signs 8 0x403242514051324154314321438043a64286a685546364536582408154315380318082508150)) = box36653_11_gram396_run0 := by decide +kernel

private def box36653_11_gram396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram396_run0.bind (run row36653Orientation.signs 8 0x403242514051324154314321438043a64286a6855463))).map Grid.toRows)
private def box36653_11_gram396_run8 : Option (Grid 11) := box36653_11_gram396_run8Rows.map Grid.ofRows
private theorem box36653_11_gram396_run8_eq : (box36653_11_gram396_run0.bind (run row36653Orientation.signs 8 0x403242514051324154314321438043a64286a6855463)) = box36653_11_gram396_run8 := by decide +kernel

private def box36653_11_gram396_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram396_run8.bind (run row36653Orientation.signs 3 0x403242514051))).map Grid.toRows)
private def box36653_11_gram396_run16 : Option (Grid 11) := box36653_11_gram396_run16Rows.map Grid.ofRows
private theorem box36653_11_gram396_run16_eq : (box36653_11_gram396_run8.bind (run row36653Orientation.signs 3 0x403242514051)) = box36653_11_gram396_run16 := by decide +kernel

private theorem box36653_11_gram396_run : box36653_11_gram394_right.bind (run row36653Orientation.signs 19 0x403242514051324154314321438043a64286a685546364536582408154315380318082508150) = box36653_11_gram396_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x403242514051324154314321438043a64286a685546364536582408154315380318082508150 box36653_11_gram396_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x403242514051324154314321438043a64286a6855463 box36653_11_gram396_run8_eq (box36653_11_gram396_run16_eq))

def box36653_11_gram396 : Tree 11 := .close 19 0x403242514051324154314321438043a64286a685546364536582408154315380318082508150
private theorem box36653_11_gram396_checked : box36653_11_gram396.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram394_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram396_run (by decide +kernel)

def box36653_11_gram394 : Tree 11 := .split 3 0x531043803180 5 8 (-87089276379344) box36653_11_gram395 box36653_11_gram396
private theorem box36653_11_gram394_checked : box36653_11_gram394.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram393_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram394_run box36653_11_gram394_left_eq box36653_11_gram394_right_eq box36653_11_gram395_checked box36653_11_gram396_checked

private def box36653_11_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram393_right.bind (run row36653Orientation.signs 8 0x50626542425165315431632143216480438031606430612053a842866184a35440636453605240516531543143214380652053a842866184a354603240516431543142315380438053203210618464834051543153804380318082508150))).map Grid.toRows)
private def box36653_11_gram397_run0 : Option (Grid 11) := box36653_11_gram397_run0Rows.map Grid.ofRows
private theorem box36653_11_gram397_run0_eq : (box36653_11_gram393_right.bind (run row36653Orientation.signs 8 0x50626542425165315431632143216480438031606430612053a842866184a35440636453605240516531543143214380652053a842866184a354603240516431543142315380438053203210618464834051543153804380318082508150)) = box36653_11_gram397_run0 := by decide +kernel

private def box36653_11_gram397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram397_run0.bind (run row36653Orientation.signs 8 0x50626542425165315431632143216480438031606430612053a842866184a35440636453605240516531543143214380652053a842866184a3546032405164315431423153804380532032106184))).map Grid.toRows)
private def box36653_11_gram397_run8 : Option (Grid 11) := box36653_11_gram397_run8Rows.map Grid.ofRows
private theorem box36653_11_gram397_run8_eq : (box36653_11_gram397_run0.bind (run row36653Orientation.signs 8 0x50626542425165315431632143216480438031606430612053a842866184a35440636453605240516531543143214380652053a842866184a3546032405164315431423153804380532032106184)) = box36653_11_gram397_run8 := by decide +kernel

private def box36653_11_gram397_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram397_run8.bind (run row36653Orientation.signs 8 0x50626542425165315431632143216480438031606430612053a842866184a35440636453605240516531543143214380652053a842866184a35460324051))).map Grid.toRows)
private def box36653_11_gram397_run16 : Option (Grid 11) := box36653_11_gram397_run16Rows.map Grid.ofRows
private theorem box36653_11_gram397_run16_eq : (box36653_11_gram397_run8.bind (run row36653Orientation.signs 8 0x50626542425165315431632143216480438031606430612053a842866184a35440636453605240516531543143214380652053a842866184a35460324051)) = box36653_11_gram397_run16 := by decide +kernel

private def box36653_11_gram397_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram397_run16.bind (run row36653Orientation.signs 8 0x50626542425165315431632143216480438031606430612053a842866184a3544063645360524051653154314321))).map Grid.toRows)
private def box36653_11_gram397_run24 : Option (Grid 11) := box36653_11_gram397_run24Rows.map Grid.ofRows
private theorem box36653_11_gram397_run24_eq : (box36653_11_gram397_run16.bind (run row36653Orientation.signs 8 0x50626542425165315431632143216480438031606430612053a842866184a3544063645360524051653154314321)) = box36653_11_gram397_run24 := by decide +kernel

private def box36653_11_gram397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram397_run24.bind (run row36653Orientation.signs 8 0x50626542425165315431632143216480438031606430612053a842866184))).map Grid.toRows)
private def box36653_11_gram397_run32 : Option (Grid 11) := box36653_11_gram397_run32Rows.map Grid.ofRows
private theorem box36653_11_gram397_run32_eq : (box36653_11_gram397_run24.bind (run row36653Orientation.signs 8 0x50626542425165315431632143216480438031606430612053a842866184)) = box36653_11_gram397_run32 := by decide +kernel

private def box36653_11_gram397_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram397_run32.bind (run row36653Orientation.signs 7 0x5062654242516531543163214321))).map Grid.toRows)
private def box36653_11_gram397_run40 : Option (Grid 11) := box36653_11_gram397_run40Rows.map Grid.ofRows
private theorem box36653_11_gram397_run40_eq : (box36653_11_gram397_run32.bind (run row36653Orientation.signs 7 0x5062654242516531543163214321)) = box36653_11_gram397_run40 := by decide +kernel

private theorem box36653_11_gram397_run : box36653_11_gram393_right.bind (run row36653Orientation.signs 47 0x50626542425165315431632143216480438031606430612053a842866184a35440636453605240516531543143214380652053a842866184a354603240516431543142315380438053203210618464834051543153804380318082508150) = box36653_11_gram397_run40 :=
  run_from_eq row36653Orientation.signs 8 39 0x50626542425165315431632143216480438031606430612053a842866184a35440636453605240516531543143214380652053a842866184a354603240516431543142315380438053203210618464834051543153804380318082508150 box36653_11_gram397_run0_eq (run_from_eq row36653Orientation.signs 8 31 0x50626542425165315431632143216480438031606430612053a842866184a35440636453605240516531543143214380652053a842866184a3546032405164315431423153804380532032106184 box36653_11_gram397_run8_eq (run_from_eq row36653Orientation.signs 8 23 0x50626542425165315431632143216480438031606430612053a842866184a35440636453605240516531543143214380652053a842866184a35460324051 box36653_11_gram397_run16_eq (run_from_eq row36653Orientation.signs 8 15 0x50626542425165315431632143216480438031606430612053a842866184a3544063645360524051653154314321 box36653_11_gram397_run24_eq (run_from_eq row36653Orientation.signs 8 7 0x50626542425165315431632143216480438031606430612053a842866184 box36653_11_gram397_run32_eq (box36653_11_gram397_run40_eq)))))

def box36653_11_gram397 : Tree 11 := .close 47 0x50626542425165315431632143216480438031606430612053a842866184a35440636453605240516531543143214380652053a842866184a354603240516431543142315380438053203210618464834051543153804380318082508150
private theorem box36653_11_gram397_checked : box36653_11_gram397.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram393_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram397_run (by decide +kernel)

def box36653_11_gram393 : Tree 11 := .split 7 0x5310405161204251318081502150 0 8 (87089276379343) box36653_11_gram394 box36653_11_gram397
private theorem box36653_11_gram393_checked : box36653_11_gram393.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram389_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram393_run box36653_11_gram393_left_eq box36653_11_gram393_right_eq box36653_11_gram394_checked box36653_11_gram397_checked

def box36653_11_gram389 : Tree 11 := .split 0 0x0 0 5 (186899799350856) box36653_11_gram390 box36653_11_gram393
private theorem box36653_11_gram389_checked : box36653_11_gram389.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram388_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram389_run box36653_11_gram389_left_eq box36653_11_gram389_right_eq box36653_11_gram390_checked box36653_11_gram393_checked

private theorem box36653_11_gram398_run : box36653_11_gram388_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram388_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram388_right

private def box36653_11_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram388_right 0 0 0 5 (186899799350856) false).map Grid.toRows)
private def box36653_11_gram398_left : Option (Grid 11) := box36653_11_gram398_leftRows.map Grid.ofRows
private theorem box36653_11_gram398_left_eq : splitChild? row36653Orientation.signs box36653_11_gram388_right 0 0 0 5 (186899799350856) false = box36653_11_gram398_left := by decide +kernel

private def box36653_11_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram388_right 0 0 0 5 (186899799350856) true).map Grid.toRows)
private def box36653_11_gram398_right : Option (Grid 11) := box36653_11_gram398_rightRows.map Grid.ofRows
private theorem box36653_11_gram398_right_eq : splitChild? row36653Orientation.signs box36653_11_gram388_right 0 0 0 5 (186899799350856) true = box36653_11_gram398_right := by decide +kernel

private def box36653_11_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram398_left.bind (run row36653Orientation.signs 8 0xa05253104210a28540813180825081502150))).map Grid.toRows)
private def box36653_11_gram399_run0 : Option (Grid 11) := box36653_11_gram399_run0Rows.map Grid.ofRows
private theorem box36653_11_gram399_run0_eq : (box36653_11_gram398_left.bind (run row36653Orientation.signs 8 0xa05253104210a28540813180825081502150)) = box36653_11_gram399_run0 := by decide +kernel

private def box36653_11_gram399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram399_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_11_gram399_run8 : Option (Grid 11) := box36653_11_gram399_run8Rows.map Grid.ofRows
private theorem box36653_11_gram399_run8_eq : (box36653_11_gram399_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_11_gram399_run8 := by decide +kernel

private theorem box36653_11_gram399_run : box36653_11_gram398_left.bind (run row36653Orientation.signs 9 0xa05253104210a28540813180825081502150) = box36653_11_gram399_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa05253104210a28540813180825081502150 box36653_11_gram399_run0_eq (box36653_11_gram399_run8_eq)

private def box36653_11_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram399_run8 0 0 0 8 (87089276379343) false).map Grid.toRows)
private def box36653_11_gram399_left : Option (Grid 11) := box36653_11_gram399_leftRows.map Grid.ofRows
private theorem box36653_11_gram399_left_eq : splitChild? row36653Orientation.signs box36653_11_gram399_run8 0 0 0 8 (87089276379343) false = box36653_11_gram399_left := by decide +kernel

private def box36653_11_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram399_run8 0 0 0 8 (87089276379343) true).map Grid.toRows)
private def box36653_11_gram399_right : Option (Grid 11) := box36653_11_gram399_rightRows.map Grid.ofRows
private theorem box36653_11_gram399_right_eq : splitChild? row36653Orientation.signs box36653_11_gram399_run8 0 0 0 8 (87089276379343) true = box36653_11_gram399_right := by decide +kernel

private def box36653_11_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram399_left.bind (run row36653Orientation.signs 8 0x618481a3645381623162a142613242a13261a24182414231a3804380a1806150a340612032104286a285a085618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_11_gram400_run0 : Option (Grid 11) := box36653_11_gram400_run0Rows.map Grid.ofRows
private theorem box36653_11_gram400_run0_eq : (box36653_11_gram399_left.bind (run row36653Orientation.signs 8 0x618481a3645381623162a142613242a13261a24182414231a3804380a1806150a340612032104286a285a085618464536582408153804380318082508150)) = box36653_11_gram400_run0 := by decide +kernel

private def box36653_11_gram400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram400_run0.bind (run row36653Orientation.signs 8 0x618481a3645381623162a142613242a13261a24182414231a3804380a1806150a340612032104286a285a0856184))).map Grid.toRows)
private def box36653_11_gram400_run8 : Option (Grid 11) := box36653_11_gram400_run8Rows.map Grid.ofRows
private theorem box36653_11_gram400_run8_eq : (box36653_11_gram400_run0.bind (run row36653Orientation.signs 8 0x618481a3645381623162a142613242a13261a24182414231a3804380a1806150a340612032104286a285a0856184)) = box36653_11_gram400_run8 := by decide +kernel

private def box36653_11_gram400_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram400_run8.bind (run row36653Orientation.signs 8 0x618481a3645381623162a142613242a13261a24182414231a3804380a180))).map Grid.toRows)
private def box36653_11_gram400_run16 : Option (Grid 11) := box36653_11_gram400_run16Rows.map Grid.ofRows
private theorem box36653_11_gram400_run16_eq : (box36653_11_gram400_run8.bind (run row36653Orientation.signs 8 0x618481a3645381623162a142613242a13261a24182414231a3804380a180)) = box36653_11_gram400_run16 := by decide +kernel

private def box36653_11_gram400_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram400_run16.bind (run row36653Orientation.signs 7 0x618481a3645381623162a1426132))).map Grid.toRows)
private def box36653_11_gram400_run24 : Option (Grid 11) := box36653_11_gram400_run24Rows.map Grid.ofRows
private theorem box36653_11_gram400_run24_eq : (box36653_11_gram400_run16.bind (run row36653Orientation.signs 7 0x618481a3645381623162a1426132)) = box36653_11_gram400_run24 := by decide +kernel

private theorem box36653_11_gram400_run : box36653_11_gram399_left.bind (run row36653Orientation.signs 31 0x618481a3645381623162a142613242a13261a24182414231a3804380a1806150a340612032104286a285a085618464536582408153804380318082508150) = box36653_11_gram400_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x618481a3645381623162a142613242a13261a24182414231a3804380a1806150a340612032104286a285a085618464536582408153804380318082508150 box36653_11_gram400_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x618481a3645381623162a142613242a13261a24182414231a3804380a1806150a340612032104286a285a0856184 box36653_11_gram400_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x618481a3645381623162a142613242a13261a24182414231a3804380a180 box36653_11_gram400_run16_eq (box36653_11_gram400_run24_eq)))

def box36653_11_gram400 : Tree 11 := .close 31 0x618481a3645381623162a142613242a13261a24182414231a3804380a1806150a340612032104286a285a085618464536582408153804380318082508150
private theorem box36653_11_gram400_checked : box36653_11_gram400.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram399_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram400_run (by decide +kernel)

private def box36653_11_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram399_right.bind (run row36653Orientation.signs 8 0x108440834382814282413241423143803210428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_11_gram401_run0 : Option (Grid 11) := box36653_11_gram401_run0Rows.map Grid.ofRows
private theorem box36653_11_gram401_run0_eq : (box36653_11_gram399_right.bind (run row36653Orientation.signs 8 0x108440834382814282413241423143803210428664536582408153804380318082508150)) = box36653_11_gram401_run0 := by decide +kernel

private def box36653_11_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram401_run0.bind (run row36653Orientation.signs 8 0x1084408343828142824132414231438032104286))).map Grid.toRows)
private def box36653_11_gram401_run8 : Option (Grid 11) := box36653_11_gram401_run8Rows.map Grid.ofRows
private theorem box36653_11_gram401_run8_eq : (box36653_11_gram401_run0.bind (run row36653Orientation.signs 8 0x1084408343828142824132414231438032104286)) = box36653_11_gram401_run8 := by decide +kernel

private def box36653_11_gram401_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram401_run8.bind (run row36653Orientation.signs 2 0x10844083))).map Grid.toRows)
private def box36653_11_gram401_run16 : Option (Grid 11) := box36653_11_gram401_run16Rows.map Grid.ofRows
private theorem box36653_11_gram401_run16_eq : (box36653_11_gram401_run8.bind (run row36653Orientation.signs 2 0x10844083)) = box36653_11_gram401_run16 := by decide +kernel

private theorem box36653_11_gram401_run : box36653_11_gram399_right.bind (run row36653Orientation.signs 18 0x108440834382814282413241423143803210428664536582408153804380318082508150) = box36653_11_gram401_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x108440834382814282413241423143803210428664536582408153804380318082508150 box36653_11_gram401_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x1084408343828142824132414231438032104286 box36653_11_gram401_run8_eq (box36653_11_gram401_run16_eq))

def box36653_11_gram401 : Tree 11 := .close 18 0x108440834382814282413241423143803210428664536582408153804380318082508150
private theorem box36653_11_gram401_checked : box36653_11_gram401.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram399_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram401_run (by decide +kernel)

def box36653_11_gram399 : Tree 11 := .split 9 0xa05253104210a28540813180825081502150 0 8 (87089276379343) box36653_11_gram400 box36653_11_gram401
private theorem box36653_11_gram399_checked : box36653_11_gram399.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram398_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram399_run box36653_11_gram399_left_eq box36653_11_gram399_right_eq box36653_11_gram400_checked box36653_11_gram401_checked

private def box36653_11_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram398_right.bind (run row36653Orientation.signs 8 0x4210405154a161205310a185318081502150))).map Grid.toRows)
private def box36653_11_gram402_run0 : Option (Grid 11) := box36653_11_gram402_run0Rows.map Grid.ofRows
private theorem box36653_11_gram402_run0_eq : (box36653_11_gram398_right.bind (run row36653Orientation.signs 8 0x4210405154a161205310a185318081502150)) = box36653_11_gram402_run0 := by decide +kernel

private def box36653_11_gram402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram402_run0.bind (run row36653Orientation.signs 1 0x4210))).map Grid.toRows)
private def box36653_11_gram402_run8 : Option (Grid 11) := box36653_11_gram402_run8Rows.map Grid.ofRows
private theorem box36653_11_gram402_run8_eq : (box36653_11_gram402_run0.bind (run row36653Orientation.signs 1 0x4210)) = box36653_11_gram402_run8 := by decide +kernel

private theorem box36653_11_gram402_run : box36653_11_gram398_right.bind (run row36653Orientation.signs 9 0x4210405154a161205310a185318081502150) = box36653_11_gram402_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x4210405154a161205310a185318081502150 box36653_11_gram402_run0_eq (box36653_11_gram402_run8_eq)

private def box36653_11_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram402_run8 0 0 0 8 (87089276379343) false).map Grid.toRows)
private def box36653_11_gram402_left : Option (Grid 11) := box36653_11_gram402_leftRows.map Grid.ofRows
private theorem box36653_11_gram402_left_eq : splitChild? row36653Orientation.signs box36653_11_gram402_run8 0 0 0 8 (87089276379343) false = box36653_11_gram402_left := by decide +kernel

private def box36653_11_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram402_run8 0 0 0 8 (87089276379343) true).map Grid.toRows)
private def box36653_11_gram402_right : Option (Grid 11) := box36653_11_gram402_rightRows.map Grid.ofRows
private theorem box36653_11_gram402_right_eq : splitChild? row36653Orientation.signs box36653_11_gram402_run8 0 0 0 8 (87089276379343) true = box36653_11_gram402_right := by decide +kernel

private def box36653_11_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram402_left.bind (run row36653Orientation.signs 8 0x40a64086a68560a4a064a08364536582a04260324051824132414231823031204286a685a36554636453a6436582a0523261824142314380421032104286a685a285618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_11_gram403_run0 : Option (Grid 11) := box36653_11_gram403_run0Rows.map Grid.ofRows
private theorem box36653_11_gram403_run0_eq : (box36653_11_gram402_left.bind (run row36653Orientation.signs 8 0x40a64086a68560a4a064a08364536582a04260324051824132414231823031204286a685a36554636453a6436582a0523261824142314380421032104286a685a285618464536582408153804380318082508150)) = box36653_11_gram403_run0 := by decide +kernel

private def box36653_11_gram403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram403_run0.bind (run row36653Orientation.signs 8 0x40a64086a68560a4a064a08364536582a04260324051824132414231823031204286a685a36554636453a6436582a0523261824142314380421032104286a685a2856184))).map Grid.toRows)
private def box36653_11_gram403_run8 : Option (Grid 11) := box36653_11_gram403_run8Rows.map Grid.ofRows
private theorem box36653_11_gram403_run8_eq : (box36653_11_gram403_run0.bind (run row36653Orientation.signs 8 0x40a64086a68560a4a064a08364536582a04260324051824132414231823031204286a685a36554636453a6436582a0523261824142314380421032104286a685a2856184)) = box36653_11_gram403_run8 := by decide +kernel

private def box36653_11_gram403_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram403_run8.bind (run row36653Orientation.signs 8 0x40a64086a68560a4a064a08364536582a04260324051824132414231823031204286a685a36554636453a6436582a05232618241))).map Grid.toRows)
private def box36653_11_gram403_run16 : Option (Grid 11) := box36653_11_gram403_run16Rows.map Grid.ofRows
private theorem box36653_11_gram403_run16_eq : (box36653_11_gram403_run8.bind (run row36653Orientation.signs 8 0x40a64086a68560a4a064a08364536582a04260324051824132414231823031204286a685a36554636453a6436582a05232618241)) = box36653_11_gram403_run16 := by decide +kernel

private def box36653_11_gram403_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram403_run16.bind (run row36653Orientation.signs 8 0x40a64086a68560a4a064a08364536582a04260324051824132414231823031204286a685))).map Grid.toRows)
private def box36653_11_gram403_run24 : Option (Grid 11) := box36653_11_gram403_run24Rows.map Grid.ofRows
private theorem box36653_11_gram403_run24_eq : (box36653_11_gram403_run16.bind (run row36653Orientation.signs 8 0x40a64086a68560a4a064a08364536582a04260324051824132414231823031204286a685)) = box36653_11_gram403_run24 := by decide +kernel

private def box36653_11_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram403_run24.bind (run row36653Orientation.signs 8 0x40a64086a68560a4a064a08364536582a0426032))).map Grid.toRows)
private def box36653_11_gram403_run32 : Option (Grid 11) := box36653_11_gram403_run32Rows.map Grid.ofRows
private theorem box36653_11_gram403_run32_eq : (box36653_11_gram403_run24.bind (run row36653Orientation.signs 8 0x40a64086a68560a4a064a08364536582a0426032)) = box36653_11_gram403_run32 := by decide +kernel

private def box36653_11_gram403_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram403_run32.bind (run row36653Orientation.signs 2 0x40a64086))).map Grid.toRows)
private def box36653_11_gram403_run40 : Option (Grid 11) := box36653_11_gram403_run40Rows.map Grid.ofRows
private theorem box36653_11_gram403_run40_eq : (box36653_11_gram403_run32.bind (run row36653Orientation.signs 2 0x40a64086)) = box36653_11_gram403_run40 := by decide +kernel

private theorem box36653_11_gram403_run : box36653_11_gram402_left.bind (run row36653Orientation.signs 42 0x40a64086a68560a4a064a08364536582a04260324051824132414231823031204286a685a36554636453a6436582a0523261824142314380421032104286a685a285618464536582408153804380318082508150) = box36653_11_gram403_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x40a64086a68560a4a064a08364536582a04260324051824132414231823031204286a685a36554636453a6436582a0523261824142314380421032104286a685a285618464536582408153804380318082508150 box36653_11_gram403_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x40a64086a68560a4a064a08364536582a04260324051824132414231823031204286a685a36554636453a6436582a0523261824142314380421032104286a685a2856184 box36653_11_gram403_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x40a64086a68560a4a064a08364536582a04260324051824132414231823031204286a685a36554636453a6436582a05232618241 box36653_11_gram403_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x40a64086a68560a4a064a08364536582a04260324051824132414231823031204286a685 box36653_11_gram403_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x40a64086a68560a4a064a08364536582a0426032 box36653_11_gram403_run32_eq (box36653_11_gram403_run40_eq)))))

def box36653_11_gram403 : Tree 11 := .close 42 0x40a64086a68560a4a064a08364536582a04260324051824132414231823031204286a685a36554636453a6436582a0523261824142314380421032104286a685a285618464536582408153804380318082508150
private theorem box36653_11_gram403_checked : box36653_11_gram403.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram402_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram403_run (by decide +kernel)

private def box36653_11_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram402_right.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464538253a6436582a142824132414286a28564536582824142314380428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_11_gram404_run0 : Option (Grid 11) := box36653_11_gram404_run0Rows.map Grid.ofRows
private theorem box36653_11_gram404_run0_eq : (box36653_11_gram402_right.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464538253a6436582a142824132414286a28564536582824142314380428664536582408153804380318082508150)) = box36653_11_gram404_run0 := by decide +kernel

private def box36653_11_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram404_run0.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464538253a6436582a142824132414286a285645365828241423143804286))).map Grid.toRows)
private def box36653_11_gram404_run8 : Option (Grid 11) := box36653_11_gram404_run8Rows.map Grid.ofRows
private theorem box36653_11_gram404_run8_eq : (box36653_11_gram404_run0.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464538253a6436582a142824132414286a285645365828241423143804286)) = box36653_11_gram404_run8 := by decide +kernel

private def box36653_11_gram404_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram404_run8.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464538253a6436582a14282413241))).map Grid.toRows)
private def box36653_11_gram404_run16 : Option (Grid 11) := box36653_11_gram404_run16Rows.map Grid.ofRows
private theorem box36653_11_gram404_run16_eq : (box36653_11_gram404_run8.bind (run row36653Orientation.signs 8 0x218681a561a521a5a685a285618464538253a6436582a14282413241)) = box36653_11_gram404_run16 := by decide +kernel

private def box36653_11_gram404_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram404_run16.bind (run row36653Orientation.signs 6 0x218681a561a521a5a685a285))).map Grid.toRows)
private def box36653_11_gram404_run24 : Option (Grid 11) := box36653_11_gram404_run24Rows.map Grid.ofRows
private theorem box36653_11_gram404_run24_eq : (box36653_11_gram404_run16.bind (run row36653Orientation.signs 6 0x218681a561a521a5a685a285)) = box36653_11_gram404_run24 := by decide +kernel

private theorem box36653_11_gram404_run : box36653_11_gram402_right.bind (run row36653Orientation.signs 30 0x218681a561a521a5a685a285618464538253a6436582a142824132414286a28564536582824142314380428664536582408153804380318082508150) = box36653_11_gram404_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x218681a561a521a5a685a285618464538253a6436582a142824132414286a28564536582824142314380428664536582408153804380318082508150 box36653_11_gram404_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x218681a561a521a5a685a285618464538253a6436582a142824132414286a285645365828241423143804286 box36653_11_gram404_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x218681a561a521a5a685a285618464538253a6436582a14282413241 box36653_11_gram404_run16_eq (box36653_11_gram404_run24_eq)))

def box36653_11_gram404 : Tree 11 := .close 30 0x218681a561a521a5a685a285618464538253a6436582a142824132414286a28564536582824142314380428664536582408153804380318082508150
private theorem box36653_11_gram404_checked : box36653_11_gram404.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram402_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram404_run (by decide +kernel)

def box36653_11_gram402 : Tree 11 := .split 9 0x4210405154a161205310a185318081502150 0 8 (87089276379343) box36653_11_gram403 box36653_11_gram404
private theorem box36653_11_gram402_checked : box36653_11_gram402.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram398_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram402_run box36653_11_gram402_left_eq box36653_11_gram402_right_eq box36653_11_gram403_checked box36653_11_gram404_checked

def box36653_11_gram398 : Tree 11 := .split 0 0x0 0 5 (186899799350856) box36653_11_gram399 box36653_11_gram402
private theorem box36653_11_gram398_checked : box36653_11_gram398.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram388_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram398_run box36653_11_gram398_left_eq box36653_11_gram398_right_eq box36653_11_gram399_checked box36653_11_gram402_checked

def box36653_11_gram388 : Tree 11 := .split 0 0x0 5 8 (-74612961007905) box36653_11_gram389 box36653_11_gram398
private theorem box36653_11_gram388_checked : box36653_11_gram388.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram374_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram388_run box36653_11_gram388_left_eq box36653_11_gram388_right_eq box36653_11_gram389_checked box36653_11_gram398_checked

def box36653_11_gram374 : Tree 11 := .split 0 0x0 0 8 (74612961007904) box36653_11_gram375 box36653_11_gram388
private theorem box36653_11_gram374_checked : box36653_11_gram374.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram354_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram374_run box36653_11_gram374_left_eq box36653_11_gram374_right_eq box36653_11_gram375_checked box36653_11_gram388_checked

def box36653_11_gram354 : Tree 11 := .split 0 0x0 0 5 (174423483979417) box36653_11_gram355 box36653_11_gram374
theorem box36653_11_gram354_checked : box36653_11_gram354.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram353_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram354_run box36653_11_gram354_left_eq box36653_11_gram354_right_eq box36653_11_gram355_checked box36653_11_gram374_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

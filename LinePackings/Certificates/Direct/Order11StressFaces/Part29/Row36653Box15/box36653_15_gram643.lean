module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_15_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram597_right.bind (run row36653Orientation.signs 2 0x60834083))).map Grid.toRows)
private def box36653_15_gram643_run0 : Option (Grid 11) := box36653_15_gram643_run0Rows.map Grid.ofRows
private theorem box36653_15_gram643_run0_eq : (box36653_15_gram597_right.bind (run row36653Orientation.signs 2 0x60834083)) = box36653_15_gram643_run0 := by decide +kernel

private theorem box36653_15_gram643_run : box36653_15_gram597_right.bind (run row36653Orientation.signs 2 0x60834083) = box36653_15_gram643_run0 :=
  box36653_15_gram643_run0_eq

private def box36653_15_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram643_run0 0 0 5 8 (-53751889668118) false).map Grid.toRows)
private def box36653_15_gram643_left : Option (Grid 11) := box36653_15_gram643_leftRows.map Grid.ofRows
private theorem box36653_15_gram643_left_eq : splitChild? row36653Orientation.signs box36653_15_gram643_run0 0 0 5 8 (-53751889668118) false = box36653_15_gram643_left := by decide +kernel

private def box36653_15_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram643_run0 0 0 5 8 (-53751889668118) true).map Grid.toRows)
private def box36653_15_gram643_right : Option (Grid 11) := box36653_15_gram643_rightRows.map Grid.ofRows
private theorem box36653_15_gram643_right_eq : splitChild? row36653Orientation.signs box36653_15_gram643_run0 0 0 5 8 (-53751889668118) true = box36653_15_gram643_right := by decide +kernel

private theorem box36653_15_gram644_run : box36653_15_gram643_left.bind (run row36653Orientation.signs 0 0x0) = box36653_15_gram643_left :=
  run_from_zero row36653Orientation.signs 0 box36653_15_gram643_left

private def box36653_15_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram643_left 0 0 0 5 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram644_left : Option (Grid 11) := box36653_15_gram644_leftRows.map Grid.ofRows
private theorem box36653_15_gram644_left_eq : splitChild? row36653Orientation.signs box36653_15_gram643_left 0 0 0 5 (127423732327198) false = box36653_15_gram644_left := by decide +kernel

private def box36653_15_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram643_left 0 0 0 5 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram644_right : Option (Grid 11) := box36653_15_gram644_rightRows.map Grid.ofRows
private theorem box36653_15_gram644_right_eq : splitChild? row36653Orientation.signs box36653_15_gram643_left 0 0 0 5 (127423732327198) true = box36653_15_gram644_right := by decide +kernel

private def box36653_15_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram644_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_15_gram645_run0 : Option (Grid 11) := box36653_15_gram645_run0Rows.map Grid.ofRows
private theorem box36653_15_gram645_run0_eq : (box36653_15_gram644_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_15_gram645_run0 := by decide +kernel

private theorem box36653_15_gram645_run : box36653_15_gram644_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_15_gram645_run0 :=
  box36653_15_gram645_run0_eq

private def box36653_15_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram645_run0 0 0 0 8 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram645_left : Option (Grid 11) := box36653_15_gram645_leftRows.map Grid.ofRows
private theorem box36653_15_gram645_left_eq : splitChild? row36653Orientation.signs box36653_15_gram645_run0 0 0 0 8 (176538294099918) false = box36653_15_gram645_left := by decide +kernel

private def box36653_15_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram645_run0 0 0 0 8 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram645_right : Option (Grid 11) := box36653_15_gram645_rightRows.map Grid.ofRows
private theorem box36653_15_gram645_right_eq : splitChild? row36653Orientation.signs box36653_15_gram645_run0 0 0 0 8 (176538294099918) true = box36653_15_gram645_right := by decide +kernel

private def box36653_15_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram645_left.bind (run row36653Orientation.signs 6 0x438040838152438082104210))).map Grid.toRows)
private def box36653_15_gram646_run0 : Option (Grid 11) := box36653_15_gram646_run0Rows.map Grid.ofRows
private theorem box36653_15_gram646_run0_eq : (box36653_15_gram645_left.bind (run row36653Orientation.signs 6 0x438040838152438082104210)) = box36653_15_gram646_run0 := by decide +kernel

private theorem box36653_15_gram646_run : box36653_15_gram645_left.bind (run row36653Orientation.signs 6 0x438040838152438082104210) = box36653_15_gram646_run0 :=
  box36653_15_gram646_run0_eq

private def box36653_15_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram646_run0 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram646_left : Option (Grid 11) := box36653_15_gram646_leftRows.map Grid.ofRows
private theorem box36653_15_gram646_left_eq : splitChild? row36653Orientation.signs box36653_15_gram646_run0 0 0 5 8 (-78309170554478) false = box36653_15_gram646_left := by decide +kernel

private def box36653_15_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram646_run0 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram646_right : Option (Grid 11) := box36653_15_gram646_rightRows.map Grid.ofRows
private theorem box36653_15_gram646_right_eq : splitChild? row36653Orientation.signs box36653_15_gram646_run0 0 0 5 8 (-78309170554478) true = box36653_15_gram646_right := by decide +kernel

private def box36653_15_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram646_left.bind (run row36653Orientation.signs 8 0x325053a832a8a35454313120328553a8a3425380536032604286a285605253108210658231808150))).map Grid.toRows)
private def box36653_15_gram647_run0 : Option (Grid 11) := box36653_15_gram647_run0Rows.map Grid.ofRows
private theorem box36653_15_gram647_run0_eq : (box36653_15_gram646_left.bind (run row36653Orientation.signs 8 0x325053a832a8a35454313120328553a8a3425380536032604286a285605253108210658231808150)) = box36653_15_gram647_run0 := by decide +kernel

private def box36653_15_gram647_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram647_run0.bind (run row36653Orientation.signs 8 0x325053a832a8a35454313120328553a8a342538053603260))).map Grid.toRows)
private def box36653_15_gram647_run8 : Option (Grid 11) := box36653_15_gram647_run8Rows.map Grid.ofRows
private theorem box36653_15_gram647_run8_eq : (box36653_15_gram647_run0.bind (run row36653Orientation.signs 8 0x325053a832a8a35454313120328553a8a342538053603260)) = box36653_15_gram647_run8 := by decide +kernel

private def box36653_15_gram647_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram647_run8.bind (run row36653Orientation.signs 4 0x325053a832a8a354))).map Grid.toRows)
private def box36653_15_gram647_run16 : Option (Grid 11) := box36653_15_gram647_run16Rows.map Grid.ofRows
private theorem box36653_15_gram647_run16_eq : (box36653_15_gram647_run8.bind (run row36653Orientation.signs 4 0x325053a832a8a354)) = box36653_15_gram647_run16 := by decide +kernel

private theorem box36653_15_gram647_run : box36653_15_gram646_left.bind (run row36653Orientation.signs 20 0x325053a832a8a35454313120328553a8a3425380536032604286a285605253108210658231808150) = box36653_15_gram647_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x325053a832a8a35454313120328553a8a3425380536032604286a285605253108210658231808150 box36653_15_gram647_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x325053a832a8a35454313120328553a8a342538053603260 box36653_15_gram647_run8_eq (box36653_15_gram647_run16_eq))

def box36653_15_gram647 : Tree 11 := .close 20 0x325053a832a8a35454313120328553a8a3425380536032604286a285605253108210658231808150
private theorem box36653_15_gram647_checked : box36653_15_gram647.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram646_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram647_run (by decide +kernel)

private def box36653_15_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram646_right.bind (run row36653Orientation.signs 8 0x53a8a2853285a185a384508353804380821053a8a38440835310318081508152))).map Grid.toRows)
private def box36653_15_gram648_run0 : Option (Grid 11) := box36653_15_gram648_run0Rows.map Grid.ofRows
private theorem box36653_15_gram648_run0_eq : (box36653_15_gram646_right.bind (run row36653Orientation.signs 8 0x53a8a2853285a185a384508353804380821053a8a38440835310318081508152)) = box36653_15_gram648_run0 := by decide +kernel

private def box36653_15_gram648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram648_run0.bind (run row36653Orientation.signs 8 0x53a8a2853285a185a384508353804380))).map Grid.toRows)
private def box36653_15_gram648_run8 : Option (Grid 11) := box36653_15_gram648_run8Rows.map Grid.ofRows
private theorem box36653_15_gram648_run8_eq : (box36653_15_gram648_run0.bind (run row36653Orientation.signs 8 0x53a8a2853285a185a384508353804380)) = box36653_15_gram648_run8 := by decide +kernel

private theorem box36653_15_gram648_run : box36653_15_gram646_right.bind (run row36653Orientation.signs 16 0x53a8a2853285a185a384508353804380821053a8a38440835310318081508152) = box36653_15_gram648_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x53a8a2853285a185a384508353804380821053a8a38440835310318081508152 box36653_15_gram648_run0_eq (box36653_15_gram648_run8_eq)

private def box36653_15_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram648_run8 0 0 0 8 (164259653656738) false).map Grid.toRows)
private def box36653_15_gram648_left : Option (Grid 11) := box36653_15_gram648_leftRows.map Grid.ofRows
private theorem box36653_15_gram648_left_eq : splitChild? row36653Orientation.signs box36653_15_gram648_run8 0 0 0 8 (164259653656738) false = box36653_15_gram648_left := by decide +kernel

private def box36653_15_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram648_run8 0 0 0 8 (164259653656738) true).map Grid.toRows)
private def box36653_15_gram648_right : Option (Grid 11) := box36653_15_gram648_rightRows.map Grid.ofRows
private theorem box36653_15_gram648_right_eq : splitChild? row36653Orientation.signs box36653_15_gram648_run8 0 0 0 8 (164259653656738) true = box36653_15_gram648_right := by decide +kernel

private def box36653_15_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram648_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_15_gram649_run0 : Option (Grid 11) := box36653_15_gram649_run0Rows.map Grid.ofRows
private theorem box36653_15_gram649_run0_eq : (box36653_15_gram648_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_15_gram649_run0 := by decide +kernel

private theorem box36653_15_gram649_run : box36653_15_gram648_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_15_gram649_run0 :=
  box36653_15_gram649_run0_eq

def box36653_15_gram649 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_15_gram649_checked : box36653_15_gram649.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram648_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram649_run (by decide +kernel)

private def box36653_15_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram648_right.bind (run row36653Orientation.signs 8 0x83a5a385a3545431a32153804380318081502150))).map Grid.toRows)
private def box36653_15_gram650_run0 : Option (Grid 11) := box36653_15_gram650_run0Rows.map Grid.ofRows
private theorem box36653_15_gram650_run0_eq : (box36653_15_gram648_right.bind (run row36653Orientation.signs 8 0x83a5a385a3545431a32153804380318081502150)) = box36653_15_gram650_run0 := by decide +kernel

private def box36653_15_gram650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram650_run0.bind (run row36653Orientation.signs 2 0x83a5a385))).map Grid.toRows)
private def box36653_15_gram650_run8 : Option (Grid 11) := box36653_15_gram650_run8Rows.map Grid.ofRows
private theorem box36653_15_gram650_run8_eq : (box36653_15_gram650_run0.bind (run row36653Orientation.signs 2 0x83a5a385)) = box36653_15_gram650_run8 := by decide +kernel

private theorem box36653_15_gram650_run : box36653_15_gram648_right.bind (run row36653Orientation.signs 10 0x83a5a385a3545431a32153804380318081502150) = box36653_15_gram650_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x83a5a385a3545431a32153804380318081502150 box36653_15_gram650_run0_eq (box36653_15_gram650_run8_eq)

def box36653_15_gram650 : Tree 11 := .close 10 0x83a5a385a3545431a32153804380318081502150
private theorem box36653_15_gram650_checked : box36653_15_gram650.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram648_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram650_run (by decide +kernel)

def box36653_15_gram648 : Tree 11 := .split 16 0x53a8a2853285a185a384508353804380821053a8a38440835310318081508152 0 8 (164259653656738) box36653_15_gram649 box36653_15_gram650
private theorem box36653_15_gram648_checked : box36653_15_gram648.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram646_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram648_run box36653_15_gram648_left_eq box36653_15_gram648_right_eq box36653_15_gram649_checked box36653_15_gram650_checked

def box36653_15_gram646 : Tree 11 := .split 6 0x438040838152438082104210 5 8 (-78309170554478) box36653_15_gram647 box36653_15_gram648
private theorem box36653_15_gram646_checked : box36653_15_gram646.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram645_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram646_run box36653_15_gram646_left_eq box36653_15_gram646_right_eq box36653_15_gram647_checked box36653_15_gram648_checked

private def box36653_15_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram645_right.bind (run row36653Orientation.signs 8 0x20533250532053a832a8a3545431312053a832a8a3424380536032605310821042104286a28540838152605265804380318081308210))).map Grid.toRows)
private def box36653_15_gram651_run0 : Option (Grid 11) := box36653_15_gram651_run0Rows.map Grid.ofRows
private theorem box36653_15_gram651_run0_eq : (box36653_15_gram645_right.bind (run row36653Orientation.signs 8 0x20533250532053a832a8a3545431312053a832a8a3424380536032605310821042104286a28540838152605265804380318081308210)) = box36653_15_gram651_run0 := by decide +kernel

private def box36653_15_gram651_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram651_run0.bind (run row36653Orientation.signs 8 0x20533250532053a832a8a3545431312053a832a8a3424380536032605310821042104286a285))).map Grid.toRows)
private def box36653_15_gram651_run8 : Option (Grid 11) := box36653_15_gram651_run8Rows.map Grid.ofRows
private theorem box36653_15_gram651_run8_eq : (box36653_15_gram651_run0.bind (run row36653Orientation.signs 8 0x20533250532053a832a8a3545431312053a832a8a3424380536032605310821042104286a285)) = box36653_15_gram651_run8 := by decide +kernel

private def box36653_15_gram651_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram651_run8.bind (run row36653Orientation.signs 8 0x20533250532053a832a8a3545431312053a832a8a342))).map Grid.toRows)
private def box36653_15_gram651_run16 : Option (Grid 11) := box36653_15_gram651_run16Rows.map Grid.ofRows
private theorem box36653_15_gram651_run16_eq : (box36653_15_gram651_run8.bind (run row36653Orientation.signs 8 0x20533250532053a832a8a3545431312053a832a8a342)) = box36653_15_gram651_run16 := by decide +kernel

private def box36653_15_gram651_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram651_run16.bind (run row36653Orientation.signs 3 0x205332505320))).map Grid.toRows)
private def box36653_15_gram651_run24 : Option (Grid 11) := box36653_15_gram651_run24Rows.map Grid.ofRows
private theorem box36653_15_gram651_run24_eq : (box36653_15_gram651_run16.bind (run row36653Orientation.signs 3 0x205332505320)) = box36653_15_gram651_run24 := by decide +kernel

private theorem box36653_15_gram651_run : box36653_15_gram645_right.bind (run row36653Orientation.signs 27 0x20533250532053a832a8a3545431312053a832a8a3424380536032605310821042104286a28540838152605265804380318081308210) = box36653_15_gram651_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x20533250532053a832a8a3545431312053a832a8a3424380536032605310821042104286a28540838152605265804380318081308210 box36653_15_gram651_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x20533250532053a832a8a3545431312053a832a8a3424380536032605310821042104286a285 box36653_15_gram651_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x20533250532053a832a8a3545431312053a832a8a342 box36653_15_gram651_run16_eq (box36653_15_gram651_run24_eq)))

def box36653_15_gram651 : Tree 11 := .close 27 0x20533250532053a832a8a3545431312053a832a8a3424380536032605310821042104286a28540838152605265804380318081308210
private theorem box36653_15_gram651_checked : box36653_15_gram651.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram645_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram651_run (by decide +kernel)

def box36653_15_gram645 : Tree 11 := .split 1 0x2150 0 8 (176538294099918) box36653_15_gram646 box36653_15_gram651
private theorem box36653_15_gram645_checked : box36653_15_gram645.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram644_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram645_run box36653_15_gram645_left_eq box36653_15_gram645_right_eq box36653_15_gram646_checked box36653_15_gram651_checked

private def box36653_15_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram644_right.bind (run row36653Orientation.signs 3 0x813040512150))).map Grid.toRows)
private def box36653_15_gram652_run0 : Option (Grid 11) := box36653_15_gram652_run0Rows.map Grid.ofRows
private theorem box36653_15_gram652_run0_eq : (box36653_15_gram644_right.bind (run row36653Orientation.signs 3 0x813040512150)) = box36653_15_gram652_run0 := by decide +kernel

private theorem box36653_15_gram652_run : box36653_15_gram644_right.bind (run row36653Orientation.signs 3 0x813040512150) = box36653_15_gram652_run0 :=
  box36653_15_gram652_run0_eq

private def box36653_15_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram652_run0 0 0 0 8 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram652_left : Option (Grid 11) := box36653_15_gram652_leftRows.map Grid.ofRows
private theorem box36653_15_gram652_left_eq : splitChild? row36653Orientation.signs box36653_15_gram652_run0 0 0 0 8 (176538294099918) false = box36653_15_gram652_left := by decide +kernel

private def box36653_15_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram652_run0 0 0 0 8 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram652_right : Option (Grid 11) := box36653_15_gram652_rightRows.map Grid.ofRows
private theorem box36653_15_gram652_right_eq : splitChild? row36653Orientation.signs box36653_15_gram652_run0 0 0 0 8 (176538294099918) true = box36653_15_gram652_right := by decide +kernel

private def box36653_15_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram652_left.bind (run row36653Orientation.signs 4 0xa384438040834380))).map Grid.toRows)
private def box36653_15_gram653_run0 : Option (Grid 11) := box36653_15_gram653_run0Rows.map Grid.ofRows
private theorem box36653_15_gram653_run0_eq : (box36653_15_gram652_left.bind (run row36653Orientation.signs 4 0xa384438040834380)) = box36653_15_gram653_run0 := by decide +kernel

private theorem box36653_15_gram653_run : box36653_15_gram652_left.bind (run row36653Orientation.signs 4 0xa384438040834380) = box36653_15_gram653_run0 :=
  box36653_15_gram653_run0_eq

private def box36653_15_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram653_run0 0 0 5 8 (-78309170554478) false).map Grid.toRows)
private def box36653_15_gram653_left : Option (Grid 11) := box36653_15_gram653_leftRows.map Grid.ofRows
private theorem box36653_15_gram653_left_eq : splitChild? row36653Orientation.signs box36653_15_gram653_run0 0 0 5 8 (-78309170554478) false = box36653_15_gram653_left := by decide +kernel

private def box36653_15_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram653_run0 0 0 5 8 (-78309170554478) true).map Grid.toRows)
private def box36653_15_gram653_right : Option (Grid 11) := box36653_15_gram653_rightRows.map Grid.ofRows
private theorem box36653_15_gram653_right_eq : splitChild? row36653Orientation.signs box36653_15_gram653_run0 0 0 5 8 (-78309170554478) true = box36653_15_gram653_right := by decide +kernel

private def box36653_15_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram653_left.bind (run row36653Orientation.signs 8 0x5032325053a8a3853251315053a8a354543153603260652053a86052658031808150))).map Grid.toRows)
private def box36653_15_gram654_run0 : Option (Grid 11) := box36653_15_gram654_run0Rows.map Grid.ofRows
private theorem box36653_15_gram654_run0_eq : (box36653_15_gram653_left.bind (run row36653Orientation.signs 8 0x5032325053a8a3853251315053a8a354543153603260652053a86052658031808150)) = box36653_15_gram654_run0 := by decide +kernel

private def box36653_15_gram654_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram654_run0.bind (run row36653Orientation.signs 8 0x5032325053a8a3853251315053a8a3545431))).map Grid.toRows)
private def box36653_15_gram654_run8 : Option (Grid 11) := box36653_15_gram654_run8Rows.map Grid.ofRows
private theorem box36653_15_gram654_run8_eq : (box36653_15_gram654_run0.bind (run row36653Orientation.signs 8 0x5032325053a8a3853251315053a8a3545431)) = box36653_15_gram654_run8 := by decide +kernel

private def box36653_15_gram654_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram654_run8.bind (run row36653Orientation.signs 1 0x5032))).map Grid.toRows)
private def box36653_15_gram654_run16 : Option (Grid 11) := box36653_15_gram654_run16Rows.map Grid.ofRows
private theorem box36653_15_gram654_run16_eq : (box36653_15_gram654_run8.bind (run row36653Orientation.signs 1 0x5032)) = box36653_15_gram654_run16 := by decide +kernel

private theorem box36653_15_gram654_run : box36653_15_gram653_left.bind (run row36653Orientation.signs 17 0x5032325053a8a3853251315053a8a354543153603260652053a86052658031808150) = box36653_15_gram654_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x5032325053a8a3853251315053a8a354543153603260652053a86052658031808150 box36653_15_gram654_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x5032325053a8a3853251315053a8a3545431 box36653_15_gram654_run8_eq (box36653_15_gram654_run16_eq))

def box36653_15_gram654 : Tree 11 := .close 17 0x5032325053a8a3853251315053a8a354543153603260652053a86052658031808150
private theorem box36653_15_gram654_checked : box36653_15_gram654.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram653_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram654_run (by decide +kernel)

private def box36653_15_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram653_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_15_gram655_run0 : Option (Grid 11) := box36653_15_gram655_run0Rows.map Grid.ofRows
private theorem box36653_15_gram655_run0_eq : (box36653_15_gram653_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_15_gram655_run0 := by decide +kernel

private theorem box36653_15_gram655_run : box36653_15_gram653_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_15_gram655_run0 :=
  box36653_15_gram655_run0_eq

private def box36653_15_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram655_run0 0 0 0 5 (139702372770378) false).map Grid.toRows)
private def box36653_15_gram655_left : Option (Grid 11) := box36653_15_gram655_leftRows.map Grid.ofRows
private theorem box36653_15_gram655_left_eq : splitChild? row36653Orientation.signs box36653_15_gram655_run0 0 0 0 5 (139702372770378) false = box36653_15_gram655_left := by decide +kernel

private def box36653_15_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram655_run0 0 0 0 5 (139702372770378) true).map Grid.toRows)
private def box36653_15_gram655_right : Option (Grid 11) := box36653_15_gram655_rightRows.map Grid.ofRows
private theorem box36653_15_gram655_right_eq : splitChild? row36653Orientation.signs box36653_15_gram655_run0 0 0 0 5 (139702372770378) true = box36653_15_gram655_right := by decide +kernel

private def box36653_15_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram655_left.bind (run row36653Orientation.signs 6 0x835053a8a354538053405410))).map Grid.toRows)
private def box36653_15_gram656_run0 : Option (Grid 11) := box36653_15_gram656_run0Rows.map Grid.ofRows
private theorem box36653_15_gram656_run0_eq : (box36653_15_gram655_left.bind (run row36653Orientation.signs 6 0x835053a8a354538053405410)) = box36653_15_gram656_run0 := by decide +kernel

private theorem box36653_15_gram656_run : box36653_15_gram655_left.bind (run row36653Orientation.signs 6 0x835053a8a354538053405410) = box36653_15_gram656_run0 :=
  box36653_15_gram656_run0_eq

def box36653_15_gram656 : Tree 11 := .close 6 0x835053a8a354538053405410
private theorem box36653_15_gram656_checked : box36653_15_gram656.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram655_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram656_run (by decide +kernel)

private def box36653_15_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram655_right.bind (run row36653Orientation.signs 8 0x54315460436031606350652053204086645340536143615260523251543143803150653053a8a35431805360643065206052405165805410))).map Grid.toRows)
private def box36653_15_gram657_run0 : Option (Grid 11) := box36653_15_gram657_run0Rows.map Grid.ofRows
private theorem box36653_15_gram657_run0_eq : (box36653_15_gram655_right.bind (run row36653Orientation.signs 8 0x54315460436031606350652053204086645340536143615260523251543143803150653053a8a35431805360643065206052405165805410)) = box36653_15_gram657_run0 := by decide +kernel

private def box36653_15_gram657_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram657_run0.bind (run row36653Orientation.signs 8 0x54315460436031606350652053204086645340536143615260523251543143803150653053a8a354))).map Grid.toRows)
private def box36653_15_gram657_run8 : Option (Grid 11) := box36653_15_gram657_run8Rows.map Grid.ofRows
private theorem box36653_15_gram657_run8_eq : (box36653_15_gram657_run0.bind (run row36653Orientation.signs 8 0x54315460436031606350652053204086645340536143615260523251543143803150653053a8a354)) = box36653_15_gram657_run8 := by decide +kernel

private def box36653_15_gram657_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram657_run8.bind (run row36653Orientation.signs 8 0x543154604360316063506520532040866453405361436152))).map Grid.toRows)
private def box36653_15_gram657_run16 : Option (Grid 11) := box36653_15_gram657_run16Rows.map Grid.ofRows
private theorem box36653_15_gram657_run16_eq : (box36653_15_gram657_run8.bind (run row36653Orientation.signs 8 0x543154604360316063506520532040866453405361436152)) = box36653_15_gram657_run16 := by decide +kernel

private def box36653_15_gram657_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram657_run16.bind (run row36653Orientation.signs 4 0x5431546043603160))).map Grid.toRows)
private def box36653_15_gram657_run24 : Option (Grid 11) := box36653_15_gram657_run24Rows.map Grid.ofRows
private theorem box36653_15_gram657_run24_eq : (box36653_15_gram657_run16.bind (run row36653Orientation.signs 4 0x5431546043603160)) = box36653_15_gram657_run24 := by decide +kernel

private theorem box36653_15_gram657_run : box36653_15_gram655_right.bind (run row36653Orientation.signs 28 0x54315460436031606350652053204086645340536143615260523251543143803150653053a8a35431805360643065206052405165805410) = box36653_15_gram657_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x54315460436031606350652053204086645340536143615260523251543143803150653053a8a35431805360643065206052405165805410 box36653_15_gram657_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x54315460436031606350652053204086645340536143615260523251543143803150653053a8a354 box36653_15_gram657_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x543154604360316063506520532040866453405361436152 box36653_15_gram657_run16_eq (box36653_15_gram657_run24_eq)))

def box36653_15_gram657 : Tree 11 := .close 28 0x54315460436031606350652053204086645340536143615260523251543143803150653053a8a35431805360643065206052405165805410
private theorem box36653_15_gram657_checked : box36653_15_gram657.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram655_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram657_run (by decide +kernel)

def box36653_15_gram655 : Tree 11 := .split 1 0x53a8 0 5 (139702372770378) box36653_15_gram656 box36653_15_gram657
private theorem box36653_15_gram655_checked : box36653_15_gram655.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram653_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram655_run box36653_15_gram655_left_eq box36653_15_gram655_right_eq box36653_15_gram656_checked box36653_15_gram657_checked

def box36653_15_gram653 : Tree 11 := .split 4 0xa384438040834380 5 8 (-78309170554478) box36653_15_gram654 box36653_15_gram655
private theorem box36653_15_gram653_checked : box36653_15_gram653.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram652_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram653_run box36653_15_gram653_left_eq box36653_15_gram653_right_eq box36653_15_gram654_checked box36653_15_gram655_checked

private def box36653_15_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram652_right.bind (run row36653Orientation.signs 8 0x316553a461848164a453645381536153614354318160316065205320651043856184a354815361536052653164315431438032608160316032505320612053a832a8a2856184a354406381526052a34264314380318053608260326081606150652061205410421053a84286a285a38440836052658043808210))).map Grid.toRows)
private def box36653_15_gram658_run0 : Option (Grid 11) := box36653_15_gram658_run0Rows.map Grid.ofRows
private theorem box36653_15_gram658_run0_eq : (box36653_15_gram652_right.bind (run row36653Orientation.signs 8 0x316553a461848164a453645381536153614354318160316065205320651043856184a354815361536052653164315431438032608160316032505320612053a832a8a2856184a354406381526052a34264314380318053608260326081606150652061205410421053a84286a285a38440836052658043808210)) = box36653_15_gram658_run0 := by decide +kernel

private def box36653_15_gram658_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram658_run0.bind (run row36653Orientation.signs 8 0x316553a461848164a453645381536153614354318160316065205320651043856184a354815361536052653164315431438032608160316032505320612053a832a8a2856184a354406381526052a34264314380318053608260326081606150652061205410421053a8))).map Grid.toRows)
private def box36653_15_gram658_run8 : Option (Grid 11) := box36653_15_gram658_run8Rows.map Grid.ofRows
private theorem box36653_15_gram658_run8_eq : (box36653_15_gram658_run0.bind (run row36653Orientation.signs 8 0x316553a461848164a453645381536153614354318160316065205320651043856184a354815361536052653164315431438032608160316032505320612053a832a8a2856184a354406381526052a34264314380318053608260326081606150652061205410421053a8)) = box36653_15_gram658_run8 := by decide +kernel

private def box36653_15_gram658_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram658_run8.bind (run row36653Orientation.signs 8 0x316553a461848164a453645381536153614354318160316065205320651043856184a354815361536052653164315431438032608160316032505320612053a832a8a2856184a354406381526052a34264314380318053608260))).map Grid.toRows)
private def box36653_15_gram658_run16 : Option (Grid 11) := box36653_15_gram658_run16Rows.map Grid.ofRows
private theorem box36653_15_gram658_run16_eq : (box36653_15_gram658_run8.bind (run row36653Orientation.signs 8 0x316553a461848164a453645381536153614354318160316065205320651043856184a354815361536052653164315431438032608160316032505320612053a832a8a2856184a354406381526052a34264314380318053608260)) = box36653_15_gram658_run16 := by decide +kernel

private def box36653_15_gram658_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram658_run16.bind (run row36653Orientation.signs 8 0x316553a461848164a453645381536153614354318160316065205320651043856184a354815361536052653164315431438032608160316032505320612053a832a8a2856184a3544063))).map Grid.toRows)
private def box36653_15_gram658_run24 : Option (Grid 11) := box36653_15_gram658_run24Rows.map Grid.ofRows
private theorem box36653_15_gram658_run24_eq : (box36653_15_gram658_run16.bind (run row36653Orientation.signs 8 0x316553a461848164a453645381536153614354318160316065205320651043856184a354815361536052653164315431438032608160316032505320612053a832a8a2856184a3544063)) = box36653_15_gram658_run24 := by decide +kernel

private def box36653_15_gram658_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram658_run24.bind (run row36653Orientation.signs 8 0x316553a461848164a453645381536153614354318160316065205320651043856184a35481536153605265316431543143803260816031603250))).map Grid.toRows)
private def box36653_15_gram658_run32 : Option (Grid 11) := box36653_15_gram658_run32Rows.map Grid.ofRows
private theorem box36653_15_gram658_run32_eq : (box36653_15_gram658_run24.bind (run row36653Orientation.signs 8 0x316553a461848164a453645381536153614354318160316065205320651043856184a35481536153605265316431543143803260816031603250)) = box36653_15_gram658_run32 := by decide +kernel

private def box36653_15_gram658_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram658_run32.bind (run row36653Orientation.signs 8 0x316553a461848164a453645381536153614354318160316065205320651043856184a354815361536052))).map Grid.toRows)
private def box36653_15_gram658_run40 : Option (Grid 11) := box36653_15_gram658_run40Rows.map Grid.ofRows
private theorem box36653_15_gram658_run40_eq : (box36653_15_gram658_run32.bind (run row36653Orientation.signs 8 0x316553a461848164a453645381536153614354318160316065205320651043856184a354815361536052)) = box36653_15_gram658_run40 := by decide +kernel

private def box36653_15_gram658_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram658_run40.bind (run row36653Orientation.signs 8 0x316553a461848164a45364538153615361435431816031606520))).map Grid.toRows)
private def box36653_15_gram658_run48 : Option (Grid 11) := box36653_15_gram658_run48Rows.map Grid.ofRows
private theorem box36653_15_gram658_run48_eq : (box36653_15_gram658_run40.bind (run row36653Orientation.signs 8 0x316553a461848164a45364538153615361435431816031606520)) = box36653_15_gram658_run48 := by decide +kernel

private def box36653_15_gram658_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram658_run48.bind (run row36653Orientation.signs 5 0x316553a461848164a453))).map Grid.toRows)
private def box36653_15_gram658_run56 : Option (Grid 11) := box36653_15_gram658_run56Rows.map Grid.ofRows
private theorem box36653_15_gram658_run56_eq : (box36653_15_gram658_run48.bind (run row36653Orientation.signs 5 0x316553a461848164a453)) = box36653_15_gram658_run56 := by decide +kernel

private theorem box36653_15_gram658_run : box36653_15_gram652_right.bind (run row36653Orientation.signs 61 0x316553a461848164a453645381536153614354318160316065205320651043856184a354815361536052653164315431438032608160316032505320612053a832a8a2856184a354406381526052a34264314380318053608260326081606150652061205410421053a84286a285a38440836052658043808210) = box36653_15_gram658_run56 :=
  run_from_eq row36653Orientation.signs 8 53 0x316553a461848164a453645381536153614354318160316065205320651043856184a354815361536052653164315431438032608160316032505320612053a832a8a2856184a354406381526052a34264314380318053608260326081606150652061205410421053a84286a285a38440836052658043808210 box36653_15_gram658_run0_eq (run_from_eq row36653Orientation.signs 8 45 0x316553a461848164a453645381536153614354318160316065205320651043856184a354815361536052653164315431438032608160316032505320612053a832a8a2856184a354406381526052a34264314380318053608260326081606150652061205410421053a8 box36653_15_gram658_run8_eq (run_from_eq row36653Orientation.signs 8 37 0x316553a461848164a453645381536153614354318160316065205320651043856184a354815361536052653164315431438032608160316032505320612053a832a8a2856184a354406381526052a34264314380318053608260 box36653_15_gram658_run16_eq (run_from_eq row36653Orientation.signs 8 29 0x316553a461848164a453645381536153614354318160316065205320651043856184a354815361536052653164315431438032608160316032505320612053a832a8a2856184a3544063 box36653_15_gram658_run24_eq (run_from_eq row36653Orientation.signs 8 21 0x316553a461848164a453645381536153614354318160316065205320651043856184a35481536153605265316431543143803260816031603250 box36653_15_gram658_run32_eq (run_from_eq row36653Orientation.signs 8 13 0x316553a461848164a453645381536153614354318160316065205320651043856184a354815361536052 box36653_15_gram658_run40_eq (run_from_eq row36653Orientation.signs 8 5 0x316553a461848164a45364538153615361435431816031606520 box36653_15_gram658_run48_eq (box36653_15_gram658_run56_eq)))))))

def box36653_15_gram658 : Tree 11 := .close 61 0x316553a461848164a453645381536153614354318160316065205320651043856184a354815361536052653164315431438032608160316032505320612053a832a8a2856184a354406381526052a34264314380318053608260326081606150652061205410421053a84286a285a38440836052658043808210
private theorem box36653_15_gram658_checked : box36653_15_gram658.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram652_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram658_run (by decide +kernel)

def box36653_15_gram652 : Tree 11 := .split 3 0x813040512150 0 8 (176538294099918) box36653_15_gram653 box36653_15_gram658
private theorem box36653_15_gram652_checked : box36653_15_gram652.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram644_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram652_run box36653_15_gram652_left_eq box36653_15_gram652_right_eq box36653_15_gram653_checked box36653_15_gram658_checked

def box36653_15_gram644 : Tree 11 := .split 0 0x0 0 5 (127423732327198) box36653_15_gram645 box36653_15_gram652
private theorem box36653_15_gram644_checked : box36653_15_gram644.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram643_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram644_run box36653_15_gram644_left_eq box36653_15_gram644_right_eq box36653_15_gram645_checked box36653_15_gram652_checked

private def box36653_15_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram643_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_15_gram659_run0 : Option (Grid 11) := box36653_15_gram659_run0Rows.map Grid.ofRows
private theorem box36653_15_gram659_run0_eq : (box36653_15_gram643_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_15_gram659_run0 := by decide +kernel

private theorem box36653_15_gram659_run : box36653_15_gram643_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_15_gram659_run0 :=
  box36653_15_gram659_run0_eq

private def box36653_15_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram659_run0 0 0 0 5 (127423732327198) false).map Grid.toRows)
private def box36653_15_gram659_left : Option (Grid 11) := box36653_15_gram659_leftRows.map Grid.ofRows
private theorem box36653_15_gram659_left_eq : splitChild? row36653Orientation.signs box36653_15_gram659_run0 0 0 0 5 (127423732327198) false = box36653_15_gram659_left := by decide +kernel

private def box36653_15_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram659_run0 0 0 0 5 (127423732327198) true).map Grid.toRows)
private def box36653_15_gram659_right : Option (Grid 11) := box36653_15_gram659_rightRows.map Grid.ofRows
private theorem box36653_15_gram659_right_eq : splitChild? row36653Orientation.signs box36653_15_gram659_run0 0 0 0 5 (127423732327198) true = box36653_15_gram659_right := by decide +kernel

private def box36653_15_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram659_left.bind (run row36653Orientation.signs 4 0x8152821021505320))).map Grid.toRows)
private def box36653_15_gram660_run0 : Option (Grid 11) := box36653_15_gram660_run0Rows.map Grid.ofRows
private theorem box36653_15_gram660_run0_eq : (box36653_15_gram659_left.bind (run row36653Orientation.signs 4 0x8152821021505320)) = box36653_15_gram660_run0 := by decide +kernel

private theorem box36653_15_gram660_run : box36653_15_gram659_left.bind (run row36653Orientation.signs 4 0x8152821021505320) = box36653_15_gram660_run0 :=
  box36653_15_gram660_run0_eq

private def box36653_15_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram660_run0 0 0 0 8 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram660_left : Option (Grid 11) := box36653_15_gram660_leftRows.map Grid.ofRows
private theorem box36653_15_gram660_left_eq : splitChild? row36653Orientation.signs box36653_15_gram660_run0 0 0 0 8 (176538294099918) false = box36653_15_gram660_left := by decide +kernel

private def box36653_15_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram660_run0 0 0 0 8 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram660_right : Option (Grid 11) := box36653_15_gram660_rightRows.map Grid.ofRows
private theorem box36653_15_gram660_right_eq : splitChild? row36653Orientation.signs box36653_15_gram660_run0 0 0 0 8 (176538294099918) true = box36653_15_gram660_right := by decide +kernel

private def box36653_15_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram660_left.bind (run row36653Orientation.signs 2 0x40834380))).map Grid.toRows)
private def box36653_15_gram661_run0 : Option (Grid 11) := box36653_15_gram661_run0Rows.map Grid.ofRows
private theorem box36653_15_gram661_run0_eq : (box36653_15_gram660_left.bind (run row36653Orientation.signs 2 0x40834380)) = box36653_15_gram661_run0 := by decide +kernel

private theorem box36653_15_gram661_run : box36653_15_gram660_left.bind (run row36653Orientation.signs 2 0x40834380) = box36653_15_gram661_run0 :=
  box36653_15_gram661_run0_eq

private def box36653_15_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram661_run0 0 0 5 8 (-29194608781758) false).map Grid.toRows)
private def box36653_15_gram661_left : Option (Grid 11) := box36653_15_gram661_leftRows.map Grid.ofRows
private theorem box36653_15_gram661_left_eq : splitChild? row36653Orientation.signs box36653_15_gram661_run0 0 0 5 8 (-29194608781758) false = box36653_15_gram661_left := by decide +kernel

private def box36653_15_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram661_run0 0 0 5 8 (-29194608781758) true).map Grid.toRows)
private def box36653_15_gram661_right : Option (Grid 11) := box36653_15_gram661_rightRows.map Grid.ofRows
private theorem box36653_15_gram661_right_eq : splitChild? row36653Orientation.signs box36653_15_gram661_run0 0 0 5 8 (-29194608781758) true = box36653_15_gram661_right := by decide +kernel

private def box36653_15_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram661_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_15_gram662_run0 : Option (Grid 11) := box36653_15_gram662_run0Rows.map Grid.ofRows
private theorem box36653_15_gram662_run0_eq : (box36653_15_gram661_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_15_gram662_run0 := by decide +kernel

private theorem box36653_15_gram662_run : box36653_15_gram661_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_15_gram662_run0 :=
  box36653_15_gram662_run0_eq

def box36653_15_gram662 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_15_gram662_checked : box36653_15_gram662.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram661_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram662_run (by decide +kernel)

private def box36653_15_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram661_right.bind (run row36653Orientation.signs 8 0x8053504154a053a4a354a054a043a05240514380541054a853a8a385a285405154805380))).map Grid.toRows)
private def box36653_15_gram663_run0 : Option (Grid 11) := box36653_15_gram663_run0Rows.map Grid.ofRows
private theorem box36653_15_gram663_run0_eq : (box36653_15_gram661_right.bind (run row36653Orientation.signs 8 0x8053504154a053a4a354a054a043a05240514380541054a853a8a385a285405154805380)) = box36653_15_gram663_run0 := by decide +kernel

private def box36653_15_gram663_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram663_run0.bind (run row36653Orientation.signs 8 0x8053504154a053a4a354a054a043a05240514380))).map Grid.toRows)
private def box36653_15_gram663_run8 : Option (Grid 11) := box36653_15_gram663_run8Rows.map Grid.ofRows
private theorem box36653_15_gram663_run8_eq : (box36653_15_gram663_run0.bind (run row36653Orientation.signs 8 0x8053504154a053a4a354a054a043a05240514380)) = box36653_15_gram663_run8 := by decide +kernel

private def box36653_15_gram663_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram663_run8.bind (run row36653Orientation.signs 2 0x80535041))).map Grid.toRows)
private def box36653_15_gram663_run16 : Option (Grid 11) := box36653_15_gram663_run16Rows.map Grid.ofRows
private theorem box36653_15_gram663_run16_eq : (box36653_15_gram663_run8.bind (run row36653Orientation.signs 2 0x80535041)) = box36653_15_gram663_run16 := by decide +kernel

private theorem box36653_15_gram663_run : box36653_15_gram661_right.bind (run row36653Orientation.signs 18 0x8053504154a053a4a354a054a043a05240514380541054a853a8a385a285405154805380) = box36653_15_gram663_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x8053504154a053a4a354a054a043a05240514380541054a853a8a385a285405154805380 box36653_15_gram663_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x8053504154a053a4a354a054a043a05240514380 box36653_15_gram663_run8_eq (box36653_15_gram663_run16_eq))

def box36653_15_gram663 : Tree 11 := .close 18 0x8053504154a053a4a354a054a043a05240514380541054a853a8a385a285405154805380
private theorem box36653_15_gram663_checked : box36653_15_gram663.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram661_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram663_run (by decide +kernel)

def box36653_15_gram661 : Tree 11 := .split 2 0x40834380 5 8 (-29194608781758) box36653_15_gram662 box36653_15_gram663
private theorem box36653_15_gram661_checked : box36653_15_gram661.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram660_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram661_run box36653_15_gram661_left_eq box36653_15_gram661_right_eq box36653_15_gram662_checked box36653_15_gram663_checked

private def box36653_15_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram660_right.bind (run row36653Orientation.signs 8 0x438554104083438554104083438554104083438053603260608340836582438031808210))).map Grid.toRows)
private def box36653_15_gram664_run0 : Option (Grid 11) := box36653_15_gram664_run0Rows.map Grid.ofRows
private theorem box36653_15_gram664_run0_eq : (box36653_15_gram660_right.bind (run row36653Orientation.signs 8 0x438554104083438554104083438554104083438053603260608340836582438031808210)) = box36653_15_gram664_run0 := by decide +kernel

private def box36653_15_gram664_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram664_run0.bind (run row36653Orientation.signs 8 0x4385541040834385541040834385541040834380))).map Grid.toRows)
private def box36653_15_gram664_run8 : Option (Grid 11) := box36653_15_gram664_run8Rows.map Grid.ofRows
private theorem box36653_15_gram664_run8_eq : (box36653_15_gram664_run0.bind (run row36653Orientation.signs 8 0x4385541040834385541040834385541040834380)) = box36653_15_gram664_run8 := by decide +kernel

private def box36653_15_gram664_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram664_run8.bind (run row36653Orientation.signs 2 0x43855410))).map Grid.toRows)
private def box36653_15_gram664_run16 : Option (Grid 11) := box36653_15_gram664_run16Rows.map Grid.ofRows
private theorem box36653_15_gram664_run16_eq : (box36653_15_gram664_run8.bind (run row36653Orientation.signs 2 0x43855410)) = box36653_15_gram664_run16 := by decide +kernel

private theorem box36653_15_gram664_run : box36653_15_gram660_right.bind (run row36653Orientation.signs 18 0x438554104083438554104083438554104083438053603260608340836582438031808210) = box36653_15_gram664_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x438554104083438554104083438554104083438053603260608340836582438031808210 box36653_15_gram664_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x4385541040834385541040834385541040834380 box36653_15_gram664_run8_eq (box36653_15_gram664_run16_eq))

private def box36653_15_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram664_run16 0 0 5 8 (-29194608781758) false).map Grid.toRows)
private def box36653_15_gram664_left : Option (Grid 11) := box36653_15_gram664_leftRows.map Grid.ofRows
private theorem box36653_15_gram664_left_eq : splitChild? row36653Orientation.signs box36653_15_gram664_run16 0 0 5 8 (-29194608781758) false = box36653_15_gram664_left := by decide +kernel

private def box36653_15_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram664_run16 0 0 5 8 (-29194608781758) true).map Grid.toRows)
private def box36653_15_gram664_right : Option (Grid 11) := box36653_15_gram664_rightRows.map Grid.ofRows
private theorem box36653_15_gram664_right_eq : splitChild? row36653Orientation.signs box36653_15_gram664_run16 0 0 5 8 (-29194608781758) true = box36653_15_gram664_right := by decide +kernel

private def box36653_15_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram664_left.bind (run row36653Orientation.signs 8 0x8530532053a8328553a4a35450835431536063503150653053a84385a384))).map Grid.toRows)
private def box36653_15_gram665_run0 : Option (Grid 11) := box36653_15_gram665_run0Rows.map Grid.ofRows
private theorem box36653_15_gram665_run0_eq : (box36653_15_gram664_left.bind (run row36653Orientation.signs 8 0x8530532053a8328553a4a35450835431536063503150653053a84385a384)) = box36653_15_gram665_run0 := by decide +kernel

private def box36653_15_gram665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram665_run0.bind (run row36653Orientation.signs 7 0x8530532053a8328553a4a3545083))).map Grid.toRows)
private def box36653_15_gram665_run8 : Option (Grid 11) := box36653_15_gram665_run8Rows.map Grid.ofRows
private theorem box36653_15_gram665_run8_eq : (box36653_15_gram665_run0.bind (run row36653Orientation.signs 7 0x8530532053a8328553a4a3545083)) = box36653_15_gram665_run8 := by decide +kernel

private theorem box36653_15_gram665_run : box36653_15_gram664_left.bind (run row36653Orientation.signs 15 0x8530532053a8328553a4a35450835431536063503150653053a84385a384) = box36653_15_gram665_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x8530532053a8328553a4a35450835431536063503150653053a84385a384 box36653_15_gram665_run0_eq (box36653_15_gram665_run8_eq)

def box36653_15_gram665 : Tree 11 := .close 15 0x8530532053a8328553a4a35450835431536063503150653053a84385a384
private theorem box36653_15_gram665_checked : box36653_15_gram665.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram664_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram665_run (by decide +kernel)

private def box36653_15_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram664_right.bind (run row36653Orientation.signs 8 0x40a5a0434051541054a8a3854385a0854085))).map Grid.toRows)
private def box36653_15_gram666_run0 : Option (Grid 11) := box36653_15_gram666_run0Rows.map Grid.ofRows
private theorem box36653_15_gram666_run0_eq : (box36653_15_gram664_right.bind (run row36653Orientation.signs 8 0x40a5a0434051541054a8a3854385a0854085)) = box36653_15_gram666_run0 := by decide +kernel

private def box36653_15_gram666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram666_run0.bind (run row36653Orientation.signs 1 0x40a5))).map Grid.toRows)
private def box36653_15_gram666_run8 : Option (Grid 11) := box36653_15_gram666_run8Rows.map Grid.ofRows
private theorem box36653_15_gram666_run8_eq : (box36653_15_gram666_run0.bind (run row36653Orientation.signs 1 0x40a5)) = box36653_15_gram666_run8 := by decide +kernel

private theorem box36653_15_gram666_run : box36653_15_gram664_right.bind (run row36653Orientation.signs 9 0x40a5a0434051541054a8a3854385a0854085) = box36653_15_gram666_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x40a5a0434051541054a8a3854385a0854085 box36653_15_gram666_run0_eq (box36653_15_gram666_run8_eq)

def box36653_15_gram666 : Tree 11 := .close 9 0x40a5a0434051541054a8a3854385a0854085
private theorem box36653_15_gram666_checked : box36653_15_gram666.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram664_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram666_run (by decide +kernel)

def box36653_15_gram664 : Tree 11 := .split 18 0x438554104083438554104083438554104083438053603260608340836582438031808210 5 8 (-29194608781758) box36653_15_gram665 box36653_15_gram666
private theorem box36653_15_gram664_checked : box36653_15_gram664.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram660_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram664_run box36653_15_gram664_left_eq box36653_15_gram664_right_eq box36653_15_gram665_checked box36653_15_gram666_checked

def box36653_15_gram660 : Tree 11 := .split 4 0x8152821021505320 0 8 (176538294099918) box36653_15_gram661 box36653_15_gram664
private theorem box36653_15_gram660_checked : box36653_15_gram660.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram659_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram660_run box36653_15_gram660_left_eq box36653_15_gram660_right_eq box36653_15_gram661_checked box36653_15_gram664_checked

private def box36653_15_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram659_right.bind (run row36653Orientation.signs 3 0x821040512150))).map Grid.toRows)
private def box36653_15_gram667_run0 : Option (Grid 11) := box36653_15_gram667_run0Rows.map Grid.ofRows
private theorem box36653_15_gram667_run0_eq : (box36653_15_gram659_right.bind (run row36653Orientation.signs 3 0x821040512150)) = box36653_15_gram667_run0 := by decide +kernel

private theorem box36653_15_gram667_run : box36653_15_gram659_right.bind (run row36653Orientation.signs 3 0x821040512150) = box36653_15_gram667_run0 :=
  box36653_15_gram667_run0_eq

private def box36653_15_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram667_run0 0 0 5 8 (-29194608781758) false).map Grid.toRows)
private def box36653_15_gram667_left : Option (Grid 11) := box36653_15_gram667_leftRows.map Grid.ofRows
private theorem box36653_15_gram667_left_eq : splitChild? row36653Orientation.signs box36653_15_gram667_run0 0 0 5 8 (-29194608781758) false = box36653_15_gram667_left := by decide +kernel

private def box36653_15_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram667_run0 0 0 5 8 (-29194608781758) true).map Grid.toRows)
private def box36653_15_gram667_right : Option (Grid 11) := box36653_15_gram667_rightRows.map Grid.ofRows
private theorem box36653_15_gram667_right_eq : splitChild? row36653Orientation.signs box36653_15_gram667_run0 0 0 5 8 (-29194608781758) true = box36653_15_gram667_right := by decide +kernel

private def box36653_15_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram667_left.bind (run row36653Orientation.signs 6 0x4083a0524380a28581528052))).map Grid.toRows)
private def box36653_15_gram668_run0 : Option (Grid 11) := box36653_15_gram668_run0Rows.map Grid.ofRows
private theorem box36653_15_gram668_run0_eq : (box36653_15_gram667_left.bind (run row36653Orientation.signs 6 0x4083a0524380a28581528052)) = box36653_15_gram668_run0 := by decide +kernel

private theorem box36653_15_gram668_run : box36653_15_gram667_left.bind (run row36653Orientation.signs 6 0x4083a0524380a28581528052) = box36653_15_gram668_run0 :=
  box36653_15_gram668_run0_eq

private def box36653_15_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram668_run0 0 0 0 8 (175909078392225) false).map Grid.toRows)
private def box36653_15_gram668_left : Option (Grid 11) := box36653_15_gram668_leftRows.map Grid.ofRows
private theorem box36653_15_gram668_left_eq : splitChild? row36653Orientation.signs box36653_15_gram668_run0 0 0 0 8 (175909078392225) false = box36653_15_gram668_left := by decide +kernel

private def box36653_15_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram668_run0 0 0 0 8 (175909078392225) true).map Grid.toRows)
private def box36653_15_gram668_right : Option (Grid 11) := box36653_15_gram668_rightRows.map Grid.ofRows
private theorem box36653_15_gram668_right_eq : splitChild? row36653Orientation.signs box36653_15_gram668_run0 0 0 0 8 (175909078392225) true = box36653_15_gram668_right := by decide +kernel

private def box36653_15_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram668_left.bind (run row36653Orientation.signs 8 0x4086648540856052653154313160652050836143605264316120438565436052543153a843856184a3546543543153a843855380a3405340541053a8a085a38464834083438031808150))).map Grid.toRows)
private def box36653_15_gram669_run0 : Option (Grid 11) := box36653_15_gram669_run0Rows.map Grid.ofRows
private theorem box36653_15_gram669_run0_eq : (box36653_15_gram668_left.bind (run row36653Orientation.signs 8 0x4086648540856052653154313160652050836143605264316120438565436052543153a843856184a3546543543153a843855380a3405340541053a8a085a38464834083438031808150)) = box36653_15_gram669_run0 := by decide +kernel

private def box36653_15_gram669_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram669_run0.bind (run row36653Orientation.signs 8 0x4086648540856052653154313160652050836143605264316120438565436052543153a843856184a3546543543153a843855380a34053405410))).map Grid.toRows)
private def box36653_15_gram669_run8 : Option (Grid 11) := box36653_15_gram669_run8Rows.map Grid.ofRows
private theorem box36653_15_gram669_run8_eq : (box36653_15_gram669_run0.bind (run row36653Orientation.signs 8 0x4086648540856052653154313160652050836143605264316120438565436052543153a843856184a3546543543153a843855380a34053405410)) = box36653_15_gram669_run8 := by decide +kernel

private def box36653_15_gram669_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram669_run8.bind (run row36653Orientation.signs 8 0x4086648540856052653154313160652050836143605264316120438565436052543153a843856184a354))).map Grid.toRows)
private def box36653_15_gram669_run16 : Option (Grid 11) := box36653_15_gram669_run16Rows.map Grid.ofRows
private theorem box36653_15_gram669_run16_eq : (box36653_15_gram669_run8.bind (run row36653Orientation.signs 8 0x4086648540856052653154313160652050836143605264316120438565436052543153a843856184a354)) = box36653_15_gram669_run16 := by decide +kernel

private def box36653_15_gram669_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram669_run16.bind (run row36653Orientation.signs 8 0x4086648540856052653154313160652050836143605264316120))).map Grid.toRows)
private def box36653_15_gram669_run24 : Option (Grid 11) := box36653_15_gram669_run24Rows.map Grid.ofRows
private theorem box36653_15_gram669_run24_eq : (box36653_15_gram669_run16.bind (run row36653Orientation.signs 8 0x4086648540856052653154313160652050836143605264316120)) = box36653_15_gram669_run24 := by decide +kernel

private def box36653_15_gram669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram669_run24.bind (run row36653Orientation.signs 5 0x40866485408560526531))).map Grid.toRows)
private def box36653_15_gram669_run32 : Option (Grid 11) := box36653_15_gram669_run32Rows.map Grid.ofRows
private theorem box36653_15_gram669_run32_eq : (box36653_15_gram669_run24.bind (run row36653Orientation.signs 5 0x40866485408560526531)) = box36653_15_gram669_run32 := by decide +kernel

private theorem box36653_15_gram669_run : box36653_15_gram668_left.bind (run row36653Orientation.signs 37 0x4086648540856052653154313160652050836143605264316120438565436052543153a843856184a3546543543153a843855380a3405340541053a8a085a38464834083438031808150) = box36653_15_gram669_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x4086648540856052653154313160652050836143605264316120438565436052543153a843856184a3546543543153a843855380a3405340541053a8a085a38464834083438031808150 box36653_15_gram669_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x4086648540856052653154313160652050836143605264316120438565436052543153a843856184a3546543543153a843855380a34053405410 box36653_15_gram669_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x4086648540856052653154313160652050836143605264316120438565436052543153a843856184a354 box36653_15_gram669_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x4086648540856052653154313160652050836143605264316120 box36653_15_gram669_run24_eq (box36653_15_gram669_run32_eq))))

def box36653_15_gram669 : Tree 11 := .close 37 0x4086648540856052653154313160652050836143605264316120438565436052543153a843856184a3546543543153a843855380a3405340541053a8a085a38464834083438031808150
private theorem box36653_15_gram669_checked : box36653_15_gram669.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram668_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram669_run (by decide +kernel)

private def box36653_15_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram668_right.bind (run row36653Orientation.signs 8 0x42969286428582656584986464535431316065205320612043853285614360525431653053a843856184a35443803180536064305410421053a8a3844083658281526052658043808210))).map Grid.toRows)
private def box36653_15_gram670_run0 : Option (Grid 11) := box36653_15_gram670_run0Rows.map Grid.ofRows
private theorem box36653_15_gram670_run0_eq : (box36653_15_gram668_right.bind (run row36653Orientation.signs 8 0x42969286428582656584986464535431316065205320612043853285614360525431653053a843856184a35443803180536064305410421053a8a3844083658281526052658043808210)) = box36653_15_gram670_run0 := by decide +kernel

private def box36653_15_gram670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram670_run0.bind (run row36653Orientation.signs 8 0x42969286428582656584986464535431316065205320612043853285614360525431653053a843856184a35443803180536064305410421053a8))).map Grid.toRows)
private def box36653_15_gram670_run8 : Option (Grid 11) := box36653_15_gram670_run8Rows.map Grid.ofRows
private theorem box36653_15_gram670_run8_eq : (box36653_15_gram670_run0.bind (run row36653Orientation.signs 8 0x42969286428582656584986464535431316065205320612043853285614360525431653053a843856184a35443803180536064305410421053a8)) = box36653_15_gram670_run8 := by decide +kernel

private def box36653_15_gram670_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram670_run8.bind (run row36653Orientation.signs 8 0x42969286428582656584986464535431316065205320612043853285614360525431653053a843856184))).map Grid.toRows)
private def box36653_15_gram670_run16 : Option (Grid 11) := box36653_15_gram670_run16Rows.map Grid.ofRows
private theorem box36653_15_gram670_run16_eq : (box36653_15_gram670_run8.bind (run row36653Orientation.signs 8 0x42969286428582656584986464535431316065205320612043853285614360525431653053a843856184)) = box36653_15_gram670_run16 := by decide +kernel

private def box36653_15_gram670_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram670_run16.bind (run row36653Orientation.signs 8 0x4296928642858265658498646453543131606520532061204385))).map Grid.toRows)
private def box36653_15_gram670_run24 : Option (Grid 11) := box36653_15_gram670_run24Rows.map Grid.ofRows
private theorem box36653_15_gram670_run24_eq : (box36653_15_gram670_run16.bind (run row36653Orientation.signs 8 0x4296928642858265658498646453543131606520532061204385)) = box36653_15_gram670_run24 := by decide +kernel

private def box36653_15_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram670_run24.bind (run row36653Orientation.signs 5 0x42969286428582656584))).map Grid.toRows)
private def box36653_15_gram670_run32 : Option (Grid 11) := box36653_15_gram670_run32Rows.map Grid.ofRows
private theorem box36653_15_gram670_run32_eq : (box36653_15_gram670_run24.bind (run row36653Orientation.signs 5 0x42969286428582656584)) = box36653_15_gram670_run32 := by decide +kernel

private theorem box36653_15_gram670_run : box36653_15_gram668_right.bind (run row36653Orientation.signs 37 0x42969286428582656584986464535431316065205320612043853285614360525431653053a843856184a35443803180536064305410421053a8a3844083658281526052658043808210) = box36653_15_gram670_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x42969286428582656584986464535431316065205320612043853285614360525431653053a843856184a35443803180536064305410421053a8a3844083658281526052658043808210 box36653_15_gram670_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x42969286428582656584986464535431316065205320612043853285614360525431653053a843856184a35443803180536064305410421053a8 box36653_15_gram670_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x42969286428582656584986464535431316065205320612043853285614360525431653053a843856184 box36653_15_gram670_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x4296928642858265658498646453543131606520532061204385 box36653_15_gram670_run24_eq (box36653_15_gram670_run32_eq))))

def box36653_15_gram670 : Tree 11 := .close 37 0x42969286428582656584986464535431316065205320612043853285614360525431653053a843856184a35443803180536064305410421053a8a3844083658281526052658043808210
private theorem box36653_15_gram670_checked : box36653_15_gram670.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram668_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram670_run (by decide +kernel)

def box36653_15_gram668 : Tree 11 := .split 6 0x4083a0524380a28581528052 0 8 (175909078392225) box36653_15_gram669 box36653_15_gram670
private theorem box36653_15_gram668_checked : box36653_15_gram668.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram667_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram668_run box36653_15_gram668_left_eq box36653_15_gram668_right_eq box36653_15_gram669_checked box36653_15_gram670_checked

private def box36653_15_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram667_right.bind (run row36653Orientation.signs 8 0x605265846043438064505410405154a865828052))).map Grid.toRows)
private def box36653_15_gram671_run0 : Option (Grid 11) := box36653_15_gram671_run0Rows.map Grid.ofRows
private theorem box36653_15_gram671_run0_eq : (box36653_15_gram667_right.bind (run row36653Orientation.signs 8 0x605265846043438064505410405154a865828052)) = box36653_15_gram671_run0 := by decide +kernel

private def box36653_15_gram671_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram671_run0.bind (run row36653Orientation.signs 2 0x60526584))).map Grid.toRows)
private def box36653_15_gram671_run8 : Option (Grid 11) := box36653_15_gram671_run8Rows.map Grid.ofRows
private theorem box36653_15_gram671_run8_eq : (box36653_15_gram671_run0.bind (run row36653Orientation.signs 2 0x60526584)) = box36653_15_gram671_run8 := by decide +kernel

private theorem box36653_15_gram671_run : box36653_15_gram667_right.bind (run row36653Orientation.signs 10 0x605265846043438064505410405154a865828052) = box36653_15_gram671_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x605265846043438064505410405154a865828052 box36653_15_gram671_run0_eq (box36653_15_gram671_run8_eq)

def box36653_15_gram671 : Tree 11 := .close 10 0x605265846043438064505410405154a865828052
private theorem box36653_15_gram671_checked : box36653_15_gram671.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram667_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram671_run (by decide +kernel)

def box36653_15_gram667 : Tree 11 := .split 3 0x821040512150 5 8 (-29194608781758) box36653_15_gram668 box36653_15_gram671
private theorem box36653_15_gram667_checked : box36653_15_gram667.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram659_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram667_run box36653_15_gram667_left_eq box36653_15_gram667_right_eq box36653_15_gram668_checked box36653_15_gram671_checked

def box36653_15_gram659 : Tree 11 := .split 1 0x53a8 0 5 (127423732327198) box36653_15_gram660 box36653_15_gram667
private theorem box36653_15_gram659_checked : box36653_15_gram659.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram643_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram659_run box36653_15_gram659_left_eq box36653_15_gram659_right_eq box36653_15_gram660_checked box36653_15_gram667_checked

def box36653_15_gram643 : Tree 11 := .split 2 0x60834083 5 8 (-53751889668118) box36653_15_gram644 box36653_15_gram659
theorem box36653_15_gram643_checked : box36653_15_gram643.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram597_right = true :=
  Tree.checkToFrom_split_eq box36653_15_gram643_run box36653_15_gram643_left_eq box36653_15_gram643_right_eq box36653_15_gram644_checked box36653_15_gram659_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

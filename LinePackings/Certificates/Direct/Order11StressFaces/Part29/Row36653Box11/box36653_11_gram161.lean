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
private def box36653_11_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram160_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram161_run0 : Option (Grid 11) := box36653_11_gram161_run0Rows.map Grid.ofRows
private theorem box36653_11_gram161_run0_eq : (box36653_11_gram160_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram161_run0 := by decide +kernel

private theorem box36653_11_gram161_run : box36653_11_gram160_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram161_run0 :=
  box36653_11_gram161_run0_eq

private def box36653_11_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram161_run0 0 0 0 8 (49660330265026) false).map Grid.toRows)
private def box36653_11_gram161_left : Option (Grid 11) := box36653_11_gram161_leftRows.map Grid.ofRows
private theorem box36653_11_gram161_left_eq : splitChild? row36653Orientation.signs box36653_11_gram161_run0 0 0 0 8 (49660330265026) false = box36653_11_gram161_left := by decide +kernel

private def box36653_11_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram161_run0 0 0 0 8 (49660330265026) true).map Grid.toRows)
private def box36653_11_gram161_right : Option (Grid 11) := box36653_11_gram161_rightRows.map Grid.ofRows
private theorem box36653_11_gram161_right_eq : splitChild? row36653Orientation.signs box36653_11_gram161_run0 0 0 0 8 (49660330265026) true = box36653_11_gram161_right := by decide +kernel

private def box36653_11_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram161_left.bind (run row36653Orientation.signs 2 0xa0833180))).map Grid.toRows)
private def box36653_11_gram162_run0 : Option (Grid 11) := box36653_11_gram162_run0Rows.map Grid.ofRows
private theorem box36653_11_gram162_run0_eq : (box36653_11_gram161_left.bind (run row36653Orientation.signs 2 0xa0833180)) = box36653_11_gram162_run0 := by decide +kernel

private theorem box36653_11_gram162_run : box36653_11_gram161_left.bind (run row36653Orientation.signs 2 0xa0833180) = box36653_11_gram162_run0 :=
  box36653_11_gram162_run0_eq

private def box36653_11_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram162_run0 0 0 5 8 (-149470853236540) false).map Grid.toRows)
private def box36653_11_gram162_left : Option (Grid 11) := box36653_11_gram162_leftRows.map Grid.ofRows
private theorem box36653_11_gram162_left_eq : splitChild? row36653Orientation.signs box36653_11_gram162_run0 0 0 5 8 (-149470853236540) false = box36653_11_gram162_left := by decide +kernel

private def box36653_11_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram162_run0 0 0 5 8 (-149470853236540) true).map Grid.toRows)
private def box36653_11_gram162_right : Option (Grid 11) := box36653_11_gram162_rightRows.map Grid.ofRows
private theorem box36653_11_gram162_right_eq : splitChild? row36653Orientation.signs box36653_11_gram162_run0 0 0 5 8 (-149470853236540) true = box36653_11_gram162_right := by decide +kernel

private def box36653_11_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram162_left.bind (run row36653Orientation.signs 8 0x408664a8a680a052a685a2856052821065a881a5))).map Grid.toRows)
private def box36653_11_gram163_run0 : Option (Grid 11) := box36653_11_gram163_run0Rows.map Grid.ofRows
private theorem box36653_11_gram163_run0_eq : (box36653_11_gram162_left.bind (run row36653Orientation.signs 8 0x408664a8a680a052a685a2856052821065a881a5)) = box36653_11_gram163_run0 := by decide +kernel

private def box36653_11_gram163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram163_run0.bind (run row36653Orientation.signs 2 0x408664a8))).map Grid.toRows)
private def box36653_11_gram163_run8 : Option (Grid 11) := box36653_11_gram163_run8Rows.map Grid.ofRows
private theorem box36653_11_gram163_run8_eq : (box36653_11_gram163_run0.bind (run row36653Orientation.signs 2 0x408664a8)) = box36653_11_gram163_run8 := by decide +kernel

private theorem box36653_11_gram163_run : box36653_11_gram162_left.bind (run row36653Orientation.signs 10 0x408664a8a680a052a685a2856052821065a881a5) = box36653_11_gram163_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x408664a8a680a052a685a2856052821065a881a5 box36653_11_gram163_run0_eq (box36653_11_gram163_run8_eq)

private def box36653_11_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram163_run8 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram163_left : Option (Grid 11) := box36653_11_gram163_leftRows.map Grid.ofRows
private theorem box36653_11_gram163_left_eq : splitChild? row36653Orientation.signs box36653_11_gram163_run8 0 0 0 5 (124518222493661) false = box36653_11_gram163_left := by decide +kernel

private def box36653_11_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram163_run8 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram163_right : Option (Grid 11) := box36653_11_gram163_rightRows.map Grid.ofRows
private theorem box36653_11_gram163_right_eq : splitChild? row36653Orientation.signs box36653_11_gram163_run8 0 0 0 5 (124518222493661) true = box36653_11_gram163_right := by decide +kernel

private def box36653_11_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram163_left.bind (run row36653Orientation.signs 8 0x60a5a06360536052653265a053a8a063a680a3603210a052536021505310))).map Grid.toRows)
private def box36653_11_gram164_run0 : Option (Grid 11) := box36653_11_gram164_run0Rows.map Grid.ofRows
private theorem box36653_11_gram164_run0_eq : (box36653_11_gram163_left.bind (run row36653Orientation.signs 8 0x60a5a06360536052653265a053a8a063a680a3603210a052536021505310)) = box36653_11_gram164_run0 := by decide +kernel

private def box36653_11_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram164_run0.bind (run row36653Orientation.signs 7 0x60a5a06360536052653265a053a8))).map Grid.toRows)
private def box36653_11_gram164_run8 : Option (Grid 11) := box36653_11_gram164_run8Rows.map Grid.ofRows
private theorem box36653_11_gram164_run8_eq : (box36653_11_gram164_run0.bind (run row36653Orientation.signs 7 0x60a5a06360536052653265a053a8)) = box36653_11_gram164_run8 := by decide +kernel

private theorem box36653_11_gram164_run : box36653_11_gram163_left.bind (run row36653Orientation.signs 15 0x60a5a06360536052653265a053a8a063a680a3603210a052536021505310) = box36653_11_gram164_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x60a5a06360536052653265a053a8a063a680a3603210a052536021505310 box36653_11_gram164_run0_eq (box36653_11_gram164_run8_eq)

def box36653_11_gram164 : Tree 11 := .close 15 0x60a5a06360536052653265a053a8a063a680a3603210a052536021505310
private theorem box36653_11_gram164_checked : box36653_11_gram164.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram163_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram164_run (by decide +kernel)

private def box36653_11_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram163_right.bind (run row36653Orientation.signs 8 0xa650652060a4a063a680a054605240515410))).map Grid.toRows)
private def box36653_11_gram165_run0 : Option (Grid 11) := box36653_11_gram165_run0Rows.map Grid.ofRows
private theorem box36653_11_gram165_run0_eq : (box36653_11_gram163_right.bind (run row36653Orientation.signs 8 0xa650652060a4a063a680a054605240515410)) = box36653_11_gram165_run0 := by decide +kernel

private def box36653_11_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram165_run0.bind (run row36653Orientation.signs 1 0xa650))).map Grid.toRows)
private def box36653_11_gram165_run8 : Option (Grid 11) := box36653_11_gram165_run8Rows.map Grid.ofRows
private theorem box36653_11_gram165_run8_eq : (box36653_11_gram165_run0.bind (run row36653Orientation.signs 1 0xa650)) = box36653_11_gram165_run8 := by decide +kernel

private theorem box36653_11_gram165_run : box36653_11_gram163_right.bind (run row36653Orientation.signs 9 0xa650652060a4a063a680a054605240515410) = box36653_11_gram165_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa650652060a4a063a680a054605240515410 box36653_11_gram165_run0_eq (box36653_11_gram165_run8_eq)

def box36653_11_gram165 : Tree 11 := .close 9 0xa650652060a4a063a680a054605240515410
private theorem box36653_11_gram165_checked : box36653_11_gram165.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram163_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram165_run (by decide +kernel)

def box36653_11_gram163 : Tree 11 := .split 10 0x408664a8a680a052a685a2856052821065a881a5 0 5 (124518222493661) box36653_11_gram164 box36653_11_gram165
private theorem box36653_11_gram163_checked : box36653_11_gram163.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram162_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram163_run box36653_11_gram163_left_eq box36653_11_gram163_right_eq box36653_11_gram164_checked box36653_11_gram165_checked

private theorem box36653_11_gram166_run : box36653_11_gram162_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram162_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram162_right

private def box36653_11_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram162_right 0 0 5 8 (-124518222493662) false).map Grid.toRows)
private def box36653_11_gram166_left : Option (Grid 11) := box36653_11_gram166_leftRows.map Grid.ofRows
private theorem box36653_11_gram166_left_eq : splitChild? row36653Orientation.signs box36653_11_gram162_right 0 0 5 8 (-124518222493662) false = box36653_11_gram166_left := by decide +kernel

private def box36653_11_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram162_right 0 0 5 8 (-124518222493662) true).map Grid.toRows)
private def box36653_11_gram166_right : Option (Grid 11) := box36653_11_gram166_rightRows.map Grid.ofRows
private theorem box36653_11_gram166_right_eq : splitChild? row36653Orientation.signs box36653_11_gram162_right 0 0 5 8 (-124518222493662) true = box36653_11_gram166_right := by decide +kernel

private def box36653_11_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram166_left.bind (run row36653Orientation.signs 6 0xa0526052821065a8a2858150))).map Grid.toRows)
private def box36653_11_gram167_run0 : Option (Grid 11) := box36653_11_gram167_run0Rows.map Grid.ofRows
private theorem box36653_11_gram167_run0_eq : (box36653_11_gram166_left.bind (run row36653Orientation.signs 6 0xa0526052821065a8a2858150)) = box36653_11_gram167_run0 := by decide +kernel

private theorem box36653_11_gram167_run : box36653_11_gram166_left.bind (run row36653Orientation.signs 6 0xa0526052821065a8a2858150) = box36653_11_gram167_run0 :=
  box36653_11_gram167_run0_eq

private def box36653_11_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram167_run0 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram167_left : Option (Grid 11) := box36653_11_gram167_leftRows.map Grid.ofRows
private theorem box36653_11_gram167_left_eq : splitChild? row36653Orientation.signs box36653_11_gram167_run0 0 0 0 5 (124518222493661) false = box36653_11_gram167_left := by decide +kernel

private def box36653_11_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram167_run0 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram167_right : Option (Grid 11) := box36653_11_gram167_rightRows.map Grid.ofRows
private theorem box36653_11_gram167_right_eq : splitChild? row36653Orientation.signs box36653_11_gram167_run0 0 0 0 5 (124518222493661) true = box36653_11_gram167_right := by decide +kernel

private def box36653_11_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram167_left.bind (run row36653Orientation.signs 8 0x5320321050a853a680a5a685a3653265a0633152a680536063503250653053a8a365605365805360531053a8a386a685a085658282502150))).map Grid.toRows)
private def box36653_11_gram168_run0 : Option (Grid 11) := box36653_11_gram168_run0Rows.map Grid.ofRows
private theorem box36653_11_gram168_run0_eq : (box36653_11_gram167_left.bind (run row36653Orientation.signs 8 0x5320321050a853a680a5a685a3653265a0633152a680536063503250653053a8a365605365805360531053a8a386a685a085658282502150)) = box36653_11_gram168_run0 := by decide +kernel

private def box36653_11_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram168_run0.bind (run row36653Orientation.signs 8 0x5320321050a853a680a5a685a3653265a0633152a680536063503250653053a8a365605365805360))).map Grid.toRows)
private def box36653_11_gram168_run8 : Option (Grid 11) := box36653_11_gram168_run8Rows.map Grid.ofRows
private theorem box36653_11_gram168_run8_eq : (box36653_11_gram168_run0.bind (run row36653Orientation.signs 8 0x5320321050a853a680a5a685a3653265a0633152a680536063503250653053a8a365605365805360)) = box36653_11_gram168_run8 := by decide +kernel

private def box36653_11_gram168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram168_run8.bind (run row36653Orientation.signs 8 0x5320321050a853a680a5a685a3653265a0633152a6805360))).map Grid.toRows)
private def box36653_11_gram168_run16 : Option (Grid 11) := box36653_11_gram168_run16Rows.map Grid.ofRows
private theorem box36653_11_gram168_run16_eq : (box36653_11_gram168_run8.bind (run row36653Orientation.signs 8 0x5320321050a853a680a5a685a3653265a0633152a6805360)) = box36653_11_gram168_run16 := by decide +kernel

private def box36653_11_gram168_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram168_run16.bind (run row36653Orientation.signs 4 0x5320321050a853a6))).map Grid.toRows)
private def box36653_11_gram168_run24 : Option (Grid 11) := box36653_11_gram168_run24Rows.map Grid.ofRows
private theorem box36653_11_gram168_run24_eq : (box36653_11_gram168_run16.bind (run row36653Orientation.signs 4 0x5320321050a853a6)) = box36653_11_gram168_run24 := by decide +kernel

private theorem box36653_11_gram168_run : box36653_11_gram167_left.bind (run row36653Orientation.signs 28 0x5320321050a853a680a5a685a3653265a0633152a680536063503250653053a8a365605365805360531053a8a386a685a085658282502150) = box36653_11_gram168_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x5320321050a853a680a5a685a3653265a0633152a680536063503250653053a8a365605365805360531053a8a386a685a085658282502150 box36653_11_gram168_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x5320321050a853a680a5a685a3653265a0633152a680536063503250653053a8a365605365805360 box36653_11_gram168_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x5320321050a853a680a5a685a3653265a0633152a6805360 box36653_11_gram168_run16_eq (box36653_11_gram168_run24_eq)))

def box36653_11_gram168 : Tree 11 := .close 28 0x5320321050a853a680a5a685a3653265a0633152a680536063503250653053a8a365605365805360531053a8a386a685a085658282502150
private theorem box36653_11_gram168_checked : box36653_11_gram168.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram167_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram168_run (by decide +kernel)

private def box36653_11_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram167_right.bind (run row36653Orientation.signs 8 0x541054a640a6a654a0636530541053a84086a36564a0a680658053605310a685a0856582605240518250))).map Grid.toRows)
private def box36653_11_gram169_run0 : Option (Grid 11) := box36653_11_gram169_run0Rows.map Grid.ofRows
private theorem box36653_11_gram169_run0_eq : (box36653_11_gram167_right.bind (run row36653Orientation.signs 8 0x541054a640a6a654a0636530541053a84086a36564a0a680658053605310a685a0856582605240518250)) = box36653_11_gram169_run0 := by decide +kernel

private def box36653_11_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram169_run0.bind (run row36653Orientation.signs 8 0x541054a640a6a654a0636530541053a84086a36564a0a6806580))).map Grid.toRows)
private def box36653_11_gram169_run8 : Option (Grid 11) := box36653_11_gram169_run8Rows.map Grid.ofRows
private theorem box36653_11_gram169_run8_eq : (box36653_11_gram169_run0.bind (run row36653Orientation.signs 8 0x541054a640a6a654a0636530541053a84086a36564a0a6806580)) = box36653_11_gram169_run8 := by decide +kernel

private def box36653_11_gram169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram169_run8.bind (run row36653Orientation.signs 5 0x541054a640a6a654a063))).map Grid.toRows)
private def box36653_11_gram169_run16 : Option (Grid 11) := box36653_11_gram169_run16Rows.map Grid.ofRows
private theorem box36653_11_gram169_run16_eq : (box36653_11_gram169_run8.bind (run row36653Orientation.signs 5 0x541054a640a6a654a063)) = box36653_11_gram169_run16 := by decide +kernel

private theorem box36653_11_gram169_run : box36653_11_gram167_right.bind (run row36653Orientation.signs 21 0x541054a640a6a654a0636530541053a84086a36564a0a680658053605310a685a0856582605240518250) = box36653_11_gram169_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x541054a640a6a654a0636530541053a84086a36564a0a680658053605310a685a0856582605240518250 box36653_11_gram169_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x541054a640a6a654a0636530541053a84086a36564a0a6806580 box36653_11_gram169_run8_eq (box36653_11_gram169_run16_eq))

def box36653_11_gram169 : Tree 11 := .close 21 0x541054a640a6a654a0636530541053a84086a36564a0a680658053605310a685a0856582605240518250
private theorem box36653_11_gram169_checked : box36653_11_gram169.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram167_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram169_run (by decide +kernel)

def box36653_11_gram167 : Tree 11 := .split 6 0xa0526052821065a8a2858150 0 5 (124518222493661) box36653_11_gram168 box36653_11_gram169
private theorem box36653_11_gram167_checked : box36653_11_gram167.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram166_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram167_run box36653_11_gram167_left_eq box36653_11_gram167_right_eq box36653_11_gram168_checked box36653_11_gram169_checked

private theorem box36653_11_gram170_run : box36653_11_gram166_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram166_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram166_right

private def box36653_11_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram166_right 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram170_left : Option (Grid 11) := box36653_11_gram170_leftRows.map Grid.ofRows
private theorem box36653_11_gram170_left_eq : splitChild? row36653Orientation.signs box36653_11_gram166_right 0 0 0 5 (124518222493661) false = box36653_11_gram170_left := by decide +kernel

private def box36653_11_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram166_right 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram170_right : Option (Grid 11) := box36653_11_gram170_rightRows.map Grid.ofRows
private theorem box36653_11_gram170_right_eq : splitChild? row36653Orientation.signs box36653_11_gram166_right 0 0 0 5 (124518222493661) true = box36653_11_gram170_right := by decide +kernel

private def box36653_11_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram170_left.bind (run row36653Orientation.signs 8 0x216561a465a36532a6412130532061203210a685a365a1653165618464536053653232506120531053a8a685a365653231205310321053a8a386a685608565823180825081502150))).map Grid.toRows)
private def box36653_11_gram171_run0 : Option (Grid 11) := box36653_11_gram171_run0Rows.map Grid.ofRows
private theorem box36653_11_gram171_run0_eq : (box36653_11_gram170_left.bind (run row36653Orientation.signs 8 0x216561a465a36532a6412130532061203210a685a365a1653165618464536053653232506120531053a8a685a365653231205310321053a8a386a685608565823180825081502150)) = box36653_11_gram171_run0 := by decide +kernel

private def box36653_11_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram171_run0.bind (run row36653Orientation.signs 8 0x216561a465a36532a6412130532061203210a685a365a1653165618464536053653232506120531053a8a685a365653231205310321053a8))).map Grid.toRows)
private def box36653_11_gram171_run8 : Option (Grid 11) := box36653_11_gram171_run8Rows.map Grid.ofRows
private theorem box36653_11_gram171_run8_eq : (box36653_11_gram171_run0.bind (run row36653Orientation.signs 8 0x216561a465a36532a6412130532061203210a685a365a1653165618464536053653232506120531053a8a685a365653231205310321053a8)) = box36653_11_gram171_run8 := by decide +kernel

private def box36653_11_gram171_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram171_run8.bind (run row36653Orientation.signs 8 0x216561a465a36532a6412130532061203210a685a365a16531656184645360536532325061205310))).map Grid.toRows)
private def box36653_11_gram171_run16 : Option (Grid 11) := box36653_11_gram171_run16Rows.map Grid.ofRows
private theorem box36653_11_gram171_run16_eq : (box36653_11_gram171_run8.bind (run row36653Orientation.signs 8 0x216561a465a36532a6412130532061203210a685a365a16531656184645360536532325061205310)) = box36653_11_gram171_run16 := by decide +kernel

private def box36653_11_gram171_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram171_run16.bind (run row36653Orientation.signs 8 0x216561a465a36532a6412130532061203210a685a365a165))).map Grid.toRows)
private def box36653_11_gram171_run24 : Option (Grid 11) := box36653_11_gram171_run24Rows.map Grid.ofRows
private theorem box36653_11_gram171_run24_eq : (box36653_11_gram171_run16.bind (run row36653Orientation.signs 8 0x216561a465a36532a6412130532061203210a685a365a165)) = box36653_11_gram171_run24 := by decide +kernel

private def box36653_11_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram171_run24.bind (run row36653Orientation.signs 4 0x216561a465a36532))).map Grid.toRows)
private def box36653_11_gram171_run32 : Option (Grid 11) := box36653_11_gram171_run32Rows.map Grid.ofRows
private theorem box36653_11_gram171_run32_eq : (box36653_11_gram171_run24.bind (run row36653Orientation.signs 4 0x216561a465a36532)) = box36653_11_gram171_run32 := by decide +kernel

private theorem box36653_11_gram171_run : box36653_11_gram170_left.bind (run row36653Orientation.signs 36 0x216561a465a36532a6412130532061203210a685a365a1653165618464536053653232506120531053a8a685a365653231205310321053a8a386a685608565823180825081502150) = box36653_11_gram171_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x216561a465a36532a6412130532061203210a685a365a1653165618464536053653232506120531053a8a685a365653231205310321053a8a386a685608565823180825081502150 box36653_11_gram171_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x216561a465a36532a6412130532061203210a685a365a1653165618464536053653232506120531053a8a685a365653231205310321053a8 box36653_11_gram171_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x216561a465a36532a6412130532061203210a685a365a16531656184645360536532325061205310 box36653_11_gram171_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x216561a465a36532a6412130532061203210a685a365a165 box36653_11_gram171_run24_eq (box36653_11_gram171_run32_eq))))

def box36653_11_gram171 : Tree 11 := .close 36 0x216561a465a36532a6412130532061203210a685a365a1653165618464536053653232506120531053a8a685a365653231205310321053a8a386a685608565823180825081502150
private theorem box36653_11_gram171_checked : box36653_11_gram171.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram170_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram171_run (by decide +kernel)

private def box36653_11_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram170_right.bind (run row36653Orientation.signs 8 0x5420541040a64286a685a0656084653264a14051321054a6a685a16531656184645365326132325053a8a3656532a680a180325053a8a085a365a05261205310321053a8a386a685a285608565823180825081502150))).map Grid.toRows)
private def box36653_11_gram172_run0 : Option (Grid 11) := box36653_11_gram172_run0Rows.map Grid.ofRows
private theorem box36653_11_gram172_run0_eq : (box36653_11_gram170_right.bind (run row36653Orientation.signs 8 0x5420541040a64286a685a0656084653264a14051321054a6a685a16531656184645365326132325053a8a3656532a680a180325053a8a085a365a05261205310321053a8a386a685a285608565823180825081502150)) = box36653_11_gram172_run0 := by decide +kernel

private def box36653_11_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram172_run0.bind (run row36653Orientation.signs 8 0x5420541040a64286a685a0656084653264a14051321054a6a685a16531656184645365326132325053a8a3656532a680a180325053a8a085a365a05261205310321053a8a386))).map Grid.toRows)
private def box36653_11_gram172_run8 : Option (Grid 11) := box36653_11_gram172_run8Rows.map Grid.ofRows
private theorem box36653_11_gram172_run8_eq : (box36653_11_gram172_run0.bind (run row36653Orientation.signs 8 0x5420541040a64286a685a0656084653264a14051321054a6a685a16531656184645365326132325053a8a3656532a680a180325053a8a085a365a05261205310321053a8a386)) = box36653_11_gram172_run8 := by decide +kernel

private def box36653_11_gram172_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram172_run8.bind (run row36653Orientation.signs 8 0x5420541040a64286a685a0656084653264a14051321054a6a685a16531656184645365326132325053a8a3656532a680a180325053a8))).map Grid.toRows)
private def box36653_11_gram172_run16 : Option (Grid 11) := box36653_11_gram172_run16Rows.map Grid.ofRows
private theorem box36653_11_gram172_run16_eq : (box36653_11_gram172_run8.bind (run row36653Orientation.signs 8 0x5420541040a64286a685a0656084653264a14051321054a6a685a16531656184645365326132325053a8a3656532a680a180325053a8)) = box36653_11_gram172_run16 := by decide +kernel

private def box36653_11_gram172_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram172_run16.bind (run row36653Orientation.signs 8 0x5420541040a64286a685a0656084653264a14051321054a6a685a16531656184645365326132))).map Grid.toRows)
private def box36653_11_gram172_run24 : Option (Grid 11) := box36653_11_gram172_run24Rows.map Grid.ofRows
private theorem box36653_11_gram172_run24_eq : (box36653_11_gram172_run16.bind (run row36653Orientation.signs 8 0x5420541040a64286a685a0656084653264a14051321054a6a685a16531656184645365326132)) = box36653_11_gram172_run24 := by decide +kernel

private def box36653_11_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram172_run24.bind (run row36653Orientation.signs 8 0x5420541040a64286a685a0656084653264a140513210))).map Grid.toRows)
private def box36653_11_gram172_run32 : Option (Grid 11) := box36653_11_gram172_run32Rows.map Grid.ofRows
private theorem box36653_11_gram172_run32_eq : (box36653_11_gram172_run24.bind (run row36653Orientation.signs 8 0x5420541040a64286a685a0656084653264a140513210)) = box36653_11_gram172_run32 := by decide +kernel

private def box36653_11_gram172_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram172_run32.bind (run row36653Orientation.signs 3 0x5420541040a6))).map Grid.toRows)
private def box36653_11_gram172_run40 : Option (Grid 11) := box36653_11_gram172_run40Rows.map Grid.ofRows
private theorem box36653_11_gram172_run40_eq : (box36653_11_gram172_run32.bind (run row36653Orientation.signs 3 0x5420541040a6)) = box36653_11_gram172_run40 := by decide +kernel

private theorem box36653_11_gram172_run : box36653_11_gram170_right.bind (run row36653Orientation.signs 43 0x5420541040a64286a685a0656084653264a14051321054a6a685a16531656184645365326132325053a8a3656532a680a180325053a8a085a365a05261205310321053a8a386a685a285608565823180825081502150) = box36653_11_gram172_run40 :=
  run_from_eq row36653Orientation.signs 8 35 0x5420541040a64286a685a0656084653264a14051321054a6a685a16531656184645365326132325053a8a3656532a680a180325053a8a085a365a05261205310321053a8a386a685a285608565823180825081502150 box36653_11_gram172_run0_eq (run_from_eq row36653Orientation.signs 8 27 0x5420541040a64286a685a0656084653264a14051321054a6a685a16531656184645365326132325053a8a3656532a680a180325053a8a085a365a05261205310321053a8a386 box36653_11_gram172_run8_eq (run_from_eq row36653Orientation.signs 8 19 0x5420541040a64286a685a0656084653264a14051321054a6a685a16531656184645365326132325053a8a3656532a680a180325053a8 box36653_11_gram172_run16_eq (run_from_eq row36653Orientation.signs 8 11 0x5420541040a64286a685a0656084653264a14051321054a6a685a16531656184645365326132 box36653_11_gram172_run24_eq (run_from_eq row36653Orientation.signs 8 3 0x5420541040a64286a685a0656084653264a140513210 box36653_11_gram172_run32_eq (box36653_11_gram172_run40_eq)))))

def box36653_11_gram172 : Tree 11 := .close 43 0x5420541040a64286a685a0656084653264a14051321054a6a685a16531656184645365326132325053a8a3656532a680a180325053a8a085a365a05261205310321053a8a386a685a285608565823180825081502150
private theorem box36653_11_gram172_checked : box36653_11_gram172.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram170_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram172_run (by decide +kernel)

def box36653_11_gram170 : Tree 11 := .split 0 0x0 0 5 (124518222493661) box36653_11_gram171 box36653_11_gram172
private theorem box36653_11_gram170_checked : box36653_11_gram170.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram166_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram170_run box36653_11_gram170_left_eq box36653_11_gram170_right_eq box36653_11_gram171_checked box36653_11_gram172_checked

def box36653_11_gram166 : Tree 11 := .split 0 0x0 5 8 (-124518222493662) box36653_11_gram167 box36653_11_gram170
private theorem box36653_11_gram166_checked : box36653_11_gram166.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram162_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram166_run box36653_11_gram166_left_eq box36653_11_gram166_right_eq box36653_11_gram167_checked box36653_11_gram170_checked

def box36653_11_gram162 : Tree 11 := .split 2 0xa0833180 5 8 (-149470853236540) box36653_11_gram163 box36653_11_gram166
private theorem box36653_11_gram162_checked : box36653_11_gram162.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram161_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram162_run box36653_11_gram162_left_eq box36653_11_gram162_right_eq box36653_11_gram163_checked box36653_11_gram166_checked

private theorem box36653_11_gram173_run : box36653_11_gram161_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram161_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram161_right

private def box36653_11_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram161_right 0 0 5 8 (-149470853236540) false).map Grid.toRows)
private def box36653_11_gram173_left : Option (Grid 11) := box36653_11_gram173_leftRows.map Grid.ofRows
private theorem box36653_11_gram173_left_eq : splitChild? row36653Orientation.signs box36653_11_gram161_right 0 0 5 8 (-149470853236540) false = box36653_11_gram173_left := by decide +kernel

private def box36653_11_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram161_right 0 0 5 8 (-149470853236540) true).map Grid.toRows)
private def box36653_11_gram173_right : Option (Grid 11) := box36653_11_gram173_rightRows.map Grid.ofRows
private theorem box36653_11_gram173_right_eq : splitChild? row36653Orientation.signs box36653_11_gram161_right 0 0 5 8 (-149470853236540) true = box36653_11_gram173_right := by decide +kernel

private def box36653_11_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram173_left.bind (run row36653Orientation.signs 6 0xa685a154605265a854a881a5))).map Grid.toRows)
private def box36653_11_gram174_run0 : Option (Grid 11) := box36653_11_gram174_run0Rows.map Grid.ofRows
private theorem box36653_11_gram174_run0_eq : (box36653_11_gram173_left.bind (run row36653Orientation.signs 6 0xa685a154605265a854a881a5)) = box36653_11_gram174_run0 := by decide +kernel

private theorem box36653_11_gram174_run : box36653_11_gram173_left.bind (run row36653Orientation.signs 6 0xa685a154605265a854a881a5) = box36653_11_gram174_run0 :=
  box36653_11_gram174_run0_eq

private def box36653_11_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram174_run0 0 0 0 8 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram174_left : Option (Grid 11) := box36653_11_gram174_leftRows.map Grid.ofRows
private theorem box36653_11_gram174_left_eq : splitChild? row36653Orientation.signs box36653_11_gram174_run0 0 0 0 8 (74612961007904) false = box36653_11_gram174_left := by decide +kernel

private def box36653_11_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram174_run0 0 0 0 8 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram174_right : Option (Grid 11) := box36653_11_gram174_rightRows.map Grid.ofRows
private theorem box36653_11_gram174_right_eq : splitChild? row36653Orientation.signs box36653_11_gram174_run0 0 0 0 8 (74612961007904) true = box36653_11_gram174_right := by decide +kernel

private def box36653_11_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram174_left.bind (run row36653Orientation.signs 4 0xa052a285a0838210))).map Grid.toRows)
private def box36653_11_gram175_run0 : Option (Grid 11) := box36653_11_gram175_run0Rows.map Grid.ofRows
private theorem box36653_11_gram175_run0_eq : (box36653_11_gram174_left.bind (run row36653Orientation.signs 4 0xa052a285a0838210)) = box36653_11_gram175_run0 := by decide +kernel

private theorem box36653_11_gram175_run : box36653_11_gram174_left.bind (run row36653Orientation.signs 4 0xa052a285a0838210) = box36653_11_gram175_run0 :=
  box36653_11_gram175_run0_eq

private def box36653_11_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram175_run0 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram175_left : Option (Grid 11) := box36653_11_gram175_leftRows.map Grid.ofRows
private theorem box36653_11_gram175_left_eq : splitChild? row36653Orientation.signs box36653_11_gram175_run0 0 0 0 5 (124518222493661) false = box36653_11_gram175_left := by decide +kernel

private def box36653_11_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram175_run0 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram175_right : Option (Grid 11) := box36653_11_gram175_rightRows.map Grid.ofRows
private theorem box36653_11_gram175_right_eq : splitChild? row36653Orientation.signs box36653_11_gram175_run0 0 0 0 5 (124518222493661) true = box36653_11_gram175_right := by decide +kernel

private def box36653_11_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram175_left.bind (run row36653Orientation.signs 8 0xa450541040a5a083a052a360a285a6808210a05281502150))).map Grid.toRows)
private def box36653_11_gram176_run0 : Option (Grid 11) := box36653_11_gram176_run0Rows.map Grid.ofRows
private theorem box36653_11_gram176_run0_eq : (box36653_11_gram175_left.bind (run row36653Orientation.signs 8 0xa450541040a5a083a052a360a285a6808210a05281502150)) = box36653_11_gram176_run0 := by decide +kernel

private def box36653_11_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram176_run0.bind (run row36653Orientation.signs 4 0xa450541040a5a083))).map Grid.toRows)
private def box36653_11_gram176_run8 : Option (Grid 11) := box36653_11_gram176_run8Rows.map Grid.ofRows
private theorem box36653_11_gram176_run8_eq : (box36653_11_gram176_run0.bind (run row36653Orientation.signs 4 0xa450541040a5a083)) = box36653_11_gram176_run8 := by decide +kernel

private theorem box36653_11_gram176_run : box36653_11_gram175_left.bind (run row36653Orientation.signs 12 0xa450541040a5a083a052a360a285a6808210a05281502150) = box36653_11_gram176_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa450541040a5a083a052a360a285a6808210a05281502150 box36653_11_gram176_run0_eq (box36653_11_gram176_run8_eq)

def box36653_11_gram176 : Tree 11 := .close 12 0xa450541040a5a083a052a360a285a6808210a05281502150
private theorem box36653_11_gram176_checked : box36653_11_gram176.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram175_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram176_run (by decide +kernel)

private def box36653_11_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram175_right.bind (run row36653Orientation.signs 8 0xa860a65065206084a054a083a6806480a360641054104086a68564a065206120a685618460524051815021506520))).map Grid.toRows)
private def box36653_11_gram177_run0 : Option (Grid 11) := box36653_11_gram177_run0Rows.map Grid.ofRows
private theorem box36653_11_gram177_run0_eq : (box36653_11_gram175_right.bind (run row36653Orientation.signs 8 0xa860a65065206084a054a083a6806480a360641054104086a68564a065206120a685618460524051815021506520)) = box36653_11_gram177_run0 := by decide +kernel

private def box36653_11_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram177_run0.bind (run row36653Orientation.signs 8 0xa860a65065206084a054a083a6806480a360641054104086a68564a06520))).map Grid.toRows)
private def box36653_11_gram177_run8 : Option (Grid 11) := box36653_11_gram177_run8Rows.map Grid.ofRows
private theorem box36653_11_gram177_run8_eq : (box36653_11_gram177_run0.bind (run row36653Orientation.signs 8 0xa860a65065206084a054a083a6806480a360641054104086a68564a06520)) = box36653_11_gram177_run8 := by decide +kernel

private def box36653_11_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram177_run8.bind (run row36653Orientation.signs 7 0xa860a65065206084a054a083a680))).map Grid.toRows)
private def box36653_11_gram177_run16 : Option (Grid 11) := box36653_11_gram177_run16Rows.map Grid.ofRows
private theorem box36653_11_gram177_run16_eq : (box36653_11_gram177_run8.bind (run row36653Orientation.signs 7 0xa860a65065206084a054a083a680)) = box36653_11_gram177_run16 := by decide +kernel

private theorem box36653_11_gram177_run : box36653_11_gram175_right.bind (run row36653Orientation.signs 23 0xa860a65065206084a054a083a6806480a360641054104086a68564a065206120a685618460524051815021506520) = box36653_11_gram177_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0xa860a65065206084a054a083a6806480a360641054104086a68564a065206120a685618460524051815021506520 box36653_11_gram177_run0_eq (run_from_eq row36653Orientation.signs 8 7 0xa860a65065206084a054a083a6806480a360641054104086a68564a06520 box36653_11_gram177_run8_eq (box36653_11_gram177_run16_eq))

def box36653_11_gram177 : Tree 11 := .close 23 0xa860a65065206084a054a083a6806480a360641054104086a68564a065206120a685618460524051815021506520
private theorem box36653_11_gram177_checked : box36653_11_gram177.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram175_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram177_run (by decide +kernel)

def box36653_11_gram175 : Tree 11 := .split 4 0xa052a285a0838210 0 5 (124518222493661) box36653_11_gram176 box36653_11_gram177
private theorem box36653_11_gram175_checked : box36653_11_gram175.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram174_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram175_run box36653_11_gram175_left_eq box36653_11_gram175_right_eq box36653_11_gram176_checked box36653_11_gram177_checked

private def box36653_11_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram174_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_11_gram178_run0 : Option (Grid 11) := box36653_11_gram178_run0Rows.map Grid.ofRows
private theorem box36653_11_gram178_run0_eq : (box36653_11_gram174_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_11_gram178_run0 := by decide +kernel

private theorem box36653_11_gram178_run : box36653_11_gram174_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_11_gram178_run0 :=
  box36653_11_gram178_run0_eq

private def box36653_11_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram178_run0 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram178_left : Option (Grid 11) := box36653_11_gram178_leftRows.map Grid.ofRows
private theorem box36653_11_gram178_left_eq : splitChild? row36653Orientation.signs box36653_11_gram178_run0 0 0 0 5 (124518222493661) false = box36653_11_gram178_left := by decide +kernel

private def box36653_11_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram178_run0 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram178_right : Option (Grid 11) := box36653_11_gram178_rightRows.map Grid.ofRows
private theorem box36653_11_gram178_right_eq : splitChild? row36653Orientation.signs box36653_11_gram178_run0 0 0 0 5 (124518222493661) true = box36653_11_gram178_right := by decide +kernel

private def box36653_11_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram178_left.bind (run row36653Orientation.signs 6 0xa054a052a285821081502150))).map Grid.toRows)
private def box36653_11_gram179_run0 : Option (Grid 11) := box36653_11_gram179_run0Rows.map Grid.ofRows
private theorem box36653_11_gram179_run0_eq : (box36653_11_gram178_left.bind (run row36653Orientation.signs 6 0xa054a052a285821081502150)) = box36653_11_gram179_run0 := by decide +kernel

private theorem box36653_11_gram179_run : box36653_11_gram178_left.bind (run row36653Orientation.signs 6 0xa054a052a285821081502150) = box36653_11_gram179_run0 :=
  box36653_11_gram179_run0_eq

private def box36653_11_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram179_run0 0 0 5 8 (-174423483979418) false).map Grid.toRows)
private def box36653_11_gram179_left : Option (Grid 11) := box36653_11_gram179_leftRows.map Grid.ofRows
private theorem box36653_11_gram179_left_eq : splitChild? row36653Orientation.signs box36653_11_gram179_run0 0 0 5 8 (-174423483979418) false = box36653_11_gram179_left := by decide +kernel

private def box36653_11_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram179_run0 0 0 5 8 (-174423483979418) true).map Grid.toRows)
private def box36653_11_gram179_right : Option (Grid 11) := box36653_11_gram179_rightRows.map Grid.ofRows
private theorem box36653_11_gram179_right_eq : splitChild? row36653Orientation.signs box36653_11_gram179_run0 0 0 5 8 (-174423483979418) true = box36653_11_gram179_right := by decide +kernel

private def box36653_11_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram179_left.bind (run row36653Orientation.signs 8 0xa054a08354a0a36054a840a54085a083a321a18031808150))).map Grid.toRows)
private def box36653_11_gram180_run0 : Option (Grid 11) := box36653_11_gram180_run0Rows.map Grid.ofRows
private theorem box36653_11_gram180_run0_eq : (box36653_11_gram179_left.bind (run row36653Orientation.signs 8 0xa054a08354a0a36054a840a54085a083a321a18031808150)) = box36653_11_gram180_run0 := by decide +kernel

private def box36653_11_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram180_run0.bind (run row36653Orientation.signs 4 0xa054a08354a0a360))).map Grid.toRows)
private def box36653_11_gram180_run8 : Option (Grid 11) := box36653_11_gram180_run8Rows.map Grid.ofRows
private theorem box36653_11_gram180_run8_eq : (box36653_11_gram180_run0.bind (run row36653Orientation.signs 4 0xa054a08354a0a360)) = box36653_11_gram180_run8 := by decide +kernel

private theorem box36653_11_gram180_run : box36653_11_gram179_left.bind (run row36653Orientation.signs 12 0xa054a08354a0a36054a840a54085a083a321a18031808150) = box36653_11_gram180_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa054a08354a0a36054a840a54085a083a321a18031808150 box36653_11_gram180_run0_eq (box36653_11_gram180_run8_eq)

def box36653_11_gram180 : Tree 11 := .close 12 0xa054a08354a0a36054a840a54085a083a321a18031808150
private theorem box36653_11_gram180_checked : box36653_11_gram180.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram179_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram180_run (by decide +kernel)

private def box36653_11_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram179_right.bind (run row36653Orientation.signs 4 0xa083a360a680a085))).map Grid.toRows)
private def box36653_11_gram181_run0 : Option (Grid 11) := box36653_11_gram181_run0Rows.map Grid.ofRows
private theorem box36653_11_gram181_run0_eq : (box36653_11_gram179_right.bind (run row36653Orientation.signs 4 0xa083a360a680a085)) = box36653_11_gram181_run0 := by decide +kernel

private theorem box36653_11_gram181_run : box36653_11_gram179_right.bind (run row36653Orientation.signs 4 0xa083a360a680a085) = box36653_11_gram181_run0 :=
  box36653_11_gram181_run0_eq

def box36653_11_gram181 : Tree 11 := .close 4 0xa083a360a680a085
private theorem box36653_11_gram181_checked : box36653_11_gram181.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram179_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram181_run (by decide +kernel)

def box36653_11_gram179 : Tree 11 := .split 6 0xa054a052a285821081502150 5 8 (-174423483979418) box36653_11_gram180 box36653_11_gram181
private theorem box36653_11_gram179_checked : box36653_11_gram179.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram178_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram179_run box36653_11_gram179_left_eq box36653_11_gram179_right_eq box36653_11_gram180_checked box36653_11_gram181_checked

private def box36653_11_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram178_right.bind (run row36653Orientation.signs 8 0xa45054104086a08364a0a680a360a054a052a685a28565208210605240512150))).map Grid.toRows)
private def box36653_11_gram182_run0 : Option (Grid 11) := box36653_11_gram182_run0Rows.map Grid.ofRows
private theorem box36653_11_gram182_run0_eq : (box36653_11_gram178_right.bind (run row36653Orientation.signs 8 0xa45054104086a08364a0a680a360a054a052a685a28565208210605240512150)) = box36653_11_gram182_run0 := by decide +kernel

private def box36653_11_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram182_run0.bind (run row36653Orientation.signs 8 0xa45054104086a08364a0a680a360a054))).map Grid.toRows)
private def box36653_11_gram182_run8 : Option (Grid 11) := box36653_11_gram182_run8Rows.map Grid.ofRows
private theorem box36653_11_gram182_run8_eq : (box36653_11_gram182_run0.bind (run row36653Orientation.signs 8 0xa45054104086a08364a0a680a360a054)) = box36653_11_gram182_run8 := by decide +kernel

private theorem box36653_11_gram182_run : box36653_11_gram178_right.bind (run row36653Orientation.signs 16 0xa45054104086a08364a0a680a360a054a052a685a28565208210605240512150) = box36653_11_gram182_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa45054104086a08364a0a680a360a054a052a685a28565208210605240512150 box36653_11_gram182_run0_eq (box36653_11_gram182_run8_eq)

def box36653_11_gram182 : Tree 11 := .close 16 0xa45054104086a08364a0a680a360a054a052a685a28565208210605240512150
private theorem box36653_11_gram182_checked : box36653_11_gram182.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram178_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram182_run (by decide +kernel)

def box36653_11_gram178 : Tree 11 := .split 1 0xa083 0 5 (124518222493661) box36653_11_gram179 box36653_11_gram182
private theorem box36653_11_gram178_checked : box36653_11_gram178.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram174_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram178_run box36653_11_gram178_left_eq box36653_11_gram178_right_eq box36653_11_gram179_checked box36653_11_gram182_checked

def box36653_11_gram174 : Tree 11 := .split 6 0xa685a154605265a854a881a5 0 8 (74612961007904) box36653_11_gram175 box36653_11_gram178
private theorem box36653_11_gram174_checked : box36653_11_gram174.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram173_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram174_run box36653_11_gram174_left_eq box36653_11_gram174_right_eq box36653_11_gram175_checked box36653_11_gram178_checked

private theorem box36653_11_gram183_run : box36653_11_gram173_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram173_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram173_right

private def box36653_11_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram173_right 0 0 0 8 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram183_left : Option (Grid 11) := box36653_11_gram183_leftRows.map Grid.ofRows
private theorem box36653_11_gram183_left_eq : splitChild? row36653Orientation.signs box36653_11_gram173_right 0 0 0 8 (74612961007904) false = box36653_11_gram183_left := by decide +kernel

private def box36653_11_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram173_right 0 0 0 8 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram183_right : Option (Grid 11) := box36653_11_gram183_rightRows.map Grid.ofRows
private theorem box36653_11_gram183_right_eq : splitChild? row36653Orientation.signs box36653_11_gram173_right 0 0 0 8 (74612961007904) true = box36653_11_gram183_right := by decide +kernel

private def box36653_11_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram183_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_11_gram184_run0 : Option (Grid 11) := box36653_11_gram184_run0Rows.map Grid.ofRows
private theorem box36653_11_gram184_run0_eq : (box36653_11_gram183_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_11_gram184_run0 := by decide +kernel

private theorem box36653_11_gram184_run : box36653_11_gram183_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_11_gram184_run0 :=
  box36653_11_gram184_run0_eq

private def box36653_11_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram184_run0 0 0 5 8 (-124518222493662) false).map Grid.toRows)
private def box36653_11_gram184_left : Option (Grid 11) := box36653_11_gram184_leftRows.map Grid.ofRows
private theorem box36653_11_gram184_left_eq : splitChild? row36653Orientation.signs box36653_11_gram184_run0 0 0 5 8 (-124518222493662) false = box36653_11_gram184_left := by decide +kernel

private def box36653_11_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram184_run0 0 0 5 8 (-124518222493662) true).map Grid.toRows)
private def box36653_11_gram184_right : Option (Grid 11) := box36653_11_gram184_rightRows.map Grid.ofRows
private theorem box36653_11_gram184_right_eq : splitChild? row36653Orientation.signs box36653_11_gram184_run0 0 0 5 8 (-124518222493662) true = box36653_11_gram184_right := by decide +kernel

private def box36653_11_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram184_left.bind (run row36653Orientation.signs 4 0xa685a05265a8a285))).map Grid.toRows)
private def box36653_11_gram185_run0 : Option (Grid 11) := box36653_11_gram185_run0Rows.map Grid.ofRows
private theorem box36653_11_gram185_run0_eq : (box36653_11_gram184_left.bind (run row36653Orientation.signs 4 0xa685a05265a8a285)) = box36653_11_gram185_run0 := by decide +kernel

private theorem box36653_11_gram185_run : box36653_11_gram184_left.bind (run row36653Orientation.signs 4 0xa685a05265a8a285) = box36653_11_gram185_run0 :=
  box36653_11_gram185_run0_eq

private def box36653_11_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram185_run0 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram185_left : Option (Grid 11) := box36653_11_gram185_leftRows.map Grid.ofRows
private theorem box36653_11_gram185_left_eq : splitChild? row36653Orientation.signs box36653_11_gram185_run0 0 0 0 5 (124518222493661) false = box36653_11_gram185_left := by decide +kernel

private def box36653_11_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram185_run0 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram185_right : Option (Grid 11) := box36653_11_gram185_rightRows.map Grid.ofRows
private theorem box36653_11_gram185_right_eq : splitChild? row36653Orientation.signs box36653_11_gram185_run0 0 0 0 5 (124518222493661) true = box36653_11_gram185_right := by decide +kernel

private def box36653_11_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram185_left.bind (run row36653Orientation.signs 5 0x80a5a083a380a085a052))).map Grid.toRows)
private def box36653_11_gram186_run0 : Option (Grid 11) := box36653_11_gram186_run0Rows.map Grid.ofRows
private theorem box36653_11_gram186_run0_eq : (box36653_11_gram185_left.bind (run row36653Orientation.signs 5 0x80a5a083a380a085a052)) = box36653_11_gram186_run0 := by decide +kernel

private theorem box36653_11_gram186_run : box36653_11_gram185_left.bind (run row36653Orientation.signs 5 0x80a5a083a380a085a052) = box36653_11_gram186_run0 :=
  box36653_11_gram186_run0_eq

def box36653_11_gram186 : Tree 11 := .close 5 0x80a5a083a380a085a052
private theorem box36653_11_gram186_checked : box36653_11_gram186.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram185_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram186_run (by decide +kernel)

private def box36653_11_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram185_right.bind (run row36653Orientation.signs 5 0x64a06120605240512150))).map Grid.toRows)
private def box36653_11_gram187_run0 : Option (Grid 11) := box36653_11_gram187_run0Rows.map Grid.ofRows
private theorem box36653_11_gram187_run0_eq : (box36653_11_gram185_right.bind (run row36653Orientation.signs 5 0x64a06120605240512150)) = box36653_11_gram187_run0 := by decide +kernel

private theorem box36653_11_gram187_run : box36653_11_gram185_right.bind (run row36653Orientation.signs 5 0x64a06120605240512150) = box36653_11_gram187_run0 :=
  box36653_11_gram187_run0_eq

private def box36653_11_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram187_run0 0 0 0 5 (136994537865100) false).map Grid.toRows)
private def box36653_11_gram187_left : Option (Grid 11) := box36653_11_gram187_leftRows.map Grid.ofRows
private theorem box36653_11_gram187_left_eq : splitChild? row36653Orientation.signs box36653_11_gram187_run0 0 0 0 5 (136994537865100) false = box36653_11_gram187_left := by decide +kernel

private def box36653_11_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram187_run0 0 0 0 5 (136994537865100) true).map Grid.toRows)
private def box36653_11_gram187_right : Option (Grid 11) := box36653_11_gram187_rightRows.map Grid.ofRows
private theorem box36653_11_gram187_right_eq : splitChild? row36653Orientation.signs box36653_11_gram187_run0 0 0 0 5 (136994537865100) true = box36653_11_gram187_right := by decide +kernel

private def box36653_11_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram187_left.bind (run row36653Orientation.signs 8 0xa083a361a680a180a0856184a05231808150))).map Grid.toRows)
private def box36653_11_gram188_run0 : Option (Grid 11) := box36653_11_gram188_run0Rows.map Grid.ofRows
private theorem box36653_11_gram188_run0_eq : (box36653_11_gram187_left.bind (run row36653Orientation.signs 8 0xa083a361a680a180a0856184a05231808150)) = box36653_11_gram188_run0 := by decide +kernel

private def box36653_11_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram188_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_11_gram188_run8 : Option (Grid 11) := box36653_11_gram188_run8Rows.map Grid.ofRows
private theorem box36653_11_gram188_run8_eq : (box36653_11_gram188_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_11_gram188_run8 := by decide +kernel

private theorem box36653_11_gram188_run : box36653_11_gram187_left.bind (run row36653Orientation.signs 9 0xa083a361a680a180a0856184a05231808150) = box36653_11_gram188_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a361a680a180a0856184a05231808150 box36653_11_gram188_run0_eq (box36653_11_gram188_run8_eq)

def box36653_11_gram188 : Tree 11 := .close 9 0xa083a361a680a180a0856184a05231808150
private theorem box36653_11_gram188_checked : box36653_11_gram188.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram187_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram188_run (by decide +kernel)

private def box36653_11_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram187_right.bind (run row36653Orientation.signs 8 0x8610618481626052618065106184613264a03210a6856582605240513180825081502150))).map Grid.toRows)
private def box36653_11_gram189_run0 : Option (Grid 11) := box36653_11_gram189_run0Rows.map Grid.ofRows
private theorem box36653_11_gram189_run0_eq : (box36653_11_gram187_right.bind (run row36653Orientation.signs 8 0x8610618481626052618065106184613264a03210a6856582605240513180825081502150)) = box36653_11_gram189_run0 := by decide +kernel

private def box36653_11_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram189_run0.bind (run row36653Orientation.signs 8 0x8610618481626052618065106184613264a03210))).map Grid.toRows)
private def box36653_11_gram189_run8 : Option (Grid 11) := box36653_11_gram189_run8Rows.map Grid.ofRows
private theorem box36653_11_gram189_run8_eq : (box36653_11_gram189_run0.bind (run row36653Orientation.signs 8 0x8610618481626052618065106184613264a03210)) = box36653_11_gram189_run8 := by decide +kernel

private def box36653_11_gram189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram189_run8.bind (run row36653Orientation.signs 2 0x86106184))).map Grid.toRows)
private def box36653_11_gram189_run16 : Option (Grid 11) := box36653_11_gram189_run16Rows.map Grid.ofRows
private theorem box36653_11_gram189_run16_eq : (box36653_11_gram189_run8.bind (run row36653Orientation.signs 2 0x86106184)) = box36653_11_gram189_run16 := by decide +kernel

private theorem box36653_11_gram189_run : box36653_11_gram187_right.bind (run row36653Orientation.signs 18 0x8610618481626052618065106184613264a03210a6856582605240513180825081502150) = box36653_11_gram189_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x8610618481626052618065106184613264a03210a6856582605240513180825081502150 box36653_11_gram189_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x8610618481626052618065106184613264a03210 box36653_11_gram189_run8_eq (box36653_11_gram189_run16_eq))

def box36653_11_gram189 : Tree 11 := .close 18 0x8610618481626052618065106184613264a03210a6856582605240513180825081502150
private theorem box36653_11_gram189_checked : box36653_11_gram189.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram187_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram189_run (by decide +kernel)

def box36653_11_gram187 : Tree 11 := .split 5 0x64a06120605240512150 0 5 (136994537865100) box36653_11_gram188 box36653_11_gram189
private theorem box36653_11_gram187_checked : box36653_11_gram187.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram185_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram187_run box36653_11_gram187_left_eq box36653_11_gram187_right_eq box36653_11_gram188_checked box36653_11_gram189_checked

def box36653_11_gram185 : Tree 11 := .split 4 0xa685a05265a8a285 0 5 (124518222493661) box36653_11_gram186 box36653_11_gram187
private theorem box36653_11_gram185_checked : box36653_11_gram185.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram184_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram185_run box36653_11_gram185_left_eq box36653_11_gram185_right_eq box36653_11_gram186_checked box36653_11_gram187_checked

private def box36653_11_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram184_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_11_gram190_run0 : Option (Grid 11) := box36653_11_gram190_run0Rows.map Grid.ofRows
private theorem box36653_11_gram190_run0_eq : (box36653_11_gram184_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_11_gram190_run0 := by decide +kernel

private theorem box36653_11_gram190_run : box36653_11_gram184_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_11_gram190_run0 :=
  box36653_11_gram190_run0_eq

private def box36653_11_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram190_run0 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram190_left : Option (Grid 11) := box36653_11_gram190_leftRows.map Grid.ofRows
private theorem box36653_11_gram190_left_eq : splitChild? row36653Orientation.signs box36653_11_gram190_run0 0 0 0 5 (124518222493661) false = box36653_11_gram190_left := by decide +kernel

private def box36653_11_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram190_run0 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram190_right : Option (Grid 11) := box36653_11_gram190_rightRows.map Grid.ofRows
private theorem box36653_11_gram190_right_eq : splitChild? row36653Orientation.signs box36653_11_gram190_run0 0 0 0 5 (124518222493661) true = box36653_11_gram190_right := by decide +kernel

private def box36653_11_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram190_left.bind (run row36653Orientation.signs 5 0x80a5a083a380a085a052))).map Grid.toRows)
private def box36653_11_gram191_run0 : Option (Grid 11) := box36653_11_gram191_run0Rows.map Grid.ofRows
private theorem box36653_11_gram191_run0_eq : (box36653_11_gram190_left.bind (run row36653Orientation.signs 5 0x80a5a083a380a085a052)) = box36653_11_gram191_run0 := by decide +kernel

private theorem box36653_11_gram191_run : box36653_11_gram190_left.bind (run row36653Orientation.signs 5 0x80a5a083a380a085a052) = box36653_11_gram191_run0 :=
  box36653_11_gram191_run0_eq

def box36653_11_gram191 : Tree 11 := .close 5 0x80a5a083a380a085a052
private theorem box36653_11_gram191_checked : box36653_11_gram191.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram190_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram191_run (by decide +kernel)

private def box36653_11_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram190_right.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150))).map Grid.toRows)
private def box36653_11_gram192_run0 : Option (Grid 11) := box36653_11_gram192_run0Rows.map Grid.ofRows
private theorem box36653_11_gram192_run0_eq : (box36653_11_gram190_right.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150)) = box36653_11_gram192_run0 := by decide +kernel

private theorem box36653_11_gram192_run : box36653_11_gram190_right.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150) = box36653_11_gram192_run0 :=
  box36653_11_gram192_run0_eq

private def box36653_11_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram192_run0 0 0 5 8 (-112041907122223) false).map Grid.toRows)
private def box36653_11_gram192_left : Option (Grid 11) := box36653_11_gram192_leftRows.map Grid.ofRows
private theorem box36653_11_gram192_left_eq : splitChild? row36653Orientation.signs box36653_11_gram192_run0 0 0 5 8 (-112041907122223) false = box36653_11_gram192_left := by decide +kernel

private def box36653_11_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram192_run0 0 0 5 8 (-112041907122223) true).map Grid.toRows)
private def box36653_11_gram192_right : Option (Grid 11) := box36653_11_gram192_rightRows.map Grid.ofRows
private theorem box36653_11_gram192_right_eq : splitChild? row36653Orientation.signs box36653_11_gram192_run0 0 0 5 8 (-112041907122223) true = box36653_11_gram192_right := by decide +kernel

private def box36653_11_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram192_left.bind (run row36653Orientation.signs 5 0x80a5a083a350a0855380))).map Grid.toRows)
private def box36653_11_gram193_run0 : Option (Grid 11) := box36653_11_gram193_run0Rows.map Grid.ofRows
private theorem box36653_11_gram193_run0_eq : (box36653_11_gram192_left.bind (run row36653Orientation.signs 5 0x80a5a083a350a0855380)) = box36653_11_gram193_run0 := by decide +kernel

private theorem box36653_11_gram193_run : box36653_11_gram192_left.bind (run row36653Orientation.signs 5 0x80a5a083a350a0855380) = box36653_11_gram193_run0 :=
  box36653_11_gram193_run0_eq

def box36653_11_gram193 : Tree 11 := .close 5 0x80a5a083a350a0855380
private theorem box36653_11_gram193_checked : box36653_11_gram193.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram192_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram193_run (by decide +kernel)

private def box36653_11_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram192_right.bind (run row36653Orientation.signs 5 0x80a5a083a350a0855380))).map Grid.toRows)
private def box36653_11_gram194_run0 : Option (Grid 11) := box36653_11_gram194_run0Rows.map Grid.ofRows
private theorem box36653_11_gram194_run0_eq : (box36653_11_gram192_right.bind (run row36653Orientation.signs 5 0x80a5a083a350a0855380)) = box36653_11_gram194_run0 := by decide +kernel

private theorem box36653_11_gram194_run : box36653_11_gram192_right.bind (run row36653Orientation.signs 5 0x80a5a083a350a0855380) = box36653_11_gram194_run0 :=
  box36653_11_gram194_run0_eq

def box36653_11_gram194 : Tree 11 := .close 5 0x80a5a083a350a0855380
private theorem box36653_11_gram194_checked : box36653_11_gram194.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram192_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram194_run (by decide +kernel)

def box36653_11_gram192 : Tree 11 := .split 6 0xa0525310a285318082508150 5 8 (-112041907122223) box36653_11_gram193 box36653_11_gram194
private theorem box36653_11_gram192_checked : box36653_11_gram192.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram190_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram192_run box36653_11_gram192_left_eq box36653_11_gram192_right_eq box36653_11_gram193_checked box36653_11_gram194_checked

def box36653_11_gram190 : Tree 11 := .split 1 0xa285 0 5 (124518222493661) box36653_11_gram191 box36653_11_gram192
private theorem box36653_11_gram190_checked : box36653_11_gram190.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram184_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram190_run box36653_11_gram190_left_eq box36653_11_gram190_right_eq box36653_11_gram191_checked box36653_11_gram192_checked

def box36653_11_gram184 : Tree 11 := .split 1 0xa083 5 8 (-124518222493662) box36653_11_gram185 box36653_11_gram190
private theorem box36653_11_gram184_checked : box36653_11_gram184.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram183_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram184_run box36653_11_gram184_left_eq box36653_11_gram184_right_eq box36653_11_gram185_checked box36653_11_gram190_checked

private def box36653_11_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram183_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_11_gram195_run0 : Option (Grid 11) := box36653_11_gram195_run0Rows.map Grid.ofRows
private theorem box36653_11_gram195_run0_eq : (box36653_11_gram183_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_11_gram195_run0 := by decide +kernel

private theorem box36653_11_gram195_run : box36653_11_gram183_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_11_gram195_run0 :=
  box36653_11_gram195_run0_eq

private def box36653_11_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram195_run0 0 0 5 8 (-124518222493662) false).map Grid.toRows)
private def box36653_11_gram195_left : Option (Grid 11) := box36653_11_gram195_leftRows.map Grid.ofRows
private theorem box36653_11_gram195_left_eq : splitChild? row36653Orientation.signs box36653_11_gram195_run0 0 0 5 8 (-124518222493662) false = box36653_11_gram195_left := by decide +kernel

private def box36653_11_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram195_run0 0 0 5 8 (-124518222493662) true).map Grid.toRows)
private def box36653_11_gram195_right : Option (Grid 11) := box36653_11_gram195_rightRows.map Grid.ofRows
private theorem box36653_11_gram195_right_eq : splitChild? row36653Orientation.signs box36653_11_gram195_run0 0 0 5 8 (-124518222493662) true = box36653_11_gram195_right := by decide +kernel

private def box36653_11_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram195_left.bind (run row36653Orientation.signs 2 0xa68565a8))).map Grid.toRows)
private def box36653_11_gram196_run0 : Option (Grid 11) := box36653_11_gram196_run0Rows.map Grid.ofRows
private theorem box36653_11_gram196_run0_eq : (box36653_11_gram195_left.bind (run row36653Orientation.signs 2 0xa68565a8)) = box36653_11_gram196_run0 := by decide +kernel

private theorem box36653_11_gram196_run : box36653_11_gram195_left.bind (run row36653Orientation.signs 2 0xa68565a8) = box36653_11_gram196_run0 :=
  box36653_11_gram196_run0_eq

private def box36653_11_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram196_run0 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram196_left : Option (Grid 11) := box36653_11_gram196_leftRows.map Grid.ofRows
private theorem box36653_11_gram196_left_eq : splitChild? row36653Orientation.signs box36653_11_gram196_run0 0 0 0 5 (124518222493661) false = box36653_11_gram196_left := by decide +kernel

private def box36653_11_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram196_run0 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram196_right : Option (Grid 11) := box36653_11_gram196_rightRows.map Grid.ofRows
private theorem box36653_11_gram196_right_eq : splitChild? row36653Orientation.signs box36653_11_gram196_run0 0 0 0 5 (124518222493661) true = box36653_11_gram196_right := by decide +kernel

private def box36653_11_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram196_left.bind (run row36653Orientation.signs 6 0xa085a052a285821081502150))).map Grid.toRows)
private def box36653_11_gram197_run0 : Option (Grid 11) := box36653_11_gram197_run0Rows.map Grid.ofRows
private theorem box36653_11_gram197_run0_eq : (box36653_11_gram196_left.bind (run row36653Orientation.signs 6 0xa085a052a285821081502150)) = box36653_11_gram197_run0 := by decide +kernel

private theorem box36653_11_gram197_run : box36653_11_gram196_left.bind (run row36653Orientation.signs 6 0xa085a052a285821081502150) = box36653_11_gram197_run0 :=
  box36653_11_gram197_run0_eq

private def box36653_11_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram197_run0 0 0 0 8 (87089276379343) false).map Grid.toRows)
private def box36653_11_gram197_left : Option (Grid 11) := box36653_11_gram197_leftRows.map Grid.ofRows
private theorem box36653_11_gram197_left_eq : splitChild? row36653Orientation.signs box36653_11_gram197_run0 0 0 0 8 (87089276379343) false = box36653_11_gram197_left := by decide +kernel

private def box36653_11_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram197_run0 0 0 0 8 (87089276379343) true).map Grid.toRows)
private def box36653_11_gram197_right : Option (Grid 11) := box36653_11_gram197_rightRows.map Grid.ofRows
private theorem box36653_11_gram197_right_eq : splitChild? row36653Orientation.signs box36653_11_gram197_run0 0 0 0 8 (87089276379343) true = box36653_11_gram197_right := by decide +kernel

private def box36653_11_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram197_left.bind (run row36653Orientation.signs 8 0xa085a083a3213280a180318081508210))).map Grid.toRows)
private def box36653_11_gram198_run0 : Option (Grid 11) := box36653_11_gram198_run0Rows.map Grid.ofRows
private theorem box36653_11_gram198_run0_eq : (box36653_11_gram197_left.bind (run row36653Orientation.signs 8 0xa085a083a3213280a180318081508210)) = box36653_11_gram198_run0 := by decide +kernel

private theorem box36653_11_gram198_run : box36653_11_gram197_left.bind (run row36653Orientation.signs 8 0xa085a083a3213280a180318081508210) = box36653_11_gram198_run0 :=
  box36653_11_gram198_run0_eq

def box36653_11_gram198 : Tree 11 := .close 8 0xa085a083a3213280a180318081508210
private theorem box36653_11_gram198_checked : box36653_11_gram198.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram197_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram198_run (by decide +kernel)

private def box36653_11_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram197_right.bind (run row36653Orientation.signs 5 0x80a5a083a321a1803180))).map Grid.toRows)
private def box36653_11_gram199_run0 : Option (Grid 11) := box36653_11_gram199_run0Rows.map Grid.ofRows
private theorem box36653_11_gram199_run0_eq : (box36653_11_gram197_right.bind (run row36653Orientation.signs 5 0x80a5a083a321a1803180)) = box36653_11_gram199_run0 := by decide +kernel

private theorem box36653_11_gram199_run : box36653_11_gram197_right.bind (run row36653Orientation.signs 5 0x80a5a083a321a1803180) = box36653_11_gram199_run0 :=
  box36653_11_gram199_run0_eq

def box36653_11_gram199 : Tree 11 := .close 5 0x80a5a083a321a1803180
private theorem box36653_11_gram199_checked : box36653_11_gram199.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram197_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram199_run (by decide +kernel)

def box36653_11_gram197 : Tree 11 := .split 6 0xa085a052a285821081502150 0 8 (87089276379343) box36653_11_gram198 box36653_11_gram199
private theorem box36653_11_gram197_checked : box36653_11_gram197.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram196_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram197_run box36653_11_gram197_left_eq box36653_11_gram197_right_eq box36653_11_gram198_checked box36653_11_gram199_checked

private def box36653_11_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram196_right.bind (run row36653Orientation.signs 8 0x64a0a052a285612082106052405181502150))).map Grid.toRows)
private def box36653_11_gram200_run0 : Option (Grid 11) := box36653_11_gram200_run0Rows.map Grid.ofRows
private theorem box36653_11_gram200_run0_eq : (box36653_11_gram196_right.bind (run row36653Orientation.signs 8 0x64a0a052a285612082106052405181502150)) = box36653_11_gram200_run0 := by decide +kernel

private def box36653_11_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram200_run0.bind (run row36653Orientation.signs 1 0x64a0))).map Grid.toRows)
private def box36653_11_gram200_run8 : Option (Grid 11) := box36653_11_gram200_run8Rows.map Grid.ofRows
private theorem box36653_11_gram200_run8_eq : (box36653_11_gram200_run0.bind (run row36653Orientation.signs 1 0x64a0)) = box36653_11_gram200_run8 := by decide +kernel

private theorem box36653_11_gram200_run : box36653_11_gram196_right.bind (run row36653Orientation.signs 9 0x64a0a052a285612082106052405181502150) = box36653_11_gram200_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x64a0a052a285612082106052405181502150 box36653_11_gram200_run0_eq (box36653_11_gram200_run8_eq)

private def box36653_11_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram200_run8 0 0 0 8 (87089276379343) false).map Grid.toRows)
private def box36653_11_gram200_left : Option (Grid 11) := box36653_11_gram200_leftRows.map Grid.ofRows
private theorem box36653_11_gram200_left_eq : splitChild? row36653Orientation.signs box36653_11_gram200_run8 0 0 0 8 (87089276379343) false = box36653_11_gram200_left := by decide +kernel

private def box36653_11_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram200_run8 0 0 0 8 (87089276379343) true).map Grid.toRows)
private def box36653_11_gram200_right : Option (Grid 11) := box36653_11_gram200_rightRows.map Grid.ofRows
private theorem box36653_11_gram200_right_eq : splitChild? row36653Orientation.signs box36653_11_gram200_run8 0 0 0 8 (87089276379343) true = box36653_11_gram200_right := by decide +kernel

private def box36653_11_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram200_left.bind (run row36653Orientation.signs 8 0x4286643161846431a285618464a053108210a08342514380318082508150))).map Grid.toRows)
private def box36653_11_gram201_run0 : Option (Grid 11) := box36653_11_gram201_run0Rows.map Grid.ofRows
private theorem box36653_11_gram201_run0_eq : (box36653_11_gram200_left.bind (run row36653Orientation.signs 8 0x4286643161846431a285618464a053108210a08342514380318082508150)) = box36653_11_gram201_run0 := by decide +kernel

private def box36653_11_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram201_run0.bind (run row36653Orientation.signs 7 0x4286643161846431a285618464a0))).map Grid.toRows)
private def box36653_11_gram201_run8 : Option (Grid 11) := box36653_11_gram201_run8Rows.map Grid.ofRows
private theorem box36653_11_gram201_run8_eq : (box36653_11_gram201_run0.bind (run row36653Orientation.signs 7 0x4286643161846431a285618464a0)) = box36653_11_gram201_run8 := by decide +kernel

private theorem box36653_11_gram201_run : box36653_11_gram200_left.bind (run row36653Orientation.signs 15 0x4286643161846431a285618464a053108210a08342514380318082508150) = box36653_11_gram201_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x4286643161846431a285618464a053108210a08342514380318082508150 box36653_11_gram201_run0_eq (box36653_11_gram201_run8_eq)

private def box36653_11_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram201_run8 0 0 0 5 (136994537865100) false).map Grid.toRows)
private def box36653_11_gram201_left : Option (Grid 11) := box36653_11_gram201_leftRows.map Grid.ofRows
private theorem box36653_11_gram201_left_eq : splitChild? row36653Orientation.signs box36653_11_gram201_run8 0 0 0 5 (136994537865100) false = box36653_11_gram201_left := by decide +kernel

private def box36653_11_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram201_run8 0 0 0 5 (136994537865100) true).map Grid.toRows)
private def box36653_11_gram201_right : Option (Grid 11) := box36653_11_gram201_rightRows.map Grid.ofRows
private theorem box36653_11_gram201_right_eq : splitChild? row36653Orientation.signs box36653_11_gram201_run8 0 0 0 5 (136994537865100) true = box36653_11_gram201_right := by decide +kernel

private def box36653_11_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram201_left.bind (run row36653Orientation.signs 8 0xa380a360a685a085a0836582a052a34242313280318082508150))).map Grid.toRows)
private def box36653_11_gram202_run0 : Option (Grid 11) := box36653_11_gram202_run0Rows.map Grid.ofRows
private theorem box36653_11_gram202_run0_eq : (box36653_11_gram201_left.bind (run row36653Orientation.signs 8 0xa380a360a685a085a0836582a052a34242313280318082508150)) = box36653_11_gram202_run0 := by decide +kernel

private def box36653_11_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram202_run0.bind (run row36653Orientation.signs 5 0xa380a360a685a085a083))).map Grid.toRows)
private def box36653_11_gram202_run8 : Option (Grid 11) := box36653_11_gram202_run8Rows.map Grid.ofRows
private theorem box36653_11_gram202_run8_eq : (box36653_11_gram202_run0.bind (run row36653Orientation.signs 5 0xa380a360a685a085a083)) = box36653_11_gram202_run8 := by decide +kernel

private theorem box36653_11_gram202_run : box36653_11_gram201_left.bind (run row36653Orientation.signs 13 0xa380a360a685a085a0836582a052a34242313280318082508150) = box36653_11_gram202_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa380a360a685a085a0836582a052a34242313280318082508150 box36653_11_gram202_run0_eq (box36653_11_gram202_run8_eq)

def box36653_11_gram202 : Tree 11 := .close 13 0xa380a360a685a085a0836582a052a34242313280318082508150
private theorem box36653_11_gram202_checked : box36653_11_gram202.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram201_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram202_run (by decide +kernel)

private def box36653_11_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram201_right.bind (run row36653Orientation.signs 8 0xa083a360a350a085a0546052405154805380))).map Grid.toRows)
private def box36653_11_gram203_run0 : Option (Grid 11) := box36653_11_gram203_run0Rows.map Grid.ofRows
private theorem box36653_11_gram203_run0_eq : (box36653_11_gram201_right.bind (run row36653Orientation.signs 8 0xa083a360a350a085a0546052405154805380)) = box36653_11_gram203_run0 := by decide +kernel

private def box36653_11_gram203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram203_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_11_gram203_run8 : Option (Grid 11) := box36653_11_gram203_run8Rows.map Grid.ofRows
private theorem box36653_11_gram203_run8_eq : (box36653_11_gram203_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_11_gram203_run8 := by decide +kernel

private theorem box36653_11_gram203_run : box36653_11_gram201_right.bind (run row36653Orientation.signs 9 0xa083a360a350a085a0546052405154805380) = box36653_11_gram203_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a360a350a085a0546052405154805380 box36653_11_gram203_run0_eq (box36653_11_gram203_run8_eq)

def box36653_11_gram203 : Tree 11 := .close 9 0xa083a360a350a085a0546052405154805380
private theorem box36653_11_gram203_checked : box36653_11_gram203.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram201_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram203_run (by decide +kernel)

def box36653_11_gram201 : Tree 11 := .split 15 0x4286643161846431a285618464a053108210a08342514380318082508150 0 5 (136994537865100) box36653_11_gram202 box36653_11_gram203
private theorem box36653_11_gram201_checked : box36653_11_gram201.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram200_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram201_run box36653_11_gram201_left_eq box36653_11_gram201_right_eq box36653_11_gram202_checked box36653_11_gram203_checked

private def box36653_11_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram200_right.bind (run row36653Orientation.signs 8 0xa85050a8a085a051a120a083a3424286a28564318210618442514380318082508150))).map Grid.toRows)
private def box36653_11_gram204_run0 : Option (Grid 11) := box36653_11_gram204_run0Rows.map Grid.ofRows
private theorem box36653_11_gram204_run0_eq : (box36653_11_gram200_right.bind (run row36653Orientation.signs 8 0xa85050a8a085a051a120a083a3424286a28564318210618442514380318082508150)) = box36653_11_gram204_run0 := by decide +kernel

private def box36653_11_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram204_run0.bind (run row36653Orientation.signs 8 0xa85050a8a085a051a120a083a3424286a285))).map Grid.toRows)
private def box36653_11_gram204_run8 : Option (Grid 11) := box36653_11_gram204_run8Rows.map Grid.ofRows
private theorem box36653_11_gram204_run8_eq : (box36653_11_gram204_run0.bind (run row36653Orientation.signs 8 0xa85050a8a085a051a120a083a3424286a285)) = box36653_11_gram204_run8 := by decide +kernel

private def box36653_11_gram204_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram204_run8.bind (run row36653Orientation.signs 1 0xa850))).map Grid.toRows)
private def box36653_11_gram204_run16 : Option (Grid 11) := box36653_11_gram204_run16Rows.map Grid.ofRows
private theorem box36653_11_gram204_run16_eq : (box36653_11_gram204_run8.bind (run row36653Orientation.signs 1 0xa850)) = box36653_11_gram204_run16 := by decide +kernel

private theorem box36653_11_gram204_run : box36653_11_gram200_right.bind (run row36653Orientation.signs 17 0xa85050a8a085a051a120a083a3424286a28564318210618442514380318082508150) = box36653_11_gram204_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0xa85050a8a085a051a120a083a3424286a28564318210618442514380318082508150 box36653_11_gram204_run0_eq (run_from_eq row36653Orientation.signs 8 1 0xa85050a8a085a051a120a083a3424286a285 box36653_11_gram204_run8_eq (box36653_11_gram204_run16_eq))

def box36653_11_gram204 : Tree 11 := .close 17 0xa85050a8a085a051a120a083a3424286a28564318210618442514380318082508150
private theorem box36653_11_gram204_checked : box36653_11_gram204.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram200_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram204_run (by decide +kernel)

def box36653_11_gram200 : Tree 11 := .split 9 0x64a0a052a285612082106052405181502150 0 8 (87089276379343) box36653_11_gram201 box36653_11_gram204
private theorem box36653_11_gram200_checked : box36653_11_gram200.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram196_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram200_run box36653_11_gram200_left_eq box36653_11_gram200_right_eq box36653_11_gram201_checked box36653_11_gram204_checked

def box36653_11_gram196 : Tree 11 := .split 2 0xa68565a8 0 5 (124518222493661) box36653_11_gram197 box36653_11_gram200
private theorem box36653_11_gram196_checked : box36653_11_gram196.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram195_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram196_run box36653_11_gram196_left_eq box36653_11_gram196_right_eq box36653_11_gram197_checked box36653_11_gram200_checked

private theorem box36653_11_gram205_run : box36653_11_gram195_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram195_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram195_right

private def box36653_11_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram195_right 0 0 0 5 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram205_left : Option (Grid 11) := box36653_11_gram205_leftRows.map Grid.ofRows
private theorem box36653_11_gram205_left_eq : splitChild? row36653Orientation.signs box36653_11_gram195_right 0 0 0 5 (124518222493661) false = box36653_11_gram205_left := by decide +kernel

private def box36653_11_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram195_right 0 0 0 5 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram205_right : Option (Grid 11) := box36653_11_gram205_rightRows.map Grid.ofRows
private theorem box36653_11_gram205_right_eq : splitChild? row36653Orientation.signs box36653_11_gram195_right 0 0 0 5 (124518222493661) true = box36653_11_gram205_right := by decide +kernel

private def box36653_11_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram205_left.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_11_gram206_run0 : Option (Grid 11) := box36653_11_gram206_run0Rows.map Grid.ofRows
private theorem box36653_11_gram206_run0_eq : (box36653_11_gram205_left.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a285318082508150)) = box36653_11_gram206_run0 := by decide +kernel

private def box36653_11_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram206_run0.bind (run row36653Orientation.signs 2 0xa083a350))).map Grid.toRows)
private def box36653_11_gram206_run8 : Option (Grid 11) := box36653_11_gram206_run8Rows.map Grid.ofRows
private theorem box36653_11_gram206_run8_eq : (box36653_11_gram206_run0.bind (run row36653Orientation.signs 2 0xa083a350)) = box36653_11_gram206_run8 := by decide +kernel

private theorem box36653_11_gram206_run : box36653_11_gram205_left.bind (run row36653Orientation.signs 10 0xa083a350a085a05253805310a285318082508150) = box36653_11_gram206_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a350a085a05253805310a285318082508150 box36653_11_gram206_run0_eq (box36653_11_gram206_run8_eq)

def box36653_11_gram206 : Tree 11 := .close 10 0xa083a350a085a05253805310a285318082508150
private theorem box36653_11_gram206_checked : box36653_11_gram206.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram205_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram206_run (by decide +kernel)

private def box36653_11_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram205_right.bind (run row36653Orientation.signs 5 0x53104051318081502150))).map Grid.toRows)
private def box36653_11_gram207_run0 : Option (Grid 11) := box36653_11_gram207_run0Rows.map Grid.ofRows
private theorem box36653_11_gram207_run0_eq : (box36653_11_gram205_right.bind (run row36653Orientation.signs 5 0x53104051318081502150)) = box36653_11_gram207_run0 := by decide +kernel

private theorem box36653_11_gram207_run : box36653_11_gram205_right.bind (run row36653Orientation.signs 5 0x53104051318081502150) = box36653_11_gram207_run0 :=
  box36653_11_gram207_run0_eq

private def box36653_11_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram207_run0 0 0 0 8 (87089276379343) false).map Grid.toRows)
private def box36653_11_gram207_left : Option (Grid 11) := box36653_11_gram207_leftRows.map Grid.ofRows
private theorem box36653_11_gram207_left_eq : splitChild? row36653Orientation.signs box36653_11_gram207_run0 0 0 0 8 (87089276379343) false = box36653_11_gram207_left := by decide +kernel

private def box36653_11_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram207_run0 0 0 0 8 (87089276379343) true).map Grid.toRows)
private def box36653_11_gram207_right : Option (Grid 11) := box36653_11_gram207_rightRows.map Grid.ofRows
private theorem box36653_11_gram207_right_eq : splitChild? row36653Orientation.signs box36653_11_gram207_run0 0 0 0 8 (87089276379343) true = box36653_11_gram207_right := by decide +kernel

private def box36653_11_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram207_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_11_gram208_run0 : Option (Grid 11) := box36653_11_gram208_run0Rows.map Grid.ofRows
private theorem box36653_11_gram208_run0_eq : (box36653_11_gram207_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250)) = box36653_11_gram208_run0 := by decide +kernel

private theorem box36653_11_gram208_run : box36653_11_gram207_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250) = box36653_11_gram208_run0 :=
  box36653_11_gram208_run0_eq

def box36653_11_gram208 : Tree 11 := .close 8 0x80a5a083a350a085a052a28553808250
private theorem box36653_11_gram208_checked : box36653_11_gram208.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram207_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram208_run (by decide +kernel)

private def box36653_11_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram207_right.bind (run row36653Orientation.signs 8 0xa052a285a0838210a384438082508150))).map Grid.toRows)
private def box36653_11_gram209_run0 : Option (Grid 11) := box36653_11_gram209_run0Rows.map Grid.ofRows
private theorem box36653_11_gram209_run0_eq : (box36653_11_gram207_right.bind (run row36653Orientation.signs 8 0xa052a285a0838210a384438082508150)) = box36653_11_gram209_run0 := by decide +kernel

private theorem box36653_11_gram209_run : box36653_11_gram207_right.bind (run row36653Orientation.signs 8 0xa052a285a0838210a384438082508150) = box36653_11_gram209_run0 :=
  box36653_11_gram209_run0_eq

private def box36653_11_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram209_run0 0 0 5 8 (-112041907122223) false).map Grid.toRows)
private def box36653_11_gram209_left : Option (Grid 11) := box36653_11_gram209_leftRows.map Grid.ofRows
private theorem box36653_11_gram209_left_eq : splitChild? row36653Orientation.signs box36653_11_gram209_run0 0 0 5 8 (-112041907122223) false = box36653_11_gram209_left := by decide +kernel

private def box36653_11_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram209_run0 0 0 5 8 (-112041907122223) true).map Grid.toRows)
private def box36653_11_gram209_right : Option (Grid 11) := box36653_11_gram209_rightRows.map Grid.ofRows
private theorem box36653_11_gram209_right_eq : splitChild? row36653Orientation.signs box36653_11_gram209_run0 0 0 5 8 (-112041907122223) true = box36653_11_gram209_right := by decide +kernel

private def box36653_11_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram209_left.bind (run row36653Orientation.signs 8 0xa380a350a085a083a052a321a285a185538031808150))).map Grid.toRows)
private def box36653_11_gram210_run0 : Option (Grid 11) := box36653_11_gram210_run0Rows.map Grid.ofRows
private theorem box36653_11_gram210_run0_eq : (box36653_11_gram209_left.bind (run row36653Orientation.signs 8 0xa380a350a085a083a052a321a285a185538031808150)) = box36653_11_gram210_run0 := by decide +kernel

private def box36653_11_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram210_run0.bind (run row36653Orientation.signs 3 0xa380a350a085))).map Grid.toRows)
private def box36653_11_gram210_run8 : Option (Grid 11) := box36653_11_gram210_run8Rows.map Grid.ofRows
private theorem box36653_11_gram210_run8_eq : (box36653_11_gram210_run0.bind (run row36653Orientation.signs 3 0xa380a350a085)) = box36653_11_gram210_run8 := by decide +kernel

private theorem box36653_11_gram210_run : box36653_11_gram209_left.bind (run row36653Orientation.signs 11 0xa380a350a085a083a052a321a285a185538031808150) = box36653_11_gram210_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa380a350a085a083a052a321a285a185538031808150 box36653_11_gram210_run0_eq (box36653_11_gram210_run8_eq)

def box36653_11_gram210 : Tree 11 := .close 11 0xa380a350a085a083a052a321a285a185538031808150
private theorem box36653_11_gram210_checked : box36653_11_gram210.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram209_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram210_run (by decide +kernel)

private def box36653_11_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram209_right.bind (run row36653Orientation.signs 8 0xa380a340a386a685a0856582408182508150))).map Grid.toRows)
private def box36653_11_gram211_run0 : Option (Grid 11) := box36653_11_gram211_run0Rows.map Grid.ofRows
private theorem box36653_11_gram211_run0_eq : (box36653_11_gram209_right.bind (run row36653Orientation.signs 8 0xa380a340a386a685a0856582408182508150)) = box36653_11_gram211_run0 := by decide +kernel

private def box36653_11_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram211_run0.bind (run row36653Orientation.signs 1 0xa380))).map Grid.toRows)
private def box36653_11_gram211_run8 : Option (Grid 11) := box36653_11_gram211_run8Rows.map Grid.ofRows
private theorem box36653_11_gram211_run8_eq : (box36653_11_gram211_run0.bind (run row36653Orientation.signs 1 0xa380)) = box36653_11_gram211_run8 := by decide +kernel

private theorem box36653_11_gram211_run : box36653_11_gram209_right.bind (run row36653Orientation.signs 9 0xa380a340a386a685a0856582408182508150) = box36653_11_gram211_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa380a340a386a685a0856582408182508150 box36653_11_gram211_run0_eq (box36653_11_gram211_run8_eq)

def box36653_11_gram211 : Tree 11 := .close 9 0xa380a340a386a685a0856582408182508150
private theorem box36653_11_gram211_checked : box36653_11_gram211.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram209_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram211_run (by decide +kernel)

def box36653_11_gram209 : Tree 11 := .split 8 0xa052a285a0838210a384438082508150 5 8 (-112041907122223) box36653_11_gram210 box36653_11_gram211
private theorem box36653_11_gram209_checked : box36653_11_gram209.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram207_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram209_run box36653_11_gram209_left_eq box36653_11_gram209_right_eq box36653_11_gram210_checked box36653_11_gram211_checked

def box36653_11_gram207 : Tree 11 := .split 5 0x53104051318081502150 0 8 (87089276379343) box36653_11_gram208 box36653_11_gram209
private theorem box36653_11_gram207_checked : box36653_11_gram207.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram205_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram207_run box36653_11_gram207_left_eq box36653_11_gram207_right_eq box36653_11_gram208_checked box36653_11_gram209_checked

def box36653_11_gram205 : Tree 11 := .split 0 0x0 0 5 (124518222493661) box36653_11_gram206 box36653_11_gram207
private theorem box36653_11_gram205_checked : box36653_11_gram205.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram195_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram205_run box36653_11_gram205_left_eq box36653_11_gram205_right_eq box36653_11_gram206_checked box36653_11_gram207_checked

def box36653_11_gram195 : Tree 11 := .split 1 0xa083 5 8 (-124518222493662) box36653_11_gram196 box36653_11_gram205
private theorem box36653_11_gram195_checked : box36653_11_gram195.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram183_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram195_run box36653_11_gram195_left_eq box36653_11_gram195_right_eq box36653_11_gram196_checked box36653_11_gram205_checked

def box36653_11_gram183 : Tree 11 := .split 0 0x0 0 8 (74612961007904) box36653_11_gram184 box36653_11_gram195
private theorem box36653_11_gram183_checked : box36653_11_gram183.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram173_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram183_run box36653_11_gram183_left_eq box36653_11_gram183_right_eq box36653_11_gram184_checked box36653_11_gram195_checked

def box36653_11_gram173 : Tree 11 := .split 0 0x0 5 8 (-149470853236540) box36653_11_gram174 box36653_11_gram183
private theorem box36653_11_gram173_checked : box36653_11_gram173.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram161_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram173_run box36653_11_gram173_left_eq box36653_11_gram173_right_eq box36653_11_gram174_checked box36653_11_gram183_checked

def box36653_11_gram161 : Tree 11 := .split 1 0x2150 0 8 (49660330265026) box36653_11_gram162 box36653_11_gram173
theorem box36653_11_gram161_checked : box36653_11_gram161.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram160_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram161_run box36653_11_gram161_left_eq box36653_11_gram161_right_eq box36653_11_gram162_checked box36653_11_gram173_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

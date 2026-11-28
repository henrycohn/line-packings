module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box13.Bounds

/-! # Gram checks for row 29713 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29713_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram0_right.bind (run row29713Orientation.signs 1 0xa9b1))).map Grid.toRows)
private def box29713_13_gram36_run0 : Option (Grid 12) := box29713_13_gram36_run0Rows.map Grid.ofRows
private theorem box29713_13_gram36_run0_eq : (box29713_13_gram0_right.bind (run row29713Orientation.signs 1 0xa9b1)) = box29713_13_gram36_run0 := by decide +kernel

private theorem box29713_13_gram36_run : box29713_13_gram0_right.bind (run row29713Orientation.signs 1 0xa9b1) = box29713_13_gram36_run0 :=
  box29713_13_gram36_run0_eq

private def box29713_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram36_run0 0 0 5 10 (-71777135437912) false).map Grid.toRows)
private def box29713_13_gram36_left : Option (Grid 12) := box29713_13_gram36_leftRows.map Grid.ofRows
private theorem box29713_13_gram36_left_eq : splitChild? row29713Orientation.signs box29713_13_gram36_run0 0 0 5 10 (-71777135437912) false = box29713_13_gram36_left := by decide +kernel

private def box29713_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram36_run0 0 0 5 10 (-71777135437912) true).map Grid.toRows)
private def box29713_13_gram36_right : Option (Grid 12) := box29713_13_gram36_rightRows.map Grid.ofRows
private theorem box29713_13_gram36_right_eq : splitChild? row29713Orientation.signs box29713_13_gram36_run0 0 0 5 10 (-71777135437912) true = box29713_13_gram36_right := by decide +kernel

private def box29713_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram36_left.bind (run row29713Orientation.signs 4 0x50a771a591a3a153))).map Grid.toRows)
private def box29713_13_gram37_run0 : Option (Grid 12) := box29713_13_gram37_run0Rows.map Grid.ofRows
private theorem box29713_13_gram37_run0_eq : (box29713_13_gram36_left.bind (run row29713Orientation.signs 4 0x50a771a591a3a153)) = box29713_13_gram37_run0 := by decide +kernel

private theorem box29713_13_gram37_run : box29713_13_gram36_left.bind (run row29713Orientation.signs 4 0x50a771a591a3a153) = box29713_13_gram37_run0 :=
  box29713_13_gram37_run0_eq

private def box29713_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram37_run0 0 0 1 10 (142630780219396) false).map Grid.toRows)
private def box29713_13_gram37_left : Option (Grid 12) := box29713_13_gram37_leftRows.map Grid.ofRows
private theorem box29713_13_gram37_left_eq : splitChild? row29713Orientation.signs box29713_13_gram37_run0 0 0 1 10 (142630780219396) false = box29713_13_gram37_left := by decide +kernel

private def box29713_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram37_run0 0 0 1 10 (142630780219396) true).map Grid.toRows)
private def box29713_13_gram37_right : Option (Grid 12) := box29713_13_gram37_rightRows.map Grid.ofRows
private theorem box29713_13_gram37_right_eq : splitChild? row29713Orientation.signs box29713_13_gram37_run0 0 0 1 10 (142630780219396) true = box29713_13_gram37_right := by decide +kernel

private theorem box29713_13_gram38_run : box29713_13_gram37_left.bind (run row29713Orientation.signs 0 0x0) = box29713_13_gram37_left :=
  run_from_zero row29713Orientation.signs 0 box29713_13_gram37_left

private def box29713_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram37_left 0 0 1 10 (129219731374157) false).map Grid.toRows)
private def box29713_13_gram38_left : Option (Grid 12) := box29713_13_gram38_leftRows.map Grid.ofRows
private theorem box29713_13_gram38_left_eq : splitChild? row29713Orientation.signs box29713_13_gram37_left 0 0 1 10 (129219731374157) false = box29713_13_gram38_left := by decide +kernel

private def box29713_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram37_left 0 0 1 10 (129219731374157) true).map Grid.toRows)
private def box29713_13_gram38_right : Option (Grid 12) := box29713_13_gram38_rightRows.map Grid.ofRows
private theorem box29713_13_gram38_right_eq : splitChild? row29713Orientation.signs box29713_13_gram37_left 0 0 1 10 (129219731374157) true = box29713_13_gram38_right := by decide +kernel

private def box29713_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram38_left.bind (run row29713Orientation.signs 26 0x817487a1a87487a1a874a86440a1a54176a0a47064b5604396b1b461405175a071a0b6a5b4a561a543a1b0a150a1a451a541a031))).map Grid.toRows)
private def box29713_13_gram39_run0 : Option (Grid 12) := box29713_13_gram39_run0Rows.map Grid.ofRows
private theorem box29713_13_gram39_run0_eq : (box29713_13_gram38_left.bind (run row29713Orientation.signs 26 0x817487a1a87487a1a874a86440a1a54176a0a47064b5604396b1b461405175a071a0b6a5b4a561a543a1b0a150a1a451a541a031)) = box29713_13_gram39_run0 := by decide +kernel

private theorem box29713_13_gram39_run : box29713_13_gram38_left.bind (run row29713Orientation.signs 26 0x817487a1a87487a1a874a86440a1a54176a0a47064b5604396b1b461405175a071a0b6a5b4a561a543a1b0a150a1a451a541a031) = box29713_13_gram39_run0 :=
  box29713_13_gram39_run0_eq

private def box29713_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram39_run0 0 0 5 10 (-82343775111409) false).map Grid.toRows)
private def box29713_13_gram39_left : Option (Grid 12) := box29713_13_gram39_leftRows.map Grid.ofRows
private theorem box29713_13_gram39_left_eq : splitChild? row29713Orientation.signs box29713_13_gram39_run0 0 0 5 10 (-82343775111409) false = box29713_13_gram39_left := by decide +kernel

private def box29713_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram39_run0 0 0 5 10 (-82343775111409) true).map Grid.toRows)
private def box29713_13_gram39_right : Option (Grid 12) := box29713_13_gram39_rightRows.map Grid.ofRows
private theorem box29713_13_gram39_right_eq : splitChild? row29713Orientation.signs box29713_13_gram39_run0 0 0 5 10 (-82343775111409) true = box29713_13_gram39_right := by decide +kernel

private def box29713_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram39_left.bind (run row29713Orientation.signs 32 0x938683a463a496846384a8649463a8438643867296b187a143a19681a451a831a47063ba83b964b5b6a576a5b4a5b3a571a561a5b36576a475a453a4a15443a140a1b861a451))).map Grid.toRows)
private def box29713_13_gram40_run0 : Option (Grid 12) := box29713_13_gram40_run0Rows.map Grid.ofRows
private theorem box29713_13_gram40_run0_eq : (box29713_13_gram39_left.bind (run row29713Orientation.signs 32 0x938683a463a496846384a8649463a8438643867296b187a143a19681a451a831a47063ba83b964b5b6a576a5b4a5b3a571a561a5b36576a475a453a4a15443a140a1b861a451)) = box29713_13_gram40_run0 := by decide +kernel

private def box29713_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram40_run0.bind (run row29713Orientation.signs 3 0x938683a463a4))).map Grid.toRows)
private def box29713_13_gram40_run32 : Option (Grid 12) := box29713_13_gram40_run32Rows.map Grid.ofRows
private theorem box29713_13_gram40_run32_eq : (box29713_13_gram40_run0.bind (run row29713Orientation.signs 3 0x938683a463a4)) = box29713_13_gram40_run32 := by decide +kernel

private theorem box29713_13_gram40_run : box29713_13_gram39_left.bind (run row29713Orientation.signs 35 0x938683a463a496846384a8649463a8438643867296b187a143a19681a451a831a47063ba83b964b5b6a576a5b4a5b3a571a561a5b36576a475a453a4a15443a140a1b861a451) = box29713_13_gram40_run32 :=
  run_from_eq row29713Orientation.signs 32 3 0x938683a463a496846384a8649463a8438643867296b187a143a19681a451a831a47063ba83b964b5b6a576a5b4a5b3a571a561a5b36576a475a453a4a15443a140a1b861a451 box29713_13_gram40_run0_eq (box29713_13_gram40_run32_eq)

def box29713_13_gram40 : Tree 12 := .close 35 0x938683a463a496846384a8649463a8438643867296b187a143a19681a451a831a47063ba83b964b5b6a576a5b4a5b3a571a561a5b36576a475a453a4a15443a140a1b861a451
private theorem box29713_13_gram40_checked : box29713_13_gram40.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box29713_13_gram40_run (by decide +kernel)

private def box29713_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram39_right.bind (run row29713Orientation.signs 32 0x8174867287a1a874817487a1817487a1817487a1a874817487a171a0a8748174a864706287a160ba64b576a5b0a5b0646043b46176a064b5b6a5b4a561a560a5))).map Grid.toRows)
private def box29713_13_gram41_run0 : Option (Grid 12) := box29713_13_gram41_run0Rows.map Grid.ofRows
private theorem box29713_13_gram41_run0_eq : (box29713_13_gram39_right.bind (run row29713Orientation.signs 32 0x8174867287a1a874817487a1817487a1817487a1a874817487a171a0a8748174a864706287a160ba64b576a5b0a5b0646043b46176a064b5b6a5b4a561a560a5)) = box29713_13_gram41_run0 := by decide +kernel

private theorem box29713_13_gram41_run : box29713_13_gram39_right.bind (run row29713Orientation.signs 32 0x8174867287a1a874817487a1817487a1817487a1a874817487a171a0a8748174a864706287a160ba64b576a5b0a5b0646043b46176a064b5b6a5b4a561a560a5) = box29713_13_gram41_run0 :=
  box29713_13_gram41_run0_eq

private def box29713_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram41_run0 0 0 1 10 (122514206951537) false).map Grid.toRows)
private def box29713_13_gram41_left : Option (Grid 12) := box29713_13_gram41_leftRows.map Grid.ofRows
private theorem box29713_13_gram41_left_eq : splitChild? row29713Orientation.signs box29713_13_gram41_run0 0 0 1 10 (122514206951537) false = box29713_13_gram41_left := by decide +kernel

private def box29713_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_13_gram41_run0 0 0 1 10 (122514206951537) true).map Grid.toRows)
private def box29713_13_gram41_right : Option (Grid 12) := box29713_13_gram41_rightRows.map Grid.ofRows
private theorem box29713_13_gram41_right_eq : splitChild? row29713Orientation.signs box29713_13_gram41_run0 0 0 1 10 (122514206951537) true = box29713_13_gram41_right := by decide +kernel

private def box29713_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram41_left.bind (run row29713Orientation.signs 32 0x543153bab398b8a6438664b5b4a5b3a5a8658364648386438543867243a1b8915381a831a47063ba83b9b39885a6438676a58174a864836485438672706287a185a1b891b86140517541a83171a063ba60ba83b964b576a5b4a5b3a5b0a58174b36483646043867287a1b3a143a1b0a150a140a1b861a4517541a03171a0))).map Grid.toRows)
private def box29713_13_gram42_run0 : Option (Grid 12) := box29713_13_gram42_run0Rows.map Grid.ofRows
private theorem box29713_13_gram42_run0_eq : (box29713_13_gram41_left.bind (run row29713Orientation.signs 32 0x543153bab398b8a6438664b5b4a5b3a5a8658364648386438543867243a1b8915381a831a47063ba83b9b39885a6438676a58174a864836485438672706287a185a1b891b86140517541a83171a063ba60ba83b964b576a5b4a5b3a5b0a58174b36483646043867287a1b3a143a1b0a150a140a1b861a4517541a03171a0)) = box29713_13_gram42_run0 := by decide +kernel

private def box29713_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram42_run0.bind (run row29713Orientation.signs 31 0x543153bab398b8a6438664b5b4a5b3a5a8658364648386438543867243a1b8915381a831a47063ba83b9b39885a6438676a58174a8648364854386727062))).map Grid.toRows)
private def box29713_13_gram42_run32 : Option (Grid 12) := box29713_13_gram42_run32Rows.map Grid.ofRows
private theorem box29713_13_gram42_run32_eq : (box29713_13_gram42_run0.bind (run row29713Orientation.signs 31 0x543153bab398b8a6438664b5b4a5b3a5a8658364648386438543867243a1b8915381a831a47063ba83b9b39885a6438676a58174a8648364854386727062)) = box29713_13_gram42_run32 := by decide +kernel

private theorem box29713_13_gram42_run : box29713_13_gram41_left.bind (run row29713Orientation.signs 63 0x543153bab398b8a6438664b5b4a5b3a5a8658364648386438543867243a1b8915381a831a47063ba83b9b39885a6438676a58174a864836485438672706287a185a1b891b86140517541a83171a063ba60ba83b964b576a5b4a5b3a5b0a58174b36483646043867287a1b3a143a1b0a150a140a1b861a4517541a03171a0) = box29713_13_gram42_run32 :=
  run_from_eq row29713Orientation.signs 32 31 0x543153bab398b8a6438664b5b4a5b3a5a8658364648386438543867243a1b8915381a831a47063ba83b9b39885a6438676a58174a864836485438672706287a185a1b891b86140517541a83171a063ba60ba83b964b576a5b4a5b3a5b0a58174b36483646043867287a1b3a143a1b0a150a140a1b861a4517541a03171a0 box29713_13_gram42_run0_eq (box29713_13_gram42_run32_eq)

def box29713_13_gram42 : Tree 12 := .close 63 0x543153bab398b8a6438664b5b4a5b3a5a8658364648386438543867243a1b8915381a831a47063ba83b9b39885a6438676a58174a864836485438672706287a185a1b891b86140517541a83171a063ba60ba83b964b576a5b4a5b3a5b0a58174b36483646043867287a1b3a143a1b0a150a140a1b861a4517541a03171a0
private theorem box29713_13_gram42_checked : box29713_13_gram42.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box29713_13_gram42_run (by decide +kernel)

private def box29713_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram41_right.bind (run row29713Orientation.signs 32 0xa084a864a8438672806286b187a140a1b891b86180514051a831a47060ba83b964b5b4a5b3a561a5b0a58174b36491a360438672a9b187a143a1b0a150a140a1b861a451a03171a0))).map Grid.toRows)
private def box29713_13_gram43_run0 : Option (Grid 12) := box29713_13_gram43_run0Rows.map Grid.ofRows
private theorem box29713_13_gram43_run0_eq : (box29713_13_gram41_right.bind (run row29713Orientation.signs 32 0xa084a864a8438672806286b187a140a1b891b86180514051a831a47060ba83b964b5b4a5b3a561a5b0a58174b36491a360438672a9b187a143a1b0a150a140a1b861a451a03171a0)) = box29713_13_gram43_run0 := by decide +kernel

private def box29713_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram43_run0.bind (run row29713Orientation.signs 4 0xa084a864a8438672))).map Grid.toRows)
private def box29713_13_gram43_run32 : Option (Grid 12) := box29713_13_gram43_run32Rows.map Grid.ofRows
private theorem box29713_13_gram43_run32_eq : (box29713_13_gram43_run0.bind (run row29713Orientation.signs 4 0xa084a864a8438672)) = box29713_13_gram43_run32 := by decide +kernel

private theorem box29713_13_gram43_run : box29713_13_gram41_right.bind (run row29713Orientation.signs 36 0xa084a864a8438672806286b187a140a1b891b86180514051a831a47060ba83b964b5b4a5b3a561a5b0a58174b36491a360438672a9b187a143a1b0a150a140a1b861a451a03171a0) = box29713_13_gram43_run32 :=
  run_from_eq row29713Orientation.signs 32 4 0xa084a864a8438672806286b187a140a1b891b86180514051a831a47060ba83b964b5b4a5b3a561a5b0a58174b36491a360438672a9b187a143a1b0a150a140a1b861a451a03171a0 box29713_13_gram43_run0_eq (box29713_13_gram43_run32_eq)

def box29713_13_gram43 : Tree 12 := .close 36 0xa084a864a8438672806286b187a140a1b891b86180514051a831a47060ba83b964b5b4a5b3a561a5b0a58174b36491a360438672a9b187a143a1b0a150a140a1b861a451a03171a0
private theorem box29713_13_gram43_checked : box29713_13_gram43.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box29713_13_gram43_run (by decide +kernel)

def box29713_13_gram41 : Tree 12 := .split 32 0x8174867287a1a874817487a1817487a1817487a1a874817487a171a0a8748174a864706287a160ba64b576a5b0a5b0646043b46176a064b5b6a5b4a561a560a5 1 10 (122514206951537) box29713_13_gram42 box29713_13_gram43
private theorem box29713_13_gram41_checked : box29713_13_gram41.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box29713_13_gram41_run box29713_13_gram41_left_eq box29713_13_gram41_right_eq box29713_13_gram42_checked box29713_13_gram43_checked

def box29713_13_gram39 : Tree 12 := .split 26 0x817487a1a87487a1a874a86440a1a54176a0a47064b5604396b1b461405175a071a0b6a5b4a561a543a1b0a150a1a451a541a031 5 10 (-82343775111409) box29713_13_gram40 box29713_13_gram41
private theorem box29713_13_gram39_checked : box29713_13_gram39.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box29713_13_gram39_run box29713_13_gram39_left_eq box29713_13_gram39_right_eq box29713_13_gram40_checked box29713_13_gram41_checked

private def box29713_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram38_right.bind (run row29713Orientation.signs 4 0xa07440a1a451a031))).map Grid.toRows)
private def box29713_13_gram44_run0 : Option (Grid 12) := box29713_13_gram44_run0Rows.map Grid.ofRows
private theorem box29713_13_gram44_run0_eq : (box29713_13_gram38_right.bind (run row29713Orientation.signs 4 0xa07440a1a451a031)) = box29713_13_gram44_run0 := by decide +kernel

private theorem box29713_13_gram44_run : box29713_13_gram38_right.bind (run row29713Orientation.signs 4 0xa07440a1a451a031) = box29713_13_gram44_run0 :=
  box29713_13_gram44_run0_eq

def box29713_13_gram44 : Tree 12 := .close 4 0xa07440a1a451a031
private theorem box29713_13_gram44_checked : box29713_13_gram44.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box29713_13_gram44_run (by decide +kernel)

def box29713_13_gram38 : Tree 12 := .split 0 0x0 1 10 (129219731374157) box29713_13_gram39 box29713_13_gram44
private theorem box29713_13_gram38_checked : box29713_13_gram38.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box29713_13_gram38_run box29713_13_gram38_left_eq box29713_13_gram38_right_eq box29713_13_gram39_checked box29713_13_gram44_checked

private def box29713_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram37_right.bind (run row29713Orientation.signs 1 0xa051))).map Grid.toRows)
private def box29713_13_gram45_run0 : Option (Grid 12) := box29713_13_gram45_run0Rows.map Grid.ofRows
private theorem box29713_13_gram45_run0_eq : (box29713_13_gram37_right.bind (run row29713Orientation.signs 1 0xa051)) = box29713_13_gram45_run0 := by decide +kernel

private theorem box29713_13_gram45_run : box29713_13_gram37_right.bind (run row29713Orientation.signs 1 0xa051) = box29713_13_gram45_run0 :=
  box29713_13_gram45_run0_eq

def box29713_13_gram45 : Tree 12 := .close 1 0xa051
private theorem box29713_13_gram45_checked : box29713_13_gram45.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box29713_13_gram45_run (by decide +kernel)

def box29713_13_gram37 : Tree 12 := .split 4 0x50a771a591a3a153 1 10 (142630780219396) box29713_13_gram38 box29713_13_gram45
private theorem box29713_13_gram37_checked : box29713_13_gram37.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box29713_13_gram37_run box29713_13_gram37_left_eq box29713_13_gram37_right_eq box29713_13_gram38_checked box29713_13_gram45_checked

private def box29713_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_13_gram36_right.bind (run row29713Orientation.signs 4 0xb5a6b6a5a5b6b6a5))).map Grid.toRows)
private def box29713_13_gram46_run0 : Option (Grid 12) := box29713_13_gram46_run0Rows.map Grid.ofRows
private theorem box29713_13_gram46_run0_eq : (box29713_13_gram36_right.bind (run row29713Orientation.signs 4 0xb5a6b6a5a5b6b6a5)) = box29713_13_gram46_run0 := by decide +kernel

private theorem box29713_13_gram46_run : box29713_13_gram36_right.bind (run row29713Orientation.signs 4 0xb5a6b6a5a5b6b6a5) = box29713_13_gram46_run0 :=
  box29713_13_gram46_run0_eq

def box29713_13_gram46 : Tree 12 := .close 4 0xb5a6b6a5a5b6b6a5
private theorem box29713_13_gram46_checked : box29713_13_gram46.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box29713_13_gram46_run (by decide +kernel)

def box29713_13_gram36 : Tree 12 := .split 1 0xa9b1 5 10 (-71777135437912) box29713_13_gram37 box29713_13_gram46
theorem box29713_13_gram36_checked : box29713_13_gram36.checkToFrom row29713Orientation.signs (fun _ => false) box29713_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box29713_13_gram36_run box29713_13_gram36_left_eq box29713_13_gram36_right_eq box29713_13_gram37_checked box29713_13_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

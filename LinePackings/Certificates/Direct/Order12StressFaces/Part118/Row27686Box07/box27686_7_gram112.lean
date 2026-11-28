module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram111_left.bind (run row27686Orientation.signs 3 0xa941a4717041))).map Grid.toRows)
private def box27686_7_gram112_run0 : Option (Grid 12) := box27686_7_gram112_run0Rows.map Grid.ofRows
private theorem box27686_7_gram112_run0_eq : (box27686_7_gram111_left.bind (run row27686Orientation.signs 3 0xa941a4717041)) = box27686_7_gram112_run0 := by decide +kernel

private theorem box27686_7_gram112_run : box27686_7_gram111_left.bind (run row27686Orientation.signs 3 0xa941a4717041) = box27686_7_gram112_run0 :=
  box27686_7_gram112_run0_eq

private def box27686_7_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram112_run0 0 0 3 7 (-11866337580396) false).map Grid.toRows)
private def box27686_7_gram112_left : Option (Grid 12) := box27686_7_gram112_leftRows.map Grid.ofRows
private theorem box27686_7_gram112_left_eq : splitChild? row27686Orientation.signs box27686_7_gram112_run0 0 0 3 7 (-11866337580396) false = box27686_7_gram112_left := by decide +kernel

private def box27686_7_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram112_run0 0 0 3 7 (-11866337580396) true).map Grid.toRows)
private def box27686_7_gram112_right : Option (Grid 12) := box27686_7_gram112_rightRows.map Grid.ofRows
private theorem box27686_7_gram112_right_eq : splitChild? row27686Orientation.signs box27686_7_gram112_run0 0 0 3 7 (-11866337580396) true = box27686_7_gram112_right := by decide +kernel

private def box27686_7_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram112_left.bind (run row27686Orientation.signs 11 0x97409073703143709740713090737031974071307031))).map Grid.toRows)
private def box27686_7_gram113_run0 : Option (Grid 12) := box27686_7_gram113_run0Rows.map Grid.ofRows
private theorem box27686_7_gram113_run0_eq : (box27686_7_gram112_left.bind (run row27686Orientation.signs 11 0x97409073703143709740713090737031974071307031)) = box27686_7_gram113_run0 := by decide +kernel

private theorem box27686_7_gram113_run : box27686_7_gram112_left.bind (run row27686Orientation.signs 11 0x97409073703143709740713090737031974071307031) = box27686_7_gram113_run0 :=
  box27686_7_gram113_run0_eq

private def box27686_7_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram113_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram113_left : Option (Grid 12) := box27686_7_gram113_leftRows.map Grid.ofRows
private theorem box27686_7_gram113_left_eq : splitChild? row27686Orientation.signs box27686_7_gram113_run0 0 0 1 10 (134803401766387) false = box27686_7_gram113_left := by decide +kernel

private def box27686_7_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram113_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram113_right : Option (Grid 12) := box27686_7_gram113_rightRows.map Grid.ofRows
private theorem box27686_7_gram113_right_eq : splitChild? row27686Orientation.signs box27686_7_gram113_run0 0 0 1 10 (134803401766387) true = box27686_7_gram113_right := by decide +kernel

private def box27686_7_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram113_left.bind (run row27686Orientation.signs 6 0xa051a041504154a1a471a341))).map Grid.toRows)
private def box27686_7_gram114_run0 : Option (Grid 12) := box27686_7_gram114_run0Rows.map Grid.ofRows
private theorem box27686_7_gram114_run0_eq : (box27686_7_gram113_left.bind (run row27686Orientation.signs 6 0xa051a041504154a1a471a341)) = box27686_7_gram114_run0 := by decide +kernel

private theorem box27686_7_gram114_run : box27686_7_gram113_left.bind (run row27686Orientation.signs 6 0xa051a041504154a1a471a341) = box27686_7_gram114_run0 :=
  box27686_7_gram114_run0_eq

private def box27686_7_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram114_run0 0 0 1 7 (-177479057920539) false).map Grid.toRows)
private def box27686_7_gram114_left : Option (Grid 12) := box27686_7_gram114_leftRows.map Grid.ofRows
private theorem box27686_7_gram114_left_eq : splitChild? row27686Orientation.signs box27686_7_gram114_run0 0 0 1 7 (-177479057920539) false = box27686_7_gram114_left := by decide +kernel

private def box27686_7_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram114_run0 0 0 1 7 (-177479057920539) true).map Grid.toRows)
private def box27686_7_gram114_right : Option (Grid 12) := box27686_7_gram114_rightRows.map Grid.ofRows
private theorem box27686_7_gram114_right_eq : splitChild? row27686Orientation.signs box27686_7_gram114_run0 0 0 1 7 (-177479057920539) true = box27686_7_gram114_right := by decide +kernel

private def box27686_7_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram114_left.bind (run row27686Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27686_7_gram115_run0 : Option (Grid 12) := box27686_7_gram115_run0Rows.map Grid.ofRows
private theorem box27686_7_gram115_run0_eq : (box27686_7_gram114_left.bind (run row27686Orientation.signs 1 0x3071)) = box27686_7_gram115_run0 := by decide +kernel

private theorem box27686_7_gram115_run : box27686_7_gram114_left.bind (run row27686Orientation.signs 1 0x3071) = box27686_7_gram115_run0 :=
  box27686_7_gram115_run0_eq

def box27686_7_gram115 : Tree 12 := .close 1 0x3071
private theorem box27686_7_gram115_checked : box27686_7_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram114_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram115_run (by decide +kernel)

private def box27686_7_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram114_right.bind (run row27686Orientation.signs 15 0xa983a341a4909870a94080a3a983a341a041987087a380a3a471a3714371))).map Grid.toRows)
private def box27686_7_gram116_run0 : Option (Grid 12) := box27686_7_gram116_run0Rows.map Grid.ofRows
private theorem box27686_7_gram116_run0_eq : (box27686_7_gram114_right.bind (run row27686Orientation.signs 15 0xa983a341a4909870a94080a3a983a341a041987087a380a3a471a3714371)) = box27686_7_gram116_run0 := by decide +kernel

private theorem box27686_7_gram116_run : box27686_7_gram114_right.bind (run row27686Orientation.signs 15 0xa983a341a4909870a94080a3a983a341a041987087a380a3a471a3714371) = box27686_7_gram116_run0 :=
  box27686_7_gram116_run0_eq

def box27686_7_gram116 : Tree 12 := .close 15 0xa983a341a4909870a94080a3a983a341a041987087a380a3a471a3714371
private theorem box27686_7_gram116_checked : box27686_7_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram114_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram116_run (by decide +kernel)

def box27686_7_gram114 : Tree 12 := .split 6 0xa051a041504154a1a471a341 1 7 (-177479057920539) box27686_7_gram115 box27686_7_gram116
private theorem box27686_7_gram114_checked : box27686_7_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram113_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram114_run box27686_7_gram114_left_eq box27686_7_gram114_right_eq box27686_7_gram115_checked box27686_7_gram116_checked

private def box27686_7_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram113_right.bind (run row27686Orientation.signs 32 0x73a8a37073a8879370319740713073a8879370319740713073a8879370319740713073a8879370319740713073a88793907370319740713073a88793907370319740713073a88793907370319740713073a887939073703173a88793987080a787a380a38793a051a341a041987087a380a3507375a1a471a451a341a041))).map Grid.toRows)
private def box27686_7_gram117_run0 : Option (Grid 12) := box27686_7_gram117_run0Rows.map Grid.ofRows
private theorem box27686_7_gram117_run0_eq : (box27686_7_gram113_right.bind (run row27686Orientation.signs 32 0x73a8a37073a8879370319740713073a8879370319740713073a8879370319740713073a8879370319740713073a88793907370319740713073a88793907370319740713073a88793907370319740713073a887939073703173a88793987080a787a380a38793a051a341a041987087a380a3507375a1a471a451a341a041)) = box27686_7_gram117_run0 := by decide +kernel

private def box27686_7_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram117_run0.bind (run row27686Orientation.signs 31 0x73a8a37073a8879370319740713073a8879370319740713073a8879370319740713073a8879370319740713073a88793907370319740713073a887939073))).map Grid.toRows)
private def box27686_7_gram117_run32 : Option (Grid 12) := box27686_7_gram117_run32Rows.map Grid.ofRows
private theorem box27686_7_gram117_run32_eq : (box27686_7_gram117_run0.bind (run row27686Orientation.signs 31 0x73a8a37073a8879370319740713073a8879370319740713073a8879370319740713073a8879370319740713073a88793907370319740713073a887939073)) = box27686_7_gram117_run32 := by decide +kernel

private theorem box27686_7_gram117_run : box27686_7_gram113_right.bind (run row27686Orientation.signs 63 0x73a8a37073a8879370319740713073a8879370319740713073a8879370319740713073a8879370319740713073a88793907370319740713073a88793907370319740713073a88793907370319740713073a887939073703173a88793987080a787a380a38793a051a341a041987087a380a3507375a1a471a451a341a041) = box27686_7_gram117_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x73a8a37073a8879370319740713073a8879370319740713073a8879370319740713073a8879370319740713073a88793907370319740713073a88793907370319740713073a88793907370319740713073a887939073703173a88793987080a787a380a38793a051a341a041987087a380a3507375a1a471a451a341a041 box27686_7_gram117_run0_eq (box27686_7_gram117_run32_eq)

def box27686_7_gram117 : Tree 12 := .close 63 0x73a8a37073a8879370319740713073a8879370319740713073a8879370319740713073a8879370319740713073a88793907370319740713073a88793907370319740713073a88793907370319740713073a887939073703173a88793987080a787a380a38793a051a341a041987087a380a3507375a1a471a451a341a041
private theorem box27686_7_gram117_checked : box27686_7_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram113_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram117_run (by decide +kernel)

def box27686_7_gram113 : Tree 12 := .split 11 0x97409073703143709740713090737031974071307031 1 10 (134803401766387) box27686_7_gram114 box27686_7_gram117
private theorem box27686_7_gram113_checked : box27686_7_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram112_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram113_run box27686_7_gram113_left_eq box27686_7_gram113_right_eq box27686_7_gram114_checked box27686_7_gram117_checked

private def box27686_7_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram112_right.bind (run row27686Orientation.signs 15 0x7031a3709740713080939073703197407130a051507375a1753170317130))).map Grid.toRows)
private def box27686_7_gram118_run0 : Option (Grid 12) := box27686_7_gram118_run0Rows.map Grid.ofRows
private theorem box27686_7_gram118_run0_eq : (box27686_7_gram112_right.bind (run row27686Orientation.signs 15 0x7031a3709740713080939073703197407130a051507375a1753170317130)) = box27686_7_gram118_run0 := by decide +kernel

private theorem box27686_7_gram118_run : box27686_7_gram112_right.bind (run row27686Orientation.signs 15 0x7031a3709740713080939073703197407130a051507375a1753170317130) = box27686_7_gram118_run0 :=
  box27686_7_gram118_run0_eq

private def box27686_7_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram118_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram118_left : Option (Grid 12) := box27686_7_gram118_leftRows.map Grid.ofRows
private theorem box27686_7_gram118_left_eq : splitChild? row27686Orientation.signs box27686_7_gram118_run0 0 0 1 10 (134803401766387) false = box27686_7_gram118_left := by decide +kernel

private def box27686_7_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram118_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram118_right : Option (Grid 12) := box27686_7_gram118_rightRows.map Grid.ofRows
private theorem box27686_7_gram118_right_eq : splitChild? row27686Orientation.signs box27686_7_gram118_run0 0 0 1 10 (134803401766387) true = box27686_7_gram118_right := by decide +kernel

private def box27686_7_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram118_left.bind (run row27686Orientation.signs 14 0xa741a490713070a9a097a983a9709870a37087a380a3a073a051a341))).map Grid.toRows)
private def box27686_7_gram119_run0 : Option (Grid 12) := box27686_7_gram119_run0Rows.map Grid.ofRows
private theorem box27686_7_gram119_run0_eq : (box27686_7_gram118_left.bind (run row27686Orientation.signs 14 0xa741a490713070a9a097a983a9709870a37087a380a3a073a051a341)) = box27686_7_gram119_run0 := by decide +kernel

private theorem box27686_7_gram119_run : box27686_7_gram118_left.bind (run row27686Orientation.signs 14 0xa741a490713070a9a097a983a9709870a37087a380a3a073a051a341) = box27686_7_gram119_run0 :=
  box27686_7_gram119_run0_eq

def box27686_7_gram119 : Tree 12 := .close 14 0xa741a490713070a9a097a983a9709870a37087a380a3a073a051a341
private theorem box27686_7_gram119_checked : box27686_7_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram118_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram119_run (by decide +kernel)

private def box27686_7_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram118_right.bind (run row27686Orientation.signs 9 0xa983a9709870a37587a380a375a1a051a341))).map Grid.toRows)
private def box27686_7_gram120_run0 : Option (Grid 12) := box27686_7_gram120_run0Rows.map Grid.ofRows
private theorem box27686_7_gram120_run0_eq : (box27686_7_gram118_right.bind (run row27686Orientation.signs 9 0xa983a9709870a37587a380a375a1a051a341)) = box27686_7_gram120_run0 := by decide +kernel

private theorem box27686_7_gram120_run : box27686_7_gram118_right.bind (run row27686Orientation.signs 9 0xa983a9709870a37587a380a375a1a051a341) = box27686_7_gram120_run0 :=
  box27686_7_gram120_run0_eq

def box27686_7_gram120 : Tree 12 := .close 9 0xa983a9709870a37587a380a375a1a051a341
private theorem box27686_7_gram120_checked : box27686_7_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram118_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram120_run (by decide +kernel)

def box27686_7_gram118 : Tree 12 := .split 15 0x7031a3709740713080939073703197407130a051507375a1753170317130 1 10 (134803401766387) box27686_7_gram119 box27686_7_gram120
private theorem box27686_7_gram118_checked : box27686_7_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram112_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram118_run box27686_7_gram118_left_eq box27686_7_gram118_right_eq box27686_7_gram119_checked box27686_7_gram120_checked

def box27686_7_gram112 : Tree 12 := .split 3 0xa941a4717041 3 7 (-11866337580396) box27686_7_gram113 box27686_7_gram118
theorem box27686_7_gram112_checked : box27686_7_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram111_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram112_run box27686_7_gram112_left_eq box27686_7_gram112_right_eq box27686_7_gram113_checked box27686_7_gram118_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box03.Bounds

/-! # Gram checks for row 30251 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30251_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram0_left.bind (run row30251Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30251_3_gram1_run0 : Option (Grid 12) := box30251_3_gram1_run0Rows.map Grid.ofRows
private theorem box30251_3_gram1_run0_eq : (box30251_3_gram0_left.bind (run row30251Orientation.signs 2 0xa0522150)) = box30251_3_gram1_run0 := by decide +kernel

private theorem box30251_3_gram1_run : box30251_3_gram0_left.bind (run row30251Orientation.signs 2 0xa0522150) = box30251_3_gram1_run0 :=
  box30251_3_gram1_run0_eq

private def box30251_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram1_run0 0 0 3 5 (-111046945961444) false).map Grid.toRows)
private def box30251_3_gram1_left : Option (Grid 12) := box30251_3_gram1_leftRows.map Grid.ofRows
private theorem box30251_3_gram1_left_eq : splitChild? row30251Orientation.signs box30251_3_gram1_run0 0 0 3 5 (-111046945961444) false = box30251_3_gram1_left := by decide +kernel

private def box30251_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram1_run0 0 0 3 5 (-111046945961444) true).map Grid.toRows)
private def box30251_3_gram1_right : Option (Grid 12) := box30251_3_gram1_rightRows.map Grid.ofRows
private theorem box30251_3_gram1_right_eq : splitChild? row30251Orientation.signs box30251_3_gram1_run0 0 0 3 5 (-111046945961444) true = box30251_3_gram1_right := by decide +kernel

private theorem box30251_3_gram2_run : box30251_3_gram1_left.bind (run row30251Orientation.signs 0 0x0) = box30251_3_gram1_left :=
  run_from_zero row30251Orientation.signs 0 box30251_3_gram1_left

private def box30251_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram1_left 0 0 3 10 (-111046945961444) false).map Grid.toRows)
private def box30251_3_gram2_left : Option (Grid 12) := box30251_3_gram2_leftRows.map Grid.ofRows
private theorem box30251_3_gram2_left_eq : splitChild? row30251Orientation.signs box30251_3_gram1_left 0 0 3 10 (-111046945961444) false = box30251_3_gram2_left := by decide +kernel

private def box30251_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram1_left 0 0 3 10 (-111046945961444) true).map Grid.toRows)
private def box30251_3_gram2_right : Option (Grid 12) := box30251_3_gram2_rightRows.map Grid.ofRows
private theorem box30251_3_gram2_right_eq : splitChild? row30251Orientation.signs box30251_3_gram1_left 0 0 3 10 (-111046945961444) true = box30251_3_gram2_right := by decide +kernel

private theorem box30251_3_gram3_run : box30251_3_gram2_left.bind (run row30251Orientation.signs 0 0x0) = box30251_3_gram2_left :=
  run_from_zero row30251Orientation.signs 0 box30251_3_gram2_left

private def box30251_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram2_left 0 0 0 5 (63937605559042) false).map Grid.toRows)
private def box30251_3_gram3_left : Option (Grid 12) := box30251_3_gram3_leftRows.map Grid.ofRows
private theorem box30251_3_gram3_left_eq : splitChild? row30251Orientation.signs box30251_3_gram2_left 0 0 0 5 (63937605559042) false = box30251_3_gram3_left := by decide +kernel

private def box30251_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram2_left 0 0 0 5 (63937605559042) true).map Grid.toRows)
private def box30251_3_gram3_right : Option (Grid 12) := box30251_3_gram3_rightRows.map Grid.ofRows
private theorem box30251_3_gram3_right_eq : splitChild? row30251Orientation.signs box30251_3_gram2_left 0 0 0 5 (63937605559042) true = box30251_3_gram3_right := by decide +kernel

private def box30251_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram3_left.bind (run row30251Orientation.signs 30 0xa065a063a651a0516530612053a7a186a6736153605350217650215075306530612053a7a652a0526032502132502150753065305021215050212150))).map Grid.toRows)
private def box30251_3_gram4_run0 : Option (Grid 12) := box30251_3_gram4_run0Rows.map Grid.ofRows
private theorem box30251_3_gram4_run0_eq : (box30251_3_gram3_left.bind (run row30251Orientation.signs 30 0xa065a063a651a0516530612053a7a186a6736153605350217650215075306530612053a7a652a0526032502132502150753065305021215050212150)) = box30251_3_gram4_run0 := by decide +kernel

private theorem box30251_3_gram4_run : box30251_3_gram3_left.bind (run row30251Orientation.signs 30 0xa065a063a651a0516530612053a7a186a6736153605350217650215075306530612053a7a652a0526032502132502150753065305021215050212150) = box30251_3_gram4_run0 :=
  box30251_3_gram4_run0_eq

def box30251_3_gram4 : Tree 12 := .close 30 0xa065a063a651a0516530612053a7a186a6736153605350217650215075306530612053a7a652a0526032502132502150753065305021215050212150
private theorem box30251_3_gram4_checked : box30251_3_gram4.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box30251_3_gram4_run (by decide +kernel)

private def box30251_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram3_right.bind (run row30251Orientation.signs 5 0x513053a7753053a77530))).map Grid.toRows)
private def box30251_3_gram5_run0 : Option (Grid 12) := box30251_3_gram5_run0Rows.map Grid.ofRows
private theorem box30251_3_gram5_run0_eq : (box30251_3_gram3_right.bind (run row30251Orientation.signs 5 0x513053a7753053a77530)) = box30251_3_gram5_run0 := by decide +kernel

private theorem box30251_3_gram5_run : box30251_3_gram3_right.bind (run row30251Orientation.signs 5 0x513053a7753053a77530) = box30251_3_gram5_run0 :=
  box30251_3_gram5_run0_eq

def box30251_3_gram5 : Tree 12 := .close 5 0x513053a7753053a77530
private theorem box30251_3_gram5_checked : box30251_3_gram5.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box30251_3_gram5_run (by decide +kernel)

def box30251_3_gram3 : Tree 12 := .split 0 0x0 0 5 (63937605559042) box30251_3_gram4 box30251_3_gram5
private theorem box30251_3_gram3_checked : box30251_3_gram3.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box30251_3_gram3_run box30251_3_gram3_left_eq box30251_3_gram3_right_eq box30251_3_gram4_checked box30251_3_gram5_checked

private def box30251_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram2_right.bind (run row30251Orientation.signs 27 0xa852a681653182653165768153616531713082a571a5316575a3a651a186a8538753a6536153a6525361653161206153603232a5a073))).map Grid.toRows)
private def box30251_3_gram6_run0 : Option (Grid 12) := box30251_3_gram6_run0Rows.map Grid.ofRows
private theorem box30251_3_gram6_run0_eq : (box30251_3_gram2_right.bind (run row30251Orientation.signs 27 0xa852a681653182653165768153616531713082a571a5316575a3a651a186a8538753a6536153a6525361653161206153603232a5a073)) = box30251_3_gram6_run0 := by decide +kernel

private theorem box30251_3_gram6_run : box30251_3_gram2_right.bind (run row30251Orientation.signs 27 0xa852a681653182653165768153616531713082a571a5316575a3a651a186a8538753a6536153a6525361653161206153603232a5a073) = box30251_3_gram6_run0 :=
  box30251_3_gram6_run0_eq

private def box30251_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram6_run0 0 0 3 10 (-63937605559043) false).map Grid.toRows)
private def box30251_3_gram6_left : Option (Grid 12) := box30251_3_gram6_leftRows.map Grid.ofRows
private theorem box30251_3_gram6_left_eq : splitChild? row30251Orientation.signs box30251_3_gram6_run0 0 0 3 10 (-63937605559043) false = box30251_3_gram6_left := by decide +kernel

private def box30251_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram6_run0 0 0 3 10 (-63937605559043) true).map Grid.toRows)
private def box30251_3_gram6_right : Option (Grid 12) := box30251_3_gram6_rightRows.map Grid.ofRows
private theorem box30251_3_gram6_right_eq : splitChild? row30251Orientation.signs box30251_3_gram6_run0 0 0 3 10 (-63937605559043) true = box30251_3_gram6_right := by decide +kernel

private def box30251_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram6_left.bind (run row30251Orientation.signs 6 0x51a6a18661a586a3a673a853))).map Grid.toRows)
private def box30251_3_gram7_run0 : Option (Grid 12) := box30251_3_gram7_run0Rows.map Grid.ofRows
private theorem box30251_3_gram7_run0_eq : (box30251_3_gram6_left.bind (run row30251Orientation.signs 6 0x51a6a18661a586a3a673a853)) = box30251_3_gram7_run0 := by decide +kernel

private theorem box30251_3_gram7_run : box30251_3_gram6_left.bind (run row30251Orientation.signs 6 0x51a6a18661a586a3a673a853) = box30251_3_gram7_run0 :=
  box30251_3_gram7_run0_eq

def box30251_3_gram7 : Tree 12 := .close 6 0x51a6a18661a586a3a673a853
private theorem box30251_3_gram7_checked : box30251_3_gram7.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box30251_3_gram7_run (by decide +kernel)

private def box30251_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram6_right.bind (run row30251Orientation.signs 10 0x631031a881a661a5a165316565a360a3a853a653))).map Grid.toRows)
private def box30251_3_gram8_run0 : Option (Grid 12) := box30251_3_gram8_run0Rows.map Grid.ofRows
private theorem box30251_3_gram8_run0_eq : (box30251_3_gram6_right.bind (run row30251Orientation.signs 10 0x631031a881a661a5a165316565a360a3a853a653)) = box30251_3_gram8_run0 := by decide +kernel

private theorem box30251_3_gram8_run : box30251_3_gram6_right.bind (run row30251Orientation.signs 10 0x631031a881a661a5a165316565a360a3a853a653) = box30251_3_gram8_run0 :=
  box30251_3_gram8_run0_eq

def box30251_3_gram8 : Tree 12 := .close 10 0x631031a881a661a5a165316565a360a3a853a653
private theorem box30251_3_gram8_checked : box30251_3_gram8.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box30251_3_gram8_run (by decide +kernel)

def box30251_3_gram6 : Tree 12 := .split 27 0xa852a681653182653165768153616531713082a571a5316575a3a651a186a8538753a6536153a6525361653161206153603232a5a073 3 10 (-63937605559043) box30251_3_gram7 box30251_3_gram8
private theorem box30251_3_gram6_checked : box30251_3_gram6.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box30251_3_gram6_run box30251_3_gram6_left_eq box30251_3_gram6_right_eq box30251_3_gram7_checked box30251_3_gram8_checked

def box30251_3_gram2 : Tree 12 := .split 0 0x0 3 10 (-111046945961444) box30251_3_gram3 box30251_3_gram6
private theorem box30251_3_gram2_checked : box30251_3_gram2.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box30251_3_gram2_run box30251_3_gram2_left_eq box30251_3_gram2_right_eq box30251_3_gram3_checked box30251_3_gram6_checked

private theorem box30251_3_gram9_run : box30251_3_gram1_right.bind (run row30251Orientation.signs 0 0x0) = box30251_3_gram1_right :=
  run_from_zero row30251Orientation.signs 0 box30251_3_gram1_right

private def box30251_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram1_right 0 0 3 10 (-111046945961444) false).map Grid.toRows)
private def box30251_3_gram9_left : Option (Grid 12) := box30251_3_gram9_leftRows.map Grid.ofRows
private theorem box30251_3_gram9_left_eq : splitChild? row30251Orientation.signs box30251_3_gram1_right 0 0 3 10 (-111046945961444) false = box30251_3_gram9_left := by decide +kernel

private def box30251_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram1_right 0 0 3 10 (-111046945961444) true).map Grid.toRows)
private def box30251_3_gram9_right : Option (Grid 12) := box30251_3_gram9_rightRows.map Grid.ofRows
private theorem box30251_3_gram9_right_eq : splitChild? row30251Orientation.signs box30251_3_gram1_right 0 0 3 10 (-111046945961444) true = box30251_3_gram9_right := by decide +kernel

private theorem box30251_3_gram10_run : box30251_3_gram9_left.bind (run row30251Orientation.signs 0 0x0) = box30251_3_gram9_left :=
  run_from_zero row30251Orientation.signs 0 box30251_3_gram9_left

private def box30251_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram9_left 0 0 3 5 (-63937605559043) false).map Grid.toRows)
private def box30251_3_gram10_left : Option (Grid 12) := box30251_3_gram10_leftRows.map Grid.ofRows
private theorem box30251_3_gram10_left_eq : splitChild? row30251Orientation.signs box30251_3_gram9_left 0 0 3 5 (-63937605559043) false = box30251_3_gram10_left := by decide +kernel

private def box30251_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram9_left 0 0 3 5 (-63937605559043) true).map Grid.toRows)
private def box30251_3_gram10_right : Option (Grid 12) := box30251_3_gram10_rightRows.map Grid.ofRows
private theorem box30251_3_gram10_right_eq : splitChild? row30251Orientation.signs box30251_3_gram9_left 0 0 3 5 (-63937605559043) true = box30251_3_gram10_right := by decide +kernel

private theorem box30251_3_gram11_run : box30251_3_gram10_left.bind (run row30251Orientation.signs 0 0x0) = box30251_3_gram10_left :=
  run_from_zero row30251Orientation.signs 0 box30251_3_gram10_left

private def box30251_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram10_left 0 0 0 5 (63937605559042) false).map Grid.toRows)
private def box30251_3_gram11_left : Option (Grid 12) := box30251_3_gram11_leftRows.map Grid.ofRows
private theorem box30251_3_gram11_left_eq : splitChild? row30251Orientation.signs box30251_3_gram10_left 0 0 0 5 (63937605559042) false = box30251_3_gram11_left := by decide +kernel

private def box30251_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram10_left 0 0 0 5 (63937605559042) true).map Grid.toRows)
private def box30251_3_gram11_right : Option (Grid 12) := box30251_3_gram11_rightRows.map Grid.ofRows
private theorem box30251_3_gram11_right_eq : splitChild? row30251Orientation.signs box30251_3_gram10_left 0 0 0 5 (63937605559042) true = box30251_3_gram11_right := by decide +kernel

private def box30251_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram11_left.bind (run row30251Orientation.signs 2 0x50212150))).map Grid.toRows)
private def box30251_3_gram12_run0 : Option (Grid 12) := box30251_3_gram12_run0Rows.map Grid.ofRows
private theorem box30251_3_gram12_run0_eq : (box30251_3_gram11_left.bind (run row30251Orientation.signs 2 0x50212150)) = box30251_3_gram12_run0 := by decide +kernel

private theorem box30251_3_gram12_run : box30251_3_gram11_left.bind (run row30251Orientation.signs 2 0x50212150) = box30251_3_gram12_run0 :=
  box30251_3_gram12_run0_eq

private def box30251_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram12_run0 0 0 3 10 (-158156286363845) false).map Grid.toRows)
private def box30251_3_gram12_left : Option (Grid 12) := box30251_3_gram12_leftRows.map Grid.ofRows
private theorem box30251_3_gram12_left_eq : splitChild? row30251Orientation.signs box30251_3_gram12_run0 0 0 3 10 (-158156286363845) false = box30251_3_gram12_left := by decide +kernel

private def box30251_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram12_run0 0 0 3 10 (-158156286363845) true).map Grid.toRows)
private def box30251_3_gram12_right : Option (Grid 12) := box30251_3_gram12_rightRows.map Grid.ofRows
private theorem box30251_3_gram12_right_eq : splitChild? row30251Orientation.signs box30251_3_gram12_run0 0 0 3 10 (-158156286363845) true = box30251_3_gram12_right := by decide +kernel

private def box30251_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram12_left.bind (run row30251Orientation.signs 22 0x71306032502121503210a673502131807650215080736032802150213250215087a375a3a853a05250212150))).map Grid.toRows)
private def box30251_3_gram13_run0 : Option (Grid 12) := box30251_3_gram13_run0Rows.map Grid.ofRows
private theorem box30251_3_gram13_run0_eq : (box30251_3_gram12_left.bind (run row30251Orientation.signs 22 0x71306032502121503210a673502131807650215080736032802150213250215087a375a3a853a05250212150)) = box30251_3_gram13_run0 := by decide +kernel

private theorem box30251_3_gram13_run : box30251_3_gram12_left.bind (run row30251Orientation.signs 22 0x71306032502121503210a673502131807650215080736032802150213250215087a375a3a853a05250212150) = box30251_3_gram13_run0 :=
  box30251_3_gram13_run0_eq

private def box30251_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram13_run0 0 0 3 5 (-87492275760244) false).map Grid.toRows)
private def box30251_3_gram13_left : Option (Grid 12) := box30251_3_gram13_leftRows.map Grid.ofRows
private theorem box30251_3_gram13_left_eq : splitChild? row30251Orientation.signs box30251_3_gram13_run0 0 0 3 5 (-87492275760244) false = box30251_3_gram13_left := by decide +kernel

private def box30251_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram13_run0 0 0 3 5 (-87492275760244) true).map Grid.toRows)
private def box30251_3_gram13_right : Option (Grid 12) := box30251_3_gram13_rightRows.map Grid.ofRows
private theorem box30251_3_gram13_right_eq : splitChild? row30251Orientation.signs box30251_3_gram13_run0 0 0 3 5 (-87492275760244) true = box30251_3_gram13_right := by decide +kernel

private def box30251_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram13_left.bind (run row30251Orientation.signs 19 0xa053a0626052603265a03250a62053a775a3a083a673a8538053a06260327650325075306530))).map Grid.toRows)
private def box30251_3_gram14_run0 : Option (Grid 12) := box30251_3_gram14_run0Rows.map Grid.ofRows
private theorem box30251_3_gram14_run0_eq : (box30251_3_gram13_left.bind (run row30251Orientation.signs 19 0xa053a0626052603265a03250a62053a775a3a083a673a8538053a06260327650325075306530)) = box30251_3_gram14_run0 := by decide +kernel

private theorem box30251_3_gram14_run : box30251_3_gram13_left.bind (run row30251Orientation.signs 19 0xa053a0626052603265a03250a62053a775a3a083a673a8538053a06260327650325075306530) = box30251_3_gram14_run0 :=
  box30251_3_gram14_run0_eq

def box30251_3_gram14 : Tree 12 := .close 19 0xa053a0626052603265a03250a62053a775a3a083a673a8538053a06260327650325075306530
private theorem box30251_3_gram14_checked : box30251_3_gram14.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box30251_3_gram14_run (by decide +kernel)

private def box30251_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram13_right.bind (run row30251Orientation.signs 13 0x206360a23210a673a053768131808130612071a575a3a0838053))).map Grid.toRows)
private def box30251_3_gram15_run0 : Option (Grid 12) := box30251_3_gram15_run0Rows.map Grid.ofRows
private theorem box30251_3_gram15_run0_eq : (box30251_3_gram13_right.bind (run row30251Orientation.signs 13 0x206360a23210a673a053768131808130612071a575a3a0838053)) = box30251_3_gram15_run0 := by decide +kernel

private theorem box30251_3_gram15_run : box30251_3_gram13_right.bind (run row30251Orientation.signs 13 0x206360a23210a673a053768131808130612071a575a3a0838053) = box30251_3_gram15_run0 :=
  box30251_3_gram15_run0_eq

def box30251_3_gram15 : Tree 12 := .close 13 0x206360a23210a673a053768131808130612071a575a3a0838053
private theorem box30251_3_gram15_checked : box30251_3_gram15.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box30251_3_gram15_run (by decide +kernel)

def box30251_3_gram13 : Tree 12 := .split 22 0x71306032502121503210a673502131807650215080736032802150213250215087a375a3a853a05250212150 3 5 (-87492275760244) box30251_3_gram14 box30251_3_gram15
private theorem box30251_3_gram13_checked : box30251_3_gram13.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box30251_3_gram13_run box30251_3_gram13_left_eq box30251_3_gram13_right_eq box30251_3_gram14_checked box30251_3_gram15_checked

private def box30251_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram12_right.bind (run row30251Orientation.signs 32 0xa062a632603232a0a350a083a67380738753a0626032802175a0a870765021503210a083a67380738753a06260328021502175a03180765021503210a083a6738073875375a031807650a083807387536032802150213250215075a3a853a05250212150))).map Grid.toRows)
private def box30251_3_gram16_run0 : Option (Grid 12) := box30251_3_gram16_run0Rows.map Grid.ofRows
private theorem box30251_3_gram16_run0_eq : (box30251_3_gram12_right.bind (run row30251Orientation.signs 32 0xa062a632603232a0a350a083a67380738753a0626032802175a0a870765021503210a083a67380738753a06260328021502175a03180765021503210a083a6738073875375a031807650a083807387536032802150213250215075a3a853a05250212150)) = box30251_3_gram16_run0 := by decide +kernel

private def box30251_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram16_run0.bind (run row30251Orientation.signs 18 0xa062a632603232a0a350a083a67380738753a0626032802175a0a870765021503210a083))).map Grid.toRows)
private def box30251_3_gram16_run32 : Option (Grid 12) := box30251_3_gram16_run32Rows.map Grid.ofRows
private theorem box30251_3_gram16_run32_eq : (box30251_3_gram16_run0.bind (run row30251Orientation.signs 18 0xa062a632603232a0a350a083a67380738753a0626032802175a0a870765021503210a083)) = box30251_3_gram16_run32 := by decide +kernel

private theorem box30251_3_gram16_run : box30251_3_gram12_right.bind (run row30251Orientation.signs 50 0xa062a632603232a0a350a083a67380738753a0626032802175a0a870765021503210a083a67380738753a06260328021502175a03180765021503210a083a6738073875375a031807650a083807387536032802150213250215075a3a853a05250212150) = box30251_3_gram16_run32 :=
  run_from_eq row30251Orientation.signs 32 18 0xa062a632603232a0a350a083a67380738753a0626032802175a0a870765021503210a083a67380738753a06260328021502175a03180765021503210a083a6738073875375a031807650a083807387536032802150213250215075a3a853a05250212150 box30251_3_gram16_run0_eq (box30251_3_gram16_run32_eq)

def box30251_3_gram16 : Tree 12 := .close 50 0xa062a632603232a0a350a083a67380738753a0626032802175a0a870765021503210a083a67380738753a06260328021502175a03180765021503210a083a6738073875375a031807650a083807387536032802150213250215075a3a853a05250212150
private theorem box30251_3_gram16_checked : box30251_3_gram16.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box30251_3_gram16_run (by decide +kernel)

def box30251_3_gram12 : Tree 12 := .split 2 0x50212150 3 10 (-158156286363845) box30251_3_gram13 box30251_3_gram16
private theorem box30251_3_gram12_checked : box30251_3_gram12.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box30251_3_gram12_run box30251_3_gram12_left_eq box30251_3_gram12_right_eq box30251_3_gram13_checked box30251_3_gram16_checked

private def box30251_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram11_right.bind (run row30251Orientation.signs 1 0x8053))).map Grid.toRows)
private def box30251_3_gram17_run0 : Option (Grid 12) := box30251_3_gram17_run0Rows.map Grid.ofRows
private theorem box30251_3_gram17_run0_eq : (box30251_3_gram11_right.bind (run row30251Orientation.signs 1 0x8053)) = box30251_3_gram17_run0 := by decide +kernel

private theorem box30251_3_gram17_run : box30251_3_gram11_right.bind (run row30251Orientation.signs 1 0x8053) = box30251_3_gram17_run0 :=
  box30251_3_gram17_run0_eq

private def box30251_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram17_run0 0 0 3 10 (-158156286363845) false).map Grid.toRows)
private def box30251_3_gram17_left : Option (Grid 12) := box30251_3_gram17_leftRows.map Grid.ofRows
private theorem box30251_3_gram17_left_eq : splitChild? row30251Orientation.signs box30251_3_gram17_run0 0 0 3 10 (-158156286363845) false = box30251_3_gram17_left := by decide +kernel

private def box30251_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram17_run0 0 0 3 10 (-158156286363845) true).map Grid.toRows)
private def box30251_3_gram17_right : Option (Grid 12) := box30251_3_gram17_rightRows.map Grid.ofRows
private theorem box30251_3_gram17_right_eq : splitChild? row30251Orientation.signs box30251_3_gram17_run0 0 0 3 10 (-158156286363845) true = box30251_3_gram17_right := by decide +kernel

private def box30251_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram17_left.bind (run row30251Orientation.signs 6 0x71303180807387a375a3a853))).map Grid.toRows)
private def box30251_3_gram18_run0 : Option (Grid 12) := box30251_3_gram18_run0Rows.map Grid.ofRows
private theorem box30251_3_gram18_run0_eq : (box30251_3_gram17_left.bind (run row30251Orientation.signs 6 0x71303180807387a375a3a853)) = box30251_3_gram18_run0 := by decide +kernel

private theorem box30251_3_gram18_run : box30251_3_gram17_left.bind (run row30251Orientation.signs 6 0x71303180807387a375a3a853) = box30251_3_gram18_run0 :=
  box30251_3_gram18_run0_eq

private def box30251_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram18_run0 0 0 0 5 (87492275760242) false).map Grid.toRows)
private def box30251_3_gram18_left : Option (Grid 12) := box30251_3_gram18_leftRows.map Grid.ofRows
private theorem box30251_3_gram18_left_eq : splitChild? row30251Orientation.signs box30251_3_gram18_run0 0 0 0 5 (87492275760242) false = box30251_3_gram18_left := by decide +kernel

private def box30251_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram18_run0 0 0 0 5 (87492275760242) true).map Grid.toRows)
private def box30251_3_gram18_right : Option (Grid 12) := box30251_3_gram18_rightRows.map Grid.ofRows
private theorem box30251_3_gram18_right_eq : splitChild? row30251Orientation.signs box30251_3_gram18_run0 0 0 0 5 (87492275760242) true = box30251_3_gram18_right := by decide +kernel

private theorem box30251_3_gram19_run : box30251_3_gram18_left.bind (run row30251Orientation.signs 0 0x0) = box30251_3_gram18_left :=
  run_from_zero row30251Orientation.signs 0 box30251_3_gram18_left

private def box30251_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram18_left 0 0 3 5 (-87492275760244) false).map Grid.toRows)
private def box30251_3_gram19_left : Option (Grid 12) := box30251_3_gram19_leftRows.map Grid.ofRows
private theorem box30251_3_gram19_left_eq : splitChild? row30251Orientation.signs box30251_3_gram18_left 0 0 3 5 (-87492275760244) false = box30251_3_gram19_left := by decide +kernel

private def box30251_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram18_left 0 0 3 5 (-87492275760244) true).map Grid.toRows)
private def box30251_3_gram19_right : Option (Grid 12) := box30251_3_gram19_rightRows.map Grid.ofRows
private theorem box30251_3_gram19_right_eq : splitChild? row30251Orientation.signs box30251_3_gram18_left 0 0 3 5 (-87492275760244) true = box30251_3_gram19_right := by decide +kernel

private def box30251_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram19_left.bind (run row30251Orientation.signs 5 0xa37575a3753053a77530))).map Grid.toRows)
private def box30251_3_gram20_run0 : Option (Grid 12) := box30251_3_gram20_run0Rows.map Grid.ofRows
private theorem box30251_3_gram20_run0_eq : (box30251_3_gram19_left.bind (run row30251Orientation.signs 5 0xa37575a3753053a77530)) = box30251_3_gram20_run0 := by decide +kernel

private theorem box30251_3_gram20_run : box30251_3_gram19_left.bind (run row30251Orientation.signs 5 0xa37575a3753053a77530) = box30251_3_gram20_run0 :=
  box30251_3_gram20_run0_eq

def box30251_3_gram20 : Tree 12 := .close 5 0xa37575a3753053a77530
private theorem box30251_3_gram20_checked : box30251_3_gram20.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box30251_3_gram20_run (by decide +kernel)

private def box30251_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram19_right.bind (run row30251Orientation.signs 32 0x865165a0a6708130612080a6a086a673706361536053a06260527681a6206120a083a67365738053605360527681a0517130a186a67365738073875376813180612071a575a3a8538753615380536053))).map Grid.toRows)
private def box30251_3_gram21_run0 : Option (Grid 12) := box30251_3_gram21_run0Rows.map Grid.ofRows
private theorem box30251_3_gram21_run0_eq : (box30251_3_gram19_right.bind (run row30251Orientation.signs 32 0x865165a0a6708130612080a6a086a673706361536053a06260527681a6206120a083a67365738053605360527681a0517130a186a67365738073875376813180612071a575a3a8538753615380536053)) = box30251_3_gram21_run0 := by decide +kernel

private def box30251_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram21_run0.bind (run row30251Orientation.signs 8 0x865165a0a6708130612080a6a086a673))).map Grid.toRows)
private def box30251_3_gram21_run32 : Option (Grid 12) := box30251_3_gram21_run32Rows.map Grid.ofRows
private theorem box30251_3_gram21_run32_eq : (box30251_3_gram21_run0.bind (run row30251Orientation.signs 8 0x865165a0a6708130612080a6a086a673)) = box30251_3_gram21_run32 := by decide +kernel

private theorem box30251_3_gram21_run : box30251_3_gram19_right.bind (run row30251Orientation.signs 40 0x865165a0a6708130612080a6a086a673706361536053a06260527681a6206120a083a67365738053605360527681a0517130a186a67365738073875376813180612071a575a3a8538753615380536053) = box30251_3_gram21_run32 :=
  run_from_eq row30251Orientation.signs 32 8 0x865165a0a6708130612080a6a086a673706361536053a06260527681a6206120a083a67365738053605360527681a0517130a186a67365738073875376813180612071a575a3a8538753615380536053 box30251_3_gram21_run0_eq (box30251_3_gram21_run32_eq)

def box30251_3_gram21 : Tree 12 := .close 40 0x865165a0a6708130612080a6a086a673706361536053a06260527681a6206120a083a67365738053605360527681a0517130a186a67365738073875376813180612071a575a3a8538753615380536053
private theorem box30251_3_gram21_checked : box30251_3_gram21.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box30251_3_gram21_run (by decide +kernel)

def box30251_3_gram19 : Tree 12 := .split 0 0x0 3 5 (-87492275760244) box30251_3_gram20 box30251_3_gram21
private theorem box30251_3_gram19_checked : box30251_3_gram19.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box30251_3_gram19_run box30251_3_gram19_left_eq box30251_3_gram19_right_eq box30251_3_gram20_checked box30251_3_gram21_checked

private def box30251_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram18_right.bind (run row30251Orientation.signs 32 0xa084a873876171a0765065206120a18671a575a370636153605360a2a06261526052a051753053a7a186a67365736153768175306520612053a771a5605321507530))).map Grid.toRows)
private def box30251_3_gram22_run0 : Option (Grid 12) := box30251_3_gram22_run0Rows.map Grid.ofRows
private theorem box30251_3_gram22_run0_eq : (box30251_3_gram18_right.bind (run row30251Orientation.signs 32 0xa084a873876171a0765065206120a18671a575a370636153605360a2a06261526052a051753053a7a186a67365736153768175306520612053a771a5605321507530)) = box30251_3_gram22_run0 := by decide +kernel

private def box30251_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram22_run0.bind (run row30251Orientation.signs 1 0xa084))).map Grid.toRows)
private def box30251_3_gram22_run32 : Option (Grid 12) := box30251_3_gram22_run32Rows.map Grid.ofRows
private theorem box30251_3_gram22_run32_eq : (box30251_3_gram22_run0.bind (run row30251Orientation.signs 1 0xa084)) = box30251_3_gram22_run32 := by decide +kernel

private theorem box30251_3_gram22_run : box30251_3_gram18_right.bind (run row30251Orientation.signs 33 0xa084a873876171a0765065206120a18671a575a370636153605360a2a06261526052a051753053a7a186a67365736153768175306520612053a771a5605321507530) = box30251_3_gram22_run32 :=
  run_from_eq row30251Orientation.signs 32 1 0xa084a873876171a0765065206120a18671a575a370636153605360a2a06261526052a051753053a7a186a67365736153768175306520612053a771a5605321507530 box30251_3_gram22_run0_eq (box30251_3_gram22_run32_eq)

def box30251_3_gram22 : Tree 12 := .close 33 0xa084a873876171a0765065206120a18671a575a370636153605360a2a06261526052a051753053a7a186a67365736153768175306520612053a771a5605321507530
private theorem box30251_3_gram22_checked : box30251_3_gram22.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box30251_3_gram22_run (by decide +kernel)

def box30251_3_gram18 : Tree 12 := .split 6 0x71303180807387a375a3a853 0 5 (87492275760242) box30251_3_gram19 box30251_3_gram22
private theorem box30251_3_gram18_checked : box30251_3_gram18.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box30251_3_gram18_run box30251_3_gram18_left_eq box30251_3_gram18_right_eq box30251_3_gram19_checked box30251_3_gram22_checked

private def box30251_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram17_right.bind (run row30251Orientation.signs 9 0xa673713031807683a0838073875375a3a853))).map Grid.toRows)
private def box30251_3_gram23_run0 : Option (Grid 12) := box30251_3_gram23_run0Rows.map Grid.ofRows
private theorem box30251_3_gram23_run0_eq : (box30251_3_gram17_right.bind (run row30251Orientation.signs 9 0xa673713031807683a0838073875375a3a853)) = box30251_3_gram23_run0 := by decide +kernel

private theorem box30251_3_gram23_run : box30251_3_gram17_right.bind (run row30251Orientation.signs 9 0xa673713031807683a0838073875375a3a853) = box30251_3_gram23_run0 :=
  box30251_3_gram23_run0_eq

private def box30251_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram23_run0 0 0 0 5 (87492275760242) false).map Grid.toRows)
private def box30251_3_gram23_left : Option (Grid 12) := box30251_3_gram23_leftRows.map Grid.ofRows
private theorem box30251_3_gram23_left_eq : splitChild? row30251Orientation.signs box30251_3_gram23_run0 0 0 0 5 (87492275760242) false = box30251_3_gram23_left := by decide +kernel

private def box30251_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram23_run0 0 0 0 5 (87492275760242) true).map Grid.toRows)
private def box30251_3_gram23_right : Option (Grid 12) := box30251_3_gram23_rightRows.map Grid.ofRows
private theorem box30251_3_gram23_right_eq : splitChild? row30251Orientation.signs box30251_3_gram23_run0 0 0 0 5 (87492275760242) true = box30251_3_gram23_right := by decide +kernel

private def box30251_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram23_left.bind (run row30251Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30251_3_gram24_run0 : Option (Grid 12) := box30251_3_gram24_run0Rows.map Grid.ofRows
private theorem box30251_3_gram24_run0_eq : (box30251_3_gram23_left.bind (run row30251Orientation.signs 2 0xa0522150)) = box30251_3_gram24_run0 := by decide +kernel

private theorem box30251_3_gram24_run : box30251_3_gram23_left.bind (run row30251Orientation.signs 2 0xa0522150) = box30251_3_gram24_run0 :=
  box30251_3_gram24_run0_eq

private def box30251_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram24_run0 0 0 3 5 (-87492275760244) false).map Grid.toRows)
private def box30251_3_gram24_left : Option (Grid 12) := box30251_3_gram24_leftRows.map Grid.ofRows
private theorem box30251_3_gram24_left_eq : splitChild? row30251Orientation.signs box30251_3_gram24_run0 0 0 3 5 (-87492275760244) false = box30251_3_gram24_left := by decide +kernel

private def box30251_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram24_run0 0 0 3 5 (-87492275760244) true).map Grid.toRows)
private def box30251_3_gram24_right : Option (Grid 12) := box30251_3_gram24_rightRows.map Grid.ofRows
private theorem box30251_3_gram24_right_eq : splitChild? row30251Orientation.signs box30251_3_gram24_run0 0 0 3 5 (-87492275760244) true = box30251_3_gram24_right := by decide +kernel

private def box30251_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram24_left.bind (run row30251Orientation.signs 11 0xa08380738753a06275a0a683a0838073a85387536053))).map Grid.toRows)
private def box30251_3_gram25_run0 : Option (Grid 12) := box30251_3_gram25_run0Rows.map Grid.ofRows
private theorem box30251_3_gram25_run0_eq : (box30251_3_gram24_left.bind (run row30251Orientation.signs 11 0xa08380738753a06275a0a683a0838073a85387536053)) = box30251_3_gram25_run0 := by decide +kernel

private theorem box30251_3_gram25_run : box30251_3_gram24_left.bind (run row30251Orientation.signs 11 0xa08380738753a06275a0a683a0838073a85387536053) = box30251_3_gram25_run0 :=
  box30251_3_gram25_run0_eq

def box30251_3_gram25 : Tree 12 := .close 11 0xa08380738753a06275a0a683a0838073a85387536053
private theorem box30251_3_gram25_checked : box30251_3_gram25.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box30251_3_gram25_run (by decide +kernel)

private def box30251_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram24_right.bind (run row30251Orientation.signs 18 0x3062605232a0321031a56573a0627681a051a120612071a575a3a0838073a85387536053))).map Grid.toRows)
private def box30251_3_gram26_run0 : Option (Grid 12) := box30251_3_gram26_run0Rows.map Grid.ofRows
private theorem box30251_3_gram26_run0_eq : (box30251_3_gram24_right.bind (run row30251Orientation.signs 18 0x3062605232a0321031a56573a0627681a051a120612071a575a3a0838073a85387536053)) = box30251_3_gram26_run0 := by decide +kernel

private theorem box30251_3_gram26_run : box30251_3_gram24_right.bind (run row30251Orientation.signs 18 0x3062605232a0321031a56573a0627681a051a120612071a575a3a0838073a85387536053) = box30251_3_gram26_run0 :=
  box30251_3_gram26_run0_eq

def box30251_3_gram26 : Tree 12 := .close 18 0x3062605232a0321031a56573a0627681a051a120612071a575a3a0838073a85387536053
private theorem box30251_3_gram26_checked : box30251_3_gram26.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box30251_3_gram26_run (by decide +kernel)

def box30251_3_gram24 : Tree 12 := .split 2 0xa0522150 3 5 (-87492275760244) box30251_3_gram25 box30251_3_gram26
private theorem box30251_3_gram24_checked : box30251_3_gram24.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box30251_3_gram24_run box30251_3_gram24_left_eq box30251_3_gram24_right_eq box30251_3_gram25_checked box30251_3_gram26_checked

private def box30251_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram23_right.bind (run row30251Orientation.signs 23 0xa083807370636053a0626052768171a0a870a850a186a6736573a0627681a051612071a580536053a18221507530))).map Grid.toRows)
private def box30251_3_gram27_run0 : Option (Grid 12) := box30251_3_gram27_run0Rows.map Grid.ofRows
private theorem box30251_3_gram27_run0_eq : (box30251_3_gram23_right.bind (run row30251Orientation.signs 23 0xa083807370636053a0626052768171a0a870a850a186a6736573a0627681a051612071a580536053a18221507530)) = box30251_3_gram27_run0 := by decide +kernel

private theorem box30251_3_gram27_run : box30251_3_gram23_right.bind (run row30251Orientation.signs 23 0xa083807370636053a0626052768171a0a870a850a186a6736573a0627681a051612071a580536053a18221507530) = box30251_3_gram27_run0 :=
  box30251_3_gram27_run0_eq

def box30251_3_gram27 : Tree 12 := .close 23 0xa083807370636053a0626052768171a0a870a850a186a6736573a0627681a051612071a580536053a18221507530
private theorem box30251_3_gram27_checked : box30251_3_gram27.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box30251_3_gram27_run (by decide +kernel)

def box30251_3_gram23 : Tree 12 := .split 9 0xa673713031807683a0838073875375a3a853 0 5 (87492275760242) box30251_3_gram24 box30251_3_gram27
private theorem box30251_3_gram23_checked : box30251_3_gram23.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box30251_3_gram23_run box30251_3_gram23_left_eq box30251_3_gram23_right_eq box30251_3_gram24_checked box30251_3_gram27_checked

def box30251_3_gram17 : Tree 12 := .split 1 0x8053 3 10 (-158156286363845) box30251_3_gram18 box30251_3_gram23
private theorem box30251_3_gram17_checked : box30251_3_gram17.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box30251_3_gram17_run box30251_3_gram17_left_eq box30251_3_gram17_right_eq box30251_3_gram18_checked box30251_3_gram23_checked

def box30251_3_gram11 : Tree 12 := .split 0 0x0 0 5 (63937605559042) box30251_3_gram12 box30251_3_gram17
private theorem box30251_3_gram11_checked : box30251_3_gram11.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box30251_3_gram11_run box30251_3_gram11_left_eq box30251_3_gram11_right_eq box30251_3_gram12_checked box30251_3_gram17_checked

private theorem box30251_3_gram28_run : box30251_3_gram10_right.bind (run row30251Orientation.signs 0 0x0) = box30251_3_gram10_right :=
  run_from_zero row30251Orientation.signs 0 box30251_3_gram10_right

private def box30251_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram10_right 0 0 0 5 (63937605559042) false).map Grid.toRows)
private def box30251_3_gram28_left : Option (Grid 12) := box30251_3_gram28_leftRows.map Grid.ofRows
private theorem box30251_3_gram28_left_eq : splitChild? row30251Orientation.signs box30251_3_gram10_right 0 0 0 5 (63937605559042) false = box30251_3_gram28_left := by decide +kernel

private def box30251_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram10_right 0 0 0 5 (63937605559042) true).map Grid.toRows)
private def box30251_3_gram28_right : Option (Grid 12) := box30251_3_gram28_rightRows.map Grid.ofRows
private theorem box30251_3_gram28_right_eq : splitChild? row30251Orientation.signs box30251_3_gram10_right 0 0 0 5 (63937605559042) true = box30251_3_gram28_right := by decide +kernel

private def box30251_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram28_left.bind (run row30251Orientation.signs 2 0x50212150))).map Grid.toRows)
private def box30251_3_gram29_run0 : Option (Grid 12) := box30251_3_gram29_run0Rows.map Grid.ofRows
private theorem box30251_3_gram29_run0_eq : (box30251_3_gram28_left.bind (run row30251Orientation.signs 2 0x50212150)) = box30251_3_gram29_run0 := by decide +kernel

private theorem box30251_3_gram29_run : box30251_3_gram28_left.bind (run row30251Orientation.signs 2 0x50212150) = box30251_3_gram29_run0 :=
  box30251_3_gram29_run0_eq

private def box30251_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram29_run0 0 0 3 10 (-158156286363845) false).map Grid.toRows)
private def box30251_3_gram29_left : Option (Grid 12) := box30251_3_gram29_leftRows.map Grid.ofRows
private theorem box30251_3_gram29_left_eq : splitChild? row30251Orientation.signs box30251_3_gram29_run0 0 0 3 10 (-158156286363845) false = box30251_3_gram29_left := by decide +kernel

private def box30251_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram29_run0 0 0 3 10 (-158156286363845) true).map Grid.toRows)
private def box30251_3_gram29_right : Option (Grid 12) := box30251_3_gram29_rightRows.map Grid.ofRows
private theorem box30251_3_gram29_right_eq : splitChild? row30251Orientation.signs box30251_3_gram29_run0 0 0 3 10 (-158156286363845) true = box30251_3_gram29_right := by decide +kernel

private def box30251_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram29_left.bind (run row30251Orientation.signs 15 0x5320321032513150502131802150807380215021215087a3a85350212150))).map Grid.toRows)
private def box30251_3_gram30_run0 : Option (Grid 12) := box30251_3_gram30_run0Rows.map Grid.ofRows
private theorem box30251_3_gram30_run0_eq : (box30251_3_gram29_left.bind (run row30251Orientation.signs 15 0x5320321032513150502131802150807380215021215087a3a85350212150)) = box30251_3_gram30_run0 := by decide +kernel

private theorem box30251_3_gram30_run : box30251_3_gram29_left.bind (run row30251Orientation.signs 15 0x5320321032513150502131802150807380215021215087a3a85350212150) = box30251_3_gram30_run0 :=
  box30251_3_gram30_run0_eq

def box30251_3_gram30 : Tree 12 := .close 15 0x5320321032513150502131802150807380215021215087a3a85350212150
private theorem box30251_3_gram30_checked : box30251_3_gram30.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box30251_3_gram30_run (by decide +kernel)

private def box30251_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram29_right.bind (run row30251Orientation.signs 32 0xa0838063a05360a2a062a6326032325131503120a083a673326076506052802150212150321082656573502131807650215075a3a85360328021502121503210))).map Grid.toRows)
private def box30251_3_gram31_run0 : Option (Grid 12) := box30251_3_gram31_run0Rows.map Grid.ofRows
private theorem box30251_3_gram31_run0_eq : (box30251_3_gram29_right.bind (run row30251Orientation.signs 32 0xa0838063a05360a2a062a6326032325131503120a083a673326076506052802150212150321082656573502131807650215075a3a85360328021502121503210)) = box30251_3_gram31_run0 := by decide +kernel

private theorem box30251_3_gram31_run : box30251_3_gram29_right.bind (run row30251Orientation.signs 32 0xa0838063a05360a2a062a6326032325131503120a083a673326076506052802150212150321082656573502131807650215075a3a85360328021502121503210) = box30251_3_gram31_run0 :=
  box30251_3_gram31_run0_eq

def box30251_3_gram31 : Tree 12 := .close 32 0xa0838063a05360a2a062a6326032325131503120a083a673326076506052802150212150321082656573502131807650215075a3a85360328021502121503210
private theorem box30251_3_gram31_checked : box30251_3_gram31.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box30251_3_gram31_run (by decide +kernel)

def box30251_3_gram29 : Tree 12 := .split 2 0x50212150 3 10 (-158156286363845) box30251_3_gram30 box30251_3_gram31
private theorem box30251_3_gram29_checked : box30251_3_gram29.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram28_left = true :=
  Tree.checkToFrom_split_eq box30251_3_gram29_run box30251_3_gram29_left_eq box30251_3_gram29_right_eq box30251_3_gram30_checked box30251_3_gram31_checked

private def box30251_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram28_right.bind (run row30251Orientation.signs 1 0x8053))).map Grid.toRows)
private def box30251_3_gram32_run0 : Option (Grid 12) := box30251_3_gram32_run0Rows.map Grid.ofRows
private theorem box30251_3_gram32_run0_eq : (box30251_3_gram28_right.bind (run row30251Orientation.signs 1 0x8053)) = box30251_3_gram32_run0 := by decide +kernel

private theorem box30251_3_gram32_run : box30251_3_gram28_right.bind (run row30251Orientation.signs 1 0x8053) = box30251_3_gram32_run0 :=
  box30251_3_gram32_run0_eq

private def box30251_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram32_run0 0 0 3 10 (-158156286363845) false).map Grid.toRows)
private def box30251_3_gram32_left : Option (Grid 12) := box30251_3_gram32_leftRows.map Grid.ofRows
private theorem box30251_3_gram32_left_eq : splitChild? row30251Orientation.signs box30251_3_gram32_run0 0 0 3 10 (-158156286363845) false = box30251_3_gram32_left := by decide +kernel

private def box30251_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram32_run0 0 0 3 10 (-158156286363845) true).map Grid.toRows)
private def box30251_3_gram32_right : Option (Grid 12) := box30251_3_gram32_rightRows.map Grid.ofRows
private theorem box30251_3_gram32_right_eq : splitChild? row30251Orientation.signs box30251_3_gram32_run0 0 0 3 10 (-158156286363845) true = box30251_3_gram32_right := by decide +kernel

private def box30251_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram32_left.bind (run row30251Orientation.signs 9 0x7130875353a7768375837183807387a3a853))).map Grid.toRows)
private def box30251_3_gram33_run0 : Option (Grid 12) := box30251_3_gram33_run0Rows.map Grid.ofRows
private theorem box30251_3_gram33_run0_eq : (box30251_3_gram32_left.bind (run row30251Orientation.signs 9 0x7130875353a7768375837183807387a3a853)) = box30251_3_gram33_run0 := by decide +kernel

private theorem box30251_3_gram33_run : box30251_3_gram32_left.bind (run row30251Orientation.signs 9 0x7130875353a7768375837183807387a3a853) = box30251_3_gram33_run0 :=
  box30251_3_gram33_run0_eq

private def box30251_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram33_run0 0 0 0 5 (87492275760242) false).map Grid.toRows)
private def box30251_3_gram33_left : Option (Grid 12) := box30251_3_gram33_leftRows.map Grid.ofRows
private theorem box30251_3_gram33_left_eq : splitChild? row30251Orientation.signs box30251_3_gram33_run0 0 0 0 5 (87492275760242) false = box30251_3_gram33_left := by decide +kernel

private def box30251_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram33_run0 0 0 0 5 (87492275760242) true).map Grid.toRows)
private def box30251_3_gram33_right : Option (Grid 12) := box30251_3_gram33_rightRows.map Grid.ofRows
private theorem box30251_3_gram33_right_eq : splitChild? row30251Orientation.signs box30251_3_gram33_run0 0 0 0 5 (87492275760242) true = box30251_3_gram33_right := by decide +kernel

private def box30251_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram33_left.bind (run row30251Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box30251_3_gram34_run0 : Option (Grid 12) := box30251_3_gram34_run0Rows.map Grid.ofRows
private theorem box30251_3_gram34_run0_eq : (box30251_3_gram33_left.bind (run row30251Orientation.signs 2 0x32102150)) = box30251_3_gram34_run0 := by decide +kernel

private theorem box30251_3_gram34_run : box30251_3_gram33_left.bind (run row30251Orientation.signs 2 0x32102150) = box30251_3_gram34_run0 :=
  box30251_3_gram34_run0_eq

private def box30251_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram34_run0 0 0 3 10 (-181710956565045) false).map Grid.toRows)
private def box30251_3_gram34_left : Option (Grid 12) := box30251_3_gram34_leftRows.map Grid.ofRows
private theorem box30251_3_gram34_left_eq : splitChild? row30251Orientation.signs box30251_3_gram34_run0 0 0 3 10 (-181710956565045) false = box30251_3_gram34_left := by decide +kernel

private def box30251_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram34_run0 0 0 3 10 (-181710956565045) true).map Grid.toRows)
private def box30251_3_gram34_right : Option (Grid 12) := box30251_3_gram34_rightRows.map Grid.ofRows
private theorem box30251_3_gram34_right_eq : splitChild? row30251Orientation.signs box30251_3_gram34_run0 0 0 3 10 (-181710956565045) true = box30251_3_gram34_right := by decide +kernel

private def box30251_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram34_left.bind (run row30251Orientation.signs 25 0xa086a673805360a2a062768171a0612053a76087a18475a37183a083a6738073a853875380537681612053a7608784a587a3))).map Grid.toRows)
private def box30251_3_gram35_run0 : Option (Grid 12) := box30251_3_gram35_run0Rows.map Grid.ofRows
private theorem box30251_3_gram35_run0_eq : (box30251_3_gram34_left.bind (run row30251Orientation.signs 25 0xa086a673805360a2a062768171a0612053a76087a18475a37183a083a6738073a853875380537681612053a7608784a587a3)) = box30251_3_gram35_run0 := by decide +kernel

private theorem box30251_3_gram35_run : box30251_3_gram34_left.bind (run row30251Orientation.signs 25 0xa086a673805360a2a062768171a0612053a76087a18475a37183a083a6738073a853875380537681612053a7608784a587a3) = box30251_3_gram35_run0 :=
  box30251_3_gram35_run0_eq

def box30251_3_gram35 : Tree 12 := .close 25 0xa086a673805360a2a062768171a0612053a76087a18475a37183a083a6738073a853875380537681612053a7608784a587a3
private theorem box30251_3_gram35_checked : box30251_3_gram35.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram34_left = true :=
  Tree.checkToFrom_close_eq box30251_3_gram35_run (by decide +kernel)

private def box30251_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram34_right.bind (run row30251Orientation.signs 21 0xa053a062603232505320321032a7a083a6738073726376813180327072506120608771a5728587a375a3))).map Grid.toRows)
private def box30251_3_gram36_run0 : Option (Grid 12) := box30251_3_gram36_run0Rows.map Grid.ofRows
private theorem box30251_3_gram36_run0_eq : (box30251_3_gram34_right.bind (run row30251Orientation.signs 21 0xa053a062603232505320321032a7a083a6738073726376813180327072506120608771a5728587a375a3)) = box30251_3_gram36_run0 := by decide +kernel

private theorem box30251_3_gram36_run : box30251_3_gram34_right.bind (run row30251Orientation.signs 21 0xa053a062603232505320321032a7a083a6738073726376813180327072506120608771a5728587a375a3) = box30251_3_gram36_run0 :=
  box30251_3_gram36_run0_eq

def box30251_3_gram36 : Tree 12 := .close 21 0xa053a062603232505320321032a7a083a6738073726376813180327072506120608771a5728587a375a3
private theorem box30251_3_gram36_checked : box30251_3_gram36.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram34_right = true :=
  Tree.checkToFrom_close_eq box30251_3_gram36_run (by decide +kernel)

def box30251_3_gram34 : Tree 12 := .split 2 0x32102150 3 10 (-181710956565045) box30251_3_gram35 box30251_3_gram36
private theorem box30251_3_gram34_checked : box30251_3_gram34.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram33_left = true :=
  Tree.checkToFrom_split_eq box30251_3_gram34_run box30251_3_gram34_left_eq box30251_3_gram34_right_eq box30251_3_gram35_checked box30251_3_gram36_checked

private def box30251_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram33_right.bind (run row30251Orientation.signs 5 0x76816120608780532150))).map Grid.toRows)
private def box30251_3_gram37_run0 : Option (Grid 12) := box30251_3_gram37_run0Rows.map Grid.ofRows
private theorem box30251_3_gram37_run0_eq : (box30251_3_gram33_right.bind (run row30251Orientation.signs 5 0x76816120608780532150)) = box30251_3_gram37_run0 := by decide +kernel

private theorem box30251_3_gram37_run : box30251_3_gram33_right.bind (run row30251Orientation.signs 5 0x76816120608780532150) = box30251_3_gram37_run0 :=
  box30251_3_gram37_run0_eq

private def box30251_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram37_run0 0 0 3 10 (-181710956565045) false).map Grid.toRows)
private def box30251_3_gram37_left : Option (Grid 12) := box30251_3_gram37_leftRows.map Grid.ofRows
private theorem box30251_3_gram37_left_eq : splitChild? row30251Orientation.signs box30251_3_gram37_run0 0 0 3 10 (-181710956565045) false = box30251_3_gram37_left := by decide +kernel

private def box30251_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram37_run0 0 0 3 10 (-181710956565045) true).map Grid.toRows)
private def box30251_3_gram37_right : Option (Grid 12) := box30251_3_gram37_rightRows.map Grid.ofRows
private theorem box30251_3_gram37_right_eq : splitChild? row30251Orientation.signs box30251_3_gram37_run0 0 0 3 10 (-181710956565045) true = box30251_3_gram37_right := by decide +kernel

private def box30251_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram37_left.bind (run row30251Orientation.signs 8 0x53a7756376816520612053a7608787a3))).map Grid.toRows)
private def box30251_3_gram38_run0 : Option (Grid 12) := box30251_3_gram38_run0Rows.map Grid.ofRows
private theorem box30251_3_gram38_run0_eq : (box30251_3_gram37_left.bind (run row30251Orientation.signs 8 0x53a7756376816520612053a7608787a3)) = box30251_3_gram38_run0 := by decide +kernel

private theorem box30251_3_gram38_run : box30251_3_gram37_left.bind (run row30251Orientation.signs 8 0x53a7756376816520612053a7608787a3) = box30251_3_gram38_run0 :=
  box30251_3_gram38_run0_eq

def box30251_3_gram38 : Tree 12 := .close 8 0x53a7756376816520612053a7608787a3
private theorem box30251_3_gram38_checked : box30251_3_gram38.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram37_left = true :=
  Tree.checkToFrom_close_eq box30251_3_gram38_run (by decide +kernel)

private def box30251_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram37_right.bind (run row30251Orientation.signs 10 0x60526087657380737681612053a7608787a375a3))).map Grid.toRows)
private def box30251_3_gram39_run0 : Option (Grid 12) := box30251_3_gram39_run0Rows.map Grid.ofRows
private theorem box30251_3_gram39_run0_eq : (box30251_3_gram37_right.bind (run row30251Orientation.signs 10 0x60526087657380737681612053a7608787a375a3)) = box30251_3_gram39_run0 := by decide +kernel

private theorem box30251_3_gram39_run : box30251_3_gram37_right.bind (run row30251Orientation.signs 10 0x60526087657380737681612053a7608787a375a3) = box30251_3_gram39_run0 :=
  box30251_3_gram39_run0_eq

def box30251_3_gram39 : Tree 12 := .close 10 0x60526087657380737681612053a7608787a375a3
private theorem box30251_3_gram39_checked : box30251_3_gram39.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram37_right = true :=
  Tree.checkToFrom_close_eq box30251_3_gram39_run (by decide +kernel)

def box30251_3_gram37 : Tree 12 := .split 5 0x76816120608780532150 3 10 (-181710956565045) box30251_3_gram38 box30251_3_gram39
private theorem box30251_3_gram37_checked : box30251_3_gram37.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram33_right = true :=
  Tree.checkToFrom_split_eq box30251_3_gram37_run box30251_3_gram37_left_eq box30251_3_gram37_right_eq box30251_3_gram38_checked box30251_3_gram39_checked

def box30251_3_gram33 : Tree 12 := .split 9 0x7130875353a7768375837183807387a3a853 0 5 (87492275760242) box30251_3_gram34 box30251_3_gram37
private theorem box30251_3_gram33_checked : box30251_3_gram33.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram32_left = true :=
  Tree.checkToFrom_split_eq box30251_3_gram33_run box30251_3_gram33_left_eq box30251_3_gram33_right_eq box30251_3_gram34_checked box30251_3_gram37_checked

private def box30251_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram32_right.bind (run row30251Orientation.signs 3 0x87a375a3a853))).map Grid.toRows)
private def box30251_3_gram40_run0 : Option (Grid 12) := box30251_3_gram40_run0Rows.map Grid.ofRows
private theorem box30251_3_gram40_run0_eq : (box30251_3_gram32_right.bind (run row30251Orientation.signs 3 0x87a375a3a853)) = box30251_3_gram40_run0 := by decide +kernel

private theorem box30251_3_gram40_run : box30251_3_gram32_right.bind (run row30251Orientation.signs 3 0x87a375a3a853) = box30251_3_gram40_run0 :=
  box30251_3_gram40_run0_eq

private def box30251_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram40_run0 0 0 0 5 (87492275760242) false).map Grid.toRows)
private def box30251_3_gram40_left : Option (Grid 12) := box30251_3_gram40_leftRows.map Grid.ofRows
private theorem box30251_3_gram40_left_eq : splitChild? row30251Orientation.signs box30251_3_gram40_run0 0 0 0 5 (87492275760242) false = box30251_3_gram40_left := by decide +kernel

private def box30251_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram40_run0 0 0 0 5 (87492275760242) true).map Grid.toRows)
private def box30251_3_gram40_right : Option (Grid 12) := box30251_3_gram40_rightRows.map Grid.ofRows
private theorem box30251_3_gram40_right_eq : splitChild? row30251Orientation.signs box30251_3_gram40_run0 0 0 0 5 (87492275760242) true = box30251_3_gram40_right := by decide +kernel

private def box30251_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram40_left.bind (run row30251Orientation.signs 32 0xa0838063a05360a2a0626032a051803132603120a186a083a673806360a232607650a685a083a673806365826052826565737650658261526052826565737650603232102150))).map Grid.toRows)
private def box30251_3_gram41_run0 : Option (Grid 12) := box30251_3_gram41_run0Rows.map Grid.ofRows
private theorem box30251_3_gram41_run0_eq : (box30251_3_gram40_left.bind (run row30251Orientation.signs 32 0xa0838063a05360a2a0626032a051803132603120a186a083a673806360a232607650a685a083a673806365826052826565737650658261526052826565737650603232102150)) = box30251_3_gram41_run0 := by decide +kernel

private def box30251_3_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram41_run0.bind (run row30251Orientation.signs 3 0xa0838063a053))).map Grid.toRows)
private def box30251_3_gram41_run32 : Option (Grid 12) := box30251_3_gram41_run32Rows.map Grid.ofRows
private theorem box30251_3_gram41_run32_eq : (box30251_3_gram41_run0.bind (run row30251Orientation.signs 3 0xa0838063a053)) = box30251_3_gram41_run32 := by decide +kernel

private theorem box30251_3_gram41_run : box30251_3_gram40_left.bind (run row30251Orientation.signs 35 0xa0838063a05360a2a0626032a051803132603120a186a083a673806360a232607650a685a083a673806365826052826565737650658261526052826565737650603232102150) = box30251_3_gram41_run32 :=
  run_from_eq row30251Orientation.signs 32 3 0xa0838063a05360a2a0626032a051803132603120a186a083a673806360a232607650a685a083a673806365826052826565737650658261526052826565737650603232102150 box30251_3_gram41_run0_eq (box30251_3_gram41_run32_eq)

def box30251_3_gram41 : Tree 12 := .close 35 0xa0838063a05360a2a0626032a051803132603120a186a083a673806360a232607650a685a083a673806365826052826565737650658261526052826565737650603232102150
private theorem box30251_3_gram41_checked : box30251_3_gram41.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram40_left = true :=
  Tree.checkToFrom_close_eq box30251_3_gram41_run (by decide +kernel)

private def box30251_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram40_right.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_3_gram42_run0 : Option (Grid 12) := box30251_3_gram42_run0Rows.map Grid.ofRows
private theorem box30251_3_gram42_run0_eq : (box30251_3_gram40_right.bind (run row30251Orientation.signs 1 0x2150)) = box30251_3_gram42_run0 := by decide +kernel

private theorem box30251_3_gram42_run : box30251_3_gram40_right.bind (run row30251Orientation.signs 1 0x2150) = box30251_3_gram42_run0 :=
  box30251_3_gram42_run0_eq

private def box30251_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram42_run0 0 0 3 5 (-40382935357843) false).map Grid.toRows)
private def box30251_3_gram42_left : Option (Grid 12) := box30251_3_gram42_leftRows.map Grid.ofRows
private theorem box30251_3_gram42_left_eq : splitChild? row30251Orientation.signs box30251_3_gram42_run0 0 0 3 5 (-40382935357843) false = box30251_3_gram42_left := by decide +kernel

private def box30251_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram42_run0 0 0 3 5 (-40382935357843) true).map Grid.toRows)
private def box30251_3_gram42_right : Option (Grid 12) := box30251_3_gram42_rightRows.map Grid.ofRows
private theorem box30251_3_gram42_right_eq : splitChild? row30251Orientation.signs box30251_3_gram42_run0 0 0 3 5 (-40382935357843) true = box30251_3_gram42_right := by decide +kernel

private def box30251_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram42_left.bind (run row30251Orientation.signs 13 0x6320321031a56052a120a083657380738753765075a380536053))).map Grid.toRows)
private def box30251_3_gram43_run0 : Option (Grid 12) := box30251_3_gram43_run0Rows.map Grid.ofRows
private theorem box30251_3_gram43_run0_eq : (box30251_3_gram42_left.bind (run row30251Orientation.signs 13 0x6320321031a56052a120a083657380738753765075a380536053)) = box30251_3_gram43_run0 := by decide +kernel

private theorem box30251_3_gram43_run : box30251_3_gram42_left.bind (run row30251Orientation.signs 13 0x6320321031a56052a120a083657380738753765075a380536053) = box30251_3_gram43_run0 :=
  box30251_3_gram43_run0_eq

def box30251_3_gram43 : Tree 12 := .close 13 0x6320321031a56052a120a083657380738753765075a380536053
private theorem box30251_3_gram43_checked : box30251_3_gram43.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram42_left = true :=
  Tree.checkToFrom_close_eq box30251_3_gram43_run (by decide +kernel)

private def box30251_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram42_right.bind (run row30251Orientation.signs 8 0x32707250325032107285318575a38753))).map Grid.toRows)
private def box30251_3_gram44_run0 : Option (Grid 12) := box30251_3_gram44_run0Rows.map Grid.ofRows
private theorem box30251_3_gram44_run0_eq : (box30251_3_gram42_right.bind (run row30251Orientation.signs 8 0x32707250325032107285318575a38753)) = box30251_3_gram44_run0 := by decide +kernel

private theorem box30251_3_gram44_run : box30251_3_gram42_right.bind (run row30251Orientation.signs 8 0x32707250325032107285318575a38753) = box30251_3_gram44_run0 :=
  box30251_3_gram44_run0_eq

def box30251_3_gram44 : Tree 12 := .close 8 0x32707250325032107285318575a38753
private theorem box30251_3_gram44_checked : box30251_3_gram44.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram42_right = true :=
  Tree.checkToFrom_close_eq box30251_3_gram44_run (by decide +kernel)

def box30251_3_gram42 : Tree 12 := .split 1 0x2150 3 5 (-40382935357843) box30251_3_gram43 box30251_3_gram44
private theorem box30251_3_gram42_checked : box30251_3_gram42.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram40_right = true :=
  Tree.checkToFrom_split_eq box30251_3_gram42_run box30251_3_gram42_left_eq box30251_3_gram42_right_eq box30251_3_gram43_checked box30251_3_gram44_checked

def box30251_3_gram40 : Tree 12 := .split 3 0x87a375a3a853 0 5 (87492275760242) box30251_3_gram41 box30251_3_gram42
private theorem box30251_3_gram40_checked : box30251_3_gram40.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram32_right = true :=
  Tree.checkToFrom_split_eq box30251_3_gram40_run box30251_3_gram40_left_eq box30251_3_gram40_right_eq box30251_3_gram41_checked box30251_3_gram42_checked

def box30251_3_gram32 : Tree 12 := .split 1 0x8053 3 10 (-158156286363845) box30251_3_gram33 box30251_3_gram40
private theorem box30251_3_gram32_checked : box30251_3_gram32.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram28_right = true :=
  Tree.checkToFrom_split_eq box30251_3_gram32_run box30251_3_gram32_left_eq box30251_3_gram32_right_eq box30251_3_gram33_checked box30251_3_gram40_checked

def box30251_3_gram28 : Tree 12 := .split 0 0x0 0 5 (63937605559042) box30251_3_gram29 box30251_3_gram32
private theorem box30251_3_gram28_checked : box30251_3_gram28.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box30251_3_gram28_run box30251_3_gram28_left_eq box30251_3_gram28_right_eq box30251_3_gram29_checked box30251_3_gram32_checked

def box30251_3_gram10 : Tree 12 := .split 0 0x0 3 5 (-63937605559043) box30251_3_gram11 box30251_3_gram28
private theorem box30251_3_gram10_checked : box30251_3_gram10.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box30251_3_gram10_run box30251_3_gram10_left_eq box30251_3_gram10_right_eq box30251_3_gram11_checked box30251_3_gram28_checked

private def box30251_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram9_right.bind (run row30251Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30251_3_gram45_run0 : Option (Grid 12) := box30251_3_gram45_run0Rows.map Grid.ofRows
private theorem box30251_3_gram45_run0_eq : (box30251_3_gram9_right.bind (run row30251Orientation.signs 1 0xa073)) = box30251_3_gram45_run0 := by decide +kernel

private theorem box30251_3_gram45_run : box30251_3_gram9_right.bind (run row30251Orientation.signs 1 0xa073) = box30251_3_gram45_run0 :=
  box30251_3_gram45_run0_eq

private def box30251_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram45_run0 0 0 3 5 (-63937605559043) false).map Grid.toRows)
private def box30251_3_gram45_left : Option (Grid 12) := box30251_3_gram45_leftRows.map Grid.ofRows
private theorem box30251_3_gram45_left_eq : splitChild? row30251Orientation.signs box30251_3_gram45_run0 0 0 3 5 (-63937605559043) false = box30251_3_gram45_left := by decide +kernel

private def box30251_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram45_run0 0 0 3 5 (-63937605559043) true).map Grid.toRows)
private def box30251_3_gram45_right : Option (Grid 12) := box30251_3_gram45_rightRows.map Grid.ofRows
private theorem box30251_3_gram45_right_eq : splitChild? row30251Orientation.signs box30251_3_gram45_run0 0 0 3 5 (-63937605559043) true = box30251_3_gram45_right := by decide +kernel

private theorem box30251_3_gram46_run : box30251_3_gram45_left.bind (run row30251Orientation.signs 0 0x0) = box30251_3_gram45_left :=
  run_from_zero row30251Orientation.signs 0 box30251_3_gram45_left

private def box30251_3_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram45_left 0 0 3 10 (-63937605559043) false).map Grid.toRows)
private def box30251_3_gram46_left : Option (Grid 12) := box30251_3_gram46_leftRows.map Grid.ofRows
private theorem box30251_3_gram46_left_eq : splitChild? row30251Orientation.signs box30251_3_gram45_left 0 0 3 10 (-63937605559043) false = box30251_3_gram46_left := by decide +kernel

private def box30251_3_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram45_left 0 0 3 10 (-63937605559043) true).map Grid.toRows)
private def box30251_3_gram46_right : Option (Grid 12) := box30251_3_gram46_rightRows.map Grid.ofRows
private theorem box30251_3_gram46_right_eq : splitChild? row30251Orientation.signs box30251_3_gram45_left 0 0 3 10 (-63937605559043) true = box30251_3_gram46_right := by decide +kernel

private def box30251_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram46_left.bind (run row30251Orientation.signs 7 0xa852a652658282a587a3a673a853))).map Grid.toRows)
private def box30251_3_gram47_run0 : Option (Grid 12) := box30251_3_gram47_run0Rows.map Grid.ofRows
private theorem box30251_3_gram47_run0_eq : (box30251_3_gram46_left.bind (run row30251Orientation.signs 7 0xa852a652658282a587a3a673a853)) = box30251_3_gram47_run0 := by decide +kernel

private theorem box30251_3_gram47_run : box30251_3_gram46_left.bind (run row30251Orientation.signs 7 0xa852a652658282a587a3a673a853) = box30251_3_gram47_run0 :=
  box30251_3_gram47_run0_eq

private def box30251_3_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram47_run0 0 0 0 5 (63937605559042) false).map Grid.toRows)
private def box30251_3_gram47_left : Option (Grid 12) := box30251_3_gram47_leftRows.map Grid.ofRows
private theorem box30251_3_gram47_left_eq : splitChild? row30251Orientation.signs box30251_3_gram47_run0 0 0 0 5 (63937605559042) false = box30251_3_gram47_left := by decide +kernel

private def box30251_3_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram47_run0 0 0 0 5 (63937605559042) true).map Grid.toRows)
private def box30251_3_gram47_right : Option (Grid 12) := box30251_3_gram47_rightRows.map Grid.ofRows
private theorem box30251_3_gram47_right_eq : splitChild? row30251Orientation.signs box30251_3_gram47_run0 0 0 0 5 (63937605559042) true = box30251_3_gram47_right := by decide +kernel

private def box30251_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram47_left.bind (run row30251Orientation.signs 19 0x65a265828652a681a6806580a87087306120821060a880a3a053a1826152a052802150212150))).map Grid.toRows)
private def box30251_3_gram48_run0 : Option (Grid 12) := box30251_3_gram48_run0Rows.map Grid.ofRows
private theorem box30251_3_gram48_run0_eq : (box30251_3_gram47_left.bind (run row30251Orientation.signs 19 0x65a265828652a681a6806580a87087306120821060a880a3a053a1826152a052802150212150)) = box30251_3_gram48_run0 := by decide +kernel

private theorem box30251_3_gram48_run : box30251_3_gram47_left.bind (run row30251Orientation.signs 19 0x65a265828652a681a6806580a87087306120821060a880a3a053a1826152a052802150212150) = box30251_3_gram48_run0 :=
  box30251_3_gram48_run0_eq

def box30251_3_gram48 : Tree 12 := .close 19 0x65a265828652a681a6806580a87087306120821060a880a3a053a1826152a052802150212150
private theorem box30251_3_gram48_checked : box30251_3_gram48.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram47_left = true :=
  Tree.checkToFrom_close_eq box30251_3_gram48_run (by decide +kernel)

private def box30251_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram47_right.bind (run row30251Orientation.signs 23 0xa870a830873080a7a08780a3a0628730a67360327680321031a580a3a051a18680a56153a05161206053a1822150))).map Grid.toRows)
private def box30251_3_gram49_run0 : Option (Grid 12) := box30251_3_gram49_run0Rows.map Grid.ofRows
private theorem box30251_3_gram49_run0_eq : (box30251_3_gram47_right.bind (run row30251Orientation.signs 23 0xa870a830873080a7a08780a3a0628730a67360327680321031a580a3a051a18680a56153a05161206053a1822150)) = box30251_3_gram49_run0 := by decide +kernel

private theorem box30251_3_gram49_run : box30251_3_gram47_right.bind (run row30251Orientation.signs 23 0xa870a830873080a7a08780a3a0628730a67360327680321031a580a3a051a18680a56153a05161206053a1822150) = box30251_3_gram49_run0 :=
  box30251_3_gram49_run0_eq

def box30251_3_gram49 : Tree 12 := .close 23 0xa870a830873080a7a08780a3a0628730a67360327680321031a580a3a051a18680a56153a05161206053a1822150
private theorem box30251_3_gram49_checked : box30251_3_gram49.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram47_right = true :=
  Tree.checkToFrom_close_eq box30251_3_gram49_run (by decide +kernel)

def box30251_3_gram47 : Tree 12 := .split 7 0xa852a652658282a587a3a673a853 0 5 (63937605559042) box30251_3_gram48 box30251_3_gram49
private theorem box30251_3_gram47_checked : box30251_3_gram47.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram46_left = true :=
  Tree.checkToFrom_split_eq box30251_3_gram47_run box30251_3_gram47_left_eq box30251_3_gram47_right_eq box30251_3_gram48_checked box30251_3_gram49_checked

private def box30251_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram46_right.bind (run row30251Orientation.signs 32 0xa08580a350a1a861a05180316130a12061a831a5a06350a23180a620a186a063a852a652613260326531803131806130321031a5a285826580a26032a12082a532a5a285a673a073a853))).map Grid.toRows)
private def box30251_3_gram50_run0 : Option (Grid 12) := box30251_3_gram50_run0Rows.map Grid.ofRows
private theorem box30251_3_gram50_run0_eq : (box30251_3_gram46_right.bind (run row30251Orientation.signs 32 0xa08580a350a1a861a05180316130a12061a831a5a06350a23180a620a186a063a852a652613260326531803131806130321031a5a285826580a26032a12082a532a5a285a673a073a853)) = box30251_3_gram50_run0 := by decide +kernel

private def box30251_3_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram50_run0.bind (run row30251Orientation.signs 5 0xa08580a350a1a861a051))).map Grid.toRows)
private def box30251_3_gram50_run32 : Option (Grid 12) := box30251_3_gram50_run32Rows.map Grid.ofRows
private theorem box30251_3_gram50_run32_eq : (box30251_3_gram50_run0.bind (run row30251Orientation.signs 5 0xa08580a350a1a861a051)) = box30251_3_gram50_run32 := by decide +kernel

private theorem box30251_3_gram50_run : box30251_3_gram46_right.bind (run row30251Orientation.signs 37 0xa08580a350a1a861a05180316130a12061a831a5a06350a23180a620a186a063a852a652613260326531803131806130321031a5a285826580a26032a12082a532a5a285a673a073a853) = box30251_3_gram50_run32 :=
  run_from_eq row30251Orientation.signs 32 5 0xa08580a350a1a861a05180316130a12061a831a5a06350a23180a620a186a063a852a652613260326531803131806130321031a5a285826580a26032a12082a532a5a285a673a073a853 box30251_3_gram50_run0_eq (box30251_3_gram50_run32_eq)

def box30251_3_gram50 : Tree 12 := .close 37 0xa08580a350a1a861a05180316130a12061a831a5a06350a23180a620a186a063a852a652613260326531803131806130321031a5a285826580a26032a12082a532a5a285a673a073a853
private theorem box30251_3_gram50_checked : box30251_3_gram50.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram46_right = true :=
  Tree.checkToFrom_close_eq box30251_3_gram50_run (by decide +kernel)

def box30251_3_gram46 : Tree 12 := .split 0 0x0 3 10 (-63937605559043) box30251_3_gram47 box30251_3_gram50
private theorem box30251_3_gram46_checked : box30251_3_gram46.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram45_left = true :=
  Tree.checkToFrom_split_eq box30251_3_gram46_run box30251_3_gram46_left_eq box30251_3_gram46_right_eq box30251_3_gram47_checked box30251_3_gram50_checked

private theorem box30251_3_gram51_run : box30251_3_gram45_right.bind (run row30251Orientation.signs 0 0x0) = box30251_3_gram45_right :=
  run_from_zero row30251Orientation.signs 0 box30251_3_gram45_right

private def box30251_3_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram45_right 0 0 3 10 (-63937605559043) false).map Grid.toRows)
private def box30251_3_gram51_left : Option (Grid 12) := box30251_3_gram51_leftRows.map Grid.ofRows
private theorem box30251_3_gram51_left_eq : splitChild? row30251Orientation.signs box30251_3_gram45_right 0 0 3 10 (-63937605559043) false = box30251_3_gram51_left := by decide +kernel

private def box30251_3_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram45_right 0 0 3 10 (-63937605559043) true).map Grid.toRows)
private def box30251_3_gram51_right : Option (Grid 12) := box30251_3_gram51_rightRows.map Grid.ofRows
private theorem box30251_3_gram51_right_eq : splitChild? row30251Orientation.signs box30251_3_gram45_right 0 0 3 10 (-63937605559043) true = box30251_3_gram51_right := by decide +kernel

private def box30251_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram51_left.bind (run row30251Orientation.signs 1 0xa853))).map Grid.toRows)
private def box30251_3_gram52_run0 : Option (Grid 12) := box30251_3_gram52_run0Rows.map Grid.ofRows
private theorem box30251_3_gram52_run0_eq : (box30251_3_gram51_left.bind (run row30251Orientation.signs 1 0xa853)) = box30251_3_gram52_run0 := by decide +kernel

private theorem box30251_3_gram52_run : box30251_3_gram51_left.bind (run row30251Orientation.signs 1 0xa853) = box30251_3_gram52_run0 :=
  box30251_3_gram52_run0_eq

private def box30251_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram52_run0 0 0 0 5 (63937605559042) false).map Grid.toRows)
private def box30251_3_gram52_left : Option (Grid 12) := box30251_3_gram52_leftRows.map Grid.ofRows
private theorem box30251_3_gram52_left_eq : splitChild? row30251Orientation.signs box30251_3_gram52_run0 0 0 0 5 (63937605559042) false = box30251_3_gram52_left := by decide +kernel

private def box30251_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram52_run0 0 0 0 5 (63937605559042) true).map Grid.toRows)
private def box30251_3_gram52_right : Option (Grid 12) := box30251_3_gram52_rightRows.map Grid.ofRows
private theorem box30251_3_gram52_right_eq : splitChild? row30251Orientation.signs box30251_3_gram52_run0 0 0 0 5 (63937605559042) true = box30251_3_gram52_right := by decide +kernel

private def box30251_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram52_left.bind (run row30251Orientation.signs 8 0x53203210315232a021503210a053a052))).map Grid.toRows)
private def box30251_3_gram53_run0 : Option (Grid 12) := box30251_3_gram53_run0Rows.map Grid.ofRows
private theorem box30251_3_gram53_run0_eq : (box30251_3_gram52_left.bind (run row30251Orientation.signs 8 0x53203210315232a021503210a053a052)) = box30251_3_gram53_run0 := by decide +kernel

private theorem box30251_3_gram53_run : box30251_3_gram52_left.bind (run row30251Orientation.signs 8 0x53203210315232a021503210a053a052) = box30251_3_gram53_run0 :=
  box30251_3_gram53_run0_eq

def box30251_3_gram53 : Tree 12 := .close 8 0x53203210315232a021503210a053a052
private theorem box30251_3_gram53_checked : box30251_3_gram53.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram52_left = true :=
  Tree.checkToFrom_close_eq box30251_3_gram53_run (by decide +kernel)

private theorem box30251_3_gram54_run : box30251_3_gram52_right.bind (run row30251Orientation.signs 0 0x0) = box30251_3_gram52_right :=
  run_from_zero row30251Orientation.signs 0 box30251_3_gram52_right

private def box30251_3_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram52_right 0 0 0 5 (87492275760242) false).map Grid.toRows)
private def box30251_3_gram54_left : Option (Grid 12) := box30251_3_gram54_leftRows.map Grid.ofRows
private theorem box30251_3_gram54_left_eq : splitChild? row30251Orientation.signs box30251_3_gram52_right 0 0 0 5 (87492275760242) false = box30251_3_gram54_left := by decide +kernel

private def box30251_3_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram52_right 0 0 0 5 (87492275760242) true).map Grid.toRows)
private def box30251_3_gram54_right : Option (Grid 12) := box30251_3_gram54_rightRows.map Grid.ofRows
private theorem box30251_3_gram54_right_eq : splitChild? row30251Orientation.signs box30251_3_gram52_right 0 0 0 5 (87492275760242) true = box30251_3_gram54_right := by decide +kernel

private def box30251_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram54_left.bind (run row30251Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30251_3_gram55_run0 : Option (Grid 12) := box30251_3_gram55_run0Rows.map Grid.ofRows
private theorem box30251_3_gram55_run0_eq : (box30251_3_gram54_left.bind (run row30251Orientation.signs 2 0xa0522150)) = box30251_3_gram55_run0 := by decide +kernel

private theorem box30251_3_gram55_run : box30251_3_gram54_left.bind (run row30251Orientation.signs 2 0xa0522150) = box30251_3_gram55_run0 :=
  box30251_3_gram55_run0_eq

private def box30251_3_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram55_run0 0 0 3 5 (-40382935357843) false).map Grid.toRows)
private def box30251_3_gram55_left : Option (Grid 12) := box30251_3_gram55_leftRows.map Grid.ofRows
private theorem box30251_3_gram55_left_eq : splitChild? row30251Orientation.signs box30251_3_gram55_run0 0 0 3 5 (-40382935357843) false = box30251_3_gram55_left := by decide +kernel

private def box30251_3_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_3_gram55_run0 0 0 3 5 (-40382935357843) true).map Grid.toRows)
private def box30251_3_gram55_right : Option (Grid 12) := box30251_3_gram55_rightRows.map Grid.ofRows
private theorem box30251_3_gram55_right_eq : splitChild? row30251Orientation.signs box30251_3_gram55_run0 0 0 3 5 (-40382935357843) true = box30251_3_gram55_right := by decide +kernel

private def box30251_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram55_left.bind (run row30251Orientation.signs 11 0xa08380738753a053a05175a0a12075a3a083a8538053))).map Grid.toRows)
private def box30251_3_gram56_run0 : Option (Grid 12) := box30251_3_gram56_run0Rows.map Grid.ofRows
private theorem box30251_3_gram56_run0_eq : (box30251_3_gram55_left.bind (run row30251Orientation.signs 11 0xa08380738753a053a05175a0a12075a3a083a8538053)) = box30251_3_gram56_run0 := by decide +kernel

private theorem box30251_3_gram56_run : box30251_3_gram55_left.bind (run row30251Orientation.signs 11 0xa08380738753a053a05175a0a12075a3a083a8538053) = box30251_3_gram56_run0 :=
  box30251_3_gram56_run0_eq

def box30251_3_gram56 : Tree 12 := .close 11 0xa08380738753a053a05175a0a12075a3a083a8538053
private theorem box30251_3_gram56_checked : box30251_3_gram56.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram55_left = true :=
  Tree.checkToFrom_close_eq box30251_3_gram56_run (by decide +kernel)

private def box30251_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram55_right.bind (run row30251Orientation.signs 5 0x60323250321031856053))).map Grid.toRows)
private def box30251_3_gram57_run0 : Option (Grid 12) := box30251_3_gram57_run0Rows.map Grid.ofRows
private theorem box30251_3_gram57_run0_eq : (box30251_3_gram55_right.bind (run row30251Orientation.signs 5 0x60323250321031856053)) = box30251_3_gram57_run0 := by decide +kernel

private theorem box30251_3_gram57_run : box30251_3_gram55_right.bind (run row30251Orientation.signs 5 0x60323250321031856053) = box30251_3_gram57_run0 :=
  box30251_3_gram57_run0_eq

def box30251_3_gram57 : Tree 12 := .close 5 0x60323250321031856053
private theorem box30251_3_gram57_checked : box30251_3_gram57.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram55_right = true :=
  Tree.checkToFrom_close_eq box30251_3_gram57_run (by decide +kernel)

def box30251_3_gram55 : Tree 12 := .split 2 0xa0522150 3 5 (-40382935357843) box30251_3_gram56 box30251_3_gram57
private theorem box30251_3_gram55_checked : box30251_3_gram55.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram54_left = true :=
  Tree.checkToFrom_split_eq box30251_3_gram55_run box30251_3_gram55_left_eq box30251_3_gram55_right_eq box30251_3_gram56_checked box30251_3_gram57_checked

private def box30251_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram54_right.bind (run row30251Orientation.signs 10 0x6530652060323250321031a5a120a08380532150))).map Grid.toRows)
private def box30251_3_gram58_run0 : Option (Grid 12) := box30251_3_gram58_run0Rows.map Grid.ofRows
private theorem box30251_3_gram58_run0_eq : (box30251_3_gram54_right.bind (run row30251Orientation.signs 10 0x6530652060323250321031a5a120a08380532150)) = box30251_3_gram58_run0 := by decide +kernel

private theorem box30251_3_gram58_run : box30251_3_gram54_right.bind (run row30251Orientation.signs 10 0x6530652060323250321031a5a120a08380532150) = box30251_3_gram58_run0 :=
  box30251_3_gram58_run0_eq

def box30251_3_gram58 : Tree 12 := .close 10 0x6530652060323250321031a5a120a08380532150
private theorem box30251_3_gram58_checked : box30251_3_gram58.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram54_right = true :=
  Tree.checkToFrom_close_eq box30251_3_gram58_run (by decide +kernel)

def box30251_3_gram54 : Tree 12 := .split 0 0x0 0 5 (87492275760242) box30251_3_gram55 box30251_3_gram58
private theorem box30251_3_gram54_checked : box30251_3_gram54.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram52_right = true :=
  Tree.checkToFrom_split_eq box30251_3_gram54_run box30251_3_gram54_left_eq box30251_3_gram54_right_eq box30251_3_gram55_checked box30251_3_gram58_checked

def box30251_3_gram52 : Tree 12 := .split 1 0xa853 0 5 (63937605559042) box30251_3_gram53 box30251_3_gram54
private theorem box30251_3_gram52_checked : box30251_3_gram52.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram51_left = true :=
  Tree.checkToFrom_split_eq box30251_3_gram52_run box30251_3_gram52_left_eq box30251_3_gram52_right_eq box30251_3_gram53_checked box30251_3_gram54_checked

private def box30251_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_3_gram51_right.bind (run row30251Orientation.signs 5 0x6320321031a5a120a073))).map Grid.toRows)
private def box30251_3_gram59_run0 : Option (Grid 12) := box30251_3_gram59_run0Rows.map Grid.ofRows
private theorem box30251_3_gram59_run0_eq : (box30251_3_gram51_right.bind (run row30251Orientation.signs 5 0x6320321031a5a120a073)) = box30251_3_gram59_run0 := by decide +kernel

private theorem box30251_3_gram59_run : box30251_3_gram51_right.bind (run row30251Orientation.signs 5 0x6320321031a5a120a073) = box30251_3_gram59_run0 :=
  box30251_3_gram59_run0_eq

def box30251_3_gram59 : Tree 12 := .close 5 0x6320321031a5a120a073
private theorem box30251_3_gram59_checked : box30251_3_gram59.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram51_right = true :=
  Tree.checkToFrom_close_eq box30251_3_gram59_run (by decide +kernel)

def box30251_3_gram51 : Tree 12 := .split 0 0x0 3 10 (-63937605559043) box30251_3_gram52 box30251_3_gram59
private theorem box30251_3_gram51_checked : box30251_3_gram51.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram45_right = true :=
  Tree.checkToFrom_split_eq box30251_3_gram51_run box30251_3_gram51_left_eq box30251_3_gram51_right_eq box30251_3_gram52_checked box30251_3_gram59_checked

def box30251_3_gram45 : Tree 12 := .split 1 0xa073 3 5 (-63937605559043) box30251_3_gram46 box30251_3_gram51
private theorem box30251_3_gram45_checked : box30251_3_gram45.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box30251_3_gram45_run box30251_3_gram45_left_eq box30251_3_gram45_right_eq box30251_3_gram46_checked box30251_3_gram51_checked

def box30251_3_gram9 : Tree 12 := .split 0 0x0 3 10 (-111046945961444) box30251_3_gram10 box30251_3_gram45
private theorem box30251_3_gram9_checked : box30251_3_gram9.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box30251_3_gram9_run box30251_3_gram9_left_eq box30251_3_gram9_right_eq box30251_3_gram10_checked box30251_3_gram45_checked

def box30251_3_gram1 : Tree 12 := .split 2 0xa0522150 3 5 (-111046945961444) box30251_3_gram2 box30251_3_gram9
theorem box30251_3_gram1_checked : box30251_3_gram1.checkToFrom row30251Orientation.signs (fun _ => false) box30251_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30251_3_gram1_run box30251_3_gram1_left_eq box30251_3_gram1_right_eq box30251_3_gram2_checked box30251_3_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

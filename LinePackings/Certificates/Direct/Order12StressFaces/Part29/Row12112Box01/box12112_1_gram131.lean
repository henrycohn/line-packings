module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.Bounds

/-! # Gram checks for row 12112 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_1_gram131_run : box12112_1_gram99_right.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram99_right :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram99_right

private def box12112_1_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram99_right 0 0 2 3 (45718393557831) false).map Grid.toRows)
private def box12112_1_gram131_left : Option (Grid 12) := box12112_1_gram131_leftRows.map Grid.ofRows
private theorem box12112_1_gram131_left_eq : splitChild? row12112Orientation.signs box12112_1_gram99_right 0 0 2 3 (45718393557831) false = box12112_1_gram131_left := by decide +kernel

private def box12112_1_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram99_right 0 0 2 3 (45718393557831) true).map Grid.toRows)
private def box12112_1_gram131_right : Option (Grid 12) := box12112_1_gram131_rightRows.map Grid.ofRows
private theorem box12112_1_gram131_right_eq : splitChild? row12112Orientation.signs box12112_1_gram99_right 0 0 2 3 (45718393557831) true = box12112_1_gram131_right := by decide +kernel

private def box12112_1_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram131_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_1_gram132_run0 : Option (Grid 12) := box12112_1_gram132_run0Rows.map Grid.ofRows
private theorem box12112_1_gram132_run0_eq : (box12112_1_gram131_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_1_gram132_run0 := by decide +kernel

private theorem box12112_1_gram132_run : box12112_1_gram131_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_1_gram132_run0 :=
  box12112_1_gram132_run0_eq

private def box12112_1_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram132_run0 0 0 3 6 (-14426060611487) false).map Grid.toRows)
private def box12112_1_gram132_left : Option (Grid 12) := box12112_1_gram132_leftRows.map Grid.ofRows
private theorem box12112_1_gram132_left_eq : splitChild? row12112Orientation.signs box12112_1_gram132_run0 0 0 3 6 (-14426060611487) false = box12112_1_gram132_left := by decide +kernel

private def box12112_1_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram132_run0 0 0 3 6 (-14426060611487) true).map Grid.toRows)
private def box12112_1_gram132_right : Option (Grid 12) := box12112_1_gram132_rightRows.map Grid.ofRows
private theorem box12112_1_gram132_right_eq : splitChild? row12112Orientation.signs box12112_1_gram132_run0 0 0 3 6 (-14426060611487) true = box12112_1_gram132_right := by decide +kernel

private def box12112_1_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram132_left.bind (run row12112Orientation.signs 2 0x65326132))).map Grid.toRows)
private def box12112_1_gram133_run0 : Option (Grid 12) := box12112_1_gram133_run0Rows.map Grid.ofRows
private theorem box12112_1_gram133_run0_eq : (box12112_1_gram132_left.bind (run row12112Orientation.signs 2 0x65326132)) = box12112_1_gram133_run0 := by decide +kernel

private theorem box12112_1_gram133_run : box12112_1_gram132_left.bind (run row12112Orientation.signs 2 0x65326132) = box12112_1_gram133_run0 :=
  box12112_1_gram133_run0_eq

private def box12112_1_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram133_run0 0 0 2 8 (-132902723294452) false).map Grid.toRows)
private def box12112_1_gram133_left : Option (Grid 12) := box12112_1_gram133_leftRows.map Grid.ofRows
private theorem box12112_1_gram133_left_eq : splitChild? row12112Orientation.signs box12112_1_gram133_run0 0 0 2 8 (-132902723294452) false = box12112_1_gram133_left := by decide +kernel

private def box12112_1_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram133_run0 0 0 2 8 (-132902723294452) true).map Grid.toRows)
private def box12112_1_gram133_right : Option (Grid 12) := box12112_1_gram133_rightRows.map Grid.ofRows
private theorem box12112_1_gram133_right_eq : splitChild? row12112Orientation.signs box12112_1_gram133_run0 0 0 2 8 (-132902723294452) true = box12112_1_gram133_right := by decide +kernel

private def box12112_1_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram133_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_1_gram134_run0 : Option (Grid 12) := box12112_1_gram134_run0Rows.map Grid.ofRows
private theorem box12112_1_gram134_run0_eq : (box12112_1_gram133_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_1_gram134_run0 := by decide +kernel

private theorem box12112_1_gram134_run : box12112_1_gram133_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_1_gram134_run0 :=
  box12112_1_gram134_run0_eq

private def box12112_1_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram134_run0 0 0 2 3 (29931728633646) false).map Grid.toRows)
private def box12112_1_gram134_left : Option (Grid 12) := box12112_1_gram134_leftRows.map Grid.ofRows
private theorem box12112_1_gram134_left_eq : splitChild? row12112Orientation.signs box12112_1_gram134_run0 0 0 2 3 (29931728633646) false = box12112_1_gram134_left := by decide +kernel

private def box12112_1_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram134_run0 0 0 2 3 (29931728633646) true).map Grid.toRows)
private def box12112_1_gram134_right : Option (Grid 12) := box12112_1_gram134_rightRows.map Grid.ofRows
private theorem box12112_1_gram134_right_eq : splitChild? row12112Orientation.signs box12112_1_gram134_run0 0 0 2 3 (29931728633646) true = box12112_1_gram134_right := by decide +kernel

private def box12112_1_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram134_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341423142a543b2a352a152425154baa2b8a3b6a8b5b873b832b532b432425154bab263b372b532b263b372b263b372b276b1657683728372638632513242107683516351628652653261322130))).map Grid.toRows)
private def box12112_1_gram135_run0 : Option (Grid 12) := box12112_1_gram135_run0Rows.map Grid.ofRows
private theorem box12112_1_gram135_run0_eq : (box12112_1_gram134_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341423142a543b2a352a152425154baa2b8a3b6a8b5b873b832b532b432425154bab263b372b532b263b372b263b372b276b1657683728372638632513242107683516351628652653261322130)) = box12112_1_gram135_run0 := by decide +kernel

private def box12112_1_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram135_run0.bind (run row12112Orientation.signs 11 0xb1a4b432b132a132a341423142a543b2a352a1524251))).map Grid.toRows)
private def box12112_1_gram135_run32 : Option (Grid 12) := box12112_1_gram135_run32Rows.map Grid.ofRows
private theorem box12112_1_gram135_run32_eq : (box12112_1_gram135_run0.bind (run row12112Orientation.signs 11 0xb1a4b432b132a132a341423142a543b2a352a1524251)) = box12112_1_gram135_run32 := by decide +kernel

private theorem box12112_1_gram135_run : box12112_1_gram134_left.bind (run row12112Orientation.signs 43 0xb1a4b432b132a132a341423142a543b2a352a152425154baa2b8a3b6a8b5b873b832b532b432425154bab263b372b532b263b372b263b372b276b1657683728372638632513242107683516351628652653261322130) = box12112_1_gram135_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb1a4b432b132a132a341423142a543b2a352a152425154baa2b8a3b6a8b5b873b832b532b432425154bab263b372b532b263b372b263b372b276b1657683728372638632513242107683516351628652653261322130 box12112_1_gram135_run0_eq (box12112_1_gram135_run32_eq)

def box12112_1_gram135 : Tree 12 := .close 43 0xb1a4b432b132a132a341423142a543b2a352a152425154baa2b8a3b6a8b5b873b832b532b432425154bab263b372b532b263b372b263b372b276b1657683728372638632513242107683516351628652653261322130
private theorem box12112_1_gram135_checked : box12112_1_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram134_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram135_run (by decide +kernel)

private def box12112_1_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram134_right.bind (run row12112Orientation.signs 22 0x7032927172837285753271327285753275217285503275217283726351635063516281326132513260322130))).map Grid.toRows)
private def box12112_1_gram136_run0 : Option (Grid 12) := box12112_1_gram136_run0Rows.map Grid.ofRows
private theorem box12112_1_gram136_run0_eq : (box12112_1_gram134_right.bind (run row12112Orientation.signs 22 0x7032927172837285753271327285753275217285503275217283726351635063516281326132513260322130)) = box12112_1_gram136_run0 := by decide +kernel

private theorem box12112_1_gram136_run : box12112_1_gram134_right.bind (run row12112Orientation.signs 22 0x7032927172837285753271327285753275217285503275217283726351635063516281326132513260322130) = box12112_1_gram136_run0 :=
  box12112_1_gram136_run0_eq

private def box12112_1_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram136_run0 0 0 3 6 (-26569581703539) false).map Grid.toRows)
private def box12112_1_gram136_left : Option (Grid 12) := box12112_1_gram136_leftRows.map Grid.ofRows
private theorem box12112_1_gram136_left_eq : splitChild? row12112Orientation.signs box12112_1_gram136_run0 0 0 3 6 (-26569581703539) false = box12112_1_gram136_left := by decide +kernel

private def box12112_1_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram136_run0 0 0 3 6 (-26569581703539) true).map Grid.toRows)
private def box12112_1_gram136_right : Option (Grid 12) := box12112_1_gram136_rightRows.map Grid.ofRows
private theorem box12112_1_gram136_right_eq : splitChild? row12112Orientation.signs box12112_1_gram136_run0 0 0 3 6 (-26569581703539) true = box12112_1_gram136_right := by decide +kernel

private def box12112_1_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram136_left.bind (run row12112Orientation.signs 7 0x86929562b1659263936265326132))).map Grid.toRows)
private def box12112_1_gram137_run0 : Option (Grid 12) := box12112_1_gram137_run0Rows.map Grid.ofRows
private theorem box12112_1_gram137_run0_eq : (box12112_1_gram136_left.bind (run row12112Orientation.signs 7 0x86929562b1659263936265326132)) = box12112_1_gram137_run0 := by decide +kernel

private theorem box12112_1_gram137_run : box12112_1_gram136_left.bind (run row12112Orientation.signs 7 0x86929562b1659263936265326132) = box12112_1_gram137_run0 :=
  box12112_1_gram137_run0_eq

private def box12112_1_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram137_run0 0 0 2 8 (-144778489252951) false).map Grid.toRows)
private def box12112_1_gram137_left : Option (Grid 12) := box12112_1_gram137_leftRows.map Grid.ofRows
private theorem box12112_1_gram137_left_eq : splitChild? row12112Orientation.signs box12112_1_gram137_run0 0 0 2 8 (-144778489252951) false = box12112_1_gram137_left := by decide +kernel

private def box12112_1_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram137_run0 0 0 2 8 (-144778489252951) true).map Grid.toRows)
private def box12112_1_gram137_right : Option (Grid 12) := box12112_1_gram137_rightRows.map Grid.ofRows
private theorem box12112_1_gram137_right_eq : splitChild? row12112Orientation.signs box12112_1_gram137_run0 0 0 2 8 (-144778489252951) true = box12112_1_gram137_right := by decide +kernel

private def box12112_1_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram137_left.bind (run row12112Orientation.signs 7 0x8296928595639562936292868632))).map Grid.toRows)
private def box12112_1_gram138_run0 : Option (Grid 12) := box12112_1_gram138_run0Rows.map Grid.ofRows
private theorem box12112_1_gram138_run0_eq : (box12112_1_gram137_left.bind (run row12112Orientation.signs 7 0x8296928595639562936292868632)) = box12112_1_gram138_run0 := by decide +kernel

private theorem box12112_1_gram138_run : box12112_1_gram137_left.bind (run row12112Orientation.signs 7 0x8296928595639562936292868632) = box12112_1_gram138_run0 :=
  box12112_1_gram138_run0_eq

def box12112_1_gram138 : Tree 12 := .close 7 0x8296928595639562936292868632
private theorem box12112_1_gram138_checked : box12112_1_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram137_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram138_run (by decide +kernel)

private def box12112_1_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram137_right.bind (run row12112Orientation.signs 23 0x71b6b1a5a19476b37683b5638692b372b1729172653271325132539895869286b276928576837283956353828632))).map Grid.toRows)
private def box12112_1_gram139_run0 : Option (Grid 12) := box12112_1_gram139_run0Rows.map Grid.ofRows
private theorem box12112_1_gram139_run0_eq : (box12112_1_gram137_right.bind (run row12112Orientation.signs 23 0x71b6b1a5a19476b37683b5638692b372b1729172653271325132539895869286b276928576837283956353828632)) = box12112_1_gram139_run0 := by decide +kernel

private theorem box12112_1_gram139_run : box12112_1_gram137_right.bind (run row12112Orientation.signs 23 0x71b6b1a5a19476b37683b5638692b372b1729172653271325132539895869286b276928576837283956353828632) = box12112_1_gram139_run0 :=
  box12112_1_gram139_run0_eq

def box12112_1_gram139 : Tree 12 := .close 23 0x71b6b1a5a19476b37683b5638692b372b1729172653271325132539895869286b276928576837283956353828632
private theorem box12112_1_gram139_checked : box12112_1_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram137_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram139_run (by decide +kernel)

def box12112_1_gram137 : Tree 12 := .split 7 0x86929562b1659263936265326132 2 8 (-144778489252951) box12112_1_gram138 box12112_1_gram139
private theorem box12112_1_gram137_checked : box12112_1_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram136_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram137_run box12112_1_gram137_left_eq box12112_1_gram137_right_eq box12112_1_gram138_checked box12112_1_gram139_checked

private def box12112_1_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram136_right.bind (run row12112Orientation.signs 8 0x90719183936290628652653261326032))).map Grid.toRows)
private def box12112_1_gram140_run0 : Option (Grid 12) := box12112_1_gram140_run0Rows.map Grid.ofRows
private theorem box12112_1_gram140_run0_eq : (box12112_1_gram136_right.bind (run row12112Orientation.signs 8 0x90719183936290628652653261326032)) = box12112_1_gram140_run0 := by decide +kernel

private theorem box12112_1_gram140_run : box12112_1_gram136_right.bind (run row12112Orientation.signs 8 0x90719183936290628652653261326032) = box12112_1_gram140_run0 :=
  box12112_1_gram140_run0_eq

private def box12112_1_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram140_run0 0 0 2 8 (-144778489252951) false).map Grid.toRows)
private def box12112_1_gram140_left : Option (Grid 12) := box12112_1_gram140_leftRows.map Grid.ofRows
private theorem box12112_1_gram140_left_eq : splitChild? row12112Orientation.signs box12112_1_gram140_run0 0 0 2 8 (-144778489252951) false = box12112_1_gram140_left := by decide +kernel

private def box12112_1_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram140_run0 0 0 2 8 (-144778489252951) true).map Grid.toRows)
private def box12112_1_gram140_right : Option (Grid 12) := box12112_1_gram140_rightRows.map Grid.ofRows
private theorem box12112_1_gram140_right_eq : splitChild? row12112Orientation.signs box12112_1_gram140_run0 0 0 2 8 (-144778489252951) true = box12112_1_gram140_right := by decide +kernel

private def box12112_1_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram140_left.bind (run row12112Orientation.signs 32 0x86418690849061988196908684919071403186909086906581939183869295829362703292719071928672857532713270324391869090657283918395825082805286328132))).map Grid.toRows)
private def box12112_1_gram141_run0 : Option (Grid 12) := box12112_1_gram141_run0Rows.map Grid.ofRows
private theorem box12112_1_gram141_run0_eq : (box12112_1_gram140_left.bind (run row12112Orientation.signs 32 0x86418690849061988196908684919071403186909086906581939183869295829362703292719071928672857532713270324391869090657283918395825082805286328132)) = box12112_1_gram141_run0 := by decide +kernel

private def box12112_1_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram141_run0.bind (run row12112Orientation.signs 3 0x864186908490))).map Grid.toRows)
private def box12112_1_gram141_run32 : Option (Grid 12) := box12112_1_gram141_run32Rows.map Grid.ofRows
private theorem box12112_1_gram141_run32_eq : (box12112_1_gram141_run0.bind (run row12112Orientation.signs 3 0x864186908490)) = box12112_1_gram141_run32 := by decide +kernel

private theorem box12112_1_gram141_run : box12112_1_gram140_left.bind (run row12112Orientation.signs 35 0x86418690849061988196908684919071403186909086906581939183869295829362703292719071928672857532713270324391869090657283918395825082805286328132) = box12112_1_gram141_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x86418690849061988196908684919071403186909086906581939183869295829362703292719071928672857532713270324391869090657283918395825082805286328132 box12112_1_gram141_run0_eq (box12112_1_gram141_run32_eq)

def box12112_1_gram141 : Tree 12 := .close 35 0x86418690849061988196908684919071403186909086906581939183869295829362703292719071928672857532713270324391869090657283918395825082805286328132
private theorem box12112_1_gram141_checked : box12112_1_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram140_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram141_run (by decide +kernel)

private def box12112_1_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram140_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b3725132b276b165a194768372839183538286328132))).map Grid.toRows)
private def box12112_1_gram142_run0 : Option (Grid 12) := box12112_1_gram142_run0Rows.map Grid.ofRows
private theorem box12112_1_gram142_run0_eq : (box12112_1_gram140_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b3725132b276b165a194768372839183538286328132)) = box12112_1_gram142_run0 := by decide +kernel

private theorem box12112_1_gram142_run : box12112_1_gram140_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b3725132b276b165a194768372839183538286328132) = box12112_1_gram142_run0 :=
  box12112_1_gram142_run0_eq

def box12112_1_gram142 : Tree 12 := .close 15 0x21b7b1a5b563b263b3725132b276b165a194768372839183538286328132
private theorem box12112_1_gram142_checked : box12112_1_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram140_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram142_run (by decide +kernel)

def box12112_1_gram140 : Tree 12 := .split 8 0x90719183936290628652653261326032 2 8 (-144778489252951) box12112_1_gram141 box12112_1_gram142
private theorem box12112_1_gram140_checked : box12112_1_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram136_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram140_run box12112_1_gram140_left_eq box12112_1_gram140_right_eq box12112_1_gram141_checked box12112_1_gram142_checked

def box12112_1_gram136 : Tree 12 := .split 22 0x7032927172837285753271327285753275217285503275217283726351635063516281326132513260322130 3 6 (-26569581703539) box12112_1_gram137 box12112_1_gram140
private theorem box12112_1_gram136_checked : box12112_1_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram134_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram136_run box12112_1_gram136_left_eq box12112_1_gram136_right_eq box12112_1_gram137_checked box12112_1_gram140_checked

def box12112_1_gram134 : Tree 12 := .split 1 0xa285 2 3 (29931728633646) box12112_1_gram135 box12112_1_gram136
private theorem box12112_1_gram134_checked : box12112_1_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram133_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram134_run box12112_1_gram134_left_eq box12112_1_gram134_right_eq box12112_1_gram135_checked box12112_1_gram136_checked

private def box12112_1_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram133_right.bind (run row12112Orientation.signs 32 0xb1a4b453b532b13254bab387a1875386a8b5b832b5326532b4328132a7b84298b387a8b542a586b382b3b873b263b832b532a2b8b387b873b263b832b3875386a8b586b3b873b563b263b832b387b873b263b8326532b3875386b873b263b8326532b3875386b873b2638163b832b38781939183b873b863b263b37293629283b173b263b37293629286b276768372837263863276838652))).map Grid.toRows)
private def box12112_1_gram143_run0 : Option (Grid 12) := box12112_1_gram143_run0Rows.map Grid.ofRows
private theorem box12112_1_gram143_run0_eq : (box12112_1_gram133_right.bind (run row12112Orientation.signs 32 0xb1a4b453b532b13254bab387a1875386a8b5b832b5326532b4328132a7b84298b387a8b542a586b382b3b873b263b832b532a2b8b387b873b263b832b3875386a8b586b3b873b563b263b832b387b873b263b8326532b3875386b873b263b8326532b3875386b873b2638163b832b38781939183b873b863b263b37293629283b173b263b37293629286b276768372837263863276838652)) = box12112_1_gram143_run0 := by decide +kernel

private def box12112_1_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram143_run0.bind (run row12112Orientation.signs 32 0xb1a4b453b532b13254bab387a1875386a8b5b832b5326532b4328132a7b84298b387a8b542a586b382b3b873b263b832b532a2b8b387b873b263b832b3875386a8b586b3b873b563b263b832b387b873b263b8326532b387))).map Grid.toRows)
private def box12112_1_gram143_run32 : Option (Grid 12) := box12112_1_gram143_run32Rows.map Grid.ofRows
private theorem box12112_1_gram143_run32_eq : (box12112_1_gram143_run0.bind (run row12112Orientation.signs 32 0xb1a4b453b532b13254bab387a1875386a8b5b832b5326532b4328132a7b84298b387a8b542a586b382b3b873b263b832b532a2b8b387b873b263b832b3875386a8b586b3b873b563b263b832b387b873b263b8326532b387)) = box12112_1_gram143_run32 := by decide +kernel

private def box12112_1_gram143_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram143_run32.bind (run row12112Orientation.signs 12 0xb1a4b453b532b13254bab387a1875386a8b5b832b5326532))).map Grid.toRows)
private def box12112_1_gram143_run64 : Option (Grid 12) := box12112_1_gram143_run64Rows.map Grid.ofRows
private theorem box12112_1_gram143_run64_eq : (box12112_1_gram143_run32.bind (run row12112Orientation.signs 12 0xb1a4b453b532b13254bab387a1875386a8b5b832b5326532)) = box12112_1_gram143_run64 := by decide +kernel

private theorem box12112_1_gram143_run : box12112_1_gram133_right.bind (run row12112Orientation.signs 76 0xb1a4b453b532b13254bab387a1875386a8b5b832b5326532b4328132a7b84298b387a8b542a586b382b3b873b263b832b532a2b8b387b873b263b832b3875386a8b586b3b873b563b263b832b387b873b263b8326532b3875386b873b263b8326532b3875386b873b2638163b832b38781939183b873b863b263b37293629283b173b263b37293629286b276768372837263863276838652) = box12112_1_gram143_run64 :=
  run_from_eq row12112Orientation.signs 32 44 0xb1a4b453b532b13254bab387a1875386a8b5b832b5326532b4328132a7b84298b387a8b542a586b382b3b873b263b832b532a2b8b387b873b263b832b3875386a8b586b3b873b563b263b832b387b873b263b8326532b3875386b873b263b8326532b3875386b873b2638163b832b38781939183b873b863b263b37293629283b173b263b37293629286b276768372837263863276838652 box12112_1_gram143_run0_eq (run_from_eq row12112Orientation.signs 32 12 0xb1a4b453b532b13254bab387a1875386a8b5b832b5326532b4328132a7b84298b387a8b542a586b382b3b873b263b832b532a2b8b387b873b263b832b3875386a8b586b3b873b563b263b832b387b873b263b8326532b387 box12112_1_gram143_run32_eq (box12112_1_gram143_run64_eq))

def box12112_1_gram143 : Tree 12 := .close 76 0xb1a4b453b532b13254bab387a1875386a8b5b832b5326532b4328132a7b84298b387a8b542a586b382b3b873b263b832b532a2b8b387b873b263b832b3875386a8b586b3b873b563b263b832b387b873b263b8326532b3875386b873b263b8326532b3875386b873b2638163b832b38781939183b873b863b263b37293629283b173b263b37293629286b276768372837263863276838652
private theorem box12112_1_gram143_checked : box12112_1_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram133_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram143_run (by decide +kernel)

def box12112_1_gram133 : Tree 12 := .split 2 0x65326132 2 8 (-132902723294452) box12112_1_gram134 box12112_1_gram143
private theorem box12112_1_gram133_checked : box12112_1_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram132_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram133_run box12112_1_gram133_left_eq box12112_1_gram133_right_eq box12112_1_gram134_checked box12112_1_gram143_checked

private def box12112_1_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram132_right.bind (run row12112Orientation.signs 6 0x726376835162865265326132))).map Grid.toRows)
private def box12112_1_gram144_run0 : Option (Grid 12) := box12112_1_gram144_run0Rows.map Grid.ofRows
private theorem box12112_1_gram144_run0_eq : (box12112_1_gram132_right.bind (run row12112Orientation.signs 6 0x726376835162865265326132)) = box12112_1_gram144_run0 := by decide +kernel

private theorem box12112_1_gram144_run : box12112_1_gram132_right.bind (run row12112Orientation.signs 6 0x726376835162865265326132) = box12112_1_gram144_run0 :=
  box12112_1_gram144_run0_eq

private def box12112_1_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram144_run0 0 0 2 8 (-132902723294452) false).map Grid.toRows)
private def box12112_1_gram144_left : Option (Grid 12) := box12112_1_gram144_leftRows.map Grid.ofRows
private theorem box12112_1_gram144_left_eq : splitChild? row12112Orientation.signs box12112_1_gram144_run0 0 0 2 8 (-132902723294452) false = box12112_1_gram144_left := by decide +kernel

private def box12112_1_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram144_run0 0 0 2 8 (-132902723294452) true).map Grid.toRows)
private def box12112_1_gram144_right : Option (Grid 12) := box12112_1_gram144_rightRows.map Grid.ofRows
private theorem box12112_1_gram144_right_eq : splitChild? row12112Orientation.signs box12112_1_gram144_run0 0 0 2 8 (-132902723294452) true = box12112_1_gram144_right := by decide +kernel

private def box12112_1_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram144_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_1_gram145_run0 : Option (Grid 12) := box12112_1_gram145_run0Rows.map Grid.ofRows
private theorem box12112_1_gram145_run0_eq : (box12112_1_gram144_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_1_gram145_run0 := by decide +kernel

private theorem box12112_1_gram145_run : box12112_1_gram144_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_1_gram145_run0 :=
  box12112_1_gram145_run0_eq

private def box12112_1_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram145_run0 0 0 2 3 (29931728633646) false).map Grid.toRows)
private def box12112_1_gram145_left : Option (Grid 12) := box12112_1_gram145_leftRows.map Grid.ofRows
private theorem box12112_1_gram145_left_eq : splitChild? row12112Orientation.signs box12112_1_gram145_run0 0 0 2 3 (29931728633646) false = box12112_1_gram145_left := by decide +kernel

private def box12112_1_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram145_run0 0 0 2 3 (29931728633646) true).map Grid.toRows)
private def box12112_1_gram145_right : Option (Grid 12) := box12112_1_gram145_rightRows.map Grid.ofRows
private theorem box12112_1_gram145_right_eq : splitChild? row12112Orientation.signs box12112_1_gram145_run0 0 0 2 3 (29931728633646) true = box12112_1_gram145_right := by decide +kernel

private def box12112_1_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram145_left.bind (run row12112Orientation.signs 31 0x51baa1b8b1a5a152b832b532b1325132a2b85386a8b5b873b563b2635163b372b173b863b263b372813272837263816386327683b2638652653261322130))).map Grid.toRows)
private def box12112_1_gram146_run0 : Option (Grid 12) := box12112_1_gram146_run0Rows.map Grid.ofRows
private theorem box12112_1_gram146_run0_eq : (box12112_1_gram145_left.bind (run row12112Orientation.signs 31 0x51baa1b8b1a5a152b832b532b1325132a2b85386a8b5b873b563b2635163b372b173b863b263b372813272837263816386327683b2638652653261322130)) = box12112_1_gram146_run0 := by decide +kernel

private theorem box12112_1_gram146_run : box12112_1_gram145_left.bind (run row12112Orientation.signs 31 0x51baa1b8b1a5a152b832b532b1325132a2b85386a8b5b873b563b2635163b372b173b863b263b372813272837263816386327683b2638652653261322130) = box12112_1_gram146_run0 :=
  box12112_1_gram146_run0_eq

def box12112_1_gram146 : Tree 12 := .close 31 0x51baa1b8b1a5a152b832b532b1325132a2b85386a8b5b873b563b2635163b372b173b863b263b372813272837263816386327683b2638652653261322130
private theorem box12112_1_gram146_checked : box12112_1_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram145_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram146_run (by decide +kernel)

private def box12112_1_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram145_right.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372b263b3727283b263728575327285753272857521a1947283918372639362b16281326132513292712130))).map Grid.toRows)
private def box12112_1_gram147_run0 : Option (Grid 12) := box12112_1_gram147_run0Rows.map Grid.ofRows
private theorem box12112_1_gram147_run0_eq : (box12112_1_gram145_right.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372b263b3727283b263728575327285753272857521a1947283918372639362b16281326132513292712130)) = box12112_1_gram147_run0 := by decide +kernel

private def box12112_1_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram147_run0.bind (run row12112Orientation.signs 5 0x51bab1a5b563b372a152))).map Grid.toRows)
private def box12112_1_gram147_run32 : Option (Grid 12) := box12112_1_gram147_run32Rows.map Grid.ofRows
private theorem box12112_1_gram147_run32_eq : (box12112_1_gram147_run0.bind (run row12112Orientation.signs 5 0x51bab1a5b563b372a152)) = box12112_1_gram147_run32 := by decide +kernel

private theorem box12112_1_gram147_run : box12112_1_gram145_right.bind (run row12112Orientation.signs 37 0x51bab1a5b563b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372b263b3727283b263728575327285753272857521a1947283918372639362b16281326132513292712130) = box12112_1_gram147_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51bab1a5b563b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372b263b3727283b263728575327285753272857521a1947283918372639362b16281326132513292712130 box12112_1_gram147_run0_eq (box12112_1_gram147_run32_eq)

def box12112_1_gram147 : Tree 12 := .close 37 0x51bab1a5b563b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372b263b3727283b263728575327285753272857521a1947283918372639362b16281326132513292712130
private theorem box12112_1_gram147_checked : box12112_1_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram145_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram147_run (by decide +kernel)

def box12112_1_gram145 : Tree 12 := .split 1 0x7283 2 3 (29931728633646) box12112_1_gram146 box12112_1_gram147
private theorem box12112_1_gram145_checked : box12112_1_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram144_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram145_run box12112_1_gram145_left_eq box12112_1_gram145_right_eq box12112_1_gram146_checked box12112_1_gram147_checked

private def box12112_1_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram144_right.bind (run row12112Orientation.signs 32 0xb194b983b87391729362b832b432b1324251213054ba32b8b387928642a586b3b873b563b2637263b8325132a2b8b38776b3b873b2635163b832b3875386a8b5b873b863b563b263b387b873b173b863b372b27676837283863272b676838652))).map Grid.toRows)
private def box12112_1_gram148_run0 : Option (Grid 12) := box12112_1_gram148_run0Rows.map Grid.ofRows
private theorem box12112_1_gram148_run0_eq : (box12112_1_gram144_right.bind (run row12112Orientation.signs 32 0xb194b983b87391729362b832b432b1324251213054ba32b8b387928642a586b3b873b563b2637263b8325132a2b8b38776b3b873b2635163b832b3875386a8b5b873b863b563b263b387b873b173b863b372b27676837283863272b676838652)) = box12112_1_gram148_run0 := by decide +kernel

private def box12112_1_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram148_run0.bind (run row12112Orientation.signs 16 0xb194b983b87391729362b832b432b1324251213054ba32b8b387928642a586b3))).map Grid.toRows)
private def box12112_1_gram148_run32 : Option (Grid 12) := box12112_1_gram148_run32Rows.map Grid.ofRows
private theorem box12112_1_gram148_run32_eq : (box12112_1_gram148_run0.bind (run row12112Orientation.signs 16 0xb194b983b87391729362b832b432b1324251213054ba32b8b387928642a586b3)) = box12112_1_gram148_run32 := by decide +kernel

private theorem box12112_1_gram148_run : box12112_1_gram144_right.bind (run row12112Orientation.signs 48 0xb194b983b87391729362b832b432b1324251213054ba32b8b387928642a586b3b873b563b2637263b8325132a2b8b38776b3b873b2635163b832b3875386a8b5b873b863b563b263b387b873b173b863b372b27676837283863272b676838652) = box12112_1_gram148_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb194b983b87391729362b832b432b1324251213054ba32b8b387928642a586b3b873b563b2637263b8325132a2b8b38776b3b873b2635163b832b3875386a8b5b873b863b563b263b387b873b173b863b372b27676837283863272b676838652 box12112_1_gram148_run0_eq (box12112_1_gram148_run32_eq)

def box12112_1_gram148 : Tree 12 := .close 48 0xb194b983b87391729362b832b432b1324251213054ba32b8b387928642a586b3b873b563b2637263b8325132a2b8b38776b3b873b2635163b832b3875386a8b5b873b863b563b263b387b873b173b863b372b27676837283863272b676838652
private theorem box12112_1_gram148_checked : box12112_1_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram144_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram148_run (by decide +kernel)

def box12112_1_gram144 : Tree 12 := .split 6 0x726376835162865265326132 2 8 (-132902723294452) box12112_1_gram145 box12112_1_gram148
private theorem box12112_1_gram144_checked : box12112_1_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram132_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram144_run box12112_1_gram144_left_eq box12112_1_gram144_right_eq box12112_1_gram145_checked box12112_1_gram148_checked

def box12112_1_gram132 : Tree 12 := .split 1 0x2130 3 6 (-14426060611487) box12112_1_gram133 box12112_1_gram144
private theorem box12112_1_gram132_checked : box12112_1_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram131_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram132_run box12112_1_gram132_left_eq box12112_1_gram132_right_eq box12112_1_gram133_checked box12112_1_gram144_checked

private def box12112_1_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram131_right.bind (run row12112Orientation.signs 9 0x513292715120728350636532603272302130))).map Grid.toRows)
private def box12112_1_gram149_run0 : Option (Grid 12) := box12112_1_gram149_run0Rows.map Grid.ofRows
private theorem box12112_1_gram149_run0_eq : (box12112_1_gram131_right.bind (run row12112Orientation.signs 9 0x513292715120728350636532603272302130)) = box12112_1_gram149_run0 := by decide +kernel

private theorem box12112_1_gram149_run : box12112_1_gram131_right.bind (run row12112Orientation.signs 9 0x513292715120728350636532603272302130) = box12112_1_gram149_run0 :=
  box12112_1_gram149_run0_eq

private def box12112_1_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram149_run0 0 0 3 6 (-14426060611487) false).map Grid.toRows)
private def box12112_1_gram149_left : Option (Grid 12) := box12112_1_gram149_leftRows.map Grid.ofRows
private theorem box12112_1_gram149_left_eq : splitChild? row12112Orientation.signs box12112_1_gram149_run0 0 0 3 6 (-14426060611487) false = box12112_1_gram149_left := by decide +kernel

private def box12112_1_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram149_run0 0 0 3 6 (-14426060611487) true).map Grid.toRows)
private def box12112_1_gram149_right : Option (Grid 12) := box12112_1_gram149_rightRows.map Grid.ofRows
private theorem box12112_1_gram149_right_eq : splitChild? row12112Orientation.signs box12112_1_gram149_run0 0 0 3 6 (-14426060611487) true = box12112_1_gram149_right := by decide +kernel

private def box12112_1_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram149_left.bind (run row12112Orientation.signs 1 0x9362))).map Grid.toRows)
private def box12112_1_gram150_run0 : Option (Grid 12) := box12112_1_gram150_run0Rows.map Grid.ofRows
private theorem box12112_1_gram150_run0_eq : (box12112_1_gram149_left.bind (run row12112Orientation.signs 1 0x9362)) = box12112_1_gram150_run0 := by decide +kernel

private theorem box12112_1_gram150_run : box12112_1_gram149_left.bind (run row12112Orientation.signs 1 0x9362) = box12112_1_gram150_run0 :=
  box12112_1_gram150_run0_eq

private def box12112_1_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram150_run0 0 0 2 8 (-132902723294452) false).map Grid.toRows)
private def box12112_1_gram150_left : Option (Grid 12) := box12112_1_gram150_leftRows.map Grid.ofRows
private theorem box12112_1_gram150_left_eq : splitChild? row12112Orientation.signs box12112_1_gram150_run0 0 0 2 8 (-132902723294452) false = box12112_1_gram150_left := by decide +kernel

private def box12112_1_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram150_run0 0 0 2 8 (-132902723294452) true).map Grid.toRows)
private def box12112_1_gram150_right : Option (Grid 12) := box12112_1_gram150_rightRows.map Grid.ofRows
private theorem box12112_1_gram150_right_eq : splitChild? row12112Orientation.signs box12112_1_gram150_run0 0 0 2 8 (-132902723294452) true = box12112_1_gram150_right := by decide +kernel

private def box12112_1_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram150_left.bind (run row12112Orientation.signs 13 0x9071703272859052927175217285752172839183958250828132))).map Grid.toRows)
private def box12112_1_gram151_run0 : Option (Grid 12) := box12112_1_gram151_run0Rows.map Grid.ofRows
private theorem box12112_1_gram151_run0_eq : (box12112_1_gram150_left.bind (run row12112Orientation.signs 13 0x9071703272859052927175217285752172839183958250828132)) = box12112_1_gram151_run0 := by decide +kernel

private theorem box12112_1_gram151_run : box12112_1_gram150_left.bind (run row12112Orientation.signs 13 0x9071703272859052927175217285752172839183958250828132) = box12112_1_gram151_run0 :=
  box12112_1_gram151_run0_eq

private def box12112_1_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram151_run0 0 0 2 3 (61505058482015) false).map Grid.toRows)
private def box12112_1_gram151_left : Option (Grid 12) := box12112_1_gram151_leftRows.map Grid.ofRows
private theorem box12112_1_gram151_left_eq : splitChild? row12112Orientation.signs box12112_1_gram151_run0 0 0 2 3 (61505058482015) false = box12112_1_gram151_left := by decide +kernel

private def box12112_1_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram151_run0 0 0 2 3 (61505058482015) true).map Grid.toRows)
private def box12112_1_gram151_right : Option (Grid 12) := box12112_1_gram151_rightRows.map Grid.ofRows
private theorem box12112_1_gram151_right_eq : splitChild? row12112Orientation.signs box12112_1_gram151_run0 0 0 2 3 (61505058482015) true = box12112_1_gram151_right := by decide +kernel

private def box12112_1_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram151_left.bind (run row12112Orientation.signs 28 0x9286869286328296928692718690728590657283918371838692958295629362906281528052863275326532813251326032503292712130))).map Grid.toRows)
private def box12112_1_gram152_run0 : Option (Grid 12) := box12112_1_gram152_run0Rows.map Grid.ofRows
private theorem box12112_1_gram152_run0_eq : (box12112_1_gram151_left.bind (run row12112Orientation.signs 28 0x9286869286328296928692718690728590657283918371838692958295629362906281528052863275326532813251326032503292712130)) = box12112_1_gram152_run0 := by decide +kernel

private theorem box12112_1_gram152_run : box12112_1_gram151_left.bind (run row12112Orientation.signs 28 0x9286869286328296928692718690728590657283918371838692958295629362906281528052863275326532813251326032503292712130) = box12112_1_gram152_run0 :=
  box12112_1_gram152_run0_eq

def box12112_1_gram152 : Tree 12 := .close 28 0x9286869286328296928692718690728590657283918371838692958295629362906281528052863275326532813251326032503292712130
private theorem box12112_1_gram152_checked : box12112_1_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram151_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram152_run (by decide +kernel)

private def box12112_1_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram151_right.bind (run row12112Orientation.signs 5 0x92868692863292712130))).map Grid.toRows)
private def box12112_1_gram153_run0 : Option (Grid 12) := box12112_1_gram153_run0Rows.map Grid.ofRows
private theorem box12112_1_gram153_run0_eq : (box12112_1_gram151_right.bind (run row12112Orientation.signs 5 0x92868692863292712130)) = box12112_1_gram153_run0 := by decide +kernel

private theorem box12112_1_gram153_run : box12112_1_gram151_right.bind (run row12112Orientation.signs 5 0x92868692863292712130) = box12112_1_gram153_run0 :=
  box12112_1_gram153_run0_eq

def box12112_1_gram153 : Tree 12 := .close 5 0x92868692863292712130
private theorem box12112_1_gram153_checked : box12112_1_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram151_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram153_run (by decide +kernel)

def box12112_1_gram151 : Tree 12 := .split 13 0x9071703272859052927175217285752172839183958250828132 2 3 (61505058482015) box12112_1_gram152 box12112_1_gram153
private theorem box12112_1_gram151_checked : box12112_1_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram150_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram151_run box12112_1_gram151_left_eq box12112_1_gram151_right_eq box12112_1_gram152_checked box12112_1_gram153_checked

private theorem box12112_1_gram154_run : box12112_1_gram150_right.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram150_right :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram150_right

private def box12112_1_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram150_right 0 0 2 3 (61505058482015) false).map Grid.toRows)
private def box12112_1_gram154_left : Option (Grid 12) := box12112_1_gram154_leftRows.map Grid.ofRows
private theorem box12112_1_gram154_left_eq : splitChild? row12112Orientation.signs box12112_1_gram150_right 0 0 2 3 (61505058482015) false = box12112_1_gram154_left := by decide +kernel

private def box12112_1_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram150_right 0 0 2 3 (61505058482015) true).map Grid.toRows)
private def box12112_1_gram154_right : Option (Grid 12) := box12112_1_gram154_rightRows.map Grid.ofRows
private theorem box12112_1_gram154_right_eq : splitChild? row12112Orientation.signs box12112_1_gram150_right 0 0 2 3 (61505058482015) true = box12112_1_gram154_right := by decide +kernel

private def box12112_1_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram154_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b2967283728192717183726391828132b16572838152613251322130))).map Grid.toRows)
private def box12112_1_gram155_run0 : Option (Grid 12) := box12112_1_gram155_run0Rows.map Grid.ofRows
private theorem box12112_1_gram155_run0_eq : (box12112_1_gram154_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b2967283728192717183726391828132b16572838152613251322130)) = box12112_1_gram155_run0 := by decide +kernel

private theorem box12112_1_gram155_run : box12112_1_gram154_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b2967283728192717183726391828132b16572838152613251322130) = box12112_1_gram155_run0 :=
  box12112_1_gram155_run0_eq

private def box12112_1_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram155_run0 0 0 3 6 (-26569581703539) false).map Grid.toRows)
private def box12112_1_gram155_left : Option (Grid 12) := box12112_1_gram155_leftRows.map Grid.ofRows
private theorem box12112_1_gram155_left_eq : splitChild? row12112Orientation.signs box12112_1_gram155_run0 0 0 3 6 (-26569581703539) false = box12112_1_gram155_left := by decide +kernel

private def box12112_1_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram155_run0 0 0 3 6 (-26569581703539) true).map Grid.toRows)
private def box12112_1_gram155_right : Option (Grid 12) := box12112_1_gram155_rightRows.map Grid.ofRows
private theorem box12112_1_gram155_right_eq : splitChild? row12112Orientation.signs box12112_1_gram155_run0 0 0 3 6 (-26569581703539) true = box12112_1_gram155_right := by decide +kernel

private def box12112_1_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram155_left.bind (run row12112Orientation.signs 19 0x825151bab1a5b563b372a152b132a2b1a251b321b1a5a1949183b563b263b37293626532b132))).map Grid.toRows)
private def box12112_1_gram156_run0 : Option (Grid 12) := box12112_1_gram156_run0Rows.map Grid.ofRows
private theorem box12112_1_gram156_run0_eq : (box12112_1_gram155_left.bind (run row12112Orientation.signs 19 0x825151bab1a5b563b372a152b132a2b1a251b321b1a5a1949183b563b263b37293626532b132)) = box12112_1_gram156_run0 := by decide +kernel

private theorem box12112_1_gram156_run : box12112_1_gram155_left.bind (run row12112Orientation.signs 19 0x825151bab1a5b563b372a152b132a2b1a251b321b1a5a1949183b563b263b37293626532b132) = box12112_1_gram156_run0 :=
  box12112_1_gram156_run0_eq

def box12112_1_gram156 : Tree 12 := .close 19 0x825151bab1a5b563b372a152b132a2b1a251b321b1a5a1949183b563b263b37293626532b132
private theorem box12112_1_gram156_checked : box12112_1_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram155_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram156_run (by decide +kernel)

private def box12112_1_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram155_right.bind (run row12112Orientation.signs 12 0xb273b263b372b321b1a5a1949183b563b263b37293626532))).map Grid.toRows)
private def box12112_1_gram157_run0 : Option (Grid 12) := box12112_1_gram157_run0Rows.map Grid.ofRows
private theorem box12112_1_gram157_run0_eq : (box12112_1_gram155_right.bind (run row12112Orientation.signs 12 0xb273b263b372b321b1a5a1949183b563b263b37293626532)) = box12112_1_gram157_run0 := by decide +kernel

private theorem box12112_1_gram157_run : box12112_1_gram155_right.bind (run row12112Orientation.signs 12 0xb273b263b372b321b1a5a1949183b563b263b37293626532) = box12112_1_gram157_run0 :=
  box12112_1_gram157_run0_eq

def box12112_1_gram157 : Tree 12 := .close 12 0xb273b263b372b321b1a5a1949183b563b263b37293626532
private theorem box12112_1_gram157_checked : box12112_1_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram155_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram157_run (by decide +kernel)

def box12112_1_gram155 : Tree 12 := .split 26 0xb263b372b263b372b263b372b263b372b263b372b263b372b2967283728192717183726391828132b16572838152613251322130 3 6 (-26569581703539) box12112_1_gram156 box12112_1_gram157
private theorem box12112_1_gram155_checked : box12112_1_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram154_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram155_run box12112_1_gram155_left_eq box12112_1_gram155_right_eq box12112_1_gram156_checked box12112_1_gram157_checked

private def box12112_1_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram154_right.bind (run row12112Orientation.signs 32 0x6198819691866194816386906480619881638063908291729052869095869286806365829071869090527032907190217285869295829562703292717521728391837263815286326532813261325132603250322130))).map Grid.toRows)
private def box12112_1_gram158_run0 : Option (Grid 12) := box12112_1_gram158_run0Rows.map Grid.ofRows
private theorem box12112_1_gram158_run0_eq : (box12112_1_gram154_right.bind (run row12112Orientation.signs 32 0x6198819691866194816386906480619881638063908291729052869095869286806365829071869090527032907190217285869295829562703292717521728391837263815286326532813261325132603250322130)) = box12112_1_gram158_run0 := by decide +kernel

private def box12112_1_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram158_run0.bind (run row12112Orientation.signs 11 0x61988196918661948163869064806198816380639082))).map Grid.toRows)
private def box12112_1_gram158_run32 : Option (Grid 12) := box12112_1_gram158_run32Rows.map Grid.ofRows
private theorem box12112_1_gram158_run32_eq : (box12112_1_gram158_run0.bind (run row12112Orientation.signs 11 0x61988196918661948163869064806198816380639082)) = box12112_1_gram158_run32 := by decide +kernel

private theorem box12112_1_gram158_run : box12112_1_gram154_right.bind (run row12112Orientation.signs 43 0x6198819691866194816386906480619881638063908291729052869095869286806365829071869090527032907190217285869295829562703292717521728391837263815286326532813261325132603250322130) = box12112_1_gram158_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x6198819691866194816386906480619881638063908291729052869095869286806365829071869090527032907190217285869295829562703292717521728391837263815286326532813261325132603250322130 box12112_1_gram158_run0_eq (box12112_1_gram158_run32_eq)

def box12112_1_gram158 : Tree 12 := .close 43 0x6198819691866194816386906480619881638063908291729052869095869286806365829071869090527032907190217285869295829562703292717521728391837263815286326532813261325132603250322130
private theorem box12112_1_gram158_checked : box12112_1_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram154_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram158_run (by decide +kernel)

def box12112_1_gram154 : Tree 12 := .split 0 0x0 2 3 (61505058482015) box12112_1_gram155 box12112_1_gram158
private theorem box12112_1_gram154_checked : box12112_1_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram150_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram154_run box12112_1_gram154_left_eq box12112_1_gram154_right_eq box12112_1_gram155_checked box12112_1_gram158_checked

def box12112_1_gram150 : Tree 12 := .split 1 0x9362 2 8 (-132902723294452) box12112_1_gram151 box12112_1_gram154
private theorem box12112_1_gram150_checked : box12112_1_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram149_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram150_run box12112_1_gram150_left_eq box12112_1_gram150_right_eq box12112_1_gram151_checked box12112_1_gram154_checked

private def box12112_1_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram149_right.bind (run row12112Orientation.signs 1 0x9362))).map Grid.toRows)
private def box12112_1_gram159_run0 : Option (Grid 12) := box12112_1_gram159_run0Rows.map Grid.ofRows
private theorem box12112_1_gram159_run0_eq : (box12112_1_gram149_right.bind (run row12112Orientation.signs 1 0x9362)) = box12112_1_gram159_run0 := by decide +kernel

private theorem box12112_1_gram159_run : box12112_1_gram149_right.bind (run row12112Orientation.signs 1 0x9362) = box12112_1_gram159_run0 :=
  box12112_1_gram159_run0_eq

private def box12112_1_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram159_run0 0 0 2 8 (-132902723294452) false).map Grid.toRows)
private def box12112_1_gram159_left : Option (Grid 12) := box12112_1_gram159_leftRows.map Grid.ofRows
private theorem box12112_1_gram159_left_eq : splitChild? row12112Orientation.signs box12112_1_gram159_run0 0 0 2 8 (-132902723294452) false = box12112_1_gram159_left := by decide +kernel

private def box12112_1_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram159_run0 0 0 2 8 (-132902723294452) true).map Grid.toRows)
private def box12112_1_gram159_right : Option (Grid 12) := box12112_1_gram159_rightRows.map Grid.ofRows
private theorem box12112_1_gram159_right_eq : splitChild? row12112Orientation.signs box12112_1_gram159_run0 0 0 2 8 (-132902723294452) true = box12112_1_gram159_right := by decide +kernel

private def box12112_1_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram159_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132))).map Grid.toRows)
private def box12112_1_gram160_run0 : Option (Grid 12) := box12112_1_gram160_run0Rows.map Grid.ofRows
private theorem box12112_1_gram160_run0_eq : (box12112_1_gram159_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132)) = box12112_1_gram160_run0 := by decide +kernel

private theorem box12112_1_gram160_run : box12112_1_gram159_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132) = box12112_1_gram160_run0 :=
  box12112_1_gram160_run0_eq

private def box12112_1_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram160_run0 0 0 2 3 (61505058482015) false).map Grid.toRows)
private def box12112_1_gram160_left : Option (Grid 12) := box12112_1_gram160_leftRows.map Grid.ofRows
private theorem box12112_1_gram160_left_eq : splitChild? row12112Orientation.signs box12112_1_gram160_run0 0 0 2 3 (61505058482015) false = box12112_1_gram160_left := by decide +kernel

private def box12112_1_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram160_run0 0 0 2 3 (61505058482015) true).map Grid.toRows)
private def box12112_1_gram160_right : Option (Grid 12) := box12112_1_gram160_rightRows.map Grid.ofRows
private theorem box12112_1_gram160_right_eq : splitChild? row12112Orientation.signs box12112_1_gram160_run0 0 0 2 3 (61505058482015) true = box12112_1_gram160_right := by decide +kernel

private def box12112_1_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram160_left.bind (run row12112Orientation.signs 32 0xb872b86272b1b2718690b1a5b873b563b26372638063b372b172a172906271329071a251b32186909286b1a576839183b563b26372638063b372b172a17293629062b13271327032869092867683b263726380639071a2518690b37676838063713270329071869072857632753271327032907172857532713270327285a194728391839362b162906286528052863275326532813261325132603250322130))).map Grid.toRows)
private def box12112_1_gram161_run0 : Option (Grid 12) := box12112_1_gram161_run0Rows.map Grid.ofRows
private theorem box12112_1_gram161_run0_eq : (box12112_1_gram160_left.bind (run row12112Orientation.signs 32 0xb872b86272b1b2718690b1a5b873b563b26372638063b372b172a172906271329071a251b32186909286b1a576839183b563b26372638063b372b172a17293629062b13271327032869092867683b263726380639071a2518690b37676838063713270329071869072857632753271327032907172857532713270327285a194728391839362b162906286528052863275326532813261325132603250322130)) = box12112_1_gram161_run0 := by decide +kernel

private def box12112_1_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram161_run0.bind (run row12112Orientation.signs 32 0xb872b86272b1b2718690b1a5b873b563b26372638063b372b172a172906271329071a251b32186909286b1a576839183b563b26372638063b372b172a17293629062b13271327032869092867683b263726380639071a2518690b37676838063))).map Grid.toRows)
private def box12112_1_gram161_run32 : Option (Grid 12) := box12112_1_gram161_run32Rows.map Grid.ofRows
private theorem box12112_1_gram161_run32_eq : (box12112_1_gram161_run0.bind (run row12112Orientation.signs 32 0xb872b86272b1b2718690b1a5b873b563b26372638063b372b172a172906271329071a251b32186909286b1a576839183b563b26372638063b372b172a17293629062b13271327032869092867683b263726380639071a2518690b37676838063)) = box12112_1_gram161_run32 := by decide +kernel

private def box12112_1_gram161_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram161_run32.bind (run row12112Orientation.signs 16 0xb872b86272b1b2718690b1a5b873b563b26372638063b372b172a17290627132))).map Grid.toRows)
private def box12112_1_gram161_run64 : Option (Grid 12) := box12112_1_gram161_run64Rows.map Grid.ofRows
private theorem box12112_1_gram161_run64_eq : (box12112_1_gram161_run32.bind (run row12112Orientation.signs 16 0xb872b86272b1b2718690b1a5b873b563b26372638063b372b172a17290627132)) = box12112_1_gram161_run64 := by decide +kernel

private theorem box12112_1_gram161_run : box12112_1_gram160_left.bind (run row12112Orientation.signs 80 0xb872b86272b1b2718690b1a5b873b563b26372638063b372b172a172906271329071a251b32186909286b1a576839183b563b26372638063b372b172a17293629062b13271327032869092867683b263726380639071a2518690b37676838063713270329071869072857632753271327032907172857532713270327285a194728391839362b162906286528052863275326532813261325132603250322130) = box12112_1_gram161_run64 :=
  run_from_eq row12112Orientation.signs 32 48 0xb872b86272b1b2718690b1a5b873b563b26372638063b372b172a172906271329071a251b32186909286b1a576839183b563b26372638063b372b172a17293629062b13271327032869092867683b263726380639071a2518690b37676838063713270329071869072857632753271327032907172857532713270327285a194728391839362b162906286528052863275326532813261325132603250322130 box12112_1_gram161_run0_eq (run_from_eq row12112Orientation.signs 32 16 0xb872b86272b1b2718690b1a5b873b563b26372638063b372b172a172906271329071a251b32186909286b1a576839183b563b26372638063b372b172a17293629062b13271327032869092867683b263726380639071a2518690b37676838063 box12112_1_gram161_run32_eq (box12112_1_gram161_run64_eq))

def box12112_1_gram161 : Tree 12 := .close 80 0xb872b86272b1b2718690b1a5b873b563b26372638063b372b172a172906271329071a251b32186909286b1a576839183b563b26372638063b372b172a17293629062b13271327032869092867683b263726380639071a2518690b37676838063713270329071869072857632753271327032907172857532713270327285a194728391839362b162906286528052863275326532813261325132603250322130
private theorem box12112_1_gram161_checked : box12112_1_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram160_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram161_run (by decide +kernel)

private def box12112_1_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram160_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130))).map Grid.toRows)
private def box12112_1_gram162_run0 : Option (Grid 12) := box12112_1_gram162_run0Rows.map Grid.ofRows
private theorem box12112_1_gram162_run0_eq : (box12112_1_gram160_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130)) = box12112_1_gram162_run0 := by decide +kernel

private theorem box12112_1_gram162_run : box12112_1_gram160_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130) = box12112_1_gram162_run0 :=
  box12112_1_gram162_run0_eq

def box12112_1_gram162 : Tree 12 := .close 6 0x829692868692863292712130
private theorem box12112_1_gram162_checked : box12112_1_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram160_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram162_run (by decide +kernel)

def box12112_1_gram160 : Tree 12 := .split 7 0x7285752172857521728391838132 2 3 (61505058482015) box12112_1_gram161 box12112_1_gram162
private theorem box12112_1_gram160_checked : box12112_1_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram159_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram160_run box12112_1_gram160_left_eq box12112_1_gram160_right_eq box12112_1_gram161_checked box12112_1_gram162_checked

private theorem box12112_1_gram163_run : box12112_1_gram159_right.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram159_right :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram159_right

private def box12112_1_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram159_right 0 0 2 3 (61505058482015) false).map Grid.toRows)
private def box12112_1_gram163_left : Option (Grid 12) := box12112_1_gram163_leftRows.map Grid.ofRows
private theorem box12112_1_gram163_left_eq : splitChild? row12112Orientation.signs box12112_1_gram159_right 0 0 2 3 (61505058482015) false = box12112_1_gram163_left := by decide +kernel

private def box12112_1_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram159_right 0 0 2 3 (61505058482015) true).map Grid.toRows)
private def box12112_1_gram163_right : Option (Grid 12) := box12112_1_gram163_rightRows.map Grid.ofRows
private theorem box12112_1_gram163_right_eq : splitChild? row12112Orientation.signs box12112_1_gram159_right 0 0 2 3 (61505058482015) true = box12112_1_gram163_right := by decide +kernel

private def box12112_1_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram163_left.bind (run row12112Orientation.signs 29 0x21b7b1a5b563b263b372a152a2b1b1a5b563b263b372b172b263b3727132a1947283726391828132b1657683b263865281526532613251322130))).map Grid.toRows)
private def box12112_1_gram164_run0 : Option (Grid 12) := box12112_1_gram164_run0Rows.map Grid.ofRows
private theorem box12112_1_gram164_run0_eq : (box12112_1_gram163_left.bind (run row12112Orientation.signs 29 0x21b7b1a5b563b263b372a152a2b1b1a5b563b263b372b172b263b3727132a1947283726391828132b1657683b263865281526532613251322130)) = box12112_1_gram164_run0 := by decide +kernel

private theorem box12112_1_gram164_run : box12112_1_gram163_left.bind (run row12112Orientation.signs 29 0x21b7b1a5b563b263b372a152a2b1b1a5b563b263b372b172b263b3727132a1947283726391828132b1657683b263865281526532613251322130) = box12112_1_gram164_run0 :=
  box12112_1_gram164_run0_eq

def box12112_1_gram164 : Tree 12 := .close 29 0x21b7b1a5b563b263b372a152a2b1b1a5b563b263b372b172b263b3727132a1947283726391828132b1657683b263865281526532613251322130
private theorem box12112_1_gram164_checked : box12112_1_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram163_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram164_run (by decide +kernel)

private def box12112_1_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram163_right.bind (run row12112Orientation.signs 32 0x7683907186908063713270329071869072638063713290717683726386907683806371327032907186907263806371327032869076837263806386907683806386909071703272857521728391839362b1629062865286326532813261325132603272302130))).map Grid.toRows)
private def box12112_1_gram165_run0 : Option (Grid 12) := box12112_1_gram165_run0Rows.map Grid.ofRows
private theorem box12112_1_gram165_run0_eq : (box12112_1_gram163_right.bind (run row12112Orientation.signs 32 0x7683907186908063713270329071869072638063713290717683726386907683806371327032907186907263806371327032869076837263806386907683806386909071703272857521728391839362b1629062865286326532813261325132603272302130)) = box12112_1_gram165_run0 := by decide +kernel

private def box12112_1_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram165_run0.bind (run row12112Orientation.signs 19 0x7683907186908063713270329071869072638063713290717683726386907683806371327032))).map Grid.toRows)
private def box12112_1_gram165_run32 : Option (Grid 12) := box12112_1_gram165_run32Rows.map Grid.ofRows
private theorem box12112_1_gram165_run32_eq : (box12112_1_gram165_run0.bind (run row12112Orientation.signs 19 0x7683907186908063713270329071869072638063713290717683726386907683806371327032)) = box12112_1_gram165_run32 := by decide +kernel

private theorem box12112_1_gram165_run : box12112_1_gram163_right.bind (run row12112Orientation.signs 51 0x7683907186908063713270329071869072638063713290717683726386907683806371327032907186907263806371327032869076837263806386907683806386909071703272857521728391839362b1629062865286326532813261325132603272302130) = box12112_1_gram165_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x7683907186908063713270329071869072638063713290717683726386907683806371327032907186907263806371327032869076837263806386907683806386909071703272857521728391839362b1629062865286326532813261325132603272302130 box12112_1_gram165_run0_eq (box12112_1_gram165_run32_eq)

private def box12112_1_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram165_run32 0 0 3 6 (-2282539519435) false).map Grid.toRows)
private def box12112_1_gram165_left : Option (Grid 12) := box12112_1_gram165_leftRows.map Grid.ofRows
private theorem box12112_1_gram165_left_eq : splitChild? row12112Orientation.signs box12112_1_gram165_run32 0 0 3 6 (-2282539519435) false = box12112_1_gram165_left := by decide +kernel

private def box12112_1_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram165_run32 0 0 3 6 (-2282539519435) true).map Grid.toRows)
private def box12112_1_gram165_right : Option (Grid 12) := box12112_1_gram165_rightRows.map Grid.ofRows
private theorem box12112_1_gram165_right_eq : splitChild? row12112Orientation.signs box12112_1_gram165_run32 0 0 3 6 (-2282539519435) true = box12112_1_gram165_right := by decide +kernel

private def box12112_1_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram165_left.bind (run row12112Orientation.signs 27 0xb762763272b1b27172b6b1a57683b563b26365827132513286905386b376a19476839183726380636582936290628632653260328690))).map Grid.toRows)
private def box12112_1_gram166_run0 : Option (Grid 12) := box12112_1_gram166_run0Rows.map Grid.ofRows
private theorem box12112_1_gram166_run0_eq : (box12112_1_gram165_left.bind (run row12112Orientation.signs 27 0xb762763272b1b27172b6b1a57683b563b26365827132513286905386b376a19476839183726380636582936290628632653260328690)) = box12112_1_gram166_run0 := by decide +kernel

private theorem box12112_1_gram166_run : box12112_1_gram165_left.bind (run row12112Orientation.signs 27 0xb762763272b1b27172b6b1a57683b563b26365827132513286905386b376a19476839183726380636582936290628632653260328690) = box12112_1_gram166_run0 :=
  box12112_1_gram166_run0_eq

def box12112_1_gram166 : Tree 12 := .close 27 0xb762763272b1b27172b6b1a57683b563b26365827132513286905386b376a19476839183726380636582936290628632653260328690
private theorem box12112_1_gram166_checked : box12112_1_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram165_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram166_run (by decide +kernel)

private def box12112_1_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram165_right.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b2637263b37265327132513253867683b26372638690b376a1947683906265326032))).map Grid.toRows)
private def box12112_1_gram167_run0 : Option (Grid 12) := box12112_1_gram167_run0Rows.map Grid.ofRows
private theorem box12112_1_gram167_run0_eq : (box12112_1_gram165_right.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b2637263b37265327132513253867683b26372638690b376a1947683906265326032)) = box12112_1_gram167_run0 := by decide +kernel

private theorem box12112_1_gram167_run : box12112_1_gram165_right.bind (run row12112Orientation.signs 20 0x21b7b1a5b563b2637263b37265327132513253867683b26372638690b376a1947683906265326032) = box12112_1_gram167_run0 :=
  box12112_1_gram167_run0_eq

def box12112_1_gram167 : Tree 12 := .close 20 0x21b7b1a5b563b2637263b37265327132513253867683b26372638690b376a1947683906265326032
private theorem box12112_1_gram167_checked : box12112_1_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram165_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram167_run (by decide +kernel)

def box12112_1_gram165 : Tree 12 := .split 51 0x7683907186908063713270329071869072638063713290717683726386907683806371327032907186907263806371327032869076837263806386907683806386909071703272857521728391839362b1629062865286326532813261325132603272302130 3 6 (-2282539519435) box12112_1_gram166 box12112_1_gram167
private theorem box12112_1_gram165_checked : box12112_1_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram163_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram165_run box12112_1_gram165_left_eq box12112_1_gram165_right_eq box12112_1_gram166_checked box12112_1_gram167_checked

def box12112_1_gram163 : Tree 12 := .split 0 0x0 2 3 (61505058482015) box12112_1_gram164 box12112_1_gram165
private theorem box12112_1_gram163_checked : box12112_1_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram159_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram163_run box12112_1_gram163_left_eq box12112_1_gram163_right_eq box12112_1_gram164_checked box12112_1_gram165_checked

def box12112_1_gram159 : Tree 12 := .split 1 0x9362 2 8 (-132902723294452) box12112_1_gram160 box12112_1_gram163
private theorem box12112_1_gram159_checked : box12112_1_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram149_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram159_run box12112_1_gram159_left_eq box12112_1_gram159_right_eq box12112_1_gram160_checked box12112_1_gram163_checked

def box12112_1_gram149 : Tree 12 := .split 9 0x513292715120728350636532603272302130 3 6 (-14426060611487) box12112_1_gram150 box12112_1_gram159
private theorem box12112_1_gram149_checked : box12112_1_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram131_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram149_run box12112_1_gram149_left_eq box12112_1_gram149_right_eq box12112_1_gram150_checked box12112_1_gram159_checked

def box12112_1_gram131 : Tree 12 := .split 0 0x0 2 3 (45718393557831) box12112_1_gram132 box12112_1_gram149
theorem box12112_1_gram131_checked : box12112_1_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram99_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram131_run box12112_1_gram131_left_eq box12112_1_gram131_right_eq box12112_1_gram132_checked box12112_1_gram149_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

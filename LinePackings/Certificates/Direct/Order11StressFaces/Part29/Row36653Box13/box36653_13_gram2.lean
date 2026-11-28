module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

/-! # Gram checks for row 36653 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_13_gram2_run : box36653_13_gram1_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram1_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram1_left

private def box36653_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram1_left 0 0 5 8 (-101213395657589) false).map Grid.toRows)
private def box36653_13_gram2_left : Option (Grid 11) := box36653_13_gram2_leftRows.map Grid.ofRows
private theorem box36653_13_gram2_left_eq : splitChild? row36653Orientation.signs box36653_13_gram1_left 0 0 5 8 (-101213395657589) false = box36653_13_gram2_left := by decide +kernel

private def box36653_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram1_left 0 0 5 8 (-101213395657589) true).map Grid.toRows)
private def box36653_13_gram2_right : Option (Grid 11) := box36653_13_gram2_rightRows.map Grid.ofRows
private theorem box36653_13_gram2_right_eq : splitChild? row36653Orientation.signs box36653_13_gram1_left 0 0 5 8 (-101213395657589) true = box36653_13_gram2_right := by decide +kernel

private theorem box36653_13_gram3_run : box36653_13_gram2_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram2_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram2_left

private def box36653_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram2_left 0 0 0 5 (51702171059239) false).map Grid.toRows)
private def box36653_13_gram3_left : Option (Grid 11) := box36653_13_gram3_leftRows.map Grid.ofRows
private theorem box36653_13_gram3_left_eq : splitChild? row36653Orientation.signs box36653_13_gram2_left 0 0 0 5 (51702171059239) false = box36653_13_gram3_left := by decide +kernel

private def box36653_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram2_left 0 0 0 5 (51702171059239) true).map Grid.toRows)
private def box36653_13_gram3_right : Option (Grid 11) := box36653_13_gram3_rightRows.map Grid.ofRows
private theorem box36653_13_gram3_right_eq : splitChild? row36653Orientation.signs box36653_13_gram2_left 0 0 0 5 (51702171059239) true = box36653_13_gram3_right := by decide +kernel

private def box36653_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram3_left.bind (run row36653Orientation.signs 3 0xa05150212150))).map Grid.toRows)
private def box36653_13_gram4_run0 : Option (Grid 11) := box36653_13_gram4_run0Rows.map Grid.ofRows
private theorem box36653_13_gram4_run0_eq : (box36653_13_gram3_left.bind (run row36653Orientation.signs 3 0xa05150212150)) = box36653_13_gram4_run0 := by decide +kernel

private theorem box36653_13_gram4_run : box36653_13_gram3_left.bind (run row36653Orientation.signs 3 0xa05150212150) = box36653_13_gram4_run0 :=
  box36653_13_gram4_run0_eq

private def box36653_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram4_run0 0 0 0 8 (51702171059239) false).map Grid.toRows)
private def box36653_13_gram4_left : Option (Grid 11) := box36653_13_gram4_leftRows.map Grid.ofRows
private theorem box36653_13_gram4_left_eq : splitChild? row36653Orientation.signs box36653_13_gram4_run0 0 0 0 8 (51702171059239) false = box36653_13_gram4_left := by decide +kernel

private def box36653_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram4_run0 0 0 0 8 (51702171059239) true).map Grid.toRows)
private def box36653_13_gram4_right : Option (Grid 11) := box36653_13_gram4_rightRows.map Grid.ofRows
private theorem box36653_13_gram4_right_eq : splitChild? row36653Orientation.signs box36653_13_gram4_run0 0 0 0 8 (51702171059239) true = box36653_13_gram4_right := by decide +kernel

private def box36653_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram4_left.bind (run row36653Orientation.signs 8 0x80a5a083a052a2858510821080a5a08380a5a0835021815021508510))).map Grid.toRows)
private def box36653_13_gram5_run0 : Option (Grid 11) := box36653_13_gram5_run0Rows.map Grid.ofRows
private theorem box36653_13_gram5_run0_eq : (box36653_13_gram4_left.bind (run row36653Orientation.signs 8 0x80a5a083a052a2858510821080a5a08380a5a0835021815021508510)) = box36653_13_gram5_run0 := by decide +kernel

private def box36653_13_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram5_run0.bind (run row36653Orientation.signs 6 0x80a5a083a052a28585108210))).map Grid.toRows)
private def box36653_13_gram5_run8 : Option (Grid 11) := box36653_13_gram5_run8Rows.map Grid.ofRows
private theorem box36653_13_gram5_run8_eq : (box36653_13_gram5_run0.bind (run row36653Orientation.signs 6 0x80a5a083a052a28585108210)) = box36653_13_gram5_run8 := by decide +kernel

private theorem box36653_13_gram5_run : box36653_13_gram4_left.bind (run row36653Orientation.signs 14 0x80a5a083a052a2858510821080a5a08380a5a0835021815021508510) = box36653_13_gram5_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x80a5a083a052a2858510821080a5a08380a5a0835021815021508510 box36653_13_gram5_run0_eq (box36653_13_gram5_run8_eq)

def box36653_13_gram5 : Tree 11 := .close 14 0x80a5a083a052a2858510821080a5a08380a5a0835021815021508510
private theorem box36653_13_gram5_checked : box36653_13_gram5.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram5_run (by decide +kernel)

private def box36653_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram4_right.bind (run row36653Orientation.signs 3 0x82108150a083))).map Grid.toRows)
private def box36653_13_gram6_run0 : Option (Grid 11) := box36653_13_gram6_run0Rows.map Grid.ofRows
private theorem box36653_13_gram6_run0_eq : (box36653_13_gram4_right.bind (run row36653Orientation.signs 3 0x82108150a083)) = box36653_13_gram6_run0 := by decide +kernel

private theorem box36653_13_gram6_run : box36653_13_gram4_right.bind (run row36653Orientation.signs 3 0x82108150a083) = box36653_13_gram6_run0 :=
  box36653_13_gram6_run0_eq

private def box36653_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram6_run0 0 0 5 8 (-150724620255938) false).map Grid.toRows)
private def box36653_13_gram6_left : Option (Grid 11) := box36653_13_gram6_leftRows.map Grid.ofRows
private theorem box36653_13_gram6_left_eq : splitChild? row36653Orientation.signs box36653_13_gram6_run0 0 0 5 8 (-150724620255938) false = box36653_13_gram6_left := by decide +kernel

private def box36653_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram6_run0 0 0 5 8 (-150724620255938) true).map Grid.toRows)
private def box36653_13_gram6_right : Option (Grid 11) := box36653_13_gram6_rightRows.map Grid.ofRows
private theorem box36653_13_gram6_right_eq : splitChild? row36653Orientation.signs box36653_13_gram6_run0 0 0 5 8 (-150724620255938) true = box36653_13_gram6_right := by decide +kernel

private def box36653_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram6_left.bind (run row36653Orientation.signs 4 0x80a5a085a052a285))).map Grid.toRows)
private def box36653_13_gram7_run0 : Option (Grid 11) := box36653_13_gram7_run0Rows.map Grid.ofRows
private theorem box36653_13_gram7_run0_eq : (box36653_13_gram6_left.bind (run row36653Orientation.signs 4 0x80a5a085a052a285)) = box36653_13_gram7_run0 := by decide +kernel

private theorem box36653_13_gram7_run : box36653_13_gram6_left.bind (run row36653Orientation.signs 4 0x80a5a085a052a285) = box36653_13_gram7_run0 :=
  box36653_13_gram7_run0_eq

def box36653_13_gram7 : Tree 11 := .close 4 0x80a5a085a052a285
private theorem box36653_13_gram7_checked : box36653_13_gram7.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram7_run (by decide +kernel)

private def box36653_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a085a052a285))).map Grid.toRows)
private def box36653_13_gram8_run0 : Option (Grid 11) := box36653_13_gram8_run0Rows.map Grid.ofRows
private theorem box36653_13_gram8_run0_eq : (box36653_13_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a085a052a285)) = box36653_13_gram8_run0 := by decide +kernel

private theorem box36653_13_gram8_run : box36653_13_gram6_right.bind (run row36653Orientation.signs 4 0x80a5a085a052a285) = box36653_13_gram8_run0 :=
  box36653_13_gram8_run0_eq

def box36653_13_gram8 : Tree 11 := .close 4 0x80a5a085a052a285
private theorem box36653_13_gram8_checked : box36653_13_gram8.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram8_run (by decide +kernel)

def box36653_13_gram6 : Tree 11 := .split 3 0x82108150a083 5 8 (-150724620255938) box36653_13_gram7 box36653_13_gram8
private theorem box36653_13_gram6_checked : box36653_13_gram6.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram6_run box36653_13_gram6_left_eq box36653_13_gram6_right_eq box36653_13_gram7_checked box36653_13_gram8_checked

def box36653_13_gram4 : Tree 11 := .split 3 0xa05150212150 0 8 (51702171059239) box36653_13_gram5 box36653_13_gram6
private theorem box36653_13_gram4_checked : box36653_13_gram4.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram4_run box36653_13_gram4_left_eq box36653_13_gram4_right_eq box36653_13_gram5_checked box36653_13_gram6_checked

private def box36653_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram3_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_13_gram9_run0 : Option (Grid 11) := box36653_13_gram9_run0Rows.map Grid.ofRows
private theorem box36653_13_gram9_run0_eq : (box36653_13_gram3_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_13_gram9_run0 := by decide +kernel

private theorem box36653_13_gram9_run : box36653_13_gram3_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_13_gram9_run0 :=
  box36653_13_gram9_run0_eq

private def box36653_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram9_run0 0 0 0 8 (51702171059239) false).map Grid.toRows)
private def box36653_13_gram9_left : Option (Grid 11) := box36653_13_gram9_leftRows.map Grid.ofRows
private theorem box36653_13_gram9_left_eq : splitChild? row36653Orientation.signs box36653_13_gram9_run0 0 0 0 8 (51702171059239) false = box36653_13_gram9_left := by decide +kernel

private def box36653_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram9_run0 0 0 0 8 (51702171059239) true).map Grid.toRows)
private def box36653_13_gram9_right : Option (Grid 11) := box36653_13_gram9_rightRows.map Grid.ofRows
private theorem box36653_13_gram9_right_eq : splitChild? row36653Orientation.signs box36653_13_gram9_run0 0 0 0 8 (51702171059239) true = box36653_13_gram9_right := by decide +kernel

private def box36653_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram9_left.bind (run row36653Orientation.signs 4 0x8210a08331808150))).map Grid.toRows)
private def box36653_13_gram10_run0 : Option (Grid 11) := box36653_13_gram10_run0Rows.map Grid.ofRows
private theorem box36653_13_gram10_run0_eq : (box36653_13_gram9_left.bind (run row36653Orientation.signs 4 0x8210a08331808150)) = box36653_13_gram10_run0 := by decide +kernel

private theorem box36653_13_gram10_run : box36653_13_gram9_left.bind (run row36653Orientation.signs 4 0x8210a08331808150) = box36653_13_gram10_run0 :=
  box36653_13_gram10_run0_eq

private def box36653_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram10_run0 0 0 5 8 (-150724620255938) false).map Grid.toRows)
private def box36653_13_gram10_left : Option (Grid 11) := box36653_13_gram10_leftRows.map Grid.ofRows
private theorem box36653_13_gram10_left_eq : splitChild? row36653Orientation.signs box36653_13_gram10_run0 0 0 5 8 (-150724620255938) false = box36653_13_gram10_left := by decide +kernel

private def box36653_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram10_run0 0 0 5 8 (-150724620255938) true).map Grid.toRows)
private def box36653_13_gram10_right : Option (Grid 11) := box36653_13_gram10_rightRows.map Grid.ofRows
private theorem box36653_13_gram10_right_eq : splitChild? row36653Orientation.signs box36653_13_gram10_run0 0 0 5 8 (-150724620255938) true = box36653_13_gram10_right := by decide +kernel

private def box36653_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram10_left.bind (run row36653Orientation.signs 7 0xa052a685a285821065a854a88150))).map Grid.toRows)
private def box36653_13_gram11_run0 : Option (Grid 11) := box36653_13_gram11_run0Rows.map Grid.ofRows
private theorem box36653_13_gram11_run0_eq : (box36653_13_gram10_left.bind (run row36653Orientation.signs 7 0xa052a685a285821065a854a88150)) = box36653_13_gram11_run0 := by decide +kernel

private theorem box36653_13_gram11_run : box36653_13_gram10_left.bind (run row36653Orientation.signs 7 0xa052a685a285821065a854a88150) = box36653_13_gram11_run0 :=
  box36653_13_gram11_run0_eq

private def box36653_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram11_run0 0 0 0 5 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram11_left : Option (Grid 11) := box36653_13_gram11_leftRows.map Grid.ofRows
private theorem box36653_13_gram11_left_eq : splitChild? row36653Orientation.signs box36653_13_gram11_run0 0 0 0 5 (76457783358413) false = box36653_13_gram11_left := by decide +kernel

private def box36653_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram11_run0 0 0 0 5 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram11_right : Option (Grid 11) := box36653_13_gram11_rightRows.map Grid.ofRows
private theorem box36653_13_gram11_right_eq : splitChild? row36653Orientation.signs box36653_13_gram11_run0 0 0 0 5 (76457783358413) true = box36653_13_gram11_right := by decide +kernel

private def box36653_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram11_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_13_gram12_run0 : Option (Grid 11) := box36653_13_gram12_run0Rows.map Grid.ofRows
private theorem box36653_13_gram12_run0_eq : (box36653_13_gram11_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_13_gram12_run0 := by decide +kernel

private theorem box36653_13_gram12_run : box36653_13_gram11_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_13_gram12_run0 :=
  box36653_13_gram12_run0_eq

def box36653_13_gram12 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_13_gram12_checked : box36653_13_gram12.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram12_run (by decide +kernel)

private def box36653_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram11_right.bind (run row36653Orientation.signs 8 0xa065a063a6536053a3626532a68053606350325053a8a685a365653253a8a380536053203210a0546052408181502150))).map Grid.toRows)
private def box36653_13_gram13_run0 : Option (Grid 11) := box36653_13_gram13_run0Rows.map Grid.ofRows
private theorem box36653_13_gram13_run0_eq : (box36653_13_gram11_right.bind (run row36653Orientation.signs 8 0xa065a063a6536053a3626532a68053606350325053a8a685a365653253a8a380536053203210a0546052408181502150)) = box36653_13_gram13_run0 := by decide +kernel

private def box36653_13_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram13_run0.bind (run row36653Orientation.signs 8 0xa065a063a6536053a3626532a68053606350325053a8a685a365653253a8a380))).map Grid.toRows)
private def box36653_13_gram13_run8 : Option (Grid 11) := box36653_13_gram13_run8Rows.map Grid.ofRows
private theorem box36653_13_gram13_run8_eq : (box36653_13_gram13_run0.bind (run row36653Orientation.signs 8 0xa065a063a6536053a3626532a68053606350325053a8a685a365653253a8a380)) = box36653_13_gram13_run8 := by decide +kernel

private def box36653_13_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram13_run8.bind (run row36653Orientation.signs 8 0xa065a063a6536053a3626532a6805360))).map Grid.toRows)
private def box36653_13_gram13_run16 : Option (Grid 11) := box36653_13_gram13_run16Rows.map Grid.ofRows
private theorem box36653_13_gram13_run16_eq : (box36653_13_gram13_run8.bind (run row36653Orientation.signs 8 0xa065a063a6536053a3626532a6805360)) = box36653_13_gram13_run16 := by decide +kernel

private theorem box36653_13_gram13_run : box36653_13_gram11_right.bind (run row36653Orientation.signs 24 0xa065a063a6536053a3626532a68053606350325053a8a685a365653253a8a380536053203210a0546052408181502150) = box36653_13_gram13_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0xa065a063a6536053a3626532a68053606350325053a8a685a365653253a8a380536053203210a0546052408181502150 box36653_13_gram13_run0_eq (run_from_eq row36653Orientation.signs 8 8 0xa065a063a6536053a3626532a68053606350325053a8a685a365653253a8a380 box36653_13_gram13_run8_eq (box36653_13_gram13_run16_eq))

def box36653_13_gram13 : Tree 11 := .close 24 0xa065a063a6536053a3626532a68053606350325053a8a685a365653253a8a380536053203210a0546052408181502150
private theorem box36653_13_gram13_checked : box36653_13_gram13.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram13_run (by decide +kernel)

def box36653_13_gram11 : Tree 11 := .split 7 0xa052a685a285821065a854a88150 0 5 (76457783358413) box36653_13_gram12 box36653_13_gram13
private theorem box36653_13_gram11_checked : box36653_13_gram11.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram11_run box36653_13_gram11_left_eq box36653_13_gram11_right_eq box36653_13_gram12_checked box36653_13_gram13_checked

private def box36653_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285))).map Grid.toRows)
private def box36653_13_gram14_run0 : Option (Grid 11) := box36653_13_gram14_run0Rows.map Grid.ofRows
private theorem box36653_13_gram14_run0_eq : (box36653_13_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285)) = box36653_13_gram14_run0 := by decide +kernel

private theorem box36653_13_gram14_run : box36653_13_gram10_right.bind (run row36653Orientation.signs 2 0xa052a285) = box36653_13_gram14_run0 :=
  box36653_13_gram14_run0_eq

private def box36653_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram14_run0 0 0 0 5 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram14_left : Option (Grid 11) := box36653_13_gram14_leftRows.map Grid.ofRows
private theorem box36653_13_gram14_left_eq : splitChild? row36653Orientation.signs box36653_13_gram14_run0 0 0 0 5 (76457783358413) false = box36653_13_gram14_left := by decide +kernel

private def box36653_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram14_run0 0 0 0 5 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram14_right : Option (Grid 11) := box36653_13_gram14_rightRows.map Grid.ofRows
private theorem box36653_13_gram14_right_eq : splitChild? row36653Orientation.signs box36653_13_gram14_run0 0 0 0 5 (76457783358413) true = box36653_13_gram14_right := by decide +kernel

private def box36653_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram14_left.bind (run row36653Orientation.signs 8 0x53a663a5a68585a0658065205320321053a880a5a0856085658285a03120a05282502150))).map Grid.toRows)
private def box36653_13_gram15_run0 : Option (Grid 11) := box36653_13_gram15_run0Rows.map Grid.ofRows
private theorem box36653_13_gram15_run0_eq : (box36653_13_gram14_left.bind (run row36653Orientation.signs 8 0x53a663a5a68585a0658065205320321053a880a5a0856085658285a03120a05282502150)) = box36653_13_gram15_run0 := by decide +kernel

private def box36653_13_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram15_run0.bind (run row36653Orientation.signs 8 0x53a663a5a68585a0658065205320321053a880a5))).map Grid.toRows)
private def box36653_13_gram15_run8 : Option (Grid 11) := box36653_13_gram15_run8Rows.map Grid.ofRows
private theorem box36653_13_gram15_run8_eq : (box36653_13_gram15_run0.bind (run row36653Orientation.signs 8 0x53a663a5a68585a0658065205320321053a880a5)) = box36653_13_gram15_run8 := by decide +kernel

private def box36653_13_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram15_run8.bind (run row36653Orientation.signs 2 0x53a663a5))).map Grid.toRows)
private def box36653_13_gram15_run16 : Option (Grid 11) := box36653_13_gram15_run16Rows.map Grid.ofRows
private theorem box36653_13_gram15_run16_eq : (box36653_13_gram15_run8.bind (run row36653Orientation.signs 2 0x53a663a5)) = box36653_13_gram15_run16 := by decide +kernel

private theorem box36653_13_gram15_run : box36653_13_gram14_left.bind (run row36653Orientation.signs 18 0x53a663a5a68585a0658065205320321053a880a5a0856085658285a03120a05282502150) = box36653_13_gram15_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x53a663a5a68585a0658065205320321053a880a5a0856085658285a03120a05282502150 box36653_13_gram15_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x53a663a5a68585a0658065205320321053a880a5 box36653_13_gram15_run8_eq (box36653_13_gram15_run16_eq))

def box36653_13_gram15 : Tree 11 := .close 18 0x53a663a5a68585a0658065205320321053a880a5a0856085658285a03120a05282502150
private theorem box36653_13_gram15_checked : box36653_13_gram15.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram15_run (by decide +kernel)

private theorem box36653_13_gram16_run : box36653_13_gram14_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram14_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram14_right

private def box36653_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram14_right 0 0 0 8 (26946558760064) false).map Grid.toRows)
private def box36653_13_gram16_left : Option (Grid 11) := box36653_13_gram16_leftRows.map Grid.ofRows
private theorem box36653_13_gram16_left_eq : splitChild? row36653Orientation.signs box36653_13_gram14_right 0 0 0 8 (26946558760064) false = box36653_13_gram16_left := by decide +kernel

private def box36653_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram14_right 0 0 0 8 (26946558760064) true).map Grid.toRows)
private def box36653_13_gram16_right : Option (Grid 11) := box36653_13_gram16_rightRows.map Grid.ofRows
private theorem box36653_13_gram16_right_eq : splitChild? row36653Orientation.signs box36653_13_gram14_right 0 0 0 8 (26946558760064) true = box36653_13_gram16_right := by decide +kernel

private def box36653_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram16_left.bind (run row36653Orientation.signs 8 0x5031315053a885a0a3805310a085a0833180))).map Grid.toRows)
private def box36653_13_gram17_run0 : Option (Grid 11) := box36653_13_gram17_run0Rows.map Grid.ofRows
private theorem box36653_13_gram17_run0_eq : (box36653_13_gram16_left.bind (run row36653Orientation.signs 8 0x5031315053a885a0a3805310a085a0833180)) = box36653_13_gram17_run0 := by decide +kernel

private def box36653_13_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram17_run0.bind (run row36653Orientation.signs 1 0x5031))).map Grid.toRows)
private def box36653_13_gram17_run8 : Option (Grid 11) := box36653_13_gram17_run8Rows.map Grid.ofRows
private theorem box36653_13_gram17_run8_eq : (box36653_13_gram17_run0.bind (run row36653Orientation.signs 1 0x5031)) = box36653_13_gram17_run8 := by decide +kernel

private theorem box36653_13_gram17_run : box36653_13_gram16_left.bind (run row36653Orientation.signs 9 0x5031315053a885a0a3805310a085a0833180) = box36653_13_gram17_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x5031315053a885a0a3805310a085a0833180 box36653_13_gram17_run0_eq (box36653_13_gram17_run8_eq)

def box36653_13_gram17 : Tree 11 := .close 9 0x5031315053a885a0a3805310a085a0833180
private theorem box36653_13_gram17_checked : box36653_13_gram17.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram17_run (by decide +kernel)

private def box36653_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram16_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_13_gram18_run0 : Option (Grid 11) := box36653_13_gram18_run0Rows.map Grid.ofRows
private theorem box36653_13_gram18_run0_eq : (box36653_13_gram16_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_13_gram18_run0 := by decide +kernel

private theorem box36653_13_gram18_run : box36653_13_gram16_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_13_gram18_run0 :=
  box36653_13_gram18_run0_eq

private def box36653_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram18_run0 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram18_left : Option (Grid 11) := box36653_13_gram18_leftRows.map Grid.ofRows
private theorem box36653_13_gram18_left_eq : splitChild? row36653Orientation.signs box36653_13_gram18_run0 0 0 5 8 (-125969007956764) false = box36653_13_gram18_left := by decide +kernel

private def box36653_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram18_run0 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram18_right : Option (Grid 11) := box36653_13_gram18_rightRows.map Grid.ofRows
private theorem box36653_13_gram18_right_eq : splitChild? row36653Orientation.signs box36653_13_gram18_run0 0 0 5 8 (-125969007956764) true = box36653_13_gram18_right := by decide +kernel

private def box36653_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram18_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_13_gram19_run0 : Option (Grid 11) := box36653_13_gram19_run0Rows.map Grid.ofRows
private theorem box36653_13_gram19_run0_eq : (box36653_13_gram18_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_13_gram19_run0 := by decide +kernel

private theorem box36653_13_gram19_run : box36653_13_gram18_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_13_gram19_run0 :=
  box36653_13_gram19_run0_eq

def box36653_13_gram19 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_13_gram19_checked : box36653_13_gram19.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram19_run (by decide +kernel)

private def box36653_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram18_right.bind (run row36653Orientation.signs 3 0x50a880a5a085))).map Grid.toRows)
private def box36653_13_gram20_run0 : Option (Grid 11) := box36653_13_gram20_run0Rows.map Grid.ofRows
private theorem box36653_13_gram20_run0_eq : (box36653_13_gram18_right.bind (run row36653Orientation.signs 3 0x50a880a5a085)) = box36653_13_gram20_run0 := by decide +kernel

private theorem box36653_13_gram20_run : box36653_13_gram18_right.bind (run row36653Orientation.signs 3 0x50a880a5a085) = box36653_13_gram20_run0 :=
  box36653_13_gram20_run0_eq

def box36653_13_gram20 : Tree 11 := .close 3 0x50a880a5a085
private theorem box36653_13_gram20_checked : box36653_13_gram20.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram20_run (by decide +kernel)

def box36653_13_gram18 : Tree 11 := .split 1 0xa083 5 8 (-125969007956764) box36653_13_gram19 box36653_13_gram20
private theorem box36653_13_gram18_checked : box36653_13_gram18.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram18_run box36653_13_gram18_left_eq box36653_13_gram18_right_eq box36653_13_gram19_checked box36653_13_gram20_checked

def box36653_13_gram16 : Tree 11 := .split 0 0x0 0 8 (26946558760064) box36653_13_gram17 box36653_13_gram18
private theorem box36653_13_gram16_checked : box36653_13_gram16.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram16_run box36653_13_gram16_left_eq box36653_13_gram16_right_eq box36653_13_gram17_checked box36653_13_gram18_checked

def box36653_13_gram14 : Tree 11 := .split 2 0xa052a285 0 5 (76457783358413) box36653_13_gram15 box36653_13_gram16
private theorem box36653_13_gram14_checked : box36653_13_gram14.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram14_run box36653_13_gram14_left_eq box36653_13_gram14_right_eq box36653_13_gram15_checked box36653_13_gram16_checked

def box36653_13_gram10 : Tree 11 := .split 4 0x8210a08331808150 5 8 (-150724620255938) box36653_13_gram11 box36653_13_gram14
private theorem box36653_13_gram10_checked : box36653_13_gram10.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram10_run box36653_13_gram10_left_eq box36653_13_gram10_right_eq box36653_13_gram11_checked box36653_13_gram14_checked

private def box36653_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram9_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_13_gram21_run0 : Option (Grid 11) := box36653_13_gram21_run0Rows.map Grid.ofRows
private theorem box36653_13_gram21_run0_eq : (box36653_13_gram9_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_13_gram21_run0 := by decide +kernel

private theorem box36653_13_gram21_run : box36653_13_gram9_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_13_gram21_run0 :=
  box36653_13_gram21_run0_eq

private def box36653_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram21_run0 0 0 5 8 (-150724620255938) false).map Grid.toRows)
private def box36653_13_gram21_left : Option (Grid 11) := box36653_13_gram21_leftRows.map Grid.ofRows
private theorem box36653_13_gram21_left_eq : splitChild? row36653Orientation.signs box36653_13_gram21_run0 0 0 5 8 (-150724620255938) false = box36653_13_gram21_left := by decide +kernel

private def box36653_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram21_run0 0 0 5 8 (-150724620255938) true).map Grid.toRows)
private def box36653_13_gram21_right : Option (Grid 11) := box36653_13_gram21_rightRows.map Grid.ofRows
private theorem box36653_13_gram21_right_eq : splitChild? row36653Orientation.signs box36653_13_gram21_run0 0 0 5 8 (-150724620255938) true = box36653_13_gram21_right := by decide +kernel

private def box36653_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram21_left.bind (run row36653Orientation.signs 5 0xa285821065a854a88150))).map Grid.toRows)
private def box36653_13_gram22_run0 : Option (Grid 11) := box36653_13_gram22_run0Rows.map Grid.ofRows
private theorem box36653_13_gram22_run0_eq : (box36653_13_gram21_left.bind (run row36653Orientation.signs 5 0xa285821065a854a88150)) = box36653_13_gram22_run0 := by decide +kernel

private theorem box36653_13_gram22_run : box36653_13_gram21_left.bind (run row36653Orientation.signs 5 0xa285821065a854a88150) = box36653_13_gram22_run0 :=
  box36653_13_gram22_run0_eq

private def box36653_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram22_run0 0 0 0 5 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram22_left : Option (Grid 11) := box36653_13_gram22_leftRows.map Grid.ofRows
private theorem box36653_13_gram22_left_eq : splitChild? row36653Orientation.signs box36653_13_gram22_run0 0 0 0 5 (76457783358413) false = box36653_13_gram22_left := by decide +kernel

private def box36653_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram22_run0 0 0 0 5 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram22_right : Option (Grid 11) := box36653_13_gram22_rightRows.map Grid.ofRows
private theorem box36653_13_gram22_right_eq : splitChild? row36653Orientation.signs box36653_13_gram22_run0 0 0 0 5 (76457783358413) true = box36653_13_gram22_right := by decide +kernel

private def box36653_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram22_left.bind (run row36653Orientation.signs 8 0xa85050a880a5a085a08385a080a5a054a052a254421040a5a05240512150))).map Grid.toRows)
private def box36653_13_gram23_run0 : Option (Grid 11) := box36653_13_gram23_run0Rows.map Grid.ofRows
private theorem box36653_13_gram23_run0_eq : (box36653_13_gram22_left.bind (run row36653Orientation.signs 8 0xa85050a880a5a085a08385a080a5a054a052a254421040a5a05240512150)) = box36653_13_gram23_run0 := by decide +kernel

private def box36653_13_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram23_run0.bind (run row36653Orientation.signs 7 0xa85050a880a5a085a08385a080a5))).map Grid.toRows)
private def box36653_13_gram23_run8 : Option (Grid 11) := box36653_13_gram23_run8Rows.map Grid.ofRows
private theorem box36653_13_gram23_run8_eq : (box36653_13_gram23_run0.bind (run row36653Orientation.signs 7 0xa85050a880a5a085a08385a080a5)) = box36653_13_gram23_run8 := by decide +kernel

private theorem box36653_13_gram23_run : box36653_13_gram22_left.bind (run row36653Orientation.signs 15 0xa85050a880a5a085a08385a080a5a054a052a254421040a5a05240512150) = box36653_13_gram23_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa85050a880a5a085a08385a080a5a054a052a254421040a5a05240512150 box36653_13_gram23_run0_eq (box36653_13_gram23_run8_eq)

def box36653_13_gram23 : Tree 11 := .close 15 0xa85050a880a5a085a08385a080a5a054a052a254421040a5a05240512150
private theorem box36653_13_gram23_checked : box36653_13_gram23.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram23_run (by decide +kernel)

private def box36653_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram22_right.bind (run row36653Orientation.signs 6 0xa054a052a285821060522150))).map Grid.toRows)
private def box36653_13_gram24_run0 : Option (Grid 11) := box36653_13_gram24_run0Rows.map Grid.ofRows
private theorem box36653_13_gram24_run0_eq : (box36653_13_gram22_right.bind (run row36653Orientation.signs 6 0xa054a052a285821060522150)) = box36653_13_gram24_run0 := by decide +kernel

private theorem box36653_13_gram24_run : box36653_13_gram22_right.bind (run row36653Orientation.signs 6 0xa054a052a285821060522150) = box36653_13_gram24_run0 :=
  box36653_13_gram24_run0_eq

private def box36653_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram24_run0 0 0 0 8 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram24_left : Option (Grid 11) := box36653_13_gram24_leftRows.map Grid.ofRows
private theorem box36653_13_gram24_left_eq : splitChild? row36653Orientation.signs box36653_13_gram24_run0 0 0 0 8 (76457783358413) false = box36653_13_gram24_left := by decide +kernel

private def box36653_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram24_run0 0 0 0 8 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram24_right : Option (Grid 11) := box36653_13_gram24_rightRows.map Grid.ofRows
private theorem box36653_13_gram24_right_eq : splitChild? row36653Orientation.signs box36653_13_gram24_run0 0 0 0 8 (76457783358413) true = box36653_13_gram24_right := by decide +kernel

private def box36653_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram24_left.bind (run row36653Orientation.signs 8 0x80a5a083a362a680a285a6828210321031808150))).map Grid.toRows)
private def box36653_13_gram25_run0 : Option (Grid 11) := box36653_13_gram25_run0Rows.map Grid.ofRows
private theorem box36653_13_gram25_run0_eq : (box36653_13_gram24_left.bind (run row36653Orientation.signs 8 0x80a5a083a362a680a285a6828210321031808150)) = box36653_13_gram25_run0 := by decide +kernel

private def box36653_13_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram25_run0.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_13_gram25_run8 : Option (Grid 11) := box36653_13_gram25_run8Rows.map Grid.ofRows
private theorem box36653_13_gram25_run8_eq : (box36653_13_gram25_run0.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_13_gram25_run8 := by decide +kernel

private theorem box36653_13_gram25_run : box36653_13_gram24_left.bind (run row36653Orientation.signs 10 0x80a5a083a362a680a285a6828210321031808150) = box36653_13_gram25_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a083a362a680a285a6828210321031808150 box36653_13_gram25_run0_eq (box36653_13_gram25_run8_eq)

def box36653_13_gram25 : Tree 11 := .close 10 0x80a5a083a362a680a285a6828210321031808150
private theorem box36653_13_gram25_checked : box36653_13_gram25.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram25_run (by decide +kernel)

private def box36653_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram24_right.bind (run row36653Orientation.signs 2 0x8210a083))).map Grid.toRows)
private def box36653_13_gram26_run0 : Option (Grid 11) := box36653_13_gram26_run0Rows.map Grid.ofRows
private theorem box36653_13_gram26_run0_eq : (box36653_13_gram24_right.bind (run row36653Orientation.signs 2 0x8210a083)) = box36653_13_gram26_run0 := by decide +kernel

private theorem box36653_13_gram26_run : box36653_13_gram24_right.bind (run row36653Orientation.signs 2 0x8210a083) = box36653_13_gram26_run0 :=
  box36653_13_gram26_run0_eq

private def box36653_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram26_run0 0 0 5 8 (-175480232555113) false).map Grid.toRows)
private def box36653_13_gram26_left : Option (Grid 11) := box36653_13_gram26_leftRows.map Grid.ofRows
private theorem box36653_13_gram26_left_eq : splitChild? row36653Orientation.signs box36653_13_gram26_run0 0 0 5 8 (-175480232555113) false = box36653_13_gram26_left := by decide +kernel

private def box36653_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram26_run0 0 0 5 8 (-175480232555113) true).map Grid.toRows)
private def box36653_13_gram26_right : Option (Grid 11) := box36653_13_gram26_rightRows.map Grid.ofRows
private theorem box36653_13_gram26_right_eq : splitChild? row36653Orientation.signs box36653_13_gram26_run0 0 0 5 8 (-175480232555113) true = box36653_13_gram26_right := by decide +kernel

private def box36653_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram26_left.bind (run row36653Orientation.signs 8 0xa0636052a05165a0a680a360a150a12050a8a154a054a0836052a321a12065a854a8a685a285a15431808150))).map Grid.toRows)
private def box36653_13_gram27_run0 : Option (Grid 11) := box36653_13_gram27_run0Rows.map Grid.ofRows
private theorem box36653_13_gram27_run0_eq : (box36653_13_gram26_left.bind (run row36653Orientation.signs 8 0xa0636052a05165a0a680a360a150a12050a8a154a054a0836052a321a12065a854a8a685a285a15431808150)) = box36653_13_gram27_run0 := by decide +kernel

private def box36653_13_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram27_run0.bind (run row36653Orientation.signs 8 0xa0636052a05165a0a680a360a150a12050a8a154a054a0836052a321))).map Grid.toRows)
private def box36653_13_gram27_run8 : Option (Grid 11) := box36653_13_gram27_run8Rows.map Grid.ofRows
private theorem box36653_13_gram27_run8_eq : (box36653_13_gram27_run0.bind (run row36653Orientation.signs 8 0xa0636052a05165a0a680a360a150a12050a8a154a054a0836052a321)) = box36653_13_gram27_run8 := by decide +kernel

private def box36653_13_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram27_run8.bind (run row36653Orientation.signs 6 0xa0636052a05165a0a680a360))).map Grid.toRows)
private def box36653_13_gram27_run16 : Option (Grid 11) := box36653_13_gram27_run16Rows.map Grid.ofRows
private theorem box36653_13_gram27_run16_eq : (box36653_13_gram27_run8.bind (run row36653Orientation.signs 6 0xa0636052a05165a0a680a360)) = box36653_13_gram27_run16 := by decide +kernel

private theorem box36653_13_gram27_run : box36653_13_gram26_left.bind (run row36653Orientation.signs 22 0xa0636052a05165a0a680a360a150a12050a8a154a054a0836052a321a12065a854a8a685a285a15431808150) = box36653_13_gram27_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0xa0636052a05165a0a680a360a150a12050a8a154a054a0836052a321a12065a854a8a685a285a15431808150 box36653_13_gram27_run0_eq (run_from_eq row36653Orientation.signs 8 6 0xa0636052a05165a0a680a360a150a12050a8a154a054a0836052a321 box36653_13_gram27_run8_eq (box36653_13_gram27_run16_eq))

def box36653_13_gram27 : Tree 11 := .close 22 0xa0636052a05165a0a680a360a150a12050a8a154a054a0836052a321a12065a854a8a685a285a15431808150
private theorem box36653_13_gram27_checked : box36653_13_gram27.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram27_run (by decide +kernel)

private def box36653_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram26_right.bind (run row36653Orientation.signs 8 0xa083a321a1803180a2508150215050a8a285a085))).map Grid.toRows)
private def box36653_13_gram28_run0 : Option (Grid 11) := box36653_13_gram28_run0Rows.map Grid.ofRows
private theorem box36653_13_gram28_run0_eq : (box36653_13_gram26_right.bind (run row36653Orientation.signs 8 0xa083a321a1803180a2508150215050a8a285a085)) = box36653_13_gram28_run0 := by decide +kernel

private def box36653_13_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram28_run0.bind (run row36653Orientation.signs 2 0xa083a321))).map Grid.toRows)
private def box36653_13_gram28_run8 : Option (Grid 11) := box36653_13_gram28_run8Rows.map Grid.ofRows
private theorem box36653_13_gram28_run8_eq : (box36653_13_gram28_run0.bind (run row36653Orientation.signs 2 0xa083a321)) = box36653_13_gram28_run8 := by decide +kernel

private theorem box36653_13_gram28_run : box36653_13_gram26_right.bind (run row36653Orientation.signs 10 0xa083a321a1803180a2508150215050a8a285a085) = box36653_13_gram28_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a321a1803180a2508150215050a8a285a085 box36653_13_gram28_run0_eq (box36653_13_gram28_run8_eq)

def box36653_13_gram28 : Tree 11 := .close 10 0xa083a321a1803180a2508150215050a8a285a085
private theorem box36653_13_gram28_checked : box36653_13_gram28.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram28_run (by decide +kernel)

def box36653_13_gram26 : Tree 11 := .split 2 0x8210a083 5 8 (-175480232555113) box36653_13_gram27 box36653_13_gram28
private theorem box36653_13_gram26_checked : box36653_13_gram26.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram26_run box36653_13_gram26_left_eq box36653_13_gram26_right_eq box36653_13_gram27_checked box36653_13_gram28_checked

def box36653_13_gram24 : Tree 11 := .split 6 0xa054a052a285821060522150 0 8 (76457783358413) box36653_13_gram25 box36653_13_gram26
private theorem box36653_13_gram24_checked : box36653_13_gram24.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram24_run box36653_13_gram24_left_eq box36653_13_gram24_right_eq box36653_13_gram25_checked box36653_13_gram26_checked

def box36653_13_gram22 : Tree 11 := .split 5 0xa285821065a854a88150 0 5 (76457783358413) box36653_13_gram23 box36653_13_gram24
private theorem box36653_13_gram22_checked : box36653_13_gram22.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram22_run box36653_13_gram22_left_eq box36653_13_gram22_right_eq box36653_13_gram23_checked box36653_13_gram24_checked

private theorem box36653_13_gram29_run : box36653_13_gram21_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram21_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram21_right

private def box36653_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram21_right 0 0 0 5 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram29_left : Option (Grid 11) := box36653_13_gram29_leftRows.map Grid.ofRows
private theorem box36653_13_gram29_left_eq : splitChild? row36653Orientation.signs box36653_13_gram21_right 0 0 0 5 (76457783358413) false = box36653_13_gram29_left := by decide +kernel

private def box36653_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram21_right 0 0 0 5 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram29_right : Option (Grid 11) := box36653_13_gram29_rightRows.map Grid.ofRows
private theorem box36653_13_gram29_right_eq : splitChild? row36653Orientation.signs box36653_13_gram21_right 0 0 0 5 (76457783358413) true = box36653_13_gram29_right := by decide +kernel

private def box36653_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram29_left.bind (run row36653Orientation.signs 3 0xa052a2858210))).map Grid.toRows)
private def box36653_13_gram30_run0 : Option (Grid 11) := box36653_13_gram30_run0Rows.map Grid.ofRows
private theorem box36653_13_gram30_run0_eq : (box36653_13_gram29_left.bind (run row36653Orientation.signs 3 0xa052a2858210)) = box36653_13_gram30_run0 := by decide +kernel

private theorem box36653_13_gram30_run : box36653_13_gram29_left.bind (run row36653Orientation.signs 3 0xa052a2858210) = box36653_13_gram30_run0 :=
  box36653_13_gram30_run0_eq

private def box36653_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram30_run0 0 0 0 8 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram30_left : Option (Grid 11) := box36653_13_gram30_leftRows.map Grid.ofRows
private theorem box36653_13_gram30_left_eq : splitChild? row36653Orientation.signs box36653_13_gram30_run0 0 0 0 8 (76457783358413) false = box36653_13_gram30_left := by decide +kernel

private def box36653_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram30_run0 0 0 0 8 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram30_right : Option (Grid 11) := box36653_13_gram30_rightRows.map Grid.ofRows
private theorem box36653_13_gram30_right_eq : splitChild? row36653Orientation.signs box36653_13_gram30_run0 0 0 0 8 (76457783358413) true = box36653_13_gram30_right := by decide +kernel

private def box36653_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram30_left.bind (run row36653Orientation.signs 3 0xa08585a0a083))).map Grid.toRows)
private def box36653_13_gram31_run0 : Option (Grid 11) := box36653_13_gram31_run0Rows.map Grid.ofRows
private theorem box36653_13_gram31_run0_eq : (box36653_13_gram30_left.bind (run row36653Orientation.signs 3 0xa08585a0a083)) = box36653_13_gram31_run0 := by decide +kernel

private theorem box36653_13_gram31_run : box36653_13_gram30_left.bind (run row36653Orientation.signs 3 0xa08585a0a083) = box36653_13_gram31_run0 :=
  box36653_13_gram31_run0_eq

def box36653_13_gram31 : Tree 11 := .close 3 0xa08585a0a083
private theorem box36653_13_gram31_checked : box36653_13_gram31.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram31_run (by decide +kernel)

private def box36653_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram30_right.bind (run row36653Orientation.signs 5 0xa052a2858210a0838150))).map Grid.toRows)
private def box36653_13_gram32_run0 : Option (Grid 11) := box36653_13_gram32_run0Rows.map Grid.ofRows
private theorem box36653_13_gram32_run0_eq : (box36653_13_gram30_right.bind (run row36653Orientation.signs 5 0xa052a2858210a0838150)) = box36653_13_gram32_run0 := by decide +kernel

private theorem box36653_13_gram32_run : box36653_13_gram30_right.bind (run row36653Orientation.signs 5 0xa052a2858210a0838150) = box36653_13_gram32_run0 :=
  box36653_13_gram32_run0_eq

private def box36653_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram32_run0 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram32_left : Option (Grid 11) := box36653_13_gram32_leftRows.map Grid.ofRows
private theorem box36653_13_gram32_left_eq : splitChild? row36653Orientation.signs box36653_13_gram32_run0 0 0 5 8 (-125969007956764) false = box36653_13_gram32_left := by decide +kernel

private def box36653_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram32_run0 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram32_right : Option (Grid 11) := box36653_13_gram32_rightRows.map Grid.ofRows
private theorem box36653_13_gram32_right_eq : splitChild? row36653Orientation.signs box36653_13_gram32_run0 0 0 5 8 (-125969007956764) true = box36653_13_gram32_right := by decide +kernel

private def box36653_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram32_left.bind (run row36653Orientation.signs 2 0xa08585a0))).map Grid.toRows)
private def box36653_13_gram33_run0 : Option (Grid 11) := box36653_13_gram33_run0Rows.map Grid.ofRows
private theorem box36653_13_gram33_run0_eq : (box36653_13_gram32_left.bind (run row36653Orientation.signs 2 0xa08585a0)) = box36653_13_gram33_run0 := by decide +kernel

private theorem box36653_13_gram33_run : box36653_13_gram32_left.bind (run row36653Orientation.signs 2 0xa08585a0) = box36653_13_gram33_run0 :=
  box36653_13_gram33_run0_eq

def box36653_13_gram33 : Tree 11 := .close 2 0xa08585a0
private theorem box36653_13_gram33_checked : box36653_13_gram33.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram33_run (by decide +kernel)

private def box36653_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram32_right.bind (run row36653Orientation.signs 2 0xa08585a0))).map Grid.toRows)
private def box36653_13_gram34_run0 : Option (Grid 11) := box36653_13_gram34_run0Rows.map Grid.ofRows
private theorem box36653_13_gram34_run0_eq : (box36653_13_gram32_right.bind (run row36653Orientation.signs 2 0xa08585a0)) = box36653_13_gram34_run0 := by decide +kernel

private theorem box36653_13_gram34_run : box36653_13_gram32_right.bind (run row36653Orientation.signs 2 0xa08585a0) = box36653_13_gram34_run0 :=
  box36653_13_gram34_run0_eq

def box36653_13_gram34 : Tree 11 := .close 2 0xa08585a0
private theorem box36653_13_gram34_checked : box36653_13_gram34.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram34_run (by decide +kernel)

def box36653_13_gram32 : Tree 11 := .split 5 0xa052a2858210a0838150 5 8 (-125969007956764) box36653_13_gram33 box36653_13_gram34
private theorem box36653_13_gram32_checked : box36653_13_gram32.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram32_run box36653_13_gram32_left_eq box36653_13_gram32_right_eq box36653_13_gram33_checked box36653_13_gram34_checked

def box36653_13_gram30 : Tree 11 := .split 3 0xa052a2858210 0 8 (76457783358413) box36653_13_gram31 box36653_13_gram32
private theorem box36653_13_gram30_checked : box36653_13_gram30.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram30_run box36653_13_gram30_left_eq box36653_13_gram30_right_eq box36653_13_gram31_checked box36653_13_gram32_checked

private theorem box36653_13_gram35_run : box36653_13_gram29_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram29_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram29_right

private def box36653_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram29_right 0 0 0 8 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram35_left : Option (Grid 11) := box36653_13_gram35_leftRows.map Grid.ofRows
private theorem box36653_13_gram35_left_eq : splitChild? row36653Orientation.signs box36653_13_gram29_right 0 0 0 8 (76457783358413) false = box36653_13_gram35_left := by decide +kernel

private def box36653_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram29_right 0 0 0 8 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram35_right : Option (Grid 11) := box36653_13_gram35_rightRows.map Grid.ofRows
private theorem box36653_13_gram35_right_eq : splitChild? row36653Orientation.signs box36653_13_gram29_right 0 0 0 8 (76457783358413) true = box36653_13_gram35_right := by decide +kernel

private def box36653_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram35_left.bind (run row36653Orientation.signs 4 0xa052a2858210a083))).map Grid.toRows)
private def box36653_13_gram36_run0 : Option (Grid 11) := box36653_13_gram36_run0Rows.map Grid.ofRows
private theorem box36653_13_gram36_run0_eq : (box36653_13_gram35_left.bind (run row36653Orientation.signs 4 0xa052a2858210a083)) = box36653_13_gram36_run0 := by decide +kernel

private theorem box36653_13_gram36_run : box36653_13_gram35_left.bind (run row36653Orientation.signs 4 0xa052a2858210a083) = box36653_13_gram36_run0 :=
  box36653_13_gram36_run0_eq

private def box36653_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram36_run0 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram36_left : Option (Grid 11) := box36653_13_gram36_leftRows.map Grid.ofRows
private theorem box36653_13_gram36_left_eq : splitChild? row36653Orientation.signs box36653_13_gram36_run0 0 0 5 8 (-125969007956764) false = box36653_13_gram36_left := by decide +kernel

private def box36653_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram36_run0 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram36_right : Option (Grid 11) := box36653_13_gram36_rightRows.map Grid.ofRows
private theorem box36653_13_gram36_right_eq : splitChild? row36653Orientation.signs box36653_13_gram36_run0 0 0 5 8 (-125969007956764) true = box36653_13_gram36_right := by decide +kernel

private def box36653_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram36_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_13_gram37_run0 : Option (Grid 11) := box36653_13_gram37_run0Rows.map Grid.ofRows
private theorem box36653_13_gram37_run0_eq : (box36653_13_gram36_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_13_gram37_run0 := by decide +kernel

private theorem box36653_13_gram37_run : box36653_13_gram36_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_13_gram37_run0 :=
  box36653_13_gram37_run0_eq

def box36653_13_gram37 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_13_gram37_checked : box36653_13_gram37.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram37_run (by decide +kernel)

private def box36653_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram36_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_13_gram38_run0 : Option (Grid 11) := box36653_13_gram38_run0Rows.map Grid.ofRows
private theorem box36653_13_gram38_run0_eq : (box36653_13_gram36_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_13_gram38_run0 := by decide +kernel

private theorem box36653_13_gram38_run : box36653_13_gram36_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_13_gram38_run0 :=
  box36653_13_gram38_run0_eq

def box36653_13_gram38 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_13_gram38_checked : box36653_13_gram38.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram38_run (by decide +kernel)

def box36653_13_gram36 : Tree 11 := .split 4 0xa052a2858210a083 5 8 (-125969007956764) box36653_13_gram37 box36653_13_gram38
private theorem box36653_13_gram36_checked : box36653_13_gram36.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram36_run box36653_13_gram36_left_eq box36653_13_gram36_right_eq box36653_13_gram37_checked box36653_13_gram38_checked

private def box36653_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram35_right.bind (run row36653Orientation.signs 5 0xa052a2858210a0838250))).map Grid.toRows)
private def box36653_13_gram39_run0 : Option (Grid 11) := box36653_13_gram39_run0Rows.map Grid.ofRows
private theorem box36653_13_gram39_run0_eq : (box36653_13_gram35_right.bind (run row36653Orientation.signs 5 0xa052a2858210a0838250)) = box36653_13_gram39_run0 := by decide +kernel

private theorem box36653_13_gram39_run : box36653_13_gram35_right.bind (run row36653Orientation.signs 5 0xa052a2858210a0838250) = box36653_13_gram39_run0 :=
  box36653_13_gram39_run0_eq

private def box36653_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram39_run0 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram39_left : Option (Grid 11) := box36653_13_gram39_leftRows.map Grid.ofRows
private theorem box36653_13_gram39_left_eq : splitChild? row36653Orientation.signs box36653_13_gram39_run0 0 0 5 8 (-125969007956764) false = box36653_13_gram39_left := by decide +kernel

private def box36653_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram39_run0 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram39_right : Option (Grid 11) := box36653_13_gram39_rightRows.map Grid.ofRows
private theorem box36653_13_gram39_right_eq : splitChild? row36653Orientation.signs box36653_13_gram39_run0 0 0 5 8 (-125969007956764) true = box36653_13_gram39_right := by decide +kernel

private def box36653_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram39_left.bind (run row36653Orientation.signs 3 0x50a880a5a085))).map Grid.toRows)
private def box36653_13_gram40_run0 : Option (Grid 11) := box36653_13_gram40_run0Rows.map Grid.ofRows
private theorem box36653_13_gram40_run0_eq : (box36653_13_gram39_left.bind (run row36653Orientation.signs 3 0x50a880a5a085)) = box36653_13_gram40_run0 := by decide +kernel

private theorem box36653_13_gram40_run : box36653_13_gram39_left.bind (run row36653Orientation.signs 3 0x50a880a5a085) = box36653_13_gram40_run0 :=
  box36653_13_gram40_run0_eq

def box36653_13_gram40 : Tree 11 := .close 3 0x50a880a5a085
private theorem box36653_13_gram40_checked : box36653_13_gram40.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram40_run (by decide +kernel)

private def box36653_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram39_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_13_gram41_run0 : Option (Grid 11) := box36653_13_gram41_run0Rows.map Grid.ofRows
private theorem box36653_13_gram41_run0_eq : (box36653_13_gram39_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_13_gram41_run0 := by decide +kernel

private theorem box36653_13_gram41_run : box36653_13_gram39_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_13_gram41_run0 :=
  box36653_13_gram41_run0_eq

def box36653_13_gram41 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_13_gram41_checked : box36653_13_gram41.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram41_run (by decide +kernel)

def box36653_13_gram39 : Tree 11 := .split 5 0xa052a2858210a0838250 5 8 (-125969007956764) box36653_13_gram40 box36653_13_gram41
private theorem box36653_13_gram39_checked : box36653_13_gram39.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram39_run box36653_13_gram39_left_eq box36653_13_gram39_right_eq box36653_13_gram40_checked box36653_13_gram41_checked

def box36653_13_gram35 : Tree 11 := .split 0 0x0 0 8 (76457783358413) box36653_13_gram36 box36653_13_gram39
private theorem box36653_13_gram35_checked : box36653_13_gram35.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram35_run box36653_13_gram35_left_eq box36653_13_gram35_right_eq box36653_13_gram36_checked box36653_13_gram39_checked

def box36653_13_gram29 : Tree 11 := .split 0 0x0 0 5 (76457783358413) box36653_13_gram30 box36653_13_gram35
private theorem box36653_13_gram29_checked : box36653_13_gram29.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram29_run box36653_13_gram29_left_eq box36653_13_gram29_right_eq box36653_13_gram30_checked box36653_13_gram35_checked

def box36653_13_gram21 : Tree 11 := .split 1 0xa083 5 8 (-150724620255938) box36653_13_gram22 box36653_13_gram29
private theorem box36653_13_gram21_checked : box36653_13_gram21.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram21_run box36653_13_gram21_left_eq box36653_13_gram21_right_eq box36653_13_gram22_checked box36653_13_gram29_checked

def box36653_13_gram9 : Tree 11 := .split 2 0x31202150 0 8 (51702171059239) box36653_13_gram10 box36653_13_gram21
private theorem box36653_13_gram9_checked : box36653_13_gram9.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram9_run box36653_13_gram9_left_eq box36653_13_gram9_right_eq box36653_13_gram10_checked box36653_13_gram21_checked

def box36653_13_gram3 : Tree 11 := .split 0 0x0 0 5 (51702171059239) box36653_13_gram4 box36653_13_gram9
private theorem box36653_13_gram3_checked : box36653_13_gram3.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram3_run box36653_13_gram3_left_eq box36653_13_gram3_right_eq box36653_13_gram4_checked box36653_13_gram9_checked

private theorem box36653_13_gram42_run : box36653_13_gram2_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram2_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram2_right

private def box36653_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram2_right 0 0 5 8 (-51702171059240) false).map Grid.toRows)
private def box36653_13_gram42_left : Option (Grid 11) := box36653_13_gram42_leftRows.map Grid.ofRows
private theorem box36653_13_gram42_left_eq : splitChild? row36653Orientation.signs box36653_13_gram2_right 0 0 5 8 (-51702171059240) false = box36653_13_gram42_left := by decide +kernel

private def box36653_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram2_right 0 0 5 8 (-51702171059240) true).map Grid.toRows)
private def box36653_13_gram42_right : Option (Grid 11) := box36653_13_gram42_rightRows.map Grid.ofRows
private theorem box36653_13_gram42_right_eq : splitChild? row36653Orientation.signs box36653_13_gram2_right 0 0 5 8 (-51702171059240) true = box36653_13_gram42_right := by decide +kernel

private def box36653_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram42_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_13_gram43_run0 : Option (Grid 11) := box36653_13_gram43_run0Rows.map Grid.ofRows
private theorem box36653_13_gram43_run0_eq : (box36653_13_gram42_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_13_gram43_run0 := by decide +kernel

private theorem box36653_13_gram43_run : box36653_13_gram42_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_13_gram43_run0 :=
  box36653_13_gram43_run0_eq

private def box36653_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram43_run0 0 0 0 5 (51702171059239) false).map Grid.toRows)
private def box36653_13_gram43_left : Option (Grid 11) := box36653_13_gram43_leftRows.map Grid.ofRows
private theorem box36653_13_gram43_left_eq : splitChild? row36653Orientation.signs box36653_13_gram43_run0 0 0 0 5 (51702171059239) false = box36653_13_gram43_left := by decide +kernel

private def box36653_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram43_run0 0 0 0 5 (51702171059239) true).map Grid.toRows)
private def box36653_13_gram43_right : Option (Grid 11) := box36653_13_gram43_rightRows.map Grid.ofRows
private theorem box36653_13_gram43_right_eq : splitChild? row36653Orientation.signs box36653_13_gram43_run0 0 0 0 5 (51702171059239) true = box36653_13_gram43_right := by decide +kernel

private def box36653_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram43_left.bind (run row36653Orientation.signs 8 0x5021215050212150502121508053502121505320))).map Grid.toRows)
private def box36653_13_gram44_run0 : Option (Grid 11) := box36653_13_gram44_run0Rows.map Grid.ofRows
private theorem box36653_13_gram44_run0_eq : (box36653_13_gram43_left.bind (run row36653Orientation.signs 8 0x5021215050212150502121508053502121505320)) = box36653_13_gram44_run0 := by decide +kernel

private def box36653_13_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram44_run0.bind (run row36653Orientation.signs 2 0x50212150))).map Grid.toRows)
private def box36653_13_gram44_run8 : Option (Grid 11) := box36653_13_gram44_run8Rows.map Grid.ofRows
private theorem box36653_13_gram44_run8_eq : (box36653_13_gram44_run0.bind (run row36653Orientation.signs 2 0x50212150)) = box36653_13_gram44_run8 := by decide +kernel

private theorem box36653_13_gram44_run : box36653_13_gram43_left.bind (run row36653Orientation.signs 10 0x5021215050212150502121508053502121505320) = box36653_13_gram44_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x5021215050212150502121508053502121505320 box36653_13_gram44_run0_eq (box36653_13_gram44_run8_eq)

private def box36653_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram44_run8 0 0 0 8 (51234419374329) false).map Grid.toRows)
private def box36653_13_gram44_left : Option (Grid 11) := box36653_13_gram44_leftRows.map Grid.ofRows
private theorem box36653_13_gram44_left_eq : splitChild? row36653Orientation.signs box36653_13_gram44_run8 0 0 0 8 (51234419374329) false = box36653_13_gram44_left := by decide +kernel

private def box36653_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram44_run8 0 0 0 8 (51234419374329) true).map Grid.toRows)
private def box36653_13_gram44_right : Option (Grid 11) := box36653_13_gram44_rightRows.map Grid.ofRows
private theorem box36653_13_gram44_right_eq : splitChild? row36653Orientation.signs box36653_13_gram44_run8 0 0 0 8 (51234419374329) true = box36653_13_gram44_right := by decide +kernel

private def box36653_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram44_left.bind (run row36653Orientation.signs 8 0xa685a65353616580856065206120312032106085658231808250))).map Grid.toRows)
private def box36653_13_gram45_run0 : Option (Grid 11) := box36653_13_gram45_run0Rows.map Grid.ofRows
private theorem box36653_13_gram45_run0_eq : (box36653_13_gram44_left.bind (run row36653Orientation.signs 8 0xa685a65353616580856065206120312032106085658231808250)) = box36653_13_gram45_run0 := by decide +kernel

private def box36653_13_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram45_run0.bind (run row36653Orientation.signs 5 0xa685a653536165808560))).map Grid.toRows)
private def box36653_13_gram45_run8 : Option (Grid 11) := box36653_13_gram45_run8Rows.map Grid.ofRows
private theorem box36653_13_gram45_run8_eq : (box36653_13_gram45_run0.bind (run row36653Orientation.signs 5 0xa685a653536165808560)) = box36653_13_gram45_run8 := by decide +kernel

private theorem box36653_13_gram45_run : box36653_13_gram44_left.bind (run row36653Orientation.signs 13 0xa685a65353616580856065206120312032106085658231808250) = box36653_13_gram45_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa685a65353616580856065206120312032106085658231808250 box36653_13_gram45_run0_eq (box36653_13_gram45_run8_eq)

def box36653_13_gram45 : Tree 11 := .close 13 0xa685a65353616580856065206120312032106085658231808250
private theorem box36653_13_gram45_checked : box36653_13_gram45.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram45_run (by decide +kernel)

private def box36653_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram44_right.bind (run row36653Orientation.signs 8 0x80a5a085a0838053a052538053203210a285318082508150))).map Grid.toRows)
private def box36653_13_gram46_run0 : Option (Grid 11) := box36653_13_gram46_run0Rows.map Grid.ofRows
private theorem box36653_13_gram46_run0_eq : (box36653_13_gram44_right.bind (run row36653Orientation.signs 8 0x80a5a085a0838053a052538053203210a285318082508150)) = box36653_13_gram46_run0 := by decide +kernel

private def box36653_13_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram46_run0.bind (run row36653Orientation.signs 4 0x80a5a085a0838053))).map Grid.toRows)
private def box36653_13_gram46_run8 : Option (Grid 11) := box36653_13_gram46_run8Rows.map Grid.ofRows
private theorem box36653_13_gram46_run8_eq : (box36653_13_gram46_run0.bind (run row36653Orientation.signs 4 0x80a5a085a0838053)) = box36653_13_gram46_run8 := by decide +kernel

private theorem box36653_13_gram46_run : box36653_13_gram44_right.bind (run row36653Orientation.signs 12 0x80a5a085a0838053a052538053203210a285318082508150) = box36653_13_gram46_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x80a5a085a0838053a052538053203210a285318082508150 box36653_13_gram46_run0_eq (box36653_13_gram46_run8_eq)

def box36653_13_gram46 : Tree 11 := .close 12 0x80a5a085a0838053a052538053203210a285318082508150
private theorem box36653_13_gram46_checked : box36653_13_gram46.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram46_run (by decide +kernel)

def box36653_13_gram44 : Tree 11 := .split 10 0x5021215050212150502121508053502121505320 0 8 (51234419374329) box36653_13_gram45 box36653_13_gram46
private theorem box36653_13_gram44_checked : box36653_13_gram44.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram44_run box36653_13_gram44_left_eq box36653_13_gram44_right_eq box36653_13_gram45_checked box36653_13_gram46_checked

private def box36653_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram43_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_13_gram47_run0 : Option (Grid 11) := box36653_13_gram47_run0Rows.map Grid.ofRows
private theorem box36653_13_gram47_run0_eq : (box36653_13_gram43_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_13_gram47_run0 := by decide +kernel

private theorem box36653_13_gram47_run : box36653_13_gram43_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_13_gram47_run0 :=
  box36653_13_gram47_run0_eq

private def box36653_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram47_run0 0 0 0 8 (51702171059239) false).map Grid.toRows)
private def box36653_13_gram47_left : Option (Grid 11) := box36653_13_gram47_leftRows.map Grid.ofRows
private theorem box36653_13_gram47_left_eq : splitChild? row36653Orientation.signs box36653_13_gram47_run0 0 0 0 8 (51702171059239) false = box36653_13_gram47_left := by decide +kernel

private def box36653_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram47_run0 0 0 0 8 (51702171059239) true).map Grid.toRows)
private def box36653_13_gram47_right : Option (Grid 11) := box36653_13_gram47_rightRows.map Grid.ofRows
private theorem box36653_13_gram47_right_eq : splitChild? row36653Orientation.signs box36653_13_gram47_run0 0 0 0 8 (51702171059239) true = box36653_13_gram47_right := by decide +kernel

private theorem box36653_13_gram48_run : box36653_13_gram47_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram47_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram47_left

private def box36653_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram47_left 0 0 0 5 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram48_left : Option (Grid 11) := box36653_13_gram48_leftRows.map Grid.ofRows
private theorem box36653_13_gram48_left_eq : splitChild? row36653Orientation.signs box36653_13_gram47_left 0 0 0 5 (76457783358413) false = box36653_13_gram48_left := by decide +kernel

private def box36653_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram47_left 0 0 0 5 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram48_right : Option (Grid 11) := box36653_13_gram48_rightRows.map Grid.ofRows
private theorem box36653_13_gram48_right_eq : splitChild? row36653Orientation.signs box36653_13_gram47_left 0 0 0 5 (76457783358413) true = box36653_13_gram48_right := by decide +kernel

private def box36653_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram48_left.bind (run row36653Orientation.signs 8 0x31505320321053a8a3656580a3806520a685a0856085a0526532532031203210a2853180825081502150))).map Grid.toRows)
private def box36653_13_gram49_run0 : Option (Grid 11) := box36653_13_gram49_run0Rows.map Grid.ofRows
private theorem box36653_13_gram49_run0_eq : (box36653_13_gram48_left.bind (run row36653Orientation.signs 8 0x31505320321053a8a3656580a3806520a685a0856085a0526532532031203210a2853180825081502150)) = box36653_13_gram49_run0 := by decide +kernel

private def box36653_13_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram49_run0.bind (run row36653Orientation.signs 8 0x31505320321053a8a3656580a3806520a685a0856085a0526532))).map Grid.toRows)
private def box36653_13_gram49_run8 : Option (Grid 11) := box36653_13_gram49_run8Rows.map Grid.ofRows
private theorem box36653_13_gram49_run8_eq : (box36653_13_gram49_run0.bind (run row36653Orientation.signs 8 0x31505320321053a8a3656580a3806520a685a0856085a0526532)) = box36653_13_gram49_run8 := by decide +kernel

private def box36653_13_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram49_run8.bind (run row36653Orientation.signs 5 0x31505320321053a8a365))).map Grid.toRows)
private def box36653_13_gram49_run16 : Option (Grid 11) := box36653_13_gram49_run16Rows.map Grid.ofRows
private theorem box36653_13_gram49_run16_eq : (box36653_13_gram49_run8.bind (run row36653Orientation.signs 5 0x31505320321053a8a365)) = box36653_13_gram49_run16 := by decide +kernel

private theorem box36653_13_gram49_run : box36653_13_gram48_left.bind (run row36653Orientation.signs 21 0x31505320321053a8a3656580a3806520a685a0856085a0526532532031203210a2853180825081502150) = box36653_13_gram49_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x31505320321053a8a3656580a3806520a685a0856085a0526532532031203210a2853180825081502150 box36653_13_gram49_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x31505320321053a8a3656580a3806520a685a0856085a0526532 box36653_13_gram49_run8_eq (box36653_13_gram49_run16_eq))

def box36653_13_gram49 : Tree 11 := .close 21 0x31505320321053a8a3656580a3806520a685a0856085a0526532532031203210a2853180825081502150
private theorem box36653_13_gram49_checked : box36653_13_gram49.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram48_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram49_run (by decide +kernel)

private def box36653_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram48_right.bind (run row36653Orientation.signs 8 0xa86585a3a6536532635053203210a685a3856385a36565325031315053a8a3656580a685608565326032532031203210318081502150))).map Grid.toRows)
private def box36653_13_gram50_run0 : Option (Grid 11) := box36653_13_gram50_run0Rows.map Grid.ofRows
private theorem box36653_13_gram50_run0_eq : (box36653_13_gram48_right.bind (run row36653Orientation.signs 8 0xa86585a3a6536532635053203210a685a3856385a36565325031315053a8a3656580a685608565326032532031203210318081502150)) = box36653_13_gram50_run0 := by decide +kernel

private def box36653_13_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram50_run0.bind (run row36653Orientation.signs 8 0xa86585a3a6536532635053203210a685a3856385a36565325031315053a8a3656580a6856085))).map Grid.toRows)
private def box36653_13_gram50_run8 : Option (Grid 11) := box36653_13_gram50_run8Rows.map Grid.ofRows
private theorem box36653_13_gram50_run8_eq : (box36653_13_gram50_run0.bind (run row36653Orientation.signs 8 0xa86585a3a6536532635053203210a685a3856385a36565325031315053a8a3656580a6856085)) = box36653_13_gram50_run8 := by decide +kernel

private def box36653_13_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram50_run8.bind (run row36653Orientation.signs 8 0xa86585a3a6536532635053203210a685a3856385a365))).map Grid.toRows)
private def box36653_13_gram50_run16 : Option (Grid 11) := box36653_13_gram50_run16Rows.map Grid.ofRows
private theorem box36653_13_gram50_run16_eq : (box36653_13_gram50_run8.bind (run row36653Orientation.signs 8 0xa86585a3a6536532635053203210a685a3856385a365)) = box36653_13_gram50_run16 := by decide +kernel

private def box36653_13_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram50_run16.bind (run row36653Orientation.signs 3 0xa86585a3a653))).map Grid.toRows)
private def box36653_13_gram50_run24 : Option (Grid 11) := box36653_13_gram50_run24Rows.map Grid.ofRows
private theorem box36653_13_gram50_run24_eq : (box36653_13_gram50_run16.bind (run row36653Orientation.signs 3 0xa86585a3a653)) = box36653_13_gram50_run24 := by decide +kernel

private theorem box36653_13_gram50_run : box36653_13_gram48_right.bind (run row36653Orientation.signs 27 0xa86585a3a6536532635053203210a685a3856385a36565325031315053a8a3656580a685608565326032532031203210318081502150) = box36653_13_gram50_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0xa86585a3a6536532635053203210a685a3856385a36565325031315053a8a3656580a685608565326032532031203210318081502150 box36653_13_gram50_run0_eq (run_from_eq row36653Orientation.signs 8 11 0xa86585a3a6536532635053203210a685a3856385a36565325031315053a8a3656580a6856085 box36653_13_gram50_run8_eq (run_from_eq row36653Orientation.signs 8 3 0xa86585a3a6536532635053203210a685a3856385a365 box36653_13_gram50_run16_eq (box36653_13_gram50_run24_eq)))

def box36653_13_gram50 : Tree 11 := .close 27 0xa86585a3a6536532635053203210a685a3856385a36565325031315053a8a3656580a685608565326032532031203210318081502150
private theorem box36653_13_gram50_checked : box36653_13_gram50.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram50_run (by decide +kernel)

def box36653_13_gram48 : Tree 11 := .split 0 0x0 0 5 (76457783358413) box36653_13_gram49 box36653_13_gram50
private theorem box36653_13_gram48_checked : box36653_13_gram48.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram48_run box36653_13_gram48_left_eq box36653_13_gram48_right_eq box36653_13_gram49_checked box36653_13_gram50_checked

private theorem box36653_13_gram51_run : box36653_13_gram47_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram47_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram47_right

private def box36653_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram47_right 0 0 0 5 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram51_left : Option (Grid 11) := box36653_13_gram51_leftRows.map Grid.ofRows
private theorem box36653_13_gram51_left_eq : splitChild? row36653Orientation.signs box36653_13_gram47_right 0 0 0 5 (76457783358413) false = box36653_13_gram51_left := by decide +kernel

private def box36653_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram47_right 0 0 0 5 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram51_right : Option (Grid 11) := box36653_13_gram51_rightRows.map Grid.ofRows
private theorem box36653_13_gram51_right_eq : splitChild? row36653Orientation.signs box36653_13_gram47_right 0 0 0 5 (76457783358413) true = box36653_13_gram51_right := by decide +kernel

private def box36653_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram51_left.bind (run row36653Orientation.signs 3 0x405121505320))).map Grid.toRows)
private def box36653_13_gram52_run0 : Option (Grid 11) := box36653_13_gram52_run0Rows.map Grid.ofRows
private theorem box36653_13_gram52_run0_eq : (box36653_13_gram51_left.bind (run row36653Orientation.signs 3 0x405121505320)) = box36653_13_gram52_run0 := by decide +kernel

private theorem box36653_13_gram52_run : box36653_13_gram51_left.bind (run row36653Orientation.signs 3 0x405121505320) = box36653_13_gram52_run0 :=
  box36653_13_gram52_run0_eq

private def box36653_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram52_run0 0 0 0 8 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram52_left : Option (Grid 11) := box36653_13_gram52_leftRows.map Grid.ofRows
private theorem box36653_13_gram52_left_eq : splitChild? row36653Orientation.signs box36653_13_gram52_run0 0 0 0 8 (76457783358413) false = box36653_13_gram52_left := by decide +kernel

private def box36653_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram52_run0 0 0 0 8 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram52_right : Option (Grid 11) := box36653_13_gram52_rightRows.map Grid.ofRows
private theorem box36653_13_gram52_right_eq : splitChild? row36653Orientation.signs box36653_13_gram52_run0 0 0 0 8 (76457783358413) true = box36653_13_gram52_right := by decide +kernel

private def box36653_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram52_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a3424251548043803250a2854051548053805320821032104081318082508150))).map Grid.toRows)
private def box36653_13_gram53_run0 : Option (Grid 11) := box36653_13_gram53_run0Rows.map Grid.ofRows
private theorem box36653_13_gram53_run0_eq : (box36653_13_gram52_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a3424251548043803250a2854051548053805320821032104081318082508150)) = box36653_13_gram53_run0 := by decide +kernel

private def box36653_13_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram53_run0.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a3424251548043803250a28540515480))).map Grid.toRows)
private def box36653_13_gram53_run8 : Option (Grid 11) := box36653_13_gram53_run8Rows.map Grid.ofRows
private theorem box36653_13_gram53_run8_eq : (box36653_13_gram53_run0.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a3424251548043803250a28540515480)) = box36653_13_gram53_run8 := by decide +kernel

private def box36653_13_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram53_run8.bind (run row36653Orientation.signs 4 0x80a5a085a083a052))).map Grid.toRows)
private def box36653_13_gram53_run16 : Option (Grid 11) := box36653_13_gram53_run16Rows.map Grid.ofRows
private theorem box36653_13_gram53_run16_eq : (box36653_13_gram53_run8.bind (run row36653Orientation.signs 4 0x80a5a085a083a052)) = box36653_13_gram53_run16 := by decide +kernel

private theorem box36653_13_gram53_run : box36653_13_gram52_left.bind (run row36653Orientation.signs 20 0x80a5a085a083a052a3424251548043803250a2854051548053805320821032104081318082508150) = box36653_13_gram53_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x80a5a085a083a052a3424251548043803250a2854051548053805320821032104081318082508150 box36653_13_gram53_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x80a5a085a083a052a3424251548043803250a28540515480 box36653_13_gram53_run8_eq (box36653_13_gram53_run16_eq))

def box36653_13_gram53 : Tree 11 := .close 20 0x80a5a085a083a052a3424251548043803250a2854051548053805320821032104081318082508150
private theorem box36653_13_gram53_checked : box36653_13_gram53.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram52_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram53_run (by decide +kernel)

private def box36653_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram52_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_13_gram54_run0 : Option (Grid 11) := box36653_13_gram54_run0Rows.map Grid.ofRows
private theorem box36653_13_gram54_run0_eq : (box36653_13_gram52_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_13_gram54_run0 := by decide +kernel

private theorem box36653_13_gram54_run : box36653_13_gram52_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_13_gram54_run0 :=
  box36653_13_gram54_run0_eq

def box36653_13_gram54 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_13_gram54_checked : box36653_13_gram54.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram52_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram54_run (by decide +kernel)

def box36653_13_gram52 : Tree 11 := .split 3 0x405121505320 0 8 (76457783358413) box36653_13_gram53 box36653_13_gram54
private theorem box36653_13_gram52_checked : box36653_13_gram52.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram51_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram52_run box36653_13_gram52_left_eq box36653_13_gram52_right_eq box36653_13_gram53_checked box36653_13_gram54_checked

private def box36653_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram51_right.bind (run row36653Orientation.signs 5 0x53108210318081502150))).map Grid.toRows)
private def box36653_13_gram55_run0 : Option (Grid 11) := box36653_13_gram55_run0Rows.map Grid.ofRows
private theorem box36653_13_gram55_run0_eq : (box36653_13_gram51_right.bind (run row36653Orientation.signs 5 0x53108210318081502150)) = box36653_13_gram55_run0 := by decide +kernel

private theorem box36653_13_gram55_run : box36653_13_gram51_right.bind (run row36653Orientation.signs 5 0x53108210318081502150) = box36653_13_gram55_run0 :=
  box36653_13_gram55_run0_eq

private def box36653_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram55_run0 0 0 0 8 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram55_left : Option (Grid 11) := box36653_13_gram55_leftRows.map Grid.ofRows
private theorem box36653_13_gram55_left_eq : splitChild? row36653Orientation.signs box36653_13_gram55_run0 0 0 0 8 (76457783358413) false = box36653_13_gram55_left := by decide +kernel

private def box36653_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram55_run0 0 0 0 8 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram55_right : Option (Grid 11) := box36653_13_gram55_rightRows.map Grid.ofRows
private theorem box36653_13_gram55_right_eq : splitChild? row36653Orientation.signs box36653_13_gram55_run0 0 0 0 8 (76457783358413) true = box36653_13_gram55_right := by decide +kernel

private def box36653_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram55_left.bind (run row36653Orientation.signs 8 0x31a0a380a180318080a5a083a380a085a052a285a08382508150))).map Grid.toRows)
private def box36653_13_gram56_run0 : Option (Grid 11) := box36653_13_gram56_run0Rows.map Grid.ofRows
private theorem box36653_13_gram56_run0_eq : (box36653_13_gram55_left.bind (run row36653Orientation.signs 8 0x31a0a380a180318080a5a083a380a085a052a285a08382508150)) = box36653_13_gram56_run0 := by decide +kernel

private def box36653_13_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram56_run0.bind (run row36653Orientation.signs 5 0x31a0a380a180318080a5))).map Grid.toRows)
private def box36653_13_gram56_run8 : Option (Grid 11) := box36653_13_gram56_run8Rows.map Grid.ofRows
private theorem box36653_13_gram56_run8_eq : (box36653_13_gram56_run0.bind (run row36653Orientation.signs 5 0x31a0a380a180318080a5)) = box36653_13_gram56_run8 := by decide +kernel

private theorem box36653_13_gram56_run : box36653_13_gram55_left.bind (run row36653Orientation.signs 13 0x31a0a380a180318080a5a083a380a085a052a285a08382508150) = box36653_13_gram56_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x31a0a380a180318080a5a083a380a085a052a285a08382508150 box36653_13_gram56_run0_eq (box36653_13_gram56_run8_eq)

def box36653_13_gram56 : Tree 11 := .close 13 0x31a0a380a180318080a5a083a380a085a052a285a08382508150
private theorem box36653_13_gram56_checked : box36653_13_gram56.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram55_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram56_run (by decide +kernel)

private theorem box36653_13_gram57_run : box36653_13_gram55_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram55_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram55_right

private def box36653_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram55_right 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram57_left : Option (Grid 11) := box36653_13_gram57_leftRows.map Grid.ofRows
private theorem box36653_13_gram57_left_eq : splitChild? row36653Orientation.signs box36653_13_gram55_right 0 0 5 8 (-76457783358415) false = box36653_13_gram57_left := by decide +kernel

private def box36653_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram55_right 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram57_right : Option (Grid 11) := box36653_13_gram57_rightRows.map Grid.ofRows
private theorem box36653_13_gram57_right_eq : splitChild? row36653Orientation.signs box36653_13_gram55_right 0 0 5 8 (-76457783358415) true = box36653_13_gram57_right := by decide +kernel

private def box36653_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram57_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_13_gram58_run0 : Option (Grid 11) := box36653_13_gram58_run0Rows.map Grid.ofRows
private theorem box36653_13_gram58_run0_eq : (box36653_13_gram57_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_13_gram58_run0 := by decide +kernel

private theorem box36653_13_gram58_run : box36653_13_gram57_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_13_gram58_run0 :=
  box36653_13_gram58_run0_eq

def box36653_13_gram58 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_13_gram58_checked : box36653_13_gram58.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram57_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram58_run (by decide +kernel)

private def box36653_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram57_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_13_gram59_run0 : Option (Grid 11) := box36653_13_gram59_run0Rows.map Grid.ofRows
private theorem box36653_13_gram59_run0_eq : (box36653_13_gram57_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_13_gram59_run0 := by decide +kernel

private theorem box36653_13_gram59_run : box36653_13_gram57_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_13_gram59_run0 :=
  box36653_13_gram59_run0_eq

def box36653_13_gram59 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_13_gram59_checked : box36653_13_gram59.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram57_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram59_run (by decide +kernel)

def box36653_13_gram57 : Tree 11 := .split 0 0x0 5 8 (-76457783358415) box36653_13_gram58 box36653_13_gram59
private theorem box36653_13_gram57_checked : box36653_13_gram57.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram57_run box36653_13_gram57_left_eq box36653_13_gram57_right_eq box36653_13_gram58_checked box36653_13_gram59_checked

def box36653_13_gram55 : Tree 11 := .split 5 0x53108210318081502150 0 8 (76457783358413) box36653_13_gram56 box36653_13_gram57
private theorem box36653_13_gram55_checked : box36653_13_gram55.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram51_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram55_run box36653_13_gram55_left_eq box36653_13_gram55_right_eq box36653_13_gram56_checked box36653_13_gram57_checked

def box36653_13_gram51 : Tree 11 := .split 0 0x0 0 5 (76457783358413) box36653_13_gram52 box36653_13_gram55
private theorem box36653_13_gram51_checked : box36653_13_gram51.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram51_run box36653_13_gram51_left_eq box36653_13_gram51_right_eq box36653_13_gram52_checked box36653_13_gram55_checked

def box36653_13_gram47 : Tree 11 := .split 2 0x31202150 0 8 (51702171059239) box36653_13_gram48 box36653_13_gram51
private theorem box36653_13_gram47_checked : box36653_13_gram47.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram43_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram47_run box36653_13_gram47_left_eq box36653_13_gram47_right_eq box36653_13_gram48_checked box36653_13_gram51_checked

def box36653_13_gram43 : Tree 11 := .split 1 0x53a8 0 5 (51702171059239) box36653_13_gram44 box36653_13_gram47
private theorem box36653_13_gram43_checked : box36653_13_gram43.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram42_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram43_run box36653_13_gram43_left_eq box36653_13_gram43_right_eq box36653_13_gram44_checked box36653_13_gram47_checked

private def box36653_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram42_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_13_gram60_run0 : Option (Grid 11) := box36653_13_gram60_run0Rows.map Grid.ofRows
private theorem box36653_13_gram60_run0_eq : (box36653_13_gram42_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_13_gram60_run0 := by decide +kernel

private theorem box36653_13_gram60_run : box36653_13_gram42_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_13_gram60_run0 :=
  box36653_13_gram60_run0_eq

private def box36653_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram60_run0 0 0 0 5 (51702171059239) false).map Grid.toRows)
private def box36653_13_gram60_left : Option (Grid 11) := box36653_13_gram60_leftRows.map Grid.ofRows
private theorem box36653_13_gram60_left_eq : splitChild? row36653Orientation.signs box36653_13_gram60_run0 0 0 0 5 (51702171059239) false = box36653_13_gram60_left := by decide +kernel

private def box36653_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram60_run0 0 0 0 5 (51702171059239) true).map Grid.toRows)
private def box36653_13_gram60_right : Option (Grid 11) := box36653_13_gram60_rightRows.map Grid.ofRows
private theorem box36653_13_gram60_right_eq : splitChild? row36653Orientation.signs box36653_13_gram60_run0 0 0 0 5 (51702171059239) true = box36653_13_gram60_right := by decide +kernel

private def box36653_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram60_left.bind (run row36653Orientation.signs 4 0x5021215050212150))).map Grid.toRows)
private def box36653_13_gram61_run0 : Option (Grid 11) := box36653_13_gram61_run0Rows.map Grid.ofRows
private theorem box36653_13_gram61_run0_eq : (box36653_13_gram60_left.bind (run row36653Orientation.signs 4 0x5021215050212150)) = box36653_13_gram61_run0 := by decide +kernel

private theorem box36653_13_gram61_run : box36653_13_gram60_left.bind (run row36653Orientation.signs 4 0x5021215050212150) = box36653_13_gram61_run0 :=
  box36653_13_gram61_run0_eq

private def box36653_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram61_run0 0 0 0 8 (51702171059239) false).map Grid.toRows)
private def box36653_13_gram61_left : Option (Grid 11) := box36653_13_gram61_leftRows.map Grid.ofRows
private theorem box36653_13_gram61_left_eq : splitChild? row36653Orientation.signs box36653_13_gram61_run0 0 0 0 8 (51702171059239) false = box36653_13_gram61_left := by decide +kernel

private def box36653_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram61_run0 0 0 0 8 (51702171059239) true).map Grid.toRows)
private def box36653_13_gram61_right : Option (Grid 11) := box36653_13_gram61_rightRows.map Grid.ofRows
private theorem box36653_13_gram61_right_eq : splitChild? row36653Orientation.signs box36653_13_gram61_run0 0 0 0 8 (51702171059239) true = box36653_13_gram61_right := by decide +kernel

private def box36653_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram61_left.bind (run row36653Orientation.signs 3 0x856265808250))).map Grid.toRows)
private def box36653_13_gram62_run0 : Option (Grid 11) := box36653_13_gram62_run0Rows.map Grid.ofRows
private theorem box36653_13_gram62_run0_eq : (box36653_13_gram61_left.bind (run row36653Orientation.signs 3 0x856265808250)) = box36653_13_gram62_run0 := by decide +kernel

private theorem box36653_13_gram62_run : box36653_13_gram61_left.bind (run row36653Orientation.signs 3 0x856265808250) = box36653_13_gram62_run0 :=
  box36653_13_gram62_run0_eq

def box36653_13_gram62 : Tree 11 := .close 3 0x856265808250
private theorem box36653_13_gram62_checked : box36653_13_gram62.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram62_run (by decide +kernel)

private def box36653_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram61_right.bind (run row36653Orientation.signs 8 0xa054a083a342a0424251405154804380325053203210a2854081a051318081503120))).map Grid.toRows)
private def box36653_13_gram63_run0 : Option (Grid 11) := box36653_13_gram63_run0Rows.map Grid.ofRows
private theorem box36653_13_gram63_run0_eq : (box36653_13_gram61_right.bind (run row36653Orientation.signs 8 0xa054a083a342a0424251405154804380325053203210a2854081a051318081503120)) = box36653_13_gram63_run0 := by decide +kernel

private def box36653_13_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram63_run0.bind (run row36653Orientation.signs 8 0xa054a083a342a04242514051548043803250))).map Grid.toRows)
private def box36653_13_gram63_run8 : Option (Grid 11) := box36653_13_gram63_run8Rows.map Grid.ofRows
private theorem box36653_13_gram63_run8_eq : (box36653_13_gram63_run0.bind (run row36653Orientation.signs 8 0xa054a083a342a04242514051548043803250)) = box36653_13_gram63_run8 := by decide +kernel

private def box36653_13_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram63_run8.bind (run row36653Orientation.signs 1 0xa054))).map Grid.toRows)
private def box36653_13_gram63_run16 : Option (Grid 11) := box36653_13_gram63_run16Rows.map Grid.ofRows
private theorem box36653_13_gram63_run16_eq : (box36653_13_gram63_run8.bind (run row36653Orientation.signs 1 0xa054)) = box36653_13_gram63_run16 := by decide +kernel

private theorem box36653_13_gram63_run : box36653_13_gram61_right.bind (run row36653Orientation.signs 17 0xa054a083a342a0424251405154804380325053203210a2854081a051318081503120) = box36653_13_gram63_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0xa054a083a342a0424251405154804380325053203210a2854081a051318081503120 box36653_13_gram63_run0_eq (run_from_eq row36653Orientation.signs 8 1 0xa054a083a342a04242514051548043803250 box36653_13_gram63_run8_eq (box36653_13_gram63_run16_eq))

def box36653_13_gram63 : Tree 11 := .close 17 0xa054a083a342a0424251405154804380325053203210a2854081a051318081503120
private theorem box36653_13_gram63_checked : box36653_13_gram63.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram63_run (by decide +kernel)

def box36653_13_gram61 : Tree 11 := .split 4 0x5021215050212150 0 8 (51702171059239) box36653_13_gram62 box36653_13_gram63
private theorem box36653_13_gram61_checked : box36653_13_gram61.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram60_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram61_run box36653_13_gram61_left_eq box36653_13_gram61_right_eq box36653_13_gram62_checked box36653_13_gram63_checked

private def box36653_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram60_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_13_gram64_run0 : Option (Grid 11) := box36653_13_gram64_run0Rows.map Grid.ofRows
private theorem box36653_13_gram64_run0_eq : (box36653_13_gram60_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_13_gram64_run0 := by decide +kernel

private theorem box36653_13_gram64_run : box36653_13_gram60_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_13_gram64_run0 :=
  box36653_13_gram64_run0_eq

private def box36653_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram64_run0 0 0 0 8 (51702171059239) false).map Grid.toRows)
private def box36653_13_gram64_left : Option (Grid 11) := box36653_13_gram64_leftRows.map Grid.ofRows
private theorem box36653_13_gram64_left_eq : splitChild? row36653Orientation.signs box36653_13_gram64_run0 0 0 0 8 (51702171059239) false = box36653_13_gram64_left := by decide +kernel

private def box36653_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram64_run0 0 0 0 8 (51702171059239) true).map Grid.toRows)
private def box36653_13_gram64_right : Option (Grid 11) := box36653_13_gram64_rightRows.map Grid.ofRows
private theorem box36653_13_gram64_right_eq : splitChild? row36653Orientation.signs box36653_13_gram64_run0 0 0 0 8 (51702171059239) true = box36653_13_gram64_right := by decide +kernel

private def box36653_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram64_left.bind (run row36653Orientation.signs 8 0x5410548650864086648560854085806550a465846084a08354a1a4516580648054808540a340652064204310608540855084a154805454a14251405154808540a154a0524051548065326032405154803210a285a083658240813180825081508130))).map Grid.toRows)
private def box36653_13_gram65_run0 : Option (Grid 11) := box36653_13_gram65_run0Rows.map Grid.ofRows
private theorem box36653_13_gram65_run0_eq : (box36653_13_gram64_left.bind (run row36653Orientation.signs 8 0x5410548650864086648560854085806550a465846084a08354a1a4516580648054808540a340652064204310608540855084a154805454a14251405154808540a154a0524051548065326032405154803210a285a083658240813180825081508130)) = box36653_13_gram65_run0 := by decide +kernel

private def box36653_13_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram65_run0.bind (run row36653Orientation.signs 8 0x5410548650864086648560854085806550a465846084a08354a1a4516580648054808540a340652064204310608540855084a154805454a14251405154808540a154a0524051548065326032405154803210))).map Grid.toRows)
private def box36653_13_gram65_run8 : Option (Grid 11) := box36653_13_gram65_run8Rows.map Grid.ofRows
private theorem box36653_13_gram65_run8_eq : (box36653_13_gram65_run0.bind (run row36653Orientation.signs 8 0x5410548650864086648560854085806550a465846084a08354a1a4516580648054808540a340652064204310608540855084a154805454a14251405154808540a154a0524051548065326032405154803210)) = box36653_13_gram65_run8 := by decide +kernel

private def box36653_13_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram65_run8.bind (run row36653Orientation.signs 8 0x5410548650864086648560854085806550a465846084a08354a1a4516580648054808540a340652064204310608540855084a154805454a14251405154808540a154))).map Grid.toRows)
private def box36653_13_gram65_run16 : Option (Grid 11) := box36653_13_gram65_run16Rows.map Grid.ofRows
private theorem box36653_13_gram65_run16_eq : (box36653_13_gram65_run8.bind (run row36653Orientation.signs 8 0x5410548650864086648560854085806550a465846084a08354a1a4516580648054808540a340652064204310608540855084a154805454a14251405154808540a154)) = box36653_13_gram65_run16 := by decide +kernel

private def box36653_13_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram65_run16.bind (run row36653Orientation.signs 8 0x5410548650864086648560854085806550a465846084a08354a1a4516580648054808540a340652064204310608540855084))).map Grid.toRows)
private def box36653_13_gram65_run24 : Option (Grid 11) := box36653_13_gram65_run24Rows.map Grid.ofRows
private theorem box36653_13_gram65_run24_eq : (box36653_13_gram65_run16.bind (run row36653Orientation.signs 8 0x5410548650864086648560854085806550a465846084a08354a1a4516580648054808540a340652064204310608540855084)) = box36653_13_gram65_run24 := by decide +kernel

private def box36653_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram65_run24.bind (run row36653Orientation.signs 8 0x5410548650864086648560854085806550a465846084a08354a1a451658064805480))).map Grid.toRows)
private def box36653_13_gram65_run32 : Option (Grid 11) := box36653_13_gram65_run32Rows.map Grid.ofRows
private theorem box36653_13_gram65_run32_eq : (box36653_13_gram65_run24.bind (run row36653Orientation.signs 8 0x5410548650864086648560854085806550a465846084a08354a1a451658064805480)) = box36653_13_gram65_run32 := by decide +kernel

private def box36653_13_gram65_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram65_run32.bind (run row36653Orientation.signs 8 0x5410548650864086648560854085806550a4))).map Grid.toRows)
private def box36653_13_gram65_run40 : Option (Grid 11) := box36653_13_gram65_run40Rows.map Grid.ofRows
private theorem box36653_13_gram65_run40_eq : (box36653_13_gram65_run32.bind (run row36653Orientation.signs 8 0x5410548650864086648560854085806550a4)) = box36653_13_gram65_run40 := by decide +kernel

private def box36653_13_gram65_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram65_run40.bind (run row36653Orientation.signs 1 0x5410))).map Grid.toRows)
private def box36653_13_gram65_run48 : Option (Grid 11) := box36653_13_gram65_run48Rows.map Grid.ofRows
private theorem box36653_13_gram65_run48_eq : (box36653_13_gram65_run40.bind (run row36653Orientation.signs 1 0x5410)) = box36653_13_gram65_run48 := by decide +kernel

private theorem box36653_13_gram65_run : box36653_13_gram64_left.bind (run row36653Orientation.signs 49 0x5410548650864086648560854085806550a465846084a08354a1a4516580648054808540a340652064204310608540855084a154805454a14251405154808540a154a0524051548065326032405154803210a285a083658240813180825081508130) = box36653_13_gram65_run48 :=
  run_from_eq row36653Orientation.signs 8 41 0x5410548650864086648560854085806550a465846084a08354a1a4516580648054808540a340652064204310608540855084a154805454a14251405154808540a154a0524051548065326032405154803210a285a083658240813180825081508130 box36653_13_gram65_run0_eq (run_from_eq row36653Orientation.signs 8 33 0x5410548650864086648560854085806550a465846084a08354a1a4516580648054808540a340652064204310608540855084a154805454a14251405154808540a154a0524051548065326032405154803210 box36653_13_gram65_run8_eq (run_from_eq row36653Orientation.signs 8 25 0x5410548650864086648560854085806550a465846084a08354a1a4516580648054808540a340652064204310608540855084a154805454a14251405154808540a154 box36653_13_gram65_run16_eq (run_from_eq row36653Orientation.signs 8 17 0x5410548650864086648560854085806550a465846084a08354a1a4516580648054808540a340652064204310608540855084 box36653_13_gram65_run24_eq (run_from_eq row36653Orientation.signs 8 9 0x5410548650864086648560854085806550a465846084a08354a1a451658064805480 box36653_13_gram65_run32_eq (run_from_eq row36653Orientation.signs 8 1 0x5410548650864086648560854085806550a4 box36653_13_gram65_run40_eq (box36653_13_gram65_run48_eq))))))

def box36653_13_gram65 : Tree 11 := .close 49 0x5410548650864086648560854085806550a465846084a08354a1a4516580648054808540a340652064204310608540855084a154805454a14251405154808540a154a0524051548065326032405154803210a285a083658240813180825081508130
private theorem box36653_13_gram65_checked : box36653_13_gram65.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram64_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram65_run (by decide +kernel)

private def box36653_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram64_right.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a480a450a15040a550a4a05454a1a45040a550a4a154a05454a1405154a0a450a15040a5a054a08354a14051a3404085a154a05454a1548043804085a154405154804051548040515480a08340515480a05240515480a285405154808250))).map Grid.toRows)
private def box36653_13_gram66_run0 : Option (Grid 11) := box36653_13_gram66_run0Rows.map Grid.ofRows
private theorem box36653_13_gram66_run0_eq : (box36653_13_gram64_right.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a480a450a15040a550a4a05454a1a45040a550a4a154a05454a1405154a0a450a15040a5a054a08354a14051a3404085a154a05454a1548043804085a154405154804051548040515480a08340515480a05240515480a285405154808250)) = box36653_13_gram66_run0 := by decide +kernel

private def box36653_13_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram66_run0.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a480a450a15040a550a4a05454a1a45040a550a4a154a05454a1405154a0a450a15040a5a054a08354a14051a3404085a154a05454a1548043804085a154405154804051548040515480a0834051))).map Grid.toRows)
private def box36653_13_gram66_run8 : Option (Grid 11) := box36653_13_gram66_run8Rows.map Grid.ofRows
private theorem box36653_13_gram66_run8_eq : (box36653_13_gram66_run0.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a480a450a15040a550a4a05454a1a45040a550a4a154a05454a1405154a0a450a15040a5a054a08354a14051a3404085a154a05454a1548043804085a154405154804051548040515480a0834051)) = box36653_13_gram66_run8 := by decide +kernel

private def box36653_13_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram66_run8.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a480a450a15040a550a4a05454a1a45040a550a4a154a05454a1405154a0a450a15040a5a054a08354a14051a3404085a154a05454a1548043804085a154))).map Grid.toRows)
private def box36653_13_gram66_run16 : Option (Grid 11) := box36653_13_gram66_run16Rows.map Grid.ofRows
private theorem box36653_13_gram66_run16_eq : (box36653_13_gram66_run8.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a480a450a15040a550a4a05454a1a45040a550a4a154a05454a1405154a0a450a15040a5a054a08354a14051a3404085a154a05454a1548043804085a154)) = box36653_13_gram66_run16 := by decide +kernel

private def box36653_13_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram66_run16.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a480a450a15040a550a4a05454a1a45040a550a4a154a05454a1405154a0a450a15040a5a054a08354a14051a340))).map Grid.toRows)
private def box36653_13_gram66_run24 : Option (Grid 11) := box36653_13_gram66_run24Rows.map Grid.ofRows
private theorem box36653_13_gram66_run24_eq : (box36653_13_gram66_run16.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a480a450a15040a550a4a05454a1a45040a550a4a154a05454a1405154a0a450a15040a5a054a08354a14051a340)) = box36653_13_gram66_run24 := by decide +kernel

private def box36653_13_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram66_run24.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a480a450a15040a550a4a05454a1a45040a550a4a154a05454a1405154a0))).map Grid.toRows)
private def box36653_13_gram66_run32 : Option (Grid 11) := box36653_13_gram66_run32Rows.map Grid.ofRows
private theorem box36653_13_gram66_run32_eq : (box36653_13_gram66_run24.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a480a450a15040a550a4a05454a1a45040a550a4a154a05454a1405154a0)) = box36653_13_gram66_run32 := by decide +kernel

private def box36653_13_gram66_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram66_run32.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a480a450a15040a550a4a05454a1))).map Grid.toRows)
private def box36653_13_gram66_run40 : Option (Grid 11) := box36653_13_gram66_run40Rows.map Grid.ofRows
private theorem box36653_13_gram66_run40_eq : (box36653_13_gram66_run32.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a480a450a15040a550a4a05454a1)) = box36653_13_gram66_run40 := by decide +kernel

private def box36653_13_gram66_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram66_run40.bind (run row36653Orientation.signs 3 0xa05454a1a451))).map Grid.toRows)
private def box36653_13_gram66_run48 : Option (Grid 11) := box36653_13_gram66_run48Rows.map Grid.ofRows
private theorem box36653_13_gram66_run48_eq : (box36653_13_gram66_run40.bind (run row36653Orientation.signs 3 0xa05454a1a451)) = box36653_13_gram66_run48 := by decide +kernel

private theorem box36653_13_gram66_run : box36653_13_gram64_right.bind (run row36653Orientation.signs 51 0xa05454a1a45154a0a480a450a15040a550a4a05454a1a45040a550a4a154a05454a1405154a0a450a15040a5a054a08354a14051a3404085a154a05454a1548043804085a154405154804051548040515480a08340515480a05240515480a285405154808250) = box36653_13_gram66_run48 :=
  run_from_eq row36653Orientation.signs 8 43 0xa05454a1a45154a0a480a450a15040a550a4a05454a1a45040a550a4a154a05454a1405154a0a450a15040a5a054a08354a14051a3404085a154a05454a1548043804085a154405154804051548040515480a08340515480a05240515480a285405154808250 box36653_13_gram66_run0_eq (run_from_eq row36653Orientation.signs 8 35 0xa05454a1a45154a0a480a450a15040a550a4a05454a1a45040a550a4a154a05454a1405154a0a450a15040a5a054a08354a14051a3404085a154a05454a1548043804085a154405154804051548040515480a0834051 box36653_13_gram66_run8_eq (run_from_eq row36653Orientation.signs 8 27 0xa05454a1a45154a0a480a450a15040a550a4a05454a1a45040a550a4a154a05454a1405154a0a450a15040a5a054a08354a14051a3404085a154a05454a1548043804085a154 box36653_13_gram66_run16_eq (run_from_eq row36653Orientation.signs 8 19 0xa05454a1a45154a0a480a450a15040a550a4a05454a1a45040a550a4a154a05454a1405154a0a450a15040a5a054a08354a14051a340 box36653_13_gram66_run24_eq (run_from_eq row36653Orientation.signs 8 11 0xa05454a1a45154a0a480a450a15040a550a4a05454a1a45040a550a4a154a05454a1405154a0 box36653_13_gram66_run32_eq (run_from_eq row36653Orientation.signs 8 3 0xa05454a1a45154a0a480a450a15040a550a4a05454a1 box36653_13_gram66_run40_eq (box36653_13_gram66_run48_eq))))))

def box36653_13_gram66 : Tree 11 := .close 51 0xa05454a1a45154a0a480a450a15040a550a4a05454a1a45040a550a4a154a05454a1405154a0a450a15040a5a054a08354a14051a3404085a154a05454a1548043804085a154405154804051548040515480a08340515480a05240515480a285405154808250
private theorem box36653_13_gram66_checked : box36653_13_gram66.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram64_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram66_run (by decide +kernel)

def box36653_13_gram64 : Tree 11 := .split 2 0x31202150 0 8 (51702171059239) box36653_13_gram65 box36653_13_gram66
private theorem box36653_13_gram64_checked : box36653_13_gram64.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram60_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram64_run box36653_13_gram64_left_eq box36653_13_gram64_right_eq box36653_13_gram65_checked box36653_13_gram66_checked

def box36653_13_gram60 : Tree 11 := .split 1 0x53a8 0 5 (51702171059239) box36653_13_gram61 box36653_13_gram64
private theorem box36653_13_gram60_checked : box36653_13_gram60.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram60_run box36653_13_gram60_left_eq box36653_13_gram60_right_eq box36653_13_gram61_checked box36653_13_gram64_checked

def box36653_13_gram42 : Tree 11 := .split 0 0x0 5 8 (-51702171059240) box36653_13_gram43 box36653_13_gram60
private theorem box36653_13_gram42_checked : box36653_13_gram42.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram42_run box36653_13_gram42_left_eq box36653_13_gram42_right_eq box36653_13_gram43_checked box36653_13_gram60_checked

def box36653_13_gram2 : Tree 11 := .split 0 0x0 5 8 (-101213395657589) box36653_13_gram3 box36653_13_gram42
theorem box36653_13_gram2_checked : box36653_13_gram2.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram2_run box36653_13_gram2_left_eq box36653_13_gram2_right_eq box36653_13_gram3_checked box36653_13_gram42_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

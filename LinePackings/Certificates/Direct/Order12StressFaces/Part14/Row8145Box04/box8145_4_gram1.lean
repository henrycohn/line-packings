module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box04.Bounds

/-! # Gram checks for row 8145 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_4_gram1_run : box8145_4_gram0_left.bind (run row8145Orientation.signs 0 0x0) = box8145_4_gram0_left :=
  run_from_zero row8145Orientation.signs 0 box8145_4_gram0_left

private def box8145_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram0_left 0 0 5 6 (110486211405193) false).map Grid.toRows)
private def box8145_4_gram1_left : Option (Grid 12) := box8145_4_gram1_leftRows.map Grid.ofRows
private theorem box8145_4_gram1_left_eq : splitChild? row8145Orientation.signs box8145_4_gram0_left 0 0 5 6 (110486211405193) false = box8145_4_gram1_left := by decide +kernel

private def box8145_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram0_left 0 0 5 6 (110486211405193) true).map Grid.toRows)
private def box8145_4_gram1_right : Option (Grid 12) := box8145_4_gram1_rightRows.map Grid.ofRows
private theorem box8145_4_gram1_right_eq : splitChild? row8145Orientation.signs box8145_4_gram0_left 0 0 5 6 (110486211405193) true = box8145_4_gram1_right := by decide +kernel

private theorem box8145_4_gram2_run : box8145_4_gram1_left.bind (run row8145Orientation.signs 0 0x0) = box8145_4_gram1_left :=
  run_from_zero row8145Orientation.signs 0 box8145_4_gram1_left

private def box8145_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram1_left 0 0 1 5 (-22207506387293) false).map Grid.toRows)
private def box8145_4_gram2_left : Option (Grid 12) := box8145_4_gram2_leftRows.map Grid.ofRows
private theorem box8145_4_gram2_left_eq : splitChild? row8145Orientation.signs box8145_4_gram1_left 0 0 1 5 (-22207506387293) false = box8145_4_gram2_left := by decide +kernel

private def box8145_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram1_left 0 0 1 5 (-22207506387293) true).map Grid.toRows)
private def box8145_4_gram2_right : Option (Grid 12) := box8145_4_gram2_rightRows.map Grid.ofRows
private theorem box8145_4_gram2_right_eq : splitChild? row8145Orientation.signs box8145_4_gram1_left 0 0 1 5 (-22207506387293) true = box8145_4_gram2_right := by decide +kernel

private def box8145_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram2_left.bind (run row8145Orientation.signs 11 0xa18486a9a4619641a195819491549142546192516521))).map Grid.toRows)
private def box8145_4_gram3_run0 : Option (Grid 12) := box8145_4_gram3_run0Rows.map Grid.ofRows
private theorem box8145_4_gram3_run0_eq : (box8145_4_gram2_left.bind (run row8145Orientation.signs 11 0xa18486a9a4619641a195819491549142546192516521)) = box8145_4_gram3_run0 := by decide +kernel

private theorem box8145_4_gram3_run : box8145_4_gram2_left.bind (run row8145Orientation.signs 11 0xa18486a9a4619641a195819491549142546192516521) = box8145_4_gram3_run0 :=
  box8145_4_gram3_run0_eq

private def box8145_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram3_run0 0 0 5 6 (68107448517563) false).map Grid.toRows)
private def box8145_4_gram3_left : Option (Grid 12) := box8145_4_gram3_leftRows.map Grid.ofRows
private theorem box8145_4_gram3_left_eq : splitChild? row8145Orientation.signs box8145_4_gram3_run0 0 0 5 6 (68107448517563) false = box8145_4_gram3_left := by decide +kernel

private def box8145_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram3_run0 0 0 5 6 (68107448517563) true).map Grid.toRows)
private def box8145_4_gram3_right : Option (Grid 12) := box8145_4_gram3_rightRows.map Grid.ofRows
private theorem box8145_4_gram3_right_eq : splitChild? row8145Orientation.signs box8145_4_gram3_run0 0 0 5 6 (68107448517563) true = box8145_4_gram3_right := by decide +kernel

private def box8145_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram3_left.bind (run row8145Orientation.signs 27 0xa651652151a621a661a5a184615465a2a4615461a265a1658165a1845164615465a2a162a45254618651a26581652165516465a2a265))).map Grid.toRows)
private def box8145_4_gram4_run0 : Option (Grid 12) := box8145_4_gram4_run0Rows.map Grid.ofRows
private theorem box8145_4_gram4_run0_eq : (box8145_4_gram3_left.bind (run row8145Orientation.signs 27 0xa651652151a621a661a5a184615465a2a4615461a265a1658165a1845164615465a2a162a45254618651a26581652165516465a2a265)) = box8145_4_gram4_run0 := by decide +kernel

private theorem box8145_4_gram4_run : box8145_4_gram3_left.bind (run row8145Orientation.signs 27 0xa651652151a621a661a5a184615465a2a4615461a265a1658165a1845164615465a2a162a45254618651a26581652165516465a2a265) = box8145_4_gram4_run0 :=
  box8145_4_gram4_run0_eq

def box8145_4_gram4 : Tree 12 := .close 27 0xa651652151a621a661a5a184615465a2a4615461a265a1658165a1845164615465a2a162a45254618651a26581652165516465a2a265
private theorem box8145_4_gram4_checked : box8145_4_gram4.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box8145_4_gram4_run (by decide +kernel)

private def box8145_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram3_right.bind (run row8145Orientation.signs 11 0x61a5a1846154a4615461a16581945164915461545461))).map Grid.toRows)
private def box8145_4_gram5_run0 : Option (Grid 12) := box8145_4_gram5_run0Rows.map Grid.ofRows
private theorem box8145_4_gram5_run0_eq : (box8145_4_gram3_right.bind (run row8145Orientation.signs 11 0x61a5a1846154a4615461a16581945164915461545461)) = box8145_4_gram5_run0 := by decide +kernel

private theorem box8145_4_gram5_run : box8145_4_gram3_right.bind (run row8145Orientation.signs 11 0x61a5a1846154a4615461a16581945164915461545461) = box8145_4_gram5_run0 :=
  box8145_4_gram5_run0_eq

def box8145_4_gram5 : Tree 12 := .close 11 0x61a5a1846154a4615461a16581945164915461545461
private theorem box8145_4_gram5_checked : box8145_4_gram5.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box8145_4_gram5_run (by decide +kernel)

def box8145_4_gram3 : Tree 12 := .split 11 0xa18486a9a4619641a195819491549142546192516521 5 6 (68107448517563) box8145_4_gram4 box8145_4_gram5
private theorem box8145_4_gram3_checked : box8145_4_gram3.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box8145_4_gram3_run box8145_4_gram3_left_eq box8145_4_gram3_right_eq box8145_4_gram4_checked box8145_4_gram5_checked

private theorem box8145_4_gram6_run : box8145_4_gram2_right.bind (run row8145Orientation.signs 0 0x0) = box8145_4_gram2_right :=
  run_from_zero row8145Orientation.signs 0 box8145_4_gram2_right

private def box8145_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram2_right 0 0 4 5 (83065933872042) false).map Grid.toRows)
private def box8145_4_gram6_left : Option (Grid 12) := box8145_4_gram6_leftRows.map Grid.ofRows
private theorem box8145_4_gram6_left_eq : splitChild? row8145Orientation.signs box8145_4_gram2_right 0 0 4 5 (83065933872042) false = box8145_4_gram6_left := by decide +kernel

private def box8145_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram2_right 0 0 4 5 (83065933872042) true).map Grid.toRows)
private def box8145_4_gram6_right : Option (Grid 12) := box8145_4_gram6_rightRows.map Grid.ofRows
private theorem box8145_4_gram6_right_eq : splitChild? row8145Orientation.signs box8145_4_gram2_right 0 0 4 5 (83065933872042) true = box8145_4_gram6_right := by decide +kernel

private theorem box8145_4_gram7_run : box8145_4_gram6_left.bind (run row8145Orientation.signs 0 0x0) = box8145_4_gram6_left :=
  run_from_zero row8145Orientation.signs 0 box8145_4_gram6_left

private def box8145_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram6_left 0 0 5 6 (64195575666551) false).map Grid.toRows)
private def box8145_4_gram7_left : Option (Grid 12) := box8145_4_gram7_leftRows.map Grid.ofRows
private theorem box8145_4_gram7_left_eq : splitChild? row8145Orientation.signs box8145_4_gram6_left 0 0 5 6 (64195575666551) false = box8145_4_gram7_left := by decide +kernel

private def box8145_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram6_left 0 0 5 6 (64195575666551) true).map Grid.toRows)
private def box8145_4_gram7_right : Option (Grid 12) := box8145_4_gram7_rightRows.map Grid.ofRows
private theorem box8145_4_gram7_right_eq : splitChild? row8145Orientation.signs box8145_4_gram6_left 0 0 5 6 (64195575666551) true = box8145_4_gram7_right := by decide +kernel

private def box8145_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram7_left.bind (run row8145Orientation.signs 9 0xa26565a2a26565a2a26565a2a26565a2a265))).map Grid.toRows)
private def box8145_4_gram8_run0 : Option (Grid 12) := box8145_4_gram8_run0Rows.map Grid.ofRows
private theorem box8145_4_gram8_run0_eq : (box8145_4_gram7_left.bind (run row8145Orientation.signs 9 0xa26565a2a26565a2a26565a2a26565a2a265)) = box8145_4_gram8_run0 := by decide +kernel

private theorem box8145_4_gram8_run : box8145_4_gram7_left.bind (run row8145Orientation.signs 9 0xa26565a2a26565a2a26565a2a26565a2a265) = box8145_4_gram8_run0 :=
  box8145_4_gram8_run0_eq

def box8145_4_gram8 : Tree 12 := .close 9 0xa26565a2a26565a2a26565a2a26565a2a265
private theorem box8145_4_gram8_checked : box8145_4_gram8.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box8145_4_gram8_run (by decide +kernel)

private def box8145_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram7_right.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_4_gram9_run0 : Option (Grid 12) := box8145_4_gram9_run0Rows.map Grid.ofRows
private theorem box8145_4_gram9_run0_eq : (box8145_4_gram7_right.bind (run row8145Orientation.signs 1 0xa265)) = box8145_4_gram9_run0 := by decide +kernel

private theorem box8145_4_gram9_run : box8145_4_gram7_right.bind (run row8145Orientation.signs 1 0xa265) = box8145_4_gram9_run0 :=
  box8145_4_gram9_run0_eq

private def box8145_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram9_run0 0 0 1 5 (15766255122785) false).map Grid.toRows)
private def box8145_4_gram9_left : Option (Grid 12) := box8145_4_gram9_leftRows.map Grid.ofRows
private theorem box8145_4_gram9_left_eq : splitChild? row8145Orientation.signs box8145_4_gram9_run0 0 0 1 5 (15766255122785) false = box8145_4_gram9_left := by decide +kernel

private def box8145_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram9_run0 0 0 1 5 (15766255122785) true).map Grid.toRows)
private def box8145_4_gram9_right : Option (Grid 12) := box8145_4_gram9_rightRows.map Grid.ofRows
private theorem box8145_4_gram9_right_eq : splitChild? row8145Orientation.signs box8145_4_gram9_run0 0 0 1 5 (15766255122785) true = box8145_4_gram9_right := by decide +kernel

private def box8145_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram9_left.bind (run row8145Orientation.signs 5 0xa461a16581949154a152))).map Grid.toRows)
private def box8145_4_gram10_run0 : Option (Grid 12) := box8145_4_gram10_run0Rows.map Grid.ofRows
private theorem box8145_4_gram10_run0_eq : (box8145_4_gram9_left.bind (run row8145Orientation.signs 5 0xa461a16581949154a152)) = box8145_4_gram10_run0 := by decide +kernel

private theorem box8145_4_gram10_run : box8145_4_gram9_left.bind (run row8145Orientation.signs 5 0xa461a16581949154a152) = box8145_4_gram10_run0 :=
  box8145_4_gram10_run0_eq

private def box8145_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram10_run0 0 0 4 5 (50485436899976) false).map Grid.toRows)
private def box8145_4_gram10_left : Option (Grid 12) := box8145_4_gram10_leftRows.map Grid.ofRows
private theorem box8145_4_gram10_left_eq : splitChild? row8145Orientation.signs box8145_4_gram10_run0 0 0 4 5 (50485436899976) false = box8145_4_gram10_left := by decide +kernel

private def box8145_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram10_run0 0 0 4 5 (50485436899976) true).map Grid.toRows)
private def box8145_4_gram10_right : Option (Grid 12) := box8145_4_gram10_rightRows.map Grid.ofRows
private theorem box8145_4_gram10_right_eq : splitChild? row8145Orientation.signs box8145_4_gram10_run0 0 0 4 5 (50485436899976) true = box8145_4_gram10_right := by decide +kernel

private def box8145_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram10_left.bind (run row8145Orientation.signs 3 0x86549154a452))).map Grid.toRows)
private def box8145_4_gram11_run0 : Option (Grid 12) := box8145_4_gram11_run0Rows.map Grid.ofRows
private theorem box8145_4_gram11_run0_eq : (box8145_4_gram10_left.bind (run row8145Orientation.signs 3 0x86549154a452)) = box8145_4_gram11_run0 := by decide +kernel

private theorem box8145_4_gram11_run : box8145_4_gram10_left.bind (run row8145Orientation.signs 3 0x86549154a452) = box8145_4_gram11_run0 :=
  box8145_4_gram11_run0_eq

private def box8145_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram11_run0 0 0 5 6 (87340893535872) false).map Grid.toRows)
private def box8145_4_gram11_left : Option (Grid 12) := box8145_4_gram11_leftRows.map Grid.ofRows
private theorem box8145_4_gram11_left_eq : splitChild? row8145Orientation.signs box8145_4_gram11_run0 0 0 5 6 (87340893535872) false = box8145_4_gram11_left := by decide +kernel

private def box8145_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram11_run0 0 0 5 6 (87340893535872) true).map Grid.toRows)
private def box8145_4_gram11_right : Option (Grid 12) := box8145_4_gram11_rightRows.map Grid.ofRows
private theorem box8145_4_gram11_right_eq : splitChild? row8145Orientation.signs box8145_4_gram11_run0 0 0 5 6 (87340893535872) true = box8145_4_gram11_right := by decide +kernel

private def box8145_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram11_left.bind (run row8145Orientation.signs 32 0x85a2856286a165a18651a251854182412130321085a981a651a621a682a561a5a1848654a95185412130321021a6a4658165a1848654a4528541a265a16581656154))).map Grid.toRows)
private def box8145_4_gram12_run0 : Option (Grid 12) := box8145_4_gram12_run0Rows.map Grid.ofRows
private theorem box8145_4_gram12_run0_eq : (box8145_4_gram11_left.bind (run row8145Orientation.signs 32 0x85a2856286a165a18651a251854182412130321085a981a651a621a682a561a5a1848654a95185412130321021a6a4658165a1848654a4528541a265a16581656154)) = box8145_4_gram12_run0 := by decide +kernel

private def box8145_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram12_run0.bind (run row8145Orientation.signs 1 0x85a2))).map Grid.toRows)
private def box8145_4_gram12_run32 : Option (Grid 12) := box8145_4_gram12_run32Rows.map Grid.ofRows
private theorem box8145_4_gram12_run32_eq : (box8145_4_gram12_run0.bind (run row8145Orientation.signs 1 0x85a2)) = box8145_4_gram12_run32 := by decide +kernel

private theorem box8145_4_gram12_run : box8145_4_gram11_left.bind (run row8145Orientation.signs 33 0x85a2856286a165a18651a251854182412130321085a981a651a621a682a561a5a1848654a95185412130321021a6a4658165a1848654a4528541a265a16581656154) = box8145_4_gram12_run32 :=
  run_from_eq row8145Orientation.signs 32 1 0x85a2856286a165a18651a251854182412130321085a981a651a621a682a561a5a1848654a95185412130321021a6a4658165a1848654a4528541a265a16581656154 box8145_4_gram12_run0_eq (box8145_4_gram12_run32_eq)

def box8145_4_gram12 : Tree 12 := .close 33 0x85a2856286a165a18651a251854182412130321085a981a651a621a682a561a5a1848654a95185412130321021a6a4658165a1848654a4528541a265a16581656154
private theorem box8145_4_gram12_checked : box8145_4_gram12.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box8145_4_gram12_run (by decide +kernel)

private def box8145_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram11_right.bind (run row8145Orientation.signs 6 0x61a5a184a465816586949654))).map Grid.toRows)
private def box8145_4_gram13_run0 : Option (Grid 12) := box8145_4_gram13_run0Rows.map Grid.ofRows
private theorem box8145_4_gram13_run0_eq : (box8145_4_gram11_right.bind (run row8145Orientation.signs 6 0x61a5a184a465816586949654)) = box8145_4_gram13_run0 := by decide +kernel

private theorem box8145_4_gram13_run : box8145_4_gram11_right.bind (run row8145Orientation.signs 6 0x61a5a184a465816586949654) = box8145_4_gram13_run0 :=
  box8145_4_gram13_run0_eq

def box8145_4_gram13 : Tree 12 := .close 6 0x61a5a184a465816586949654
private theorem box8145_4_gram13_checked : box8145_4_gram13.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box8145_4_gram13_run (by decide +kernel)

def box8145_4_gram11 : Tree 12 := .split 3 0x86549154a452 5 6 (87340893535872) box8145_4_gram12 box8145_4_gram13
private theorem box8145_4_gram11_checked : box8145_4_gram11.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box8145_4_gram11_run box8145_4_gram11_left_eq box8145_4_gram11_right_eq box8145_4_gram12_checked box8145_4_gram13_checked

private def box8145_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram10_right.bind (run row8145Orientation.signs 15 0x51a661a5a1848192a46182a6a165a18486549254915461542154a4526541))).map Grid.toRows)
private def box8145_4_gram14_run0 : Option (Grid 12) := box8145_4_gram14_run0Rows.map Grid.ofRows
private theorem box8145_4_gram14_run0_eq : (box8145_4_gram10_right.bind (run row8145Orientation.signs 15 0x51a661a5a1848192a46182a6a165a18486549254915461542154a4526541)) = box8145_4_gram14_run0 := by decide +kernel

private theorem box8145_4_gram14_run : box8145_4_gram10_right.bind (run row8145Orientation.signs 15 0x51a661a5a1848192a46182a6a165a18486549254915461542154a4526541) = box8145_4_gram14_run0 :=
  box8145_4_gram14_run0_eq

def box8145_4_gram14 : Tree 12 := .close 15 0x51a661a5a1848192a46182a6a165a18486549254915461542154a4526541
private theorem box8145_4_gram14_checked : box8145_4_gram14.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box8145_4_gram14_run (by decide +kernel)

def box8145_4_gram10 : Tree 12 := .split 5 0xa461a16581949154a152 4 5 (50485436899976) box8145_4_gram11 box8145_4_gram14
private theorem box8145_4_gram10_checked : box8145_4_gram10.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box8145_4_gram10_run box8145_4_gram10_left_eq box8145_4_gram10_right_eq box8145_4_gram11_checked box8145_4_gram14_checked

private def box8145_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram9_right.bind (run row8145Orientation.signs 4 0x213032102165a152))).map Grid.toRows)
private def box8145_4_gram15_run0 : Option (Grid 12) := box8145_4_gram15_run0Rows.map Grid.ofRows
private theorem box8145_4_gram15_run0_eq : (box8145_4_gram9_right.bind (run row8145Orientation.signs 4 0x213032102165a152)) = box8145_4_gram15_run0 := by decide +kernel

private theorem box8145_4_gram15_run : box8145_4_gram9_right.bind (run row8145Orientation.signs 4 0x213032102165a152) = box8145_4_gram15_run0 :=
  box8145_4_gram15_run0_eq

private def box8145_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram15_run0 0 0 4 5 (50485436899976) false).map Grid.toRows)
private def box8145_4_gram15_left : Option (Grid 12) := box8145_4_gram15_leftRows.map Grid.ofRows
private theorem box8145_4_gram15_left_eq : splitChild? row8145Orientation.signs box8145_4_gram15_run0 0 0 4 5 (50485436899976) false = box8145_4_gram15_left := by decide +kernel

private def box8145_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram15_run0 0 0 4 5 (50485436899976) true).map Grid.toRows)
private def box8145_4_gram15_right : Option (Grid 12) := box8145_4_gram15_rightRows.map Grid.ofRows
private theorem box8145_4_gram15_right_eq : splitChild? row8145Orientation.signs box8145_4_gram15_run0 0 0 4 5 (50485436899976) true = box8145_4_gram15_right := by decide +kernel

private def box8145_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram15_left.bind (run row8145Orientation.signs 8 0x4021321082a68654925491542154a452))).map Grid.toRows)
private def box8145_4_gram16_run0 : Option (Grid 12) := box8145_4_gram16_run0Rows.map Grid.ofRows
private theorem box8145_4_gram16_run0_eq : (box8145_4_gram15_left.bind (run row8145Orientation.signs 8 0x4021321082a68654925491542154a452)) = box8145_4_gram16_run0 := by decide +kernel

private theorem box8145_4_gram16_run : box8145_4_gram15_left.bind (run row8145Orientation.signs 8 0x4021321082a68654925491542154a452) = box8145_4_gram16_run0 :=
  box8145_4_gram16_run0_eq

private def box8145_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram16_run0 0 0 5 6 (87340893535872) false).map Grid.toRows)
private def box8145_4_gram16_left : Option (Grid 12) := box8145_4_gram16_leftRows.map Grid.ofRows
private theorem box8145_4_gram16_left_eq : splitChild? row8145Orientation.signs box8145_4_gram16_run0 0 0 5 6 (87340893535872) false = box8145_4_gram16_left := by decide +kernel

private def box8145_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram16_run0 0 0 5 6 (87340893535872) true).map Grid.toRows)
private def box8145_4_gram16_right : Option (Grid 12) := box8145_4_gram16_rightRows.map Grid.ofRows
private theorem box8145_4_gram16_right_eq : splitChild? row8145Orientation.signs box8145_4_gram16_run0 0 0 5 6 (87340893535872) true = box8145_4_gram16_right := by decide +kernel

private def box8145_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram16_left.bind (run row8145Orientation.signs 20 0x5042405150424051213050424051321050424051504240512130a465a45250424051a26521655042))).map Grid.toRows)
private def box8145_4_gram17_run0 : Option (Grid 12) := box8145_4_gram17_run0Rows.map Grid.ofRows
private theorem box8145_4_gram17_run0_eq : (box8145_4_gram16_left.bind (run row8145Orientation.signs 20 0x5042405150424051213050424051321050424051504240512130a465a45250424051a26521655042)) = box8145_4_gram17_run0 := by decide +kernel

private theorem box8145_4_gram17_run : box8145_4_gram16_left.bind (run row8145Orientation.signs 20 0x5042405150424051213050424051321050424051504240512130a465a45250424051a26521655042) = box8145_4_gram17_run0 :=
  box8145_4_gram17_run0_eq

private def box8145_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram17_run0 0 0 1 5 (34753135877824) false).map Grid.toRows)
private def box8145_4_gram17_left : Option (Grid 12) := box8145_4_gram17_leftRows.map Grid.ofRows
private theorem box8145_4_gram17_left_eq : splitChild? row8145Orientation.signs box8145_4_gram17_run0 0 0 1 5 (34753135877824) false = box8145_4_gram17_left := by decide +kernel

private def box8145_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram17_run0 0 0 1 5 (34753135877824) true).map Grid.toRows)
private def box8145_4_gram17_right : Option (Grid 12) := box8145_4_gram17_rightRows.map Grid.ofRows
private theorem box8145_4_gram17_right_eq : splitChild? row8145Orientation.signs box8145_4_gram17_run0 0 0 1 5 (34753135877824) true = box8145_4_gram17_right := by decide +kernel

private def box8145_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram17_left.bind (run row8145Orientation.signs 20 0x312021a661a5a1848152854182412130321082a521a58165a1848654854181658654854181656154))).map Grid.toRows)
private def box8145_4_gram18_run0 : Option (Grid 12) := box8145_4_gram18_run0Rows.map Grid.ofRows
private theorem box8145_4_gram18_run0_eq : (box8145_4_gram17_left.bind (run row8145Orientation.signs 20 0x312021a661a5a1848152854182412130321082a521a58165a1848654854181658654854181656154)) = box8145_4_gram18_run0 := by decide +kernel

private theorem box8145_4_gram18_run : box8145_4_gram17_left.bind (run row8145Orientation.signs 20 0x312021a661a5a1848152854182412130321082a521a58165a1848654854181658654854181656154) = box8145_4_gram18_run0 :=
  box8145_4_gram18_run0_eq

def box8145_4_gram18 : Tree 12 := .close 20 0x312021a661a5a1848152854182412130321082a521a58165a1848654854181658654854181656154
private theorem box8145_4_gram18_checked : box8145_4_gram18.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box8145_4_gram18_run (by decide +kernel)

private def box8145_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram17_right.bind (run row8145Orientation.signs 32 0xa18686a561a5a1848654a1526152a2518541a4502130321081a621a686a5a1848654a0625062a1528152605140518241a45085402130321082a5816586548043a06250626152834250424251605140518041854021304310321082a58043506283425042425160514051854021304310321082a68654804350626152834242516051405180418540213043103210804350626152834250424251605140518241804150212130431032105062615260514051213032102165615450424051))).map Grid.toRows)
private def box8145_4_gram19_run0 : Option (Grid 12) := box8145_4_gram19_run0Rows.map Grid.ofRows
private theorem box8145_4_gram19_run0_eq : (box8145_4_gram17_right.bind (run row8145Orientation.signs 32 0xa18686a561a5a1848654a1526152a2518541a4502130321081a621a686a5a1848654a0625062a1528152605140518241a45085402130321082a5816586548043a06250626152834250424251605140518041854021304310321082a58043506283425042425160514051854021304310321082a68654804350626152834242516051405180418540213043103210804350626152834250424251605140518241804150212130431032105062615260514051213032102165615450424051)) = box8145_4_gram19_run0 := by decide +kernel

private def box8145_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram19_run0.bind (run row8145Orientation.signs 32 0xa18686a561a5a1848654a1526152a2518541a4502130321081a621a686a5a1848654a0625062a1528152605140518241a45085402130321082a5816586548043a06250626152834250424251605140518041854021304310321082a58043506283425042425160514051854021304310321082a686548043506261528342))).map Grid.toRows)
private def box8145_4_gram19_run32 : Option (Grid 12) := box8145_4_gram19_run32Rows.map Grid.ofRows
private theorem box8145_4_gram19_run32_eq : (box8145_4_gram19_run0.bind (run row8145Orientation.signs 32 0xa18686a561a5a1848654a1526152a2518541a4502130321081a621a686a5a1848654a0625062a1528152605140518241a45085402130321082a5816586548043a06250626152834250424251605140518041854021304310321082a58043506283425042425160514051854021304310321082a686548043506261528342)) = box8145_4_gram19_run32 := by decide +kernel

private def box8145_4_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram19_run32.bind (run row8145Orientation.signs 31 0xa18686a561a5a1848654a1526152a2518541a4502130321081a621a686a5a1848654a0625062a1528152605140518241a45085402130321082a581658654))).map Grid.toRows)
private def box8145_4_gram19_run64 : Option (Grid 12) := box8145_4_gram19_run64Rows.map Grid.ofRows
private theorem box8145_4_gram19_run64_eq : (box8145_4_gram19_run32.bind (run row8145Orientation.signs 31 0xa18686a561a5a1848654a1526152a2518541a4502130321081a621a686a5a1848654a0625062a1528152605140518241a45085402130321082a581658654)) = box8145_4_gram19_run64 := by decide +kernel

private theorem box8145_4_gram19_run : box8145_4_gram17_right.bind (run row8145Orientation.signs 95 0xa18686a561a5a1848654a1526152a2518541a4502130321081a621a686a5a1848654a0625062a1528152605140518241a45085402130321082a5816586548043a06250626152834250424251605140518041854021304310321082a58043506283425042425160514051854021304310321082a68654804350626152834242516051405180418540213043103210804350626152834250424251605140518241804150212130431032105062615260514051213032102165615450424051) = box8145_4_gram19_run64 :=
  run_from_eq row8145Orientation.signs 32 63 0xa18686a561a5a1848654a1526152a2518541a4502130321081a621a686a5a1848654a0625062a1528152605140518241a45085402130321082a5816586548043a06250626152834250424251605140518041854021304310321082a58043506283425042425160514051854021304310321082a68654804350626152834242516051405180418540213043103210804350626152834250424251605140518241804150212130431032105062615260514051213032102165615450424051 box8145_4_gram19_run0_eq (run_from_eq row8145Orientation.signs 32 31 0xa18686a561a5a1848654a1526152a2518541a4502130321081a621a686a5a1848654a0625062a1528152605140518241a45085402130321082a5816586548043a06250626152834250424251605140518041854021304310321082a58043506283425042425160514051854021304310321082a686548043506261528342 box8145_4_gram19_run32_eq (box8145_4_gram19_run64_eq))

def box8145_4_gram19 : Tree 12 := .close 95 0xa18686a561a5a1848654a1526152a2518541a4502130321081a621a686a5a1848654a0625062a1528152605140518241a45085402130321082a5816586548043a06250626152834250424251605140518041854021304310321082a58043506283425042425160514051854021304310321082a68654804350626152834242516051405180418540213043103210804350626152834250424251605140518241804150212130431032105062615260514051213032102165615450424051
private theorem box8145_4_gram19_checked : box8145_4_gram19.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box8145_4_gram19_run (by decide +kernel)

def box8145_4_gram17 : Tree 12 := .split 20 0x5042405150424051213050424051321050424051504240512130a465a45250424051a26521655042 1 5 (34753135877824) box8145_4_gram18 box8145_4_gram19
private theorem box8145_4_gram17_checked : box8145_4_gram17.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box8145_4_gram17_run box8145_4_gram17_left_eq box8145_4_gram17_right_eq box8145_4_gram18_checked box8145_4_gram19_checked

private def box8145_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram16_right.bind (run row8145Orientation.signs 23 0x85a2a261854182412130321081a621a6a165a1848192615282412130321082a642a6a465a2652165869496542130))).map Grid.toRows)
private def box8145_4_gram20_run0 : Option (Grid 12) := box8145_4_gram20_run0Rows.map Grid.ofRows
private theorem box8145_4_gram20_run0_eq : (box8145_4_gram16_right.bind (run row8145Orientation.signs 23 0x85a2a261854182412130321081a621a6a165a1848192615282412130321082a642a6a465a2652165869496542130)) = box8145_4_gram20_run0 := by decide +kernel

private theorem box8145_4_gram20_run : box8145_4_gram16_right.bind (run row8145Orientation.signs 23 0x85a2a261854182412130321081a621a6a165a1848192615282412130321082a642a6a465a2652165869496542130) = box8145_4_gram20_run0 :=
  box8145_4_gram20_run0_eq

def box8145_4_gram20 : Tree 12 := .close 23 0x85a2a261854182412130321081a621a6a165a1848192615282412130321082a642a6a465a2652165869496542130
private theorem box8145_4_gram20_checked : box8145_4_gram20.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box8145_4_gram20_run (by decide +kernel)

def box8145_4_gram16 : Tree 12 := .split 8 0x4021321082a68654925491542154a452 5 6 (87340893535872) box8145_4_gram17 box8145_4_gram20
private theorem box8145_4_gram16_checked : box8145_4_gram16.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box8145_4_gram16_run box8145_4_gram16_left_eq box8145_4_gram16_right_eq box8145_4_gram17_checked box8145_4_gram20_checked

private def box8145_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram15_right.bind (run row8145Orientation.signs 32 0x61a8a19886a5a184a15285428142a461a2612130321082a686a5a184618421848654a1528542a46185412130321082a686a5a1842184a152854281428691a461854182412130321082a681a6a1842184819286918291a4612130321082a6a18481928691a461964182a6a165819496548654925491546154a452))).map Grid.toRows)
private def box8145_4_gram21_run0 : Option (Grid 12) := box8145_4_gram21_run0Rows.map Grid.ofRows
private theorem box8145_4_gram21_run0_eq : (box8145_4_gram15_right.bind (run row8145Orientation.signs 32 0x61a8a19886a5a184a15285428142a461a2612130321082a686a5a184618421848654a1528542a46185412130321082a686a5a1842184a152854281428691a461854182412130321082a681a6a1842184819286918291a4612130321082a6a18481928691a461964182a6a165819496548654925491546154a452)) = box8145_4_gram21_run0 := by decide +kernel

private def box8145_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram21_run0.bind (run row8145Orientation.signs 29 0x61a8a19886a5a184a15285428142a461a2612130321082a686a5a184618421848654a1528542a46185412130321082a686a5a1842184a1528542))).map Grid.toRows)
private def box8145_4_gram21_run32 : Option (Grid 12) := box8145_4_gram21_run32Rows.map Grid.ofRows
private theorem box8145_4_gram21_run32_eq : (box8145_4_gram21_run0.bind (run row8145Orientation.signs 29 0x61a8a19886a5a184a15285428142a461a2612130321082a686a5a184618421848654a1528542a46185412130321082a686a5a1842184a1528542)) = box8145_4_gram21_run32 := by decide +kernel

private theorem box8145_4_gram21_run : box8145_4_gram15_right.bind (run row8145Orientation.signs 61 0x61a8a19886a5a184a15285428142a461a2612130321082a686a5a184618421848654a1528542a46185412130321082a686a5a1842184a152854281428691a461854182412130321082a681a6a1842184819286918291a4612130321082a6a18481928691a461964182a6a165819496548654925491546154a452) = box8145_4_gram21_run32 :=
  run_from_eq row8145Orientation.signs 32 29 0x61a8a19886a5a184a15285428142a461a2612130321082a686a5a184618421848654a1528542a46185412130321082a686a5a1842184a152854281428691a461854182412130321082a681a6a1842184819286918291a4612130321082a6a18481928691a461964182a6a165819496548654925491546154a452 box8145_4_gram21_run0_eq (box8145_4_gram21_run32_eq)

def box8145_4_gram21 : Tree 12 := .close 61 0x61a8a19886a5a184a15285428142a461a2612130321082a686a5a184618421848654a1528542a46185412130321082a686a5a1842184a152854281428691a461854182412130321082a681a6a1842184819286918291a4612130321082a6a18481928691a461964182a6a165819496548654925491546154a452
private theorem box8145_4_gram21_checked : box8145_4_gram21.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box8145_4_gram21_run (by decide +kernel)

def box8145_4_gram15 : Tree 12 := .split 4 0x213032102165a152 4 5 (50485436899976) box8145_4_gram16 box8145_4_gram21
private theorem box8145_4_gram15_checked : box8145_4_gram15.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box8145_4_gram15_run box8145_4_gram15_left_eq box8145_4_gram15_right_eq box8145_4_gram16_checked box8145_4_gram21_checked

def box8145_4_gram9 : Tree 12 := .split 1 0xa265 1 5 (15766255122785) box8145_4_gram10 box8145_4_gram15
private theorem box8145_4_gram9_checked : box8145_4_gram9.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box8145_4_gram9_run box8145_4_gram9_left_eq box8145_4_gram9_right_eq box8145_4_gram10_checked box8145_4_gram15_checked

def box8145_4_gram7 : Tree 12 := .split 0 0x0 5 6 (64195575666551) box8145_4_gram8 box8145_4_gram9
private theorem box8145_4_gram7_checked : box8145_4_gram7.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box8145_4_gram7_run box8145_4_gram7_left_eq box8145_4_gram7_right_eq box8145_4_gram8_checked box8145_4_gram9_checked

private def box8145_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram6_right.bind (run row8145Orientation.signs 4 0xa1526541a2655164))).map Grid.toRows)
private def box8145_4_gram22_run0 : Option (Grid 12) := box8145_4_gram22_run0Rows.map Grid.ofRows
private theorem box8145_4_gram22_run0_eq : (box8145_4_gram6_right.bind (run row8145Orientation.signs 4 0xa1526541a2655164)) = box8145_4_gram22_run0 := by decide +kernel

private theorem box8145_4_gram22_run : box8145_4_gram6_right.bind (run row8145Orientation.signs 4 0xa1526541a2655164) = box8145_4_gram22_run0 :=
  box8145_4_gram22_run0_eq

private def box8145_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram22_run0 0 0 5 6 (56009978257687) false).map Grid.toRows)
private def box8145_4_gram22_left : Option (Grid 12) := box8145_4_gram22_leftRows.map Grid.ofRows
private theorem box8145_4_gram22_left_eq : splitChild? row8145Orientation.signs box8145_4_gram22_run0 0 0 5 6 (56009978257687) false = box8145_4_gram22_left := by decide +kernel

private def box8145_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram22_run0 0 0 5 6 (56009978257687) true).map Grid.toRows)
private def box8145_4_gram22_right : Option (Grid 12) := box8145_4_gram22_rightRows.map Grid.ofRows
private theorem box8145_4_gram22_right_eq : splitChild? row8145Orientation.signs box8145_4_gram22_run0 0 0 5 6 (56009978257687) true = box8145_4_gram22_right := by decide +kernel

private def box8145_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram22_left.bind (run row8145Orientation.signs 1 0xa652))).map Grid.toRows)
private def box8145_4_gram23_run0 : Option (Grid 12) := box8145_4_gram23_run0Rows.map Grid.ofRows
private theorem box8145_4_gram23_run0_eq : (box8145_4_gram22_left.bind (run row8145Orientation.signs 1 0xa652)) = box8145_4_gram23_run0 := by decide +kernel

private theorem box8145_4_gram23_run : box8145_4_gram22_left.bind (run row8145Orientation.signs 1 0xa652) = box8145_4_gram23_run0 :=
  box8145_4_gram23_run0_eq

def box8145_4_gram23 : Tree 12 := .close 1 0xa652
private theorem box8145_4_gram23_checked : box8145_4_gram23.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box8145_4_gram23_run (by decide +kernel)

private def box8145_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram22_right.bind (run row8145Orientation.signs 32 0xa184a482a452a1528291a2519251425121303210a19882a681a621a6a165a1849154615421548192a45291428691a461546196516541219882a6a265a1658194516486549254915461545461))).map Grid.toRows)
private def box8145_4_gram24_run0 : Option (Grid 12) := box8145_4_gram24_run0Rows.map Grid.ofRows
private theorem box8145_4_gram24_run0_eq : (box8145_4_gram22_right.bind (run row8145Orientation.signs 32 0xa184a482a452a1528291a2519251425121303210a19882a681a621a6a165a1849154615421548192a45291428691a461546196516541219882a6a265a1658194516486549254915461545461)) = box8145_4_gram24_run0 := by decide +kernel

private def box8145_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram24_run0.bind (run row8145Orientation.signs 6 0xa184a482a452a1528291a251))).map Grid.toRows)
private def box8145_4_gram24_run32 : Option (Grid 12) := box8145_4_gram24_run32Rows.map Grid.ofRows
private theorem box8145_4_gram24_run32_eq : (box8145_4_gram24_run0.bind (run row8145Orientation.signs 6 0xa184a482a452a1528291a251)) = box8145_4_gram24_run32 := by decide +kernel

private theorem box8145_4_gram24_run : box8145_4_gram22_right.bind (run row8145Orientation.signs 38 0xa184a482a452a1528291a2519251425121303210a19882a681a621a6a165a1849154615421548192a45291428691a461546196516541219882a6a265a1658194516486549254915461545461) = box8145_4_gram24_run32 :=
  run_from_eq row8145Orientation.signs 32 6 0xa184a482a452a1528291a2519251425121303210a19882a681a621a6a165a1849154615421548192a45291428691a461546196516541219882a6a265a1658194516486549254915461545461 box8145_4_gram24_run0_eq (box8145_4_gram24_run32_eq)

def box8145_4_gram24 : Tree 12 := .close 38 0xa184a482a452a1528291a2519251425121303210a19882a681a621a6a165a1849154615421548192a45291428691a461546196516541219882a6a265a1658194516486549254915461545461
private theorem box8145_4_gram24_checked : box8145_4_gram24.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box8145_4_gram24_run (by decide +kernel)

def box8145_4_gram22 : Tree 12 := .split 4 0xa1526541a2655164 5 6 (56009978257687) box8145_4_gram23 box8145_4_gram24
private theorem box8145_4_gram22_checked : box8145_4_gram22.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box8145_4_gram22_run box8145_4_gram22_left_eq box8145_4_gram22_right_eq box8145_4_gram23_checked box8145_4_gram24_checked

def box8145_4_gram6 : Tree 12 := .split 0 0x0 4 5 (83065933872042) box8145_4_gram7 box8145_4_gram22
private theorem box8145_4_gram6_checked : box8145_4_gram6.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box8145_4_gram6_run box8145_4_gram6_left_eq box8145_4_gram6_right_eq box8145_4_gram7_checked box8145_4_gram22_checked

def box8145_4_gram2 : Tree 12 := .split 0 0x0 1 5 (-22207506387293) box8145_4_gram3 box8145_4_gram6
private theorem box8145_4_gram2_checked : box8145_4_gram2.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box8145_4_gram2_run box8145_4_gram2_left_eq box8145_4_gram2_right_eq box8145_4_gram3_checked box8145_4_gram6_checked

private def box8145_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram1_right.bind (run row8145Orientation.signs 8 0xa195b194916496545461a4b8b4655164))).map Grid.toRows)
private def box8145_4_gram25_run0 : Option (Grid 12) := box8145_4_gram25_run0Rows.map Grid.ofRows
private theorem box8145_4_gram25_run0_eq : (box8145_4_gram1_right.bind (run row8145Orientation.signs 8 0xa195b194916496545461a4b8b4655164)) = box8145_4_gram25_run0 := by decide +kernel

private theorem box8145_4_gram25_run : box8145_4_gram1_right.bind (run row8145Orientation.signs 8 0xa195b194916496545461a4b8b4655164) = box8145_4_gram25_run0 :=
  box8145_4_gram25_run0_eq

private def box8145_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram25_run0 0 0 1 5 (15903895062786) false).map Grid.toRows)
private def box8145_4_gram25_left : Option (Grid 12) := box8145_4_gram25_leftRows.map Grid.ofRows
private theorem box8145_4_gram25_left_eq : splitChild? row8145Orientation.signs box8145_4_gram25_run0 0 0 1 5 (15903895062786) false = box8145_4_gram25_left := by decide +kernel

private def box8145_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram25_run0 0 0 1 5 (15903895062786) true).map Grid.toRows)
private def box8145_4_gram25_right : Option (Grid 12) := box8145_4_gram25_rightRows.map Grid.ofRows
private theorem box8145_4_gram25_right_eq : splitChild? row8145Orientation.signs box8145_4_gram25_run0 0 0 1 5 (15903895062786) true = box8145_4_gram25_right := by decide +kernel

private def box8145_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram25_left.bind (run row8145Orientation.signs 9 0x61a5a184a46181b5a165b1646154b5616541))).map Grid.toRows)
private def box8145_4_gram26_run0 : Option (Grid 12) := box8145_4_gram26_run0Rows.map Grid.ofRows
private theorem box8145_4_gram26_run0_eq : (box8145_4_gram25_left.bind (run row8145Orientation.signs 9 0x61a5a184a46181b5a165b1646154b5616541)) = box8145_4_gram26_run0 := by decide +kernel

private theorem box8145_4_gram26_run : box8145_4_gram25_left.bind (run row8145Orientation.signs 9 0x61a5a184a46181b5a165b1646154b5616541) = box8145_4_gram26_run0 :=
  box8145_4_gram26_run0_eq

def box8145_4_gram26 : Tree 12 := .close 9 0x61a5a184a46181b5a165b1646154b5616541
private theorem box8145_4_gram26_checked : box8145_4_gram26.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box8145_4_gram26_run (by decide +kernel)

private def box8145_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram25_right.bind (run row8145Orientation.signs 12 0x81b5431085b9a184b56181b5b154b5618654b15454616541))).map Grid.toRows)
private def box8145_4_gram27_run0 : Option (Grid 12) := box8145_4_gram27_run0Rows.map Grid.ofRows
private theorem box8145_4_gram27_run0_eq : (box8145_4_gram25_right.bind (run row8145Orientation.signs 12 0x81b5431085b9a184b56181b5b154b5618654b15454616541)) = box8145_4_gram27_run0 := by decide +kernel

private theorem box8145_4_gram27_run : box8145_4_gram25_right.bind (run row8145Orientation.signs 12 0x81b5431085b9a184b56181b5b154b5618654b15454616541) = box8145_4_gram27_run0 :=
  box8145_4_gram27_run0_eq

private def box8145_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram27_run0 0 0 5 6 (144804682017546) false).map Grid.toRows)
private def box8145_4_gram27_left : Option (Grid 12) := box8145_4_gram27_leftRows.map Grid.ofRows
private theorem box8145_4_gram27_left_eq : splitChild? row8145Orientation.signs box8145_4_gram27_run0 0 0 5 6 (144804682017546) false = box8145_4_gram27_left := by decide +kernel

private def box8145_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_4_gram27_run0 0 0 5 6 (144804682017546) true).map Grid.toRows)
private def box8145_4_gram27_right : Option (Grid 12) := box8145_4_gram27_rightRows.map Grid.ofRows
private theorem box8145_4_gram27_right_eq : splitChild? row8145Orientation.signs box8145_4_gram27_run0 0 0 5 6 (144804682017546) true = box8145_4_gram27_right := by decide +kernel

private def box8145_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram27_left.bind (run row8145Orientation.signs 16 0x61a5a18481434382516261528342a461824143212130321082a6a265a1652165))).map Grid.toRows)
private def box8145_4_gram28_run0 : Option (Grid 12) := box8145_4_gram28_run0Rows.map Grid.ofRows
private theorem box8145_4_gram28_run0_eq : (box8145_4_gram27_left.bind (run row8145Orientation.signs 16 0x61a5a18481434382516261528342a461824143212130321082a6a265a1652165)) = box8145_4_gram28_run0 := by decide +kernel

private theorem box8145_4_gram28_run : box8145_4_gram27_left.bind (run row8145Orientation.signs 16 0x61a5a18481434382516261528342a461824143212130321082a6a265a1652165) = box8145_4_gram28_run0 :=
  box8145_4_gram28_run0_eq

def box8145_4_gram28 : Tree 12 := .close 16 0x61a5a18481434382516261528342a461824143212130321082a6a265a1652165
private theorem box8145_4_gram28_checked : box8145_4_gram28.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box8145_4_gram28_run (by decide +kernel)

private def box8145_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_4_gram27_right.bind (run row8145Orientation.signs 4 0x6521213032102165))).map Grid.toRows)
private def box8145_4_gram29_run0 : Option (Grid 12) := box8145_4_gram29_run0Rows.map Grid.ofRows
private theorem box8145_4_gram29_run0_eq : (box8145_4_gram27_right.bind (run row8145Orientation.signs 4 0x6521213032102165)) = box8145_4_gram29_run0 := by decide +kernel

private theorem box8145_4_gram29_run : box8145_4_gram27_right.bind (run row8145Orientation.signs 4 0x6521213032102165) = box8145_4_gram29_run0 :=
  box8145_4_gram29_run0_eq

def box8145_4_gram29 : Tree 12 := .close 4 0x6521213032102165
private theorem box8145_4_gram29_checked : box8145_4_gram29.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box8145_4_gram29_run (by decide +kernel)

def box8145_4_gram27 : Tree 12 := .split 12 0x81b5431085b9a184b56181b5b154b5618654b15454616541 5 6 (144804682017546) box8145_4_gram28 box8145_4_gram29
private theorem box8145_4_gram27_checked : box8145_4_gram27.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box8145_4_gram27_run box8145_4_gram27_left_eq box8145_4_gram27_right_eq box8145_4_gram28_checked box8145_4_gram29_checked

def box8145_4_gram25 : Tree 12 := .split 8 0xa195b194916496545461a4b8b4655164 1 5 (15903895062786) box8145_4_gram26 box8145_4_gram27
private theorem box8145_4_gram25_checked : box8145_4_gram25.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box8145_4_gram25_run box8145_4_gram25_left_eq box8145_4_gram25_right_eq box8145_4_gram26_checked box8145_4_gram27_checked

def box8145_4_gram1 : Tree 12 := .split 0 0x0 5 6 (110486211405193) box8145_4_gram2 box8145_4_gram25
theorem box8145_4_gram1_checked : box8145_4_gram1.checkToFrom row8145Orientation.signs (fun _ => false) box8145_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box8145_4_gram1_run box8145_4_gram1_left_eq box8145_4_gram1_right_eq box8145_4_gram2_checked box8145_4_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

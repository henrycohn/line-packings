module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13218 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13218_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13218Pattern row13218Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box13218_9_start : Option (Grid 12) := box13218_9_startRows.map Grid.ofRows
private theorem box13218_9_start_eq : (some (angleStart row13218Pattern row13218Cuts (207112806300908, 207482242207841))) = box13218_9_start := by decide +kernel

private def box13218_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_start.bind (run row13218Orientation.signs 9 0x91b22130326042b98496b295829564a3a063))).map Grid.toRows)
private def box13218_9_gram0_run0 : Option (Grid 12) := box13218_9_gram0_run0Rows.map Grid.ofRows
private theorem box13218_9_gram0_run0_eq : (box13218_9_start.bind (run row13218Orientation.signs 9 0x91b22130326042b98496b295829564a3a063)) = box13218_9_gram0_run0 := by decide +kernel

private theorem box13218_9_gram0_run : box13218_9_start.bind (run row13218Orientation.signs 9 0x91b22130326042b98496b295829564a3a063) = box13218_9_gram0_run0 :=
  box13218_9_gram0_run0_eq

private def box13218_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram0_run0 0 0 1 8 (117528569079968) false).map Grid.toRows)
private def box13218_9_gram0_left : Option (Grid 12) := box13218_9_gram0_leftRows.map Grid.ofRows
private theorem box13218_9_gram0_left_eq : splitChild? row13218Orientation.signs box13218_9_gram0_run0 0 0 1 8 (117528569079968) false = box13218_9_gram0_left := by decide +kernel

private def box13218_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram0_run0 0 0 1 8 (117528569079968) true).map Grid.toRows)
private def box13218_9_gram0_right : Option (Grid 12) := box13218_9_gram0_rightRows.map Grid.ofRows
private theorem box13218_9_gram0_right_eq : splitChild? row13218Orientation.signs box13218_9_gram0_run0 0 0 1 8 (117528569079968) true = box13218_9_gram0_right := by decide +kernel

private theorem box13218_9_gram1_run : box13218_9_gram0_left.bind (run row13218Orientation.signs 0 0x0) = box13218_9_gram0_left :=
  run_from_zero row13218Orientation.signs 0 box13218_9_gram0_left

private def box13218_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram0_left 0 0 1 9 (132042123112956) false).map Grid.toRows)
private def box13218_9_gram1_left : Option (Grid 12) := box13218_9_gram1_leftRows.map Grid.ofRows
private theorem box13218_9_gram1_left_eq : splitChild? row13218Orientation.signs box13218_9_gram0_left 0 0 1 9 (132042123112956) false = box13218_9_gram1_left := by decide +kernel

private def box13218_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram0_left 0 0 1 9 (132042123112956) true).map Grid.toRows)
private def box13218_9_gram1_right : Option (Grid 12) := box13218_9_gram1_rightRows.map Grid.ofRows
private theorem box13218_9_gram1_right_eq : splitChild? row13218Orientation.signs box13218_9_gram0_left 0 0 1 9 (132042123112956) true = box13218_9_gram1_right := by decide +kernel

private def box13218_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192))).map Grid.toRows)
private def box13218_9_gram2_run0 : Option (Grid 12) := box13218_9_gram2_run0Rows.map Grid.ofRows
private theorem box13218_9_gram2_run0_eq : (box13218_9_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192)) = box13218_9_gram2_run0 := by decide +kernel

private theorem box13218_9_gram2_run : box13218_9_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192) = box13218_9_gram2_run0 :=
  box13218_9_gram2_run0_eq

def box13218_9_gram2 : Tree 12 := .close 3 0x312021b9b192
private theorem box13218_9_gram2_checked : box13218_9_gram2.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box13218_9_gram2_run (by decide +kernel)

private theorem box13218_9_gram3_run : box13218_9_gram1_right.bind (run row13218Orientation.signs 0 0x0) = box13218_9_gram1_right :=
  run_from_zero row13218Orientation.signs 0 box13218_9_gram1_right

private def box13218_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram1_right 0 0 1 8 (72551732516032) false).map Grid.toRows)
private def box13218_9_gram3_left : Option (Grid 12) := box13218_9_gram3_leftRows.map Grid.ofRows
private theorem box13218_9_gram3_left_eq : splitChild? row13218Orientation.signs box13218_9_gram1_right 0 0 1 8 (72551732516032) false = box13218_9_gram3_left := by decide +kernel

private def box13218_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram1_right 0 0 1 8 (72551732516032) true).map Grid.toRows)
private def box13218_9_gram3_right : Option (Grid 12) := box13218_9_gram3_rightRows.map Grid.ofRows
private theorem box13218_9_gram3_right_eq : splitChild? row13218Orientation.signs box13218_9_gram1_right 0 0 1 8 (72551732516032) true = box13218_9_gram3_right := by decide +kernel

private def box13218_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram3_left.bind (run row13218Orientation.signs 17 0x9184843132604310403143106098603290414031431040316183a381938143819081))).map Grid.toRows)
private def box13218_9_gram4_run0 : Option (Grid 12) := box13218_9_gram4_run0Rows.map Grid.ofRows
private theorem box13218_9_gram4_run0_eq : (box13218_9_gram3_left.bind (run row13218Orientation.signs 17 0x9184843132604310403143106098603290414031431040316183a381938143819081)) = box13218_9_gram4_run0 := by decide +kernel

private theorem box13218_9_gram4_run : box13218_9_gram3_left.bind (run row13218Orientation.signs 17 0x9184843132604310403143106098603290414031431040316183a381938143819081) = box13218_9_gram4_run0 :=
  box13218_9_gram4_run0_eq

private def box13218_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram4_run0 0 0 1 9 (167147953179168) false).map Grid.toRows)
private def box13218_9_gram4_left : Option (Grid 12) := box13218_9_gram4_leftRows.map Grid.ofRows
private theorem box13218_9_gram4_left_eq : splitChild? row13218Orientation.signs box13218_9_gram4_run0 0 0 1 9 (167147953179168) false = box13218_9_gram4_left := by decide +kernel

private def box13218_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram4_run0 0 0 1 9 (167147953179168) true).map Grid.toRows)
private def box13218_9_gram4_right : Option (Grid 12) := box13218_9_gram4_rightRows.map Grid.ofRows
private theorem box13218_9_gram4_right_eq : splitChild? row13218Orientation.signs box13218_9_gram4_run0 0 0 1 9 (167147953179168) true = box13218_9_gram4_right := by decide +kernel

private def box13218_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram4_left.bind (run row13218Orientation.signs 15 0x62a1a261a23121306120321021b961986098a194b1926032a98190412130))).map Grid.toRows)
private def box13218_9_gram5_run0 : Option (Grid 12) := box13218_9_gram5_run0Rows.map Grid.ofRows
private theorem box13218_9_gram5_run0_eq : (box13218_9_gram4_left.bind (run row13218Orientation.signs 15 0x62a1a261a23121306120321021b961986098a194b1926032a98190412130)) = box13218_9_gram5_run0 := by decide +kernel

private theorem box13218_9_gram5_run : box13218_9_gram4_left.bind (run row13218Orientation.signs 15 0x62a1a261a23121306120321021b961986098a194b1926032a98190412130) = box13218_9_gram5_run0 :=
  box13218_9_gram5_run0_eq

def box13218_9_gram5 : Tree 12 := .close 15 0x62a1a261a23121306120321021b961986098a194b1926032a98190412130
private theorem box13218_9_gram5_checked : box13218_9_gram5.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box13218_9_gram5_run (by decide +kernel)

private def box13218_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram4_right.bind (run row13218Orientation.signs 32 0x326121306120321021a6a1848490a230613021306098a0846032a381408190318490326060988194a18491848073876360327081408187319031849032606398609881949184603284919381908190314031))).map Grid.toRows)
private def box13218_9_gram6_run0 : Option (Grid 12) := box13218_9_gram6_run0Rows.map Grid.ofRows
private theorem box13218_9_gram6_run0_eq : (box13218_9_gram4_right.bind (run row13218Orientation.signs 32 0x326121306120321021a6a1848490a230613021306098a0846032a381408190318490326060988194a18491848073876360327081408187319031849032606398609881949184603284919381908190314031)) = box13218_9_gram6_run0 := by decide +kernel

private def box13218_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram6_run0.bind (run row13218Orientation.signs 9 0x326121306120321021a6a1848490a2306130))).map Grid.toRows)
private def box13218_9_gram6_run32 : Option (Grid 12) := box13218_9_gram6_run32Rows.map Grid.ofRows
private theorem box13218_9_gram6_run32_eq : (box13218_9_gram6_run0.bind (run row13218Orientation.signs 9 0x326121306120321021a6a1848490a2306130)) = box13218_9_gram6_run32 := by decide +kernel

private theorem box13218_9_gram6_run : box13218_9_gram4_right.bind (run row13218Orientation.signs 41 0x326121306120321021a6a1848490a230613021306098a0846032a381408190318490326060988194a18491848073876360327081408187319031849032606398609881949184603284919381908190314031) = box13218_9_gram6_run32 :=
  run_from_eq row13218Orientation.signs 32 9 0x326121306120321021a6a1848490a230613021306098a0846032a381408190318490326060988194a18491848073876360327081408187319031849032606398609881949184603284919381908190314031 box13218_9_gram6_run0_eq (box13218_9_gram6_run32_eq)

def box13218_9_gram6 : Tree 12 := .close 41 0x326121306120321021a6a1848490a230613021306098a0846032a381408190318490326060988194a18491848073876360327081408187319031849032606398609881949184603284919381908190314031
private theorem box13218_9_gram6_checked : box13218_9_gram6.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box13218_9_gram6_run (by decide +kernel)

def box13218_9_gram4 : Tree 12 := .split 17 0x9184843132604310403143106098603290414031431040316183a381938143819081 1 9 (167147953179168) box13218_9_gram5 box13218_9_gram6
private theorem box13218_9_gram4_checked : box13218_9_gram4.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box13218_9_gram4_run box13218_9_gram4_left_eq box13218_9_gram4_right_eq box13218_9_gram5_checked box13218_9_gram6_checked

private def box13218_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram3_right.bind (run row13218Orientation.signs 4 0x2130326060328031))).map Grid.toRows)
private def box13218_9_gram7_run0 : Option (Grid 12) := box13218_9_gram7_run0Rows.map Grid.ofRows
private theorem box13218_9_gram7_run0_eq : (box13218_9_gram3_right.bind (run row13218Orientation.signs 4 0x2130326060328031)) = box13218_9_gram7_run0 := by decide +kernel

private theorem box13218_9_gram7_run : box13218_9_gram3_right.bind (run row13218Orientation.signs 4 0x2130326060328031) = box13218_9_gram7_run0 :=
  box13218_9_gram7_run0_eq

private def box13218_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram7_run0 0 0 1 9 (169762182660398) false).map Grid.toRows)
private def box13218_9_gram7_left : Option (Grid 12) := box13218_9_gram7_leftRows.map Grid.ofRows
private theorem box13218_9_gram7_left_eq : splitChild? row13218Orientation.signs box13218_9_gram7_run0 0 0 1 9 (169762182660398) false = box13218_9_gram7_left := by decide +kernel

private def box13218_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram7_run0 0 0 1 9 (169762182660398) true).map Grid.toRows)
private def box13218_9_gram7_right : Option (Grid 12) := box13218_9_gram7_rightRows.map Grid.ofRows
private theorem box13218_9_gram7_right_eq : splitChild? row13218Orientation.signs box13218_9_gram7_run0 0 0 1 9 (169762182660398) true = box13218_9_gram7_right := by decide +kernel

private def box13218_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram7_left.bind (run row13218Orientation.signs 8 0x109890b5b052b041b192509290819031))).map Grid.toRows)
private def box13218_9_gram8_run0 : Option (Grid 12) := box13218_9_gram8_run0Rows.map Grid.ofRows
private theorem box13218_9_gram8_run0_eq : (box13218_9_gram7_left.bind (run row13218Orientation.signs 8 0x109890b5b052b041b192509290819031)) = box13218_9_gram8_run0 := by decide +kernel

private theorem box13218_9_gram8_run : box13218_9_gram7_left.bind (run row13218Orientation.signs 8 0x109890b5b052b041b192509290819031) = box13218_9_gram8_run0 :=
  box13218_9_gram8_run0_eq

def box13218_9_gram8 : Tree 12 := .close 8 0x109890b5b052b041b192509290819031
private theorem box13218_9_gram8_checked : box13218_9_gram8.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box13218_9_gram8_run (by decide +kernel)

private def box13218_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram7_right.bind (run row13218Orientation.signs 4 0x6098903184919381))).map Grid.toRows)
private def box13218_9_gram9_run0 : Option (Grid 12) := box13218_9_gram9_run0Rows.map Grid.ofRows
private theorem box13218_9_gram9_run0_eq : (box13218_9_gram7_right.bind (run row13218Orientation.signs 4 0x6098903184919381)) = box13218_9_gram9_run0 := by decide +kernel

private theorem box13218_9_gram9_run : box13218_9_gram7_right.bind (run row13218Orientation.signs 4 0x6098903184919381) = box13218_9_gram9_run0 :=
  box13218_9_gram9_run0_eq

private def box13218_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram9_run0 0 0 1 8 (95040150798000) false).map Grid.toRows)
private def box13218_9_gram9_left : Option (Grid 12) := box13218_9_gram9_leftRows.map Grid.ofRows
private theorem box13218_9_gram9_left_eq : splitChild? row13218Orientation.signs box13218_9_gram9_run0 0 0 1 8 (95040150798000) false = box13218_9_gram9_left := by decide +kernel

private def box13218_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram9_run0 0 0 1 8 (95040150798000) true).map Grid.toRows)
private def box13218_9_gram9_right : Option (Grid 12) := box13218_9_gram9_rightRows.map Grid.ofRows
private theorem box13218_9_gram9_right_eq : splitChild? row13218Orientation.signs box13218_9_gram9_run0 0 0 1 8 (95040150798000) true = box13218_9_gram9_right := by decide +kernel

private def box13218_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram9_left.bind (run row13218Orientation.signs 22 0x632121306120321021a66180a260a2302130a184a0846032a381408184903260619860989086908140818031))).map Grid.toRows)
private def box13218_9_gram10_run0 : Option (Grid 12) := box13218_9_gram10_run0Rows.map Grid.ofRows
private theorem box13218_9_gram10_run0_eq : (box13218_9_gram9_left.bind (run row13218Orientation.signs 22 0x632121306120321021a66180a260a2302130a184a0846032a381408184903260619860989086908140818031)) = box13218_9_gram10_run0 := by decide +kernel

private theorem box13218_9_gram10_run : box13218_9_gram9_left.bind (run row13218Orientation.signs 22 0x632121306120321021a66180a260a2302130a184a0846032a381408184903260619860989086908140818031) = box13218_9_gram10_run0 :=
  box13218_9_gram10_run0_eq

def box13218_9_gram10 : Tree 12 := .close 22 0x632121306120321021a66180a260a2302130a184a0846032a381408184903260619860989086908140818031
private theorem box13218_9_gram10_checked : box13218_9_gram10.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box13218_9_gram10_run (by decide +kernel)

private def box13218_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram9_right.bind (run row13218Orientation.signs 13 0x2160213032102163603232606130632061986098908690818031))).map Grid.toRows)
private def box13218_9_gram11_run0 : Option (Grid 12) := box13218_9_gram11_run0Rows.map Grid.ofRows
private theorem box13218_9_gram11_run0_eq : (box13218_9_gram9_right.bind (run row13218Orientation.signs 13 0x2160213032102163603232606130632061986098908690818031)) = box13218_9_gram11_run0 := by decide +kernel

private theorem box13218_9_gram11_run : box13218_9_gram9_right.bind (run row13218Orientation.signs 13 0x2160213032102163603232606130632061986098908690818031) = box13218_9_gram11_run0 :=
  box13218_9_gram11_run0_eq

def box13218_9_gram11 : Tree 12 := .close 13 0x2160213032102163603232606130632061986098908690818031
private theorem box13218_9_gram11_checked : box13218_9_gram11.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box13218_9_gram11_run (by decide +kernel)

def box13218_9_gram9 : Tree 12 := .split 4 0x6098903184919381 1 8 (95040150798000) box13218_9_gram10 box13218_9_gram11
private theorem box13218_9_gram9_checked : box13218_9_gram9.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box13218_9_gram9_run box13218_9_gram9_left_eq box13218_9_gram9_right_eq box13218_9_gram10_checked box13218_9_gram11_checked

def box13218_9_gram7 : Tree 12 := .split 4 0x2130326060328031 1 9 (169762182660398) box13218_9_gram8 box13218_9_gram9
private theorem box13218_9_gram7_checked : box13218_9_gram7.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box13218_9_gram7_run box13218_9_gram7_left_eq box13218_9_gram7_right_eq box13218_9_gram8_checked box13218_9_gram9_checked

def box13218_9_gram3 : Tree 12 := .split 0 0x0 1 8 (72551732516032) box13218_9_gram4 box13218_9_gram7
private theorem box13218_9_gram3_checked : box13218_9_gram3.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box13218_9_gram3_run box13218_9_gram3_left_eq box13218_9_gram3_right_eq box13218_9_gram4_checked box13218_9_gram7_checked

def box13218_9_gram1 : Tree 12 := .split 0 0x0 1 9 (132042123112956) box13218_9_gram2 box13218_9_gram3
private theorem box13218_9_gram1_checked : box13218_9_gram1.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box13218_9_gram1_run box13218_9_gram1_left_eq box13218_9_gram1_right_eq box13218_9_gram2_checked box13218_9_gram3_checked

private theorem box13218_9_gram12_run : box13218_9_gram0_right.bind (run row13218Orientation.signs 0 0x0) = box13218_9_gram0_right :=
  run_from_zero row13218Orientation.signs 0 box13218_9_gram0_right

private def box13218_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram0_right 0 0 1 9 (132042123112956) false).map Grid.toRows)
private def box13218_9_gram12_left : Option (Grid 12) := box13218_9_gram12_leftRows.map Grid.ofRows
private theorem box13218_9_gram12_left_eq : splitChild? row13218Orientation.signs box13218_9_gram0_right 0 0 1 9 (132042123112956) false = box13218_9_gram12_left := by decide +kernel

private def box13218_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram0_right 0 0 1 9 (132042123112956) true).map Grid.toRows)
private def box13218_9_gram12_right : Option (Grid 12) := box13218_9_gram12_rightRows.map Grid.ofRows
private theorem box13218_9_gram12_right_eq : splitChild? row13218Orientation.signs box13218_9_gram0_right 0 0 1 9 (132042123112956) true = box13218_9_gram12_right := by decide +kernel

private def box13218_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram12_left.bind (run row13218Orientation.signs 3 0x312021b9b192))).map Grid.toRows)
private def box13218_9_gram13_run0 : Option (Grid 12) := box13218_9_gram13_run0Rows.map Grid.ofRows
private theorem box13218_9_gram13_run0_eq : (box13218_9_gram12_left.bind (run row13218Orientation.signs 3 0x312021b9b192)) = box13218_9_gram13_run0 := by decide +kernel

private theorem box13218_9_gram13_run : box13218_9_gram12_left.bind (run row13218Orientation.signs 3 0x312021b9b192) = box13218_9_gram13_run0 :=
  box13218_9_gram13_run0_eq

def box13218_9_gram13 : Tree 12 := .close 3 0x312021b9b192
private theorem box13218_9_gram13_checked : box13218_9_gram13.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box13218_9_gram13_run (by decide +kernel)

private theorem box13218_9_gram14_run : box13218_9_gram12_right.bind (run row13218Orientation.signs 0 0x0) = box13218_9_gram12_right :=
  run_from_zero row13218Orientation.signs 0 box13218_9_gram12_right

private def box13218_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram12_right 0 0 1 8 (162505405643904) false).map Grid.toRows)
private def box13218_9_gram14_left : Option (Grid 12) := box13218_9_gram14_leftRows.map Grid.ofRows
private theorem box13218_9_gram14_left_eq : splitChild? row13218Orientation.signs box13218_9_gram12_right 0 0 1 8 (162505405643904) false = box13218_9_gram14_left := by decide +kernel

private def box13218_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram12_right 0 0 1 8 (162505405643904) true).map Grid.toRows)
private def box13218_9_gram14_right : Option (Grid 12) := box13218_9_gram14_rightRows.map Grid.ofRows
private theorem box13218_9_gram14_right_eq : splitChild? row13218Orientation.signs box13218_9_gram12_right 0 0 1 8 (162505405643904) true = box13218_9_gram14_right := by decide +kernel

private def box13218_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram14_left.bind (run row13218Orientation.signs 6 0x213032606032603161a86198))).map Grid.toRows)
private def box13218_9_gram15_run0 : Option (Grid 12) := box13218_9_gram15_run0Rows.map Grid.ofRows
private theorem box13218_9_gram15_run0_eq : (box13218_9_gram14_left.bind (run row13218Orientation.signs 6 0x213032606032603161a86198)) = box13218_9_gram15_run0 := by decide +kernel

private theorem box13218_9_gram15_run : box13218_9_gram14_left.bind (run row13218Orientation.signs 6 0x213032606032603161a86198) = box13218_9_gram15_run0 :=
  box13218_9_gram15_run0_eq

private def box13218_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram15_run0 0 0 1 9 (169762182660398) false).map Grid.toRows)
private def box13218_9_gram15_left : Option (Grid 12) := box13218_9_gram15_leftRows.map Grid.ofRows
private theorem box13218_9_gram15_left_eq : splitChild? row13218Orientation.signs box13218_9_gram15_run0 0 0 1 9 (169762182660398) false = box13218_9_gram15_left := by decide +kernel

private def box13218_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram15_run0 0 0 1 9 (169762182660398) true).map Grid.toRows)
private def box13218_9_gram15_right : Option (Grid 12) := box13218_9_gram15_rightRows.map Grid.ofRows
private theorem box13218_9_gram15_right_eq : splitChild? row13218Orientation.signs box13218_9_gram15_run0 0 0 1 9 (169762182660398) true = box13218_9_gram15_right := by decide +kernel

private def box13218_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram15_left.bind (run row13218Orientation.signs 7 0xb092b052b041b192509290819031))).map Grid.toRows)
private def box13218_9_gram16_run0 : Option (Grid 12) := box13218_9_gram16_run0Rows.map Grid.ofRows
private theorem box13218_9_gram16_run0_eq : (box13218_9_gram15_left.bind (run row13218Orientation.signs 7 0xb092b052b041b192509290819031)) = box13218_9_gram16_run0 := by decide +kernel

private theorem box13218_9_gram16_run : box13218_9_gram15_left.bind (run row13218Orientation.signs 7 0xb092b052b041b192509290819031) = box13218_9_gram16_run0 :=
  box13218_9_gram16_run0_eq

def box13218_9_gram16 : Tree 12 := .close 7 0xb092b052b041b192509290819031
private theorem box13218_9_gram16_checked : box13218_9_gram16.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box13218_9_gram16_run (by decide +kernel)

private def box13218_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram15_right.bind (run row13218Orientation.signs 4 0x9031603161989341))).map Grid.toRows)
private def box13218_9_gram17_run0 : Option (Grid 12) := box13218_9_gram17_run0Rows.map Grid.ofRows
private theorem box13218_9_gram17_run0_eq : (box13218_9_gram15_right.bind (run row13218Orientation.signs 4 0x9031603161989341)) = box13218_9_gram17_run0 := by decide +kernel

private theorem box13218_9_gram17_run : box13218_9_gram15_right.bind (run row13218Orientation.signs 4 0x9031603161989341) = box13218_9_gram17_run0 :=
  box13218_9_gram17_run0_eq

private def box13218_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram17_run0 0 0 1 8 (140016987361936) false).map Grid.toRows)
private def box13218_9_gram17_left : Option (Grid 12) := box13218_9_gram17_leftRows.map Grid.ofRows
private theorem box13218_9_gram17_left_eq : splitChild? row13218Orientation.signs box13218_9_gram17_run0 0 0 1 8 (140016987361936) false = box13218_9_gram17_left := by decide +kernel

private def box13218_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram17_run0 0 0 1 8 (140016987361936) true).map Grid.toRows)
private def box13218_9_gram17_right : Option (Grid 12) := box13218_9_gram17_rightRows.map Grid.ofRows
private theorem box13218_9_gram17_right_eq : splitChild? row13218Orientation.signs box13218_9_gram17_run0 0 0 1 8 (140016987361936) true = box13218_9_gram17_right := by decide +kernel

private def box13218_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram17_left.bind (run row13218Orientation.signs 22 0x321032b6b376b295b6732163b392b65276a1b361958065803260613063206198609890865092938190818031))).map Grid.toRows)
private def box13218_9_gram18_run0 : Option (Grid 12) := box13218_9_gram18_run0Rows.map Grid.ofRows
private theorem box13218_9_gram18_run0_eq : (box13218_9_gram17_left.bind (run row13218Orientation.signs 22 0x321032b6b376b295b6732163b392b65276a1b361958065803260613063206198609890865092938190818031)) = box13218_9_gram18_run0 := by decide +kernel

private theorem box13218_9_gram18_run : box13218_9_gram17_left.bind (run row13218Orientation.signs 22 0x321032b6b376b295b6732163b392b65276a1b361958065803260613063206198609890865092938190818031) = box13218_9_gram18_run0 :=
  box13218_9_gram18_run0_eq

def box13218_9_gram18 : Tree 12 := .close 22 0x321032b6b376b295b6732163b392b65276a1b361958065803260613063206198609890865092938190818031
private theorem box13218_9_gram18_checked : box13218_9_gram18.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box13218_9_gram18_run (by decide +kernel)

private def box13218_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram17_right.bind (run row13218Orientation.signs 32 0x321032b6b376b295b6732163b392b65276a1b361b69095806580b1803260613021306320321021b960989086b095b1837183b392b052603287a13260619860987183509287a1938190818031))).map Grid.toRows)
private def box13218_9_gram19_run0 : Option (Grid 12) := box13218_9_gram19_run0Rows.map Grid.ofRows
private theorem box13218_9_gram19_run0_eq : (box13218_9_gram17_right.bind (run row13218Orientation.signs 32 0x321032b6b376b295b6732163b392b65276a1b361b69095806580b1803260613021306320321021b960989086b095b1837183b392b052603287a13260619860987183509287a1938190818031)) = box13218_9_gram19_run0 := by decide +kernel

private def box13218_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram19_run0.bind (run row13218Orientation.signs 6 0x321032b6b376b295b6732163))).map Grid.toRows)
private def box13218_9_gram19_run32 : Option (Grid 12) := box13218_9_gram19_run32Rows.map Grid.ofRows
private theorem box13218_9_gram19_run32_eq : (box13218_9_gram19_run0.bind (run row13218Orientation.signs 6 0x321032b6b376b295b6732163)) = box13218_9_gram19_run32 := by decide +kernel

private theorem box13218_9_gram19_run : box13218_9_gram17_right.bind (run row13218Orientation.signs 38 0x321032b6b376b295b6732163b392b65276a1b361b69095806580b1803260613021306320321021b960989086b095b1837183b392b052603287a13260619860987183509287a1938190818031) = box13218_9_gram19_run32 :=
  run_from_eq row13218Orientation.signs 32 6 0x321032b6b376b295b6732163b392b65276a1b361b69095806580b1803260613021306320321021b960989086b095b1837183b392b052603287a13260619860987183509287a1938190818031 box13218_9_gram19_run0_eq (box13218_9_gram19_run32_eq)

def box13218_9_gram19 : Tree 12 := .close 38 0x321032b6b376b295b6732163b392b65276a1b361b69095806580b1803260613021306320321021b960989086b095b1837183b392b052603287a13260619860987183509287a1938190818031
private theorem box13218_9_gram19_checked : box13218_9_gram19.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box13218_9_gram19_run (by decide +kernel)

def box13218_9_gram17 : Tree 12 := .split 4 0x9031603161989341 1 8 (140016987361936) box13218_9_gram18 box13218_9_gram19
private theorem box13218_9_gram17_checked : box13218_9_gram17.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box13218_9_gram17_run box13218_9_gram17_left_eq box13218_9_gram17_right_eq box13218_9_gram18_checked box13218_9_gram19_checked

def box13218_9_gram15 : Tree 12 := .split 6 0x213032606032603161a86198 1 9 (169762182660398) box13218_9_gram16 box13218_9_gram17
private theorem box13218_9_gram15_checked : box13218_9_gram15.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box13218_9_gram15_run box13218_9_gram15_left_eq box13218_9_gram15_right_eq box13218_9_gram16_checked box13218_9_gram17_checked

private def box13218_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram14_right.bind (run row13218Orientation.signs 32 0x72b961a8a8962176b8a497a46194a184a9647263ba43b392b092b04276a1a3817461903140313260213072b964a861a86498639891a6a8968496428697a46194a184a96493647263814360329381746143616031326064a861a8649891a6a896849661949384a184a9648143603276a143616031326064a861a86498a89684966194a9648143436164a861a86498a8968496a96464a86498a8968496a96464a86498849664a864988496429664a86498849664a864988496603264a86498849664a8649861988431))).map Grid.toRows)
private def box13218_9_gram20_run0 : Option (Grid 12) := box13218_9_gram20_run0Rows.map Grid.ofRows
private theorem box13218_9_gram20_run0_eq : (box13218_9_gram14_right.bind (run row13218Orientation.signs 32 0x72b961a8a8962176b8a497a46194a184a9647263ba43b392b092b04276a1a3817461903140313260213072b964a861a86498639891a6a8968496428697a46194a184a96493647263814360329381746143616031326064a861a8649891a6a896849661949384a184a9648143603276a143616031326064a861a86498a89684966194a9648143436164a861a86498a8968496a96464a86498a8968496a96464a86498849664a864988496429664a86498849664a864988496603264a86498849664a8649861988431)) = box13218_9_gram20_run0 := by decide +kernel

private def box13218_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram20_run0.bind (run row13218Orientation.signs 32 0x72b961a8a8962176b8a497a46194a184a9647263ba43b392b092b04276a1a3817461903140313260213072b964a861a86498639891a6a8968496428697a46194a184a96493647263814360329381746143616031326064a861a8649891a6a896849661949384a184a9648143603276a143616031326064a861a86498a89684966194a96481434361))).map Grid.toRows)
private def box13218_9_gram20_run32 : Option (Grid 12) := box13218_9_gram20_run32Rows.map Grid.ofRows
private theorem box13218_9_gram20_run32_eq : (box13218_9_gram20_run0.bind (run row13218Orientation.signs 32 0x72b961a8a8962176b8a497a46194a184a9647263ba43b392b092b04276a1a3817461903140313260213072b964a861a86498639891a6a8968496428697a46194a184a96493647263814360329381746143616031326064a861a8649891a6a896849661949384a184a9648143603276a143616031326064a861a86498a89684966194a96481434361)) = box13218_9_gram20_run32 := by decide +kernel

private def box13218_9_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram20_run32.bind (run row13218Orientation.signs 32 0x72b961a8a8962176b8a497a46194a184a9647263ba43b392b092b04276a1a3817461903140313260213072b964a861a86498639891a6a8968496428697a46194a184a96493647263))).map Grid.toRows)
private def box13218_9_gram20_run64 : Option (Grid 12) := box13218_9_gram20_run64Rows.map Grid.ofRows
private theorem box13218_9_gram20_run64_eq : (box13218_9_gram20_run32.bind (run row13218Orientation.signs 32 0x72b961a8a8962176b8a497a46194a184a9647263ba43b392b092b04276a1a3817461903140313260213072b964a861a86498639891a6a8968496428697a46194a184a96493647263)) = box13218_9_gram20_run64 := by decide +kernel

private def box13218_9_gram20_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram20_run64.bind (run row13218Orientation.signs 4 0x72b961a8a8962176))).map Grid.toRows)
private def box13218_9_gram20_run96 : Option (Grid 12) := box13218_9_gram20_run96Rows.map Grid.ofRows
private theorem box13218_9_gram20_run96_eq : (box13218_9_gram20_run64.bind (run row13218Orientation.signs 4 0x72b961a8a8962176)) = box13218_9_gram20_run96 := by decide +kernel

private theorem box13218_9_gram20_run : box13218_9_gram14_right.bind (run row13218Orientation.signs 100 0x72b961a8a8962176b8a497a46194a184a9647263ba43b392b092b04276a1a3817461903140313260213072b964a861a86498639891a6a8968496428697a46194a184a96493647263814360329381746143616031326064a861a8649891a6a896849661949384a184a9648143603276a143616031326064a861a86498a89684966194a9648143436164a861a86498a8968496a96464a86498a8968496a96464a86498849664a864988496429664a86498849664a864988496603264a86498849664a8649861988431) = box13218_9_gram20_run96 :=
  run_from_eq row13218Orientation.signs 32 68 0x72b961a8a8962176b8a497a46194a184a9647263ba43b392b092b04276a1a3817461903140313260213072b964a861a86498639891a6a8968496428697a46194a184a96493647263814360329381746143616031326064a861a8649891a6a896849661949384a184a9648143603276a143616031326064a861a86498a89684966194a9648143436164a861a86498a8968496a96464a86498a8968496a96464a86498849664a864988496429664a86498849664a864988496603264a86498849664a8649861988431 box13218_9_gram20_run0_eq (run_from_eq row13218Orientation.signs 32 36 0x72b961a8a8962176b8a497a46194a184a9647263ba43b392b092b04276a1a3817461903140313260213072b964a861a86498639891a6a8968496428697a46194a184a96493647263814360329381746143616031326064a861a8649891a6a896849661949384a184a9648143603276a143616031326064a861a86498a89684966194a96481434361 box13218_9_gram20_run32_eq (run_from_eq row13218Orientation.signs 32 4 0x72b961a8a8962176b8a497a46194a184a9647263ba43b392b092b04276a1a3817461903140313260213072b964a861a86498639891a6a8968496428697a46194a184a96493647263 box13218_9_gram20_run64_eq (box13218_9_gram20_run96_eq)))

private def box13218_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram20_run96 0 0 1 9 (189619591903747) false).map Grid.toRows)
private def box13218_9_gram20_left : Option (Grid 12) := box13218_9_gram20_leftRows.map Grid.ofRows
private theorem box13218_9_gram20_left_eq : splitChild? row13218Orientation.signs box13218_9_gram20_run96 0 0 1 9 (189619591903747) false = box13218_9_gram20_left := by decide +kernel

private def box13218_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_9_gram20_run96 0 0 1 9 (189619591903747) true).map Grid.toRows)
private def box13218_9_gram20_right : Option (Grid 12) := box13218_9_gram20_rightRows.map Grid.ofRows
private theorem box13218_9_gram20_right_eq : splitChild? row13218Orientation.signs box13218_9_gram20_run96 0 0 1 9 (189619591903747) true = box13218_9_gram20_right := by decide +kernel

private def box13218_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram20_left.bind (run row13218Orientation.signs 4 0xb921b18021303210))).map Grid.toRows)
private def box13218_9_gram21_run0 : Option (Grid 12) := box13218_9_gram21_run0Rows.map Grid.ofRows
private theorem box13218_9_gram21_run0_eq : (box13218_9_gram20_left.bind (run row13218Orientation.signs 4 0xb921b18021303210)) = box13218_9_gram21_run0 := by decide +kernel

private theorem box13218_9_gram21_run : box13218_9_gram20_left.bind (run row13218Orientation.signs 4 0xb921b18021303210) = box13218_9_gram21_run0 :=
  box13218_9_gram21_run0_eq

def box13218_9_gram21 : Tree 12 := .close 4 0xb921b18021303210
private theorem box13218_9_gram21_checked : box13218_9_gram21.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box13218_9_gram21_run (by decide +kernel)

private def box13218_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_9_gram20_right.bind (run row13218Orientation.signs 4 0x7261762121303210))).map Grid.toRows)
private def box13218_9_gram22_run0 : Option (Grid 12) := box13218_9_gram22_run0Rows.map Grid.ofRows
private theorem box13218_9_gram22_run0_eq : (box13218_9_gram20_right.bind (run row13218Orientation.signs 4 0x7261762121303210)) = box13218_9_gram22_run0 := by decide +kernel

private theorem box13218_9_gram22_run : box13218_9_gram20_right.bind (run row13218Orientation.signs 4 0x7261762121303210) = box13218_9_gram22_run0 :=
  box13218_9_gram22_run0_eq

def box13218_9_gram22 : Tree 12 := .close 4 0x7261762121303210
private theorem box13218_9_gram22_checked : box13218_9_gram22.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box13218_9_gram22_run (by decide +kernel)

def box13218_9_gram20 : Tree 12 := .split 100 0x72b961a8a8962176b8a497a46194a184a9647263ba43b392b092b04276a1a3817461903140313260213072b964a861a86498639891a6a8968496428697a46194a184a96493647263814360329381746143616031326064a861a8649891a6a896849661949384a184a9648143603276a143616031326064a861a86498a89684966194a9648143436164a861a86498a8968496a96464a86498a8968496a96464a86498849664a864988496429664a86498849664a864988496603264a86498849664a8649861988431 1 9 (189619591903747) box13218_9_gram21 box13218_9_gram22
private theorem box13218_9_gram20_checked : box13218_9_gram20.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box13218_9_gram20_run box13218_9_gram20_left_eq box13218_9_gram20_right_eq box13218_9_gram21_checked box13218_9_gram22_checked

def box13218_9_gram14 : Tree 12 := .split 0 0x0 1 8 (162505405643904) box13218_9_gram15 box13218_9_gram20
private theorem box13218_9_gram14_checked : box13218_9_gram14.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box13218_9_gram14_run box13218_9_gram14_left_eq box13218_9_gram14_right_eq box13218_9_gram15_checked box13218_9_gram20_checked

def box13218_9_gram12 : Tree 12 := .split 0 0x0 1 9 (132042123112956) box13218_9_gram13 box13218_9_gram14
private theorem box13218_9_gram12_checked : box13218_9_gram12.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box13218_9_gram12_run box13218_9_gram12_left_eq box13218_9_gram12_right_eq box13218_9_gram13_checked box13218_9_gram14_checked

def box13218_9_gram0 : Tree 12 := .split 9 0x91b22130326042b98496b295829564a3a063 1 8 (117528569079968) box13218_9_gram1 box13218_9_gram12
private theorem box13218_9_gram0_checked : box13218_9_gram0.checkToFrom row13218Orientation.signs (fun _ => false) box13218_9_start = true :=
  Tree.checkToFrom_split_eq box13218_9_gram0_run box13218_9_gram0_left_eq box13218_9_gram0_right_eq box13218_9_gram1_checked box13218_9_gram12_checked

def box13218_9 : CoherenceTree 12 := .box box13218_9_gram0

theorem box13218_9_checked : box13218_9.withAngles row13218Pattern row13218Orientation.signs row13218Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13218Pattern) (s := row13218Orientation.signs) (cuts := row13218Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box13218_9_gram0)
    box13218_9_start_eq box13218_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

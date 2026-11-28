module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18679 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18679_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18679Pattern row18679Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box18679_11_start : Option (Grid 12) := box18679_11_startRows.map Grid.ofRows
private theorem box18679_11_start_eq : (some (angleStart row18679Pattern row18679Cuts (207851678114774, 208221114021707))) = box18679_11_start := by decide +kernel

private def box18679_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_start.bind (run row18679Orientation.signs 9 0x86b9b4982153957143716351438021303210))).map Grid.toRows)
private def box18679_11_gram0_run0 : Option (Grid 12) := box18679_11_gram0_run0Rows.map Grid.ofRows
private theorem box18679_11_gram0_run0_eq : (box18679_11_start.bind (run row18679Orientation.signs 9 0x86b9b4982153957143716351438021303210)) = box18679_11_gram0_run0 := by decide +kernel

private theorem box18679_11_gram0_run : box18679_11_start.bind (run row18679Orientation.signs 9 0x86b9b4982153957143716351438021303210) = box18679_11_gram0_run0 :=
  box18679_11_gram0_run0_eq

private def box18679_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram0_run0 0 0 3 9 (-116858542213403) false).map Grid.toRows)
private def box18679_11_gram0_left : Option (Grid 12) := box18679_11_gram0_leftRows.map Grid.ofRows
private theorem box18679_11_gram0_left_eq : splitChild? row18679Orientation.signs box18679_11_gram0_run0 0 0 3 9 (-116858542213403) false = box18679_11_gram0_left := by decide +kernel

private def box18679_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram0_run0 0 0 3 9 (-116858542213403) true).map Grid.toRows)
private def box18679_11_gram0_right : Option (Grid 12) := box18679_11_gram0_rightRows.map Grid.ofRows
private theorem box18679_11_gram0_right_eq : splitChild? row18679Orientation.signs box18679_11_gram0_run0 0 0 3 9 (-116858542213403) true = box18679_11_gram0_right := by decide +kernel

private def box18679_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram0_left.bind (run row18679Orientation.signs 9 0x823182303210639781939083215321303210))).map Grid.toRows)
private def box18679_11_gram1_run0 : Option (Grid 12) := box18679_11_gram1_run0Rows.map Grid.ofRows
private theorem box18679_11_gram1_run0_eq : (box18679_11_gram0_left.bind (run row18679Orientation.signs 9 0x823182303210639781939083215321303210)) = box18679_11_gram1_run0 := by decide +kernel

private theorem box18679_11_gram1_run : box18679_11_gram0_left.bind (run row18679Orientation.signs 9 0x823182303210639781939083215321303210) = box18679_11_gram1_run0 :=
  box18679_11_gram1_run0_eq

private def box18679_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram1_run0 0 0 3 9 (-162539828117555) false).map Grid.toRows)
private def box18679_11_gram1_left : Option (Grid 12) := box18679_11_gram1_leftRows.map Grid.ofRows
private theorem box18679_11_gram1_left_eq : splitChild? row18679Orientation.signs box18679_11_gram1_run0 0 0 3 9 (-162539828117555) false = box18679_11_gram1_left := by decide +kernel

private def box18679_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram1_run0 0 0 3 9 (-162539828117555) true).map Grid.toRows)
private def box18679_11_gram1_right : Option (Grid 12) := box18679_11_gram1_rightRows.map Grid.ofRows
private theorem box18679_11_gram1_right_eq : splitChild? row18679Orientation.signs box18679_11_gram1_run0 0 0 3 9 (-162539828117555) true = box18679_11_gram1_right := by decide +kernel

private def box18679_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram1_left.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_11_gram2_run0 : Option (Grid 12) := box18679_11_gram2_run0Rows.map Grid.ofRows
private theorem box18679_11_gram2_run0_eq : (box18679_11_gram1_left.bind (run row18679Orientation.signs 1 0x9043)) = box18679_11_gram2_run0 := by decide +kernel

private theorem box18679_11_gram2_run : box18679_11_gram1_left.bind (run row18679Orientation.signs 1 0x9043) = box18679_11_gram2_run0 :=
  box18679_11_gram2_run0_eq

def box18679_11_gram2 : Tree 12 := .close 1 0x9043
private theorem box18679_11_gram2_checked : box18679_11_gram2.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box18679_11_gram2_run (by decide +kernel)

private theorem box18679_11_gram3_run : box18679_11_gram1_right.bind (run row18679Orientation.signs 0 0x0) = box18679_11_gram1_right :=
  run_from_zero row18679Orientation.signs 0 box18679_11_gram1_right

private def box18679_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram1_right 0 0 3 4 (89909025247643) false).map Grid.toRows)
private def box18679_11_gram3_left : Option (Grid 12) := box18679_11_gram3_leftRows.map Grid.ofRows
private theorem box18679_11_gram3_left_eq : splitChild? row18679Orientation.signs box18679_11_gram1_right 0 0 3 4 (89909025247643) false = box18679_11_gram3_left := by decide +kernel

private def box18679_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram1_right 0 0 3 4 (89909025247643) true).map Grid.toRows)
private def box18679_11_gram3_right : Option (Grid 12) := box18679_11_gram3_rightRows.map Grid.ofRows
private theorem box18679_11_gram3_right_eq : splitChild? row18679Orientation.signs box18679_11_gram1_right 0 0 3 4 (89909025247643) true = box18679_11_gram3_right := by decide +kernel

private def box18679_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram3_left.bind (run row18679Orientation.signs 23 0x90843240b59860529532854140315021438082403240213081438043543240314380324040314380804354314031))).map Grid.toRows)
private def box18679_11_gram4_run0 : Option (Grid 12) := box18679_11_gram4_run0Rows.map Grid.ofRows
private theorem box18679_11_gram4_run0_eq : (box18679_11_gram3_left.bind (run row18679Orientation.signs 23 0x90843240b59860529532854140315021438082403240213081438043543240314380324040314380804354314031)) = box18679_11_gram4_run0 := by decide +kernel

private theorem box18679_11_gram4_run : box18679_11_gram3_left.bind (run row18679Orientation.signs 23 0x90843240b59860529532854140315021438082403240213081438043543240314380324040314380804354314031) = box18679_11_gram4_run0 :=
  box18679_11_gram4_run0_eq

private def box18679_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram4_run0 0 0 3 9 (-139699185165479) false).map Grid.toRows)
private def box18679_11_gram4_left : Option (Grid 12) := box18679_11_gram4_leftRows.map Grid.ofRows
private theorem box18679_11_gram4_left_eq : splitChild? row18679Orientation.signs box18679_11_gram4_run0 0 0 3 9 (-139699185165479) false = box18679_11_gram4_left := by decide +kernel

private def box18679_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram4_run0 0 0 3 9 (-139699185165479) true).map Grid.toRows)
private def box18679_11_gram4_right : Option (Grid 12) := box18679_11_gram4_rightRows.map Grid.ofRows
private theorem box18679_11_gram4_right_eq : splitChild? row18679Orientation.signs box18679_11_gram4_run0 0 0 3 9 (-139699185165479) true = box18679_11_gram4_right := by decide +kernel

private def box18679_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram4_left.bind (run row18679Orientation.signs 20 0xb480b420b0984296b0629031913092b8b29882b6b265608490839253b56265328691639195319130))).map Grid.toRows)
private def box18679_11_gram5_run0 : Option (Grid 12) := box18679_11_gram5_run0Rows.map Grid.ofRows
private theorem box18679_11_gram5_run0_eq : (box18679_11_gram4_left.bind (run row18679Orientation.signs 20 0xb480b420b0984296b0629031913092b8b29882b6b265608490839253b56265328691639195319130)) = box18679_11_gram5_run0 := by decide +kernel

private theorem box18679_11_gram5_run : box18679_11_gram4_left.bind (run row18679Orientation.signs 20 0xb480b420b0984296b0629031913092b8b29882b6b265608490839253b56265328691639195319130) = box18679_11_gram5_run0 :=
  box18679_11_gram5_run0_eq

def box18679_11_gram5 : Tree 12 := .close 20 0xb480b420b0984296b0629031913092b8b29882b6b265608490839253b56265328691639195319130
private theorem box18679_11_gram5_checked : box18679_11_gram5.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box18679_11_gram5_run (by decide +kernel)

private def box18679_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram4_right.bind (run row18679Orientation.signs 1 0x8642))).map Grid.toRows)
private def box18679_11_gram6_run0 : Option (Grid 12) := box18679_11_gram6_run0Rows.map Grid.ofRows
private theorem box18679_11_gram6_run0_eq : (box18679_11_gram4_right.bind (run row18679Orientation.signs 1 0x8642)) = box18679_11_gram6_run0 := by decide +kernel

private theorem box18679_11_gram6_run : box18679_11_gram4_right.bind (run row18679Orientation.signs 1 0x8642) = box18679_11_gram6_run0 :=
  box18679_11_gram6_run0_eq

private def box18679_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram6_run0 0 0 3 4 (71329284815761) false).map Grid.toRows)
private def box18679_11_gram6_left : Option (Grid 12) := box18679_11_gram6_leftRows.map Grid.ofRows
private theorem box18679_11_gram6_left_eq : splitChild? row18679Orientation.signs box18679_11_gram6_run0 0 0 3 4 (71329284815761) false = box18679_11_gram6_left := by decide +kernel

private def box18679_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram6_run0 0 0 3 4 (71329284815761) true).map Grid.toRows)
private def box18679_11_gram6_right : Option (Grid 12) := box18679_11_gram6_rightRows.map Grid.ofRows
private theorem box18679_11_gram6_right_eq : splitChild? row18679Orientation.signs box18679_11_gram6_run0 0 0 3 4 (71329284815761) true = box18679_11_gram6_right := by decide +kernel

private def box18679_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram6_left.bind (run row18679Orientation.signs 25 0xb480b420b298b09882b642969263b06260528642502182403240214092b8b298b26590846084408392638243804365326341))).map Grid.toRows)
private def box18679_11_gram7_run0 : Option (Grid 12) := box18679_11_gram7_run0Rows.map Grid.ofRows
private theorem box18679_11_gram7_run0_eq : (box18679_11_gram6_left.bind (run row18679Orientation.signs 25 0xb480b420b298b09882b642969263b06260528642502182403240214092b8b298b26590846084408392638243804365326341)) = box18679_11_gram7_run0 := by decide +kernel

private theorem box18679_11_gram7_run : box18679_11_gram6_left.bind (run row18679Orientation.signs 25 0xb480b420b298b09882b642969263b06260528642502182403240214092b8b298b26590846084408392638243804365326341) = box18679_11_gram7_run0 :=
  box18679_11_gram7_run0_eq

def box18679_11_gram7 : Tree 12 := .close 25 0xb480b420b298b09882b642969263b06260528642502182403240214092b8b298b26590846084408392638243804365326341
private theorem box18679_11_gram7_checked : box18679_11_gram7.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box18679_11_gram7_run (by decide +kernel)

private def box18679_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram6_right.bind (run row18679Orientation.signs 16 0x3120219692636392913292b8b29882b6b2659263653286918240324091434031))).map Grid.toRows)
private def box18679_11_gram8_run0 : Option (Grid 12) := box18679_11_gram8_run0Rows.map Grid.ofRows
private theorem box18679_11_gram8_run0_eq : (box18679_11_gram6_right.bind (run row18679Orientation.signs 16 0x3120219692636392913292b8b29882b6b2659263653286918240324091434031)) = box18679_11_gram8_run0 := by decide +kernel

private theorem box18679_11_gram8_run : box18679_11_gram6_right.bind (run row18679Orientation.signs 16 0x3120219692636392913292b8b29882b6b2659263653286918240324091434031) = box18679_11_gram8_run0 :=
  box18679_11_gram8_run0_eq

def box18679_11_gram8 : Tree 12 := .close 16 0x3120219692636392913292b8b29882b6b2659263653286918240324091434031
private theorem box18679_11_gram8_checked : box18679_11_gram8.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box18679_11_gram8_run (by decide +kernel)

def box18679_11_gram6 : Tree 12 := .split 1 0x8642 3 4 (71329284815761) box18679_11_gram7 box18679_11_gram8
private theorem box18679_11_gram6_checked : box18679_11_gram6.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box18679_11_gram6_run box18679_11_gram6_left_eq box18679_11_gram6_right_eq box18679_11_gram7_checked box18679_11_gram8_checked

def box18679_11_gram4 : Tree 12 := .split 23 0x90843240b59860529532854140315021438082403240213081438043543240314380324040314380804354314031 3 9 (-139699185165479) box18679_11_gram5 box18679_11_gram6
private theorem box18679_11_gram4_checked : box18679_11_gram4.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box18679_11_gram4_run box18679_11_gram4_left_eq box18679_11_gram4_right_eq box18679_11_gram5_checked box18679_11_gram6_checked

private def box18679_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram3_right.bind (run row18679Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18679_11_gram9_run0 : Option (Grid 12) := box18679_11_gram9_run0Rows.map Grid.ofRows
private theorem box18679_11_gram9_run0_eq : (box18679_11_gram3_right.bind (run row18679Orientation.signs 1 0x9043)) = box18679_11_gram9_run0 := by decide +kernel

private theorem box18679_11_gram9_run : box18679_11_gram3_right.bind (run row18679Orientation.signs 1 0x9043) = box18679_11_gram9_run0 :=
  box18679_11_gram9_run0_eq

def box18679_11_gram9 : Tree 12 := .close 1 0x9043
private theorem box18679_11_gram9_checked : box18679_11_gram9.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box18679_11_gram9_run (by decide +kernel)

def box18679_11_gram3 : Tree 12 := .split 0 0x0 3 4 (89909025247643) box18679_11_gram4 box18679_11_gram9
private theorem box18679_11_gram3_checked : box18679_11_gram3.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box18679_11_gram3_run box18679_11_gram3_left_eq box18679_11_gram3_right_eq box18679_11_gram4_checked box18679_11_gram9_checked

def box18679_11_gram1 : Tree 12 := .split 9 0x823182303210639781939083215321303210 3 9 (-162539828117555) box18679_11_gram2 box18679_11_gram3
private theorem box18679_11_gram1_checked : box18679_11_gram1.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box18679_11_gram1_run box18679_11_gram1_left_eq box18679_11_gram1_right_eq box18679_11_gram2_checked box18679_11_gram3_checked

private def box18679_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram0_right.bind (run row18679Orientation.signs 19 0x2130321021535021823021303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box18679_11_gram10_run0 : Option (Grid 12) := box18679_11_gram10_run0Rows.map Grid.ofRows
private theorem box18679_11_gram10_run0_eq : (box18679_11_gram0_right.bind (run row18679Orientation.signs 19 0x2130321021535021823021303210215321303210215321303210215321303210215321303210)) = box18679_11_gram10_run0 := by decide +kernel

private theorem box18679_11_gram10_run : box18679_11_gram0_right.bind (run row18679Orientation.signs 19 0x2130321021535021823021303210215321303210215321303210215321303210215321303210) = box18679_11_gram10_run0 :=
  box18679_11_gram10_run0_eq

private def box18679_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram10_run0 0 0 3 4 (126840235362682) false).map Grid.toRows)
private def box18679_11_gram10_left : Option (Grid 12) := box18679_11_gram10_leftRows.map Grid.ofRows
private theorem box18679_11_gram10_left_eq : splitChild? row18679Orientation.signs box18679_11_gram10_run0 0 0 3 4 (126840235362682) false = box18679_11_gram10_left := by decide +kernel

private def box18679_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram10_run0 0 0 3 4 (126840235362682) true).map Grid.toRows)
private def box18679_11_gram10_right : Option (Grid 12) := box18679_11_gram10_rightRows.map Grid.ofRows
private theorem box18679_11_gram10_right_eq : splitChild? row18679Orientation.signs box18679_11_gram10_run0 0 0 3 4 (126840235362682) true = box18679_11_gram10_right := by decide +kernel

private def box18679_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143))).map Grid.toRows)
private def box18679_11_gram11_run0 : Option (Grid 12) := box18679_11_gram11_run0Rows.map Grid.ofRows
private theorem box18679_11_gram11_run0_eq : (box18679_11_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143)) = box18679_11_gram11_run0 := by decide +kernel

private theorem box18679_11_gram11_run : box18679_11_gram10_left.bind (run row18679Orientation.signs 4 0x9284824082318143) = box18679_11_gram11_run0 :=
  box18679_11_gram11_run0_eq

private def box18679_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram11_run0 0 0 3 9 (-71177256309251) false).map Grid.toRows)
private def box18679_11_gram11_left : Option (Grid 12) := box18679_11_gram11_leftRows.map Grid.ofRows
private theorem box18679_11_gram11_left_eq : splitChild? row18679Orientation.signs box18679_11_gram11_run0 0 0 3 9 (-71177256309251) false = box18679_11_gram11_left := by decide +kernel

private def box18679_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram11_run0 0 0 3 9 (-71177256309251) true).map Grid.toRows)
private def box18679_11_gram11_right : Option (Grid 12) := box18679_11_gram11_rightRows.map Grid.ofRows
private theorem box18679_11_gram11_right_eq : splitChild? row18679Orientation.signs box18679_11_gram11_run0 0 0 3 9 (-71177256309251) true = box18679_11_gram11_right := by decide +kernel

private theorem box18679_11_gram12_run : box18679_11_gram11_left.bind (run row18679Orientation.signs 0 0x0) = box18679_11_gram11_left :=
  run_from_zero row18679Orientation.signs 0 box18679_11_gram11_left

private def box18679_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram11_left 0 0 3 4 (87955814712927) false).map Grid.toRows)
private def box18679_11_gram12_left : Option (Grid 12) := box18679_11_gram12_leftRows.map Grid.ofRows
private theorem box18679_11_gram12_left_eq : splitChild? row18679Orientation.signs box18679_11_gram11_left 0 0 3 4 (87955814712927) false = box18679_11_gram12_left := by decide +kernel

private def box18679_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram11_left 0 0 3 4 (87955814712927) true).map Grid.toRows)
private def box18679_11_gram12_right : Option (Grid 12) := box18679_11_gram12_rightRows.map Grid.ofRows
private theorem box18679_11_gram12_right_eq : splitChild? row18679Orientation.signs box18679_11_gram11_left 0 0 3 4 (87955814712927) true = box18679_11_gram12_right := by decide +kernel

private def box18679_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram12_left.bind (run row18679Orientation.signs 17 0x43803240213091748043864240314380824032407430403143808143804363414031))).map Grid.toRows)
private def box18679_11_gram13_run0 : Option (Grid 12) := box18679_11_gram13_run0Rows.map Grid.ofRows
private theorem box18679_11_gram13_run0_eq : (box18679_11_gram12_left.bind (run row18679Orientation.signs 17 0x43803240213091748043864240314380824032407430403143808143804363414031)) = box18679_11_gram13_run0 := by decide +kernel

private theorem box18679_11_gram13_run : box18679_11_gram12_left.bind (run row18679Orientation.signs 17 0x43803240213091748043864240314380824032407430403143808143804363414031) = box18679_11_gram13_run0 :=
  box18679_11_gram13_run0_eq

private def box18679_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram13_run0 0 0 3 9 (-94017899261327) false).map Grid.toRows)
private def box18679_11_gram13_left : Option (Grid 12) := box18679_11_gram13_leftRows.map Grid.ofRows
private theorem box18679_11_gram13_left_eq : splitChild? row18679Orientation.signs box18679_11_gram13_run0 0 0 3 9 (-94017899261327) false = box18679_11_gram13_left := by decide +kernel

private def box18679_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram13_run0 0 0 3 9 (-94017899261327) true).map Grid.toRows)
private def box18679_11_gram13_right : Option (Grid 12) := box18679_11_gram13_rightRows.map Grid.ofRows
private theorem box18679_11_gram13_right_eq : splitChild? row18679Orientation.signs box18679_11_gram13_run0 0 0 3 9 (-94017899261327) true = box18679_11_gram13_right := by decide +kernel

private def box18679_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram13_left.bind (run row18679Orientation.signs 1 0x9083))).map Grid.toRows)
private def box18679_11_gram14_run0 : Option (Grid 12) := box18679_11_gram14_run0Rows.map Grid.ofRows
private theorem box18679_11_gram14_run0_eq : (box18679_11_gram13_left.bind (run row18679Orientation.signs 1 0x9083)) = box18679_11_gram14_run0 := by decide +kernel

private theorem box18679_11_gram14_run : box18679_11_gram13_left.bind (run row18679Orientation.signs 1 0x9083) = box18679_11_gram14_run0 :=
  box18679_11_gram14_run0_eq

private def box18679_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram14_run0 0 0 3 4 (70747879375896) false).map Grid.toRows)
private def box18679_11_gram14_left : Option (Grid 12) := box18679_11_gram14_leftRows.map Grid.ofRows
private theorem box18679_11_gram14_left_eq : splitChild? row18679Orientation.signs box18679_11_gram14_run0 0 0 3 4 (70747879375896) false = box18679_11_gram14_left := by decide +kernel

private def box18679_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram14_run0 0 0 3 4 (70747879375896) true).map Grid.toRows)
private def box18679_11_gram14_right : Option (Grid 12) := box18679_11_gram14_rightRows.map Grid.ofRows
private theorem box18679_11_gram14_right_eq : splitChild? row18679Orientation.signs box18679_11_gram14_run0 0 0 3 4 (70747879375896) true = box18679_11_gram14_right := by decide +kernel

private def box18679_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram14_left.bind (run row18679Orientation.signs 18 0x403232614280218032402140431082b992b8b29863944083926382438143804363413240))).map Grid.toRows)
private def box18679_11_gram15_run0 : Option (Grid 12) := box18679_11_gram15_run0Rows.map Grid.ofRows
private theorem box18679_11_gram15_run0_eq : (box18679_11_gram14_left.bind (run row18679Orientation.signs 18 0x403232614280218032402140431082b992b8b29863944083926382438143804363413240)) = box18679_11_gram15_run0 := by decide +kernel

private theorem box18679_11_gram15_run : box18679_11_gram14_left.bind (run row18679Orientation.signs 18 0x403232614280218032402140431082b992b8b29863944083926382438143804363413240) = box18679_11_gram15_run0 :=
  box18679_11_gram15_run0_eq

def box18679_11_gram15 : Tree 12 := .close 18 0x403232614280218032402140431082b992b8b29863944083926382438143804363413240
private theorem box18679_11_gram15_checked : box18679_11_gram15.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box18679_11_gram15_run (by decide +kernel)

private def box18679_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram14_right.bind (run row18679Orientation.signs 32 0xb480b420b29882b64296926386536392b06292b8b29882b6b26560849263653263212130b598b0986384b0846052864295326532b0618541502182403240b198908460842153824391438143543240313240))).map Grid.toRows)
private def box18679_11_gram16_run0 : Option (Grid 12) := box18679_11_gram16_run0Rows.map Grid.ofRows
private theorem box18679_11_gram16_run0_eq : (box18679_11_gram14_right.bind (run row18679Orientation.signs 32 0xb480b420b29882b64296926386536392b06292b8b29882b6b26560849263653263212130b598b0986384b0846052864295326532b0618541502182403240b198908460842153824391438143543240313240)) = box18679_11_gram16_run0 := by decide +kernel

private def box18679_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram16_run0.bind (run row18679Orientation.signs 9 0xb480b420b29882b64296926386536392b062))).map Grid.toRows)
private def box18679_11_gram16_run32 : Option (Grid 12) := box18679_11_gram16_run32Rows.map Grid.ofRows
private theorem box18679_11_gram16_run32_eq : (box18679_11_gram16_run0.bind (run row18679Orientation.signs 9 0xb480b420b29882b64296926386536392b062)) = box18679_11_gram16_run32 := by decide +kernel

private theorem box18679_11_gram16_run : box18679_11_gram14_right.bind (run row18679Orientation.signs 41 0xb480b420b29882b64296926386536392b06292b8b29882b6b26560849263653263212130b598b0986384b0846052864295326532b0618541502182403240b198908460842153824391438143543240313240) = box18679_11_gram16_run32 :=
  run_from_eq row18679Orientation.signs 32 9 0xb480b420b29882b64296926386536392b06292b8b29882b6b26560849263653263212130b598b0986384b0846052864295326532b0618541502182403240b198908460842153824391438143543240313240 box18679_11_gram16_run0_eq (box18679_11_gram16_run32_eq)

def box18679_11_gram16 : Tree 12 := .close 41 0xb480b420b29882b64296926386536392b06292b8b29882b6b26560849263653263212130b598b0986384b0846052864295326532b0618541502182403240b198908460842153824391438143543240313240
private theorem box18679_11_gram16_checked : box18679_11_gram16.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box18679_11_gram16_run (by decide +kernel)

def box18679_11_gram14 : Tree 12 := .split 1 0x9083 3 4 (70747879375896) box18679_11_gram15 box18679_11_gram16
private theorem box18679_11_gram14_checked : box18679_11_gram14.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box18679_11_gram14_run box18679_11_gram14_left_eq box18679_11_gram14_right_eq box18679_11_gram15_checked box18679_11_gram16_checked

private def box18679_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram13_right.bind (run row18679Orientation.signs 10 0x4293926363926321213032102196918392639243))).map Grid.toRows)
private def box18679_11_gram17_run0 : Option (Grid 12) := box18679_11_gram17_run0Rows.map Grid.ofRows
private theorem box18679_11_gram17_run0_eq : (box18679_11_gram13_right.bind (run row18679Orientation.signs 10 0x4293926363926321213032102196918392639243)) = box18679_11_gram17_run0 := by decide +kernel

private theorem box18679_11_gram17_run : box18679_11_gram13_right.bind (run row18679Orientation.signs 10 0x4293926363926321213032102196918392639243) = box18679_11_gram17_run0 :=
  box18679_11_gram17_run0_eq

def box18679_11_gram17 : Tree 12 := .close 10 0x4293926363926321213032102196918392639243
private theorem box18679_11_gram17_checked : box18679_11_gram17.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box18679_11_gram17_run (by decide +kernel)

def box18679_11_gram13 : Tree 12 := .split 17 0x43803240213091748043864240314380824032407430403143808143804363414031 3 9 (-94017899261327) box18679_11_gram14 box18679_11_gram17
private theorem box18679_11_gram13_checked : box18679_11_gram13.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box18679_11_gram13_run box18679_11_gram13_left_eq box18679_11_gram13_right_eq box18679_11_gram14_checked box18679_11_gram17_checked

private def box18679_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram12_right.bind (run row18679Orientation.signs 4 0x2130824032404031))).map Grid.toRows)
private def box18679_11_gram18_run0 : Option (Grid 12) := box18679_11_gram18_run0Rows.map Grid.ofRows
private theorem box18679_11_gram18_run0_eq : (box18679_11_gram12_right.bind (run row18679Orientation.signs 4 0x2130824032404031)) = box18679_11_gram18_run0 := by decide +kernel

private theorem box18679_11_gram18_run : box18679_11_gram12_right.bind (run row18679Orientation.signs 4 0x2130824032404031) = box18679_11_gram18_run0 :=
  box18679_11_gram18_run0_eq

private def box18679_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram18_run0 0 0 3 9 (-94017899261327) false).map Grid.toRows)
private def box18679_11_gram18_left : Option (Grid 12) := box18679_11_gram18_leftRows.map Grid.ofRows
private theorem box18679_11_gram18_left_eq : splitChild? row18679Orientation.signs box18679_11_gram18_run0 0 0 3 9 (-94017899261327) false = box18679_11_gram18_left := by decide +kernel

private def box18679_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram18_run0 0 0 3 9 (-94017899261327) true).map Grid.toRows)
private def box18679_11_gram18_right : Option (Grid 12) := box18679_11_gram18_rightRows.map Grid.ofRows
private theorem box18679_11_gram18_right_eq : splitChild? row18679Orientation.signs box18679_11_gram18_run0 0 0 3 9 (-94017899261327) true = box18679_11_gram18_right := by decide +kernel

private theorem box18679_11_gram19_run : box18679_11_gram18_left.bind (run row18679Orientation.signs 0 0x0) = box18679_11_gram18_left :=
  run_from_zero row18679Orientation.signs 0 box18679_11_gram18_left

private def box18679_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram18_left 0 0 3 4 (107398025037804) false).map Grid.toRows)
private def box18679_11_gram19_left : Option (Grid 12) := box18679_11_gram19_leftRows.map Grid.ofRows
private theorem box18679_11_gram19_left_eq : splitChild? row18679Orientation.signs box18679_11_gram18_left 0 0 3 4 (107398025037804) false = box18679_11_gram19_left := by decide +kernel

private def box18679_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram18_left 0 0 3 4 (107398025037804) true).map Grid.toRows)
private def box18679_11_gram19_right : Option (Grid 12) := box18679_11_gram19_rightRows.map Grid.ofRows
private theorem box18679_11_gram19_right_eq : splitChild? row18679Orientation.signs box18679_11_gram18_left 0 0 3 4 (107398025037804) true = box18679_11_gram19_right := by decide +kernel

private def box18679_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram19_left.bind (run row18679Orientation.signs 29 0x21966184926386536392913292b8b29882b6b26592632143864263428240b5986532854142316321213063848642953254323240814321434031))).map Grid.toRows)
private def box18679_11_gram20_run0 : Option (Grid 12) := box18679_11_gram20_run0Rows.map Grid.ofRows
private theorem box18679_11_gram20_run0_eq : (box18679_11_gram19_left.bind (run row18679Orientation.signs 29 0x21966184926386536392913292b8b29882b6b26592632143864263428240b5986532854142316321213063848642953254323240814321434031)) = box18679_11_gram20_run0 := by decide +kernel

private theorem box18679_11_gram20_run : box18679_11_gram19_left.bind (run row18679Orientation.signs 29 0x21966184926386536392913292b8b29882b6b26592632143864263428240b5986532854142316321213063848642953254323240814321434031) = box18679_11_gram20_run0 :=
  box18679_11_gram20_run0_eq

def box18679_11_gram20 : Tree 12 := .close 29 0x21966184926386536392913292b8b29882b6b26592632143864263428240b5986532854142316321213063848642953254323240814321434031
private theorem box18679_11_gram20_checked : box18679_11_gram20.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box18679_11_gram20_run (by decide +kernel)

private def box18679_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram19_right.bind (run row18679Orientation.signs 13 0x9264926392b1b291423121303210b19863949243914381432143))).map Grid.toRows)
private def box18679_11_gram21_run0 : Option (Grid 12) := box18679_11_gram21_run0Rows.map Grid.ofRows
private theorem box18679_11_gram21_run0_eq : (box18679_11_gram19_right.bind (run row18679Orientation.signs 13 0x9264926392b1b291423121303210b19863949243914381432143)) = box18679_11_gram21_run0 := by decide +kernel

private theorem box18679_11_gram21_run : box18679_11_gram19_right.bind (run row18679Orientation.signs 13 0x9264926392b1b291423121303210b19863949243914381432143) = box18679_11_gram21_run0 :=
  box18679_11_gram21_run0_eq

def box18679_11_gram21 : Tree 12 := .close 13 0x9264926392b1b291423121303210b19863949243914381432143
private theorem box18679_11_gram21_checked : box18679_11_gram21.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box18679_11_gram21_run (by decide +kernel)

def box18679_11_gram19 : Tree 12 := .split 0 0x0 3 4 (107398025037804) box18679_11_gram20 box18679_11_gram21
private theorem box18679_11_gram19_checked : box18679_11_gram19.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box18679_11_gram19_run box18679_11_gram19_left_eq box18679_11_gram19_right_eq box18679_11_gram20_checked box18679_11_gram21_checked

private def box18679_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram18_right.bind (run row18679Orientation.signs 2 0x63848642))).map Grid.toRows)
private def box18679_11_gram22_run0 : Option (Grid 12) := box18679_11_gram22_run0Rows.map Grid.ofRows
private theorem box18679_11_gram22_run0_eq : (box18679_11_gram18_right.bind (run row18679Orientation.signs 2 0x63848642)) = box18679_11_gram22_run0 := by decide +kernel

private theorem box18679_11_gram22_run : box18679_11_gram18_right.bind (run row18679Orientation.signs 2 0x63848642) = box18679_11_gram22_run0 :=
  box18679_11_gram22_run0_eq

private def box18679_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram22_run0 0 0 3 4 (107398025037804) false).map Grid.toRows)
private def box18679_11_gram22_left : Option (Grid 12) := box18679_11_gram22_leftRows.map Grid.ofRows
private theorem box18679_11_gram22_left_eq : splitChild? row18679Orientation.signs box18679_11_gram22_run0 0 0 3 4 (107398025037804) false = box18679_11_gram22_left := by decide +kernel

private def box18679_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram22_run0 0 0 3 4 (107398025037804) true).map Grid.toRows)
private def box18679_11_gram22_right : Option (Grid 12) := box18679_11_gram22_rightRows.map Grid.ofRows
private theorem box18679_11_gram22_right_eq : splitChild? row18679Orientation.signs box18679_11_gram22_run0 0 0 3 4 (107398025037804) true = box18679_11_gram22_right := by decide +kernel

private def box18679_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram22_left.bind (run row18679Orientation.signs 23 0x908393629062904280429832423163214280213082b992b8b29882b66084b2939263214363428240324063844031))).map Grid.toRows)
private def box18679_11_gram23_run0 : Option (Grid 12) := box18679_11_gram23_run0Rows.map Grid.ofRows
private theorem box18679_11_gram23_run0_eq : (box18679_11_gram22_left.bind (run row18679Orientation.signs 23 0x908393629062904280429832423163214280213082b992b8b29882b66084b2939263214363428240324063844031)) = box18679_11_gram23_run0 := by decide +kernel

private theorem box18679_11_gram23_run : box18679_11_gram22_left.bind (run row18679Orientation.signs 23 0x908393629062904280429832423163214280213082b992b8b29882b66084b2939263214363428240324063844031) = box18679_11_gram23_run0 :=
  box18679_11_gram23_run0_eq

def box18679_11_gram23 : Tree 12 := .close 23 0x908393629062904280429832423163214280213082b992b8b29882b66084b2939263214363428240324063844031
private theorem box18679_11_gram23_checked : box18679_11_gram23.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box18679_11_gram23_run (by decide +kernel)

private def box18679_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram22_right.bind (run row18679Orientation.signs 14 0x42b3b293b483b392b932b4323210b398b38492632143634242313240))).map Grid.toRows)
private def box18679_11_gram24_run0 : Option (Grid 12) := box18679_11_gram24_run0Rows.map Grid.ofRows
private theorem box18679_11_gram24_run0_eq : (box18679_11_gram22_right.bind (run row18679Orientation.signs 14 0x42b3b293b483b392b932b4323210b398b38492632143634242313240)) = box18679_11_gram24_run0 := by decide +kernel

private theorem box18679_11_gram24_run : box18679_11_gram22_right.bind (run row18679Orientation.signs 14 0x42b3b293b483b392b932b4323210b398b38492632143634242313240) = box18679_11_gram24_run0 :=
  box18679_11_gram24_run0_eq

def box18679_11_gram24 : Tree 12 := .close 14 0x42b3b293b483b392b932b4323210b398b38492632143634242313240
private theorem box18679_11_gram24_checked : box18679_11_gram24.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box18679_11_gram24_run (by decide +kernel)

def box18679_11_gram22 : Tree 12 := .split 2 0x63848642 3 4 (107398025037804) box18679_11_gram23 box18679_11_gram24
private theorem box18679_11_gram22_checked : box18679_11_gram22.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box18679_11_gram22_run box18679_11_gram22_left_eq box18679_11_gram22_right_eq box18679_11_gram23_checked box18679_11_gram24_checked

def box18679_11_gram18 : Tree 12 := .split 4 0x2130824032404031 3 9 (-94017899261327) box18679_11_gram19 box18679_11_gram22
private theorem box18679_11_gram18_checked : box18679_11_gram18.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box18679_11_gram18_run box18679_11_gram18_left_eq box18679_11_gram18_right_eq box18679_11_gram19_checked box18679_11_gram22_checked

def box18679_11_gram12 : Tree 12 := .split 0 0x0 3 4 (87955814712927) box18679_11_gram13 box18679_11_gram18
private theorem box18679_11_gram12_checked : box18679_11_gram12.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box18679_11_gram12_run box18679_11_gram12_left_eq box18679_11_gram12_right_eq box18679_11_gram13_checked box18679_11_gram18_checked

private def box18679_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram11_right.bind (run row18679Orientation.signs 22 0x40b8b496b0626052b932502121303210219692846084917474b392b3b2938642b43282404296829492b3b398))).map Grid.toRows)
private def box18679_11_gram25_run0 : Option (Grid 12) := box18679_11_gram25_run0Rows.map Grid.ofRows
private theorem box18679_11_gram25_run0_eq : (box18679_11_gram11_right.bind (run row18679Orientation.signs 22 0x40b8b496b0626052b932502121303210219692846084917474b392b3b2938642b43282404296829492b3b398)) = box18679_11_gram25_run0 := by decide +kernel

private theorem box18679_11_gram25_run : box18679_11_gram11_right.bind (run row18679Orientation.signs 22 0x40b8b496b0626052b932502121303210219692846084917474b392b3b2938642b43282404296829492b3b398) = box18679_11_gram25_run0 :=
  box18679_11_gram25_run0_eq

def box18679_11_gram25 : Tree 12 := .close 22 0x40b8b496b0626052b932502121303210219692846084917474b392b3b2938642b43282404296829492b3b398
private theorem box18679_11_gram25_checked : box18679_11_gram25.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box18679_11_gram25_run (by decide +kernel)

def box18679_11_gram11 : Tree 12 := .split 4 0x9284824082318143 3 9 (-71177256309251) box18679_11_gram12 box18679_11_gram25
private theorem box18679_11_gram11_checked : box18679_11_gram11.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box18679_11_gram11_run box18679_11_gram11_left_eq box18679_11_gram11_right_eq box18679_11_gram12_checked box18679_11_gram25_checked

private def box18679_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram10_right.bind (run row18679Orientation.signs 7 0x8231819491749043743142314031))).map Grid.toRows)
private def box18679_11_gram26_run0 : Option (Grid 12) := box18679_11_gram26_run0Rows.map Grid.ofRows
private theorem box18679_11_gram26_run0_eq : (box18679_11_gram10_right.bind (run row18679Orientation.signs 7 0x8231819491749043743142314031)) = box18679_11_gram26_run0 := by decide +kernel

private theorem box18679_11_gram26_run : box18679_11_gram10_right.bind (run row18679Orientation.signs 7 0x8231819491749043743142314031) = box18679_11_gram26_run0 :=
  box18679_11_gram26_run0_eq

private def box18679_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram26_run0 0 0 3 9 (-71177256309251) false).map Grid.toRows)
private def box18679_11_gram26_left : Option (Grid 12) := box18679_11_gram26_leftRows.map Grid.ofRows
private theorem box18679_11_gram26_left_eq : splitChild? row18679Orientation.signs box18679_11_gram26_run0 0 0 3 9 (-71177256309251) false = box18679_11_gram26_left := by decide +kernel

private def box18679_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_11_gram26_run0 0 0 3 9 (-71177256309251) true).map Grid.toRows)
private def box18679_11_gram26_right : Option (Grid 12) := box18679_11_gram26_rightRows.map Grid.ofRows
private theorem box18679_11_gram26_right_eq : splitChild? row18679Orientation.signs box18679_11_gram26_run0 0 0 3 9 (-71177256309251) true = box18679_11_gram26_right := by decide +kernel

private def box18679_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram26_left.bind (run row18679Orientation.signs 13 0xb29882b6b2969264864242312130928482403240423140314398))).map Grid.toRows)
private def box18679_11_gram27_run0 : Option (Grid 12) := box18679_11_gram27_run0Rows.map Grid.ofRows
private theorem box18679_11_gram27_run0_eq : (box18679_11_gram26_left.bind (run row18679Orientation.signs 13 0xb29882b6b2969264864242312130928482403240423140314398)) = box18679_11_gram27_run0 := by decide +kernel

private theorem box18679_11_gram27_run : box18679_11_gram26_left.bind (run row18679Orientation.signs 13 0xb29882b6b2969264864242312130928482403240423140314398) = box18679_11_gram27_run0 :=
  box18679_11_gram27_run0_eq

def box18679_11_gram27 : Tree 12 := .close 13 0xb29882b6b2969264864242312130928482403240423140314398
private theorem box18679_11_gram27_checked : box18679_11_gram27.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box18679_11_gram27_run (by decide +kernel)

private def box18679_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_11_gram26_right.bind (run row18679Orientation.signs 29 0x4280824082b6429686b4926363428231b48063b88194917474b3b483b352b052b532b253b352b532b253b593b2939532b098926492b3b083b398))).map Grid.toRows)
private def box18679_11_gram28_run0 : Option (Grid 12) := box18679_11_gram28_run0Rows.map Grid.ofRows
private theorem box18679_11_gram28_run0_eq : (box18679_11_gram26_right.bind (run row18679Orientation.signs 29 0x4280824082b6429686b4926363428231b48063b88194917474b3b483b352b052b532b253b352b532b253b593b2939532b098926492b3b083b398)) = box18679_11_gram28_run0 := by decide +kernel

private theorem box18679_11_gram28_run : box18679_11_gram26_right.bind (run row18679Orientation.signs 29 0x4280824082b6429686b4926363428231b48063b88194917474b3b483b352b052b532b253b352b532b253b593b2939532b098926492b3b083b398) = box18679_11_gram28_run0 :=
  box18679_11_gram28_run0_eq

def box18679_11_gram28 : Tree 12 := .close 29 0x4280824082b6429686b4926363428231b48063b88194917474b3b483b352b052b532b253b352b532b253b593b2939532b098926492b3b083b398
private theorem box18679_11_gram28_checked : box18679_11_gram28.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box18679_11_gram28_run (by decide +kernel)

def box18679_11_gram26 : Tree 12 := .split 7 0x8231819491749043743142314031 3 9 (-71177256309251) box18679_11_gram27 box18679_11_gram28
private theorem box18679_11_gram26_checked : box18679_11_gram26.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box18679_11_gram26_run box18679_11_gram26_left_eq box18679_11_gram26_right_eq box18679_11_gram27_checked box18679_11_gram28_checked

def box18679_11_gram10 : Tree 12 := .split 19 0x2130321021535021823021303210215321303210215321303210215321303210215321303210 3 4 (126840235362682) box18679_11_gram11 box18679_11_gram26
private theorem box18679_11_gram10_checked : box18679_11_gram10.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box18679_11_gram10_run box18679_11_gram10_left_eq box18679_11_gram10_right_eq box18679_11_gram11_checked box18679_11_gram26_checked

def box18679_11_gram0 : Tree 12 := .split 9 0x86b9b4982153957143716351438021303210 3 9 (-116858542213403) box18679_11_gram1 box18679_11_gram10
private theorem box18679_11_gram0_checked : box18679_11_gram0.checkToFrom row18679Orientation.signs (fun _ => false) box18679_11_start = true :=
  Tree.checkToFrom_split_eq box18679_11_gram0_run box18679_11_gram0_left_eq box18679_11_gram0_right_eq box18679_11_gram1_checked box18679_11_gram10_checked

def box18679_11 : CoherenceTree 12 := .box box18679_11_gram0

theorem box18679_11_checked : box18679_11.withAngles row18679Pattern row18679Orientation.signs row18679Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18679Pattern) (s := row18679Orientation.signs) (cuts := row18679Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box18679_11_gram0)
    box18679_11_start_eq box18679_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

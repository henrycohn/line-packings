module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box04.Bounds

/-! # Gram checks for row 20987 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box20987_4_gram15_run : box20987_4_gram14_left.bind (run row20987Orientation.signs 0 0x0) = box20987_4_gram14_left :=
  run_from_zero row20987Orientation.signs 0 box20987_4_gram14_left

private def box20987_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram14_left 0 0 0 7 (82698574514024) false).map Grid.toRows)
private def box20987_4_gram15_left : Option (Grid 12) := box20987_4_gram15_leftRows.map Grid.ofRows
private theorem box20987_4_gram15_left_eq : splitChild? row20987Orientation.signs box20987_4_gram14_left 0 0 0 7 (82698574514024) false = box20987_4_gram15_left := by decide +kernel

private def box20987_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram14_left 0 0 0 7 (82698574514024) true).map Grid.toRows)
private def box20987_4_gram15_right : Option (Grid 12) := box20987_4_gram15_rightRows.map Grid.ofRows
private theorem box20987_4_gram15_right_eq : splitChild? row20987Orientation.signs box20987_4_gram14_left 0 0 0 7 (82698574514024) true = box20987_4_gram15_right := by decide +kernel

private def box20987_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram15_left.bind (run row20987Orientation.signs 5 0x75317540734071407130))).map Grid.toRows)
private def box20987_4_gram16_run0 : Option (Grid 12) := box20987_4_gram16_run0Rows.map Grid.ofRows
private theorem box20987_4_gram16_run0_eq : (box20987_4_gram15_left.bind (run row20987Orientation.signs 5 0x75317540734071407130)) = box20987_4_gram16_run0 := by decide +kernel

private theorem box20987_4_gram16_run : box20987_4_gram15_left.bind (run row20987Orientation.signs 5 0x75317540734071407130) = box20987_4_gram16_run0 :=
  box20987_4_gram16_run0_eq

def box20987_4_gram16 : Tree 12 := .close 5 0x75317540734071407130
private theorem box20987_4_gram16_checked : box20987_4_gram16.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box20987_4_gram16_run (by decide +kernel)

private def box20987_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram15_right.bind (run row20987Orientation.signs 1 0x7640))).map Grid.toRows)
private def box20987_4_gram17_run0 : Option (Grid 12) := box20987_4_gram17_run0Rows.map Grid.ofRows
private theorem box20987_4_gram17_run0_eq : (box20987_4_gram15_right.bind (run row20987Orientation.signs 1 0x7640)) = box20987_4_gram17_run0 := by decide +kernel

private theorem box20987_4_gram17_run : box20987_4_gram15_right.bind (run row20987Orientation.signs 1 0x7640) = box20987_4_gram17_run0 :=
  box20987_4_gram17_run0_eq

private def box20987_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram17_run0 0 0 0 11 (96925783428275) false).map Grid.toRows)
private def box20987_4_gram17_left : Option (Grid 12) := box20987_4_gram17_leftRows.map Grid.ofRows
private theorem box20987_4_gram17_left_eq : splitChild? row20987Orientation.signs box20987_4_gram17_run0 0 0 0 11 (96925783428275) false = box20987_4_gram17_left := by decide +kernel

private def box20987_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram17_run0 0 0 0 11 (96925783428275) true).map Grid.toRows)
private def box20987_4_gram17_right : Option (Grid 12) := box20987_4_gram17_rightRows.map Grid.ofRows
private theorem box20987_4_gram17_right_eq : splitChild? row20987Orientation.signs box20987_4_gram17_run0 0 0 0 11 (96925783428275) true = box20987_4_gram17_right := by decide +kernel

private def box20987_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram17_left.bind (run row20987Orientation.signs 2 0xb672b270))).map Grid.toRows)
private def box20987_4_gram18_run0 : Option (Grid 12) := box20987_4_gram18_run0Rows.map Grid.ofRows
private theorem box20987_4_gram18_run0_eq : (box20987_4_gram17_left.bind (run row20987Orientation.signs 2 0xb672b270)) = box20987_4_gram18_run0 := by decide +kernel

private theorem box20987_4_gram18_run : box20987_4_gram17_left.bind (run row20987Orientation.signs 2 0xb672b270) = box20987_4_gram18_run0 :=
  box20987_4_gram18_run0_eq

private def box20987_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram18_run0 0 0 0 7 (107838212023309) false).map Grid.toRows)
private def box20987_4_gram18_left : Option (Grid 12) := box20987_4_gram18_leftRows.map Grid.ofRows
private theorem box20987_4_gram18_left_eq : splitChild? row20987Orientation.signs box20987_4_gram18_run0 0 0 0 7 (107838212023309) false = box20987_4_gram18_left := by decide +kernel

private def box20987_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram18_run0 0 0 0 7 (107838212023309) true).map Grid.toRows)
private def box20987_4_gram18_right : Option (Grid 12) := box20987_4_gram18_rightRows.map Grid.ofRows
private theorem box20987_4_gram18_right_eq : splitChild? row20987Orientation.signs box20987_4_gram18_run0 0 0 0 7 (107838212023309) true = box20987_4_gram18_right := by decide +kernel

private def box20987_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram18_left.bind (run row20987Orientation.signs 32 0x98a698759675657498738673857398719671937187b086b0764085b993b893b797b591b59175b5747354705480b3807360525371b4705470b370b540b1407140b4756574507473547154705453415041b570b4705470b4607540547150717541b670764071407130))).map Grid.toRows)
private def box20987_4_gram19_run0 : Option (Grid 12) := box20987_4_gram19_run0Rows.map Grid.ofRows
private theorem box20987_4_gram19_run0_eq : (box20987_4_gram18_left.bind (run row20987Orientation.signs 32 0x98a698759675657498738673857398719671937187b086b0764085b993b893b797b591b59175b5747354705480b3807360525371b4705470b370b540b1407140b4756574507473547154705453415041b570b4705470b4607540547150717541b670764071407130)) = box20987_4_gram19_run0 := by decide +kernel

private def box20987_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram19_run0.bind (run row20987Orientation.signs 20 0x98a698759675657498738673857398719671937187b086b0764085b993b893b797b591b59175b574))).map Grid.toRows)
private def box20987_4_gram19_run32 : Option (Grid 12) := box20987_4_gram19_run32Rows.map Grid.ofRows
private theorem box20987_4_gram19_run32_eq : (box20987_4_gram19_run0.bind (run row20987Orientation.signs 20 0x98a698759675657498738673857398719671937187b086b0764085b993b893b797b591b59175b574)) = box20987_4_gram19_run32 := by decide +kernel

private theorem box20987_4_gram19_run : box20987_4_gram18_left.bind (run row20987Orientation.signs 52 0x98a698759675657498738673857398719671937187b086b0764085b993b893b797b591b59175b5747354705480b3807360525371b4705470b370b540b1407140b4756574507473547154705453415041b570b4705470b4607540547150717541b670764071407130) = box20987_4_gram19_run32 :=
  run_from_eq row20987Orientation.signs 32 20 0x98a698759675657498738673857398719671937187b086b0764085b993b893b797b591b59175b5747354705480b3807360525371b4705470b370b540b1407140b4756574507473547154705453415041b570b4705470b4607540547150717541b670764071407130 box20987_4_gram19_run0_eq (box20987_4_gram19_run32_eq)

def box20987_4_gram19 : Tree 12 := .close 52 0x98a698759675657498738673857398719671937187b086b0764085b993b893b797b591b59175b5747354705480b3807360525371b4705470b370b540b1407140b4756574507473547154705453415041b570b4705470b4607540547150717541b670764071407130
private theorem box20987_4_gram19_checked : box20987_4_gram19.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box20987_4_gram19_run (by decide +kernel)

private def box20987_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram18_right.bind (run row20987Orientation.signs 15 0x7032b67032707364607276406340607276406072703232b0b370b2707640))).map Grid.toRows)
private def box20987_4_gram20_run0 : Option (Grid 12) := box20987_4_gram20_run0Rows.map Grid.ofRows
private theorem box20987_4_gram20_run0_eq : (box20987_4_gram18_right.bind (run row20987Orientation.signs 15 0x7032b67032707364607276406340607276406072703232b0b370b2707640)) = box20987_4_gram20_run0 := by decide +kernel

private theorem box20987_4_gram20_run : box20987_4_gram18_right.bind (run row20987Orientation.signs 15 0x7032b67032707364607276406340607276406072703232b0b370b2707640) = box20987_4_gram20_run0 :=
  box20987_4_gram20_run0_eq

private def box20987_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram20_run0 0 0 0 11 (78807570220791) false).map Grid.toRows)
private def box20987_4_gram20_left : Option (Grid 12) := box20987_4_gram20_leftRows.map Grid.ofRows
private theorem box20987_4_gram20_left_eq : splitChild? row20987Orientation.signs box20987_4_gram20_run0 0 0 0 11 (78807570220791) false = box20987_4_gram20_left := by decide +kernel

private def box20987_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram20_run0 0 0 0 11 (78807570220791) true).map Grid.toRows)
private def box20987_4_gram20_right : Option (Grid 12) := box20987_4_gram20_rightRows.map Grid.ofRows
private theorem box20987_4_gram20_right_eq : splitChild? row20987Orientation.signs box20987_4_gram20_run0 0 0 0 11 (78807570220791) true = box20987_4_gram20_right := by decide +kernel

private def box20987_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram20_left.bind (run row20987Orientation.signs 32 0x75b99753b53275329341b34093b89871714091b59175736487b3b573b532703297b194b132b0b470b370b2707640b3407140b13091b591757364b573b273b5327532703232b0b470b370b2707640b3407140b1307364b273703232b0b470b370b2707640b3407132703232b0b470b370b270b4602130))).map Grid.toRows)
private def box20987_4_gram21_run0 : Option (Grid 12) := box20987_4_gram21_run0Rows.map Grid.ofRows
private theorem box20987_4_gram21_run0_eq : (box20987_4_gram20_left.bind (run row20987Orientation.signs 32 0x75b99753b53275329341b34093b89871714091b59175736487b3b573b532703297b194b132b0b470b370b2707640b3407140b13091b591757364b573b273b5327532703232b0b470b370b2707640b3407140b1307364b273703232b0b470b370b2707640b3407132703232b0b470b370b270b4602130)) = box20987_4_gram21_run0 := by decide +kernel

private def box20987_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram21_run0.bind (run row20987Orientation.signs 27 0x75b99753b53275329341b34093b89871714091b59175736487b3b573b532703297b194b132b0b470b370b2707640b3407140b13091b5))).map Grid.toRows)
private def box20987_4_gram21_run32 : Option (Grid 12) := box20987_4_gram21_run32Rows.map Grid.ofRows
private theorem box20987_4_gram21_run32_eq : (box20987_4_gram21_run0.bind (run row20987Orientation.signs 27 0x75b99753b53275329341b34093b89871714091b59175736487b3b573b532703297b194b132b0b470b370b2707640b3407140b13091b5)) = box20987_4_gram21_run32 := by decide +kernel

private theorem box20987_4_gram21_run : box20987_4_gram20_left.bind (run row20987Orientation.signs 59 0x75b99753b53275329341b34093b89871714091b59175736487b3b573b532703297b194b132b0b470b370b2707640b3407140b13091b591757364b573b273b5327532703232b0b470b370b2707640b3407140b1307364b273703232b0b470b370b2707640b3407132703232b0b470b370b270b4602130) = box20987_4_gram21_run32 :=
  run_from_eq row20987Orientation.signs 32 27 0x75b99753b53275329341b34093b89871714091b59175736487b3b573b532703297b194b132b0b470b370b2707640b3407140b13091b591757364b573b273b5327532703232b0b470b370b2707640b3407140b1307364b273703232b0b470b370b2707640b3407132703232b0b470b370b270b4602130 box20987_4_gram21_run0_eq (box20987_4_gram21_run32_eq)

def box20987_4_gram21 : Tree 12 := .close 59 0x75b99753b53275329341b34093b89871714091b59175736487b3b573b532703297b194b132b0b470b370b2707640b3407140b13091b591757364b573b273b5327532703232b0b470b370b2707640b3407140b1307364b273703232b0b470b370b2707640b3407132703232b0b470b370b270b4602130
private theorem box20987_4_gram21_checked : box20987_4_gram21.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box20987_4_gram21_run (by decide +kernel)

private def box20987_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram20_right.bind (run row20987Orientation.signs 12 0xb273703232b0b340b470b460b273703232b0b670b370b270))).map Grid.toRows)
private def box20987_4_gram22_run0 : Option (Grid 12) := box20987_4_gram22_run0Rows.map Grid.ofRows
private theorem box20987_4_gram22_run0_eq : (box20987_4_gram20_right.bind (run row20987Orientation.signs 12 0xb273703232b0b340b470b460b273703232b0b670b370b270)) = box20987_4_gram22_run0 := by decide +kernel

private theorem box20987_4_gram22_run : box20987_4_gram20_right.bind (run row20987Orientation.signs 12 0xb273703232b0b340b470b460b273703232b0b670b370b270) = box20987_4_gram22_run0 :=
  box20987_4_gram22_run0_eq

private def box20987_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram22_run0 0 0 0 7 (119405422840145) false).map Grid.toRows)
private def box20987_4_gram22_left : Option (Grid 12) := box20987_4_gram22_leftRows.map Grid.ofRows
private theorem box20987_4_gram22_left_eq : splitChild? row20987Orientation.signs box20987_4_gram22_run0 0 0 0 7 (119405422840145) false = box20987_4_gram22_left := by decide +kernel

private def box20987_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram22_run0 0 0 0 7 (119405422840145) true).map Grid.toRows)
private def box20987_4_gram22_right : Option (Grid 12) := box20987_4_gram22_rightRows.map Grid.ofRows
private theorem box20987_4_gram22_right_eq : splitChild? row20987Orientation.signs box20987_4_gram22_run0 0 0 0 7 (119405422840145) true = box20987_4_gram22_right := by decide +kernel

private def box20987_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram22_left.bind (run row20987Orientation.signs 23 0x8795987597b385739871937193b893b797b591b5917587b3b573b53275325371b370b270327073407140b1307130))).map Grid.toRows)
private def box20987_4_gram23_run0 : Option (Grid 12) := box20987_4_gram23_run0Rows.map Grid.ofRows
private theorem box20987_4_gram23_run0_eq : (box20987_4_gram22_left.bind (run row20987Orientation.signs 23 0x8795987597b385739871937193b893b797b591b5917587b3b573b53275325371b370b270327073407140b1307130)) = box20987_4_gram23_run0 := by decide +kernel

private theorem box20987_4_gram23_run : box20987_4_gram22_left.bind (run row20987Orientation.signs 23 0x8795987597b385739871937193b893b797b591b5917587b3b573b53275325371b370b270327073407140b1307130) = box20987_4_gram23_run0 :=
  box20987_4_gram23_run0_eq

def box20987_4_gram23 : Tree 12 := .close 23 0x8795987597b385739871937193b893b797b591b5917587b3b573b53275325371b370b270327073407140b1307130
private theorem box20987_4_gram23_checked : box20987_4_gram23.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box20987_4_gram23_run (by decide +kernel)

private def box20987_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram22_right.bind (run row20987Orientation.signs 32 0x918798a69875917587b385738173753297b196b19871537187b086b032b0b670b370b160b6407640b34071406140b13097b591b5917580b3b57380736072b53275327032537132b0b470b370b27076407140b13071307320))).map Grid.toRows)
private def box20987_4_gram24_run0 : Option (Grid 12) := box20987_4_gram24_run0Rows.map Grid.ofRows
private theorem box20987_4_gram24_run0_eq : (box20987_4_gram22_right.bind (run row20987Orientation.signs 32 0x918798a69875917587b385738173753297b196b19871537187b086b032b0b670b370b160b6407640b34071406140b13097b591b5917580b3b57380736072b53275327032537132b0b470b370b27076407140b13071307320)) = box20987_4_gram24_run0 := by decide +kernel

private def box20987_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram24_run0.bind (run row20987Orientation.signs 12 0x918798a69875917587b385738173753297b196b198715371))).map Grid.toRows)
private def box20987_4_gram24_run32 : Option (Grid 12) := box20987_4_gram24_run32Rows.map Grid.ofRows
private theorem box20987_4_gram24_run32_eq : (box20987_4_gram24_run0.bind (run row20987Orientation.signs 12 0x918798a69875917587b385738173753297b196b198715371)) = box20987_4_gram24_run32 := by decide +kernel

private theorem box20987_4_gram24_run : box20987_4_gram22_right.bind (run row20987Orientation.signs 44 0x918798a69875917587b385738173753297b196b19871537187b086b032b0b670b370b160b6407640b34071406140b13097b591b5917580b3b57380736072b53275327032537132b0b470b370b27076407140b13071307320) = box20987_4_gram24_run32 :=
  run_from_eq row20987Orientation.signs 32 12 0x918798a69875917587b385738173753297b196b19871537187b086b032b0b670b370b160b6407640b34071406140b13097b591b5917580b3b57380736072b53275327032537132b0b470b370b27076407140b13071307320 box20987_4_gram24_run0_eq (box20987_4_gram24_run32_eq)

def box20987_4_gram24 : Tree 12 := .close 44 0x918798a69875917587b385738173753297b196b19871537187b086b032b0b670b370b160b6407640b34071406140b13097b591b5917580b3b57380736072b53275327032537132b0b470b370b27076407140b13071307320
private theorem box20987_4_gram24_checked : box20987_4_gram24.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box20987_4_gram24_run (by decide +kernel)

def box20987_4_gram22 : Tree 12 := .split 12 0xb273703232b0b340b470b460b273703232b0b670b370b270 0 7 (119405422840145) box20987_4_gram23 box20987_4_gram24
private theorem box20987_4_gram22_checked : box20987_4_gram22.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box20987_4_gram22_run box20987_4_gram22_left_eq box20987_4_gram22_right_eq box20987_4_gram23_checked box20987_4_gram24_checked

def box20987_4_gram20 : Tree 12 := .split 15 0x7032b67032707364607276406340607276406072703232b0b370b2707640 0 11 (78807570220791) box20987_4_gram21 box20987_4_gram22
private theorem box20987_4_gram20_checked : box20987_4_gram20.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box20987_4_gram20_run box20987_4_gram20_left_eq box20987_4_gram20_right_eq box20987_4_gram21_checked box20987_4_gram22_checked

def box20987_4_gram18 : Tree 12 := .split 2 0xb672b270 0 7 (107838212023309) box20987_4_gram19 box20987_4_gram20
private theorem box20987_4_gram18_checked : box20987_4_gram18.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram17_left = true :=
  Tree.checkToFrom_split_eq box20987_4_gram18_run box20987_4_gram18_left_eq box20987_4_gram18_right_eq box20987_4_gram19_checked box20987_4_gram20_checked

private def box20987_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram17_right.bind (run row20987Orientation.signs 2 0xb672b270))).map Grid.toRows)
private def box20987_4_gram25_run0 : Option (Grid 12) := box20987_4_gram25_run0Rows.map Grid.ofRows
private theorem box20987_4_gram25_run0_eq : (box20987_4_gram17_right.bind (run row20987Orientation.signs 2 0xb672b270)) = box20987_4_gram25_run0 := by decide +kernel

private theorem box20987_4_gram25_run : box20987_4_gram17_right.bind (run row20987Orientation.signs 2 0xb672b270) = box20987_4_gram25_run0 :=
  box20987_4_gram25_run0_eq

private def box20987_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram25_run0 0 0 0 7 (107838212023309) false).map Grid.toRows)
private def box20987_4_gram25_left : Option (Grid 12) := box20987_4_gram25_leftRows.map Grid.ofRows
private theorem box20987_4_gram25_left_eq : splitChild? row20987Orientation.signs box20987_4_gram25_run0 0 0 0 7 (107838212023309) false = box20987_4_gram25_left := by decide +kernel

private def box20987_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram25_run0 0 0 0 7 (107838212023309) true).map Grid.toRows)
private def box20987_4_gram25_right : Option (Grid 12) := box20987_4_gram25_rightRows.map Grid.ofRows
private theorem box20987_4_gram25_right_eq : splitChild? row20987Orientation.signs box20987_4_gram25_run0 0 0 0 7 (107838212023309) true = box20987_4_gram25_right := by decide +kernel

private def box20987_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram25_left.bind (run row20987Orientation.signs 32 0x408580b485738073845385a6657486736543637287b186715371b470547076406340b1407140b47573547154705460525341504187b0b5706570b47054707540b430b130541065745074607254717541b3707640734071407130))).map Grid.toRows)
private def box20987_4_gram26_run0 : Option (Grid 12) := box20987_4_gram26_run0Rows.map Grid.ofRows
private theorem box20987_4_gram26_run0_eq : (box20987_4_gram25_left.bind (run row20987Orientation.signs 32 0x408580b485738073845385a6657486736543637287b186715371b470547076406340b1407140b47573547154705460525341504187b0b5706570b47054707540b430b130541065745074607254717541b3707640734071407130)) = box20987_4_gram26_run0 := by decide +kernel

private def box20987_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram26_run0.bind (run row20987Orientation.signs 13 0x408580b485738073845385a6657486736543637287b186715371))).map Grid.toRows)
private def box20987_4_gram26_run32 : Option (Grid 12) := box20987_4_gram26_run32Rows.map Grid.ofRows
private theorem box20987_4_gram26_run32_eq : (box20987_4_gram26_run0.bind (run row20987Orientation.signs 13 0x408580b485738073845385a6657486736543637287b186715371)) = box20987_4_gram26_run32 := by decide +kernel

private theorem box20987_4_gram26_run : box20987_4_gram25_left.bind (run row20987Orientation.signs 45 0x408580b485738073845385a6657486736543637287b186715371b470547076406340b1407140b47573547154705460525341504187b0b5706570b47054707540b430b130541065745074607254717541b3707640734071407130) = box20987_4_gram26_run32 :=
  run_from_eq row20987Orientation.signs 32 13 0x408580b485738073845385a6657486736543637287b186715371b470547076406340b1407140b47573547154705460525341504187b0b5706570b47054707540b430b130541065745074607254717541b3707640734071407130 box20987_4_gram26_run0_eq (box20987_4_gram26_run32_eq)

def box20987_4_gram26 : Tree 12 := .close 45 0x408580b485738073845385a6657486736543637287b186715371b470547076406340b1407140b47573547154705460525341504187b0b5706570b47054707540b430b130541065745074607254717541b3707640734071407130
private theorem box20987_4_gram26_checked : box20987_4_gram26.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box20987_4_gram26_run (by decide +kernel)

private def box20987_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram25_right.bind (run row20987Orientation.signs 19 0x8463864360727640634061406072703232707640607276407340607270323270764073407320))).map Grid.toRows)
private def box20987_4_gram27_run0 : Option (Grid 12) := box20987_4_gram27_run0Rows.map Grid.ofRows
private theorem box20987_4_gram27_run0_eq : (box20987_4_gram25_right.bind (run row20987Orientation.signs 19 0x8463864360727640634061406072703232707640607276407340607270323270764073407320)) = box20987_4_gram27_run0 := by decide +kernel

private theorem box20987_4_gram27_run : box20987_4_gram25_right.bind (run row20987Orientation.signs 19 0x8463864360727640634061406072703232707640607276407340607270323270764073407320) = box20987_4_gram27_run0 :=
  box20987_4_gram27_run0_eq

private def box20987_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram27_run0 0 0 0 11 (115043996635758) false).map Grid.toRows)
private def box20987_4_gram27_left : Option (Grid 12) := box20987_4_gram27_leftRows.map Grid.ofRows
private theorem box20987_4_gram27_left_eq : splitChild? row20987Orientation.signs box20987_4_gram27_run0 0 0 0 11 (115043996635758) false = box20987_4_gram27_left := by decide +kernel

private def box20987_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram27_run0 0 0 0 11 (115043996635758) true).map Grid.toRows)
private def box20987_4_gram27_right : Option (Grid 12) := box20987_4_gram27_rightRows.map Grid.ofRows
private theorem box20987_4_gram27_right_eq : splitChild? row20987Orientation.signs box20987_4_gram27_run0 0 0 0 11 (115043996635758) true = box20987_4_gram27_right := by decide +kernel

private def box20987_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram27_left.bind (run row20987Orientation.signs 32 0xb3402130703232b0b470b37080b3b273703232b0b370b270b340b273703232b0b470b340b273703232b0b470b270b340b273703232b0b470b3707364b273703232b0b370b27076407364703232b0b370b270b460b670))).map Grid.toRows)
private def box20987_4_gram28_run0 : Option (Grid 12) := box20987_4_gram28_run0Rows.map Grid.ofRows
private theorem box20987_4_gram28_run0_eq : (box20987_4_gram27_left.bind (run row20987Orientation.signs 32 0xb3402130703232b0b470b37080b3b273703232b0b370b270b340b273703232b0b470b340b273703232b0b470b270b340b273703232b0b470b3707364b273703232b0b370b27076407364703232b0b370b270b460b670)) = box20987_4_gram28_run0 := by decide +kernel

private def box20987_4_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram28_run0.bind (run row20987Orientation.signs 11 0xb3402130703232b0b470b37080b3b273703232b0b370))).map Grid.toRows)
private def box20987_4_gram28_run32 : Option (Grid 12) := box20987_4_gram28_run32Rows.map Grid.ofRows
private theorem box20987_4_gram28_run32_eq : (box20987_4_gram28_run0.bind (run row20987Orientation.signs 11 0xb3402130703232b0b470b37080b3b273703232b0b370)) = box20987_4_gram28_run32 := by decide +kernel

private theorem box20987_4_gram28_run : box20987_4_gram27_left.bind (run row20987Orientation.signs 43 0xb3402130703232b0b470b37080b3b273703232b0b370b270b340b273703232b0b470b340b273703232b0b470b270b340b273703232b0b470b3707364b273703232b0b370b27076407364703232b0b370b270b460b670) = box20987_4_gram28_run32 :=
  run_from_eq row20987Orientation.signs 32 11 0xb3402130703232b0b470b37080b3b273703232b0b370b270b340b273703232b0b470b340b273703232b0b470b270b340b273703232b0b470b3707364b273703232b0b370b27076407364703232b0b370b270b460b670 box20987_4_gram28_run0_eq (box20987_4_gram28_run32_eq)

private def box20987_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram28_run32 0 0 0 7 (119588060879948) false).map Grid.toRows)
private def box20987_4_gram28_left : Option (Grid 12) := box20987_4_gram28_leftRows.map Grid.ofRows
private theorem box20987_4_gram28_left_eq : splitChild? row20987Orientation.signs box20987_4_gram28_run32 0 0 0 7 (119588060879948) false = box20987_4_gram28_left := by decide +kernel

private def box20987_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram28_run32 0 0 0 7 (119588060879948) true).map Grid.toRows)
private def box20987_4_gram28_right : Option (Grid 12) := box20987_4_gram28_rightRows.map Grid.ofRows
private theorem box20987_4_gram28_right_eq : splitChild? row20987Orientation.signs box20987_4_gram28_run32 0 0 0 7 (119588060879948) true = box20987_4_gram28_right := by decide +kernel

private def box20987_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram28_left.bind (run row20987Orientation.signs 32 0x81a6a1959175a584a57385738173a7638463864363727532547187b084b085a6a486a38691b56574a764736486b380b3b5736573b5325371806186b084b0b670b470b370b2703270764073407140b1307130))).map Grid.toRows)
private def box20987_4_gram29_run0 : Option (Grid 12) := box20987_4_gram29_run0Rows.map Grid.ofRows
private theorem box20987_4_gram29_run0_eq : (box20987_4_gram28_left.bind (run row20987Orientation.signs 32 0x81a6a1959175a584a57385738173a7638463864363727532547187b084b085a6a486a38691b56574a764736486b380b3b5736573b5325371806186b084b0b670b470b370b2703270764073407140b1307130)) = box20987_4_gram29_run0 := by decide +kernel

private def box20987_4_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram29_run0.bind (run row20987Orientation.signs 9 0x81a6a1959175a584a57385738173a7638463))).map Grid.toRows)
private def box20987_4_gram29_run32 : Option (Grid 12) := box20987_4_gram29_run32Rows.map Grid.ofRows
private theorem box20987_4_gram29_run32_eq : (box20987_4_gram29_run0.bind (run row20987Orientation.signs 9 0x81a6a1959175a584a57385738173a7638463)) = box20987_4_gram29_run32 := by decide +kernel

private theorem box20987_4_gram29_run : box20987_4_gram28_left.bind (run row20987Orientation.signs 41 0x81a6a1959175a584a57385738173a7638463864363727532547187b084b085a6a486a38691b56574a764736486b380b3b5736573b5325371806186b084b0b670b470b370b2703270764073407140b1307130) = box20987_4_gram29_run32 :=
  run_from_eq row20987Orientation.signs 32 9 0x81a6a1959175a584a57385738173a7638463864363727532547187b084b085a6a486a38691b56574a764736486b380b3b5736573b5325371806186b084b0b670b470b370b2703270764073407140b1307130 box20987_4_gram29_run0_eq (box20987_4_gram29_run32_eq)

def box20987_4_gram29 : Tree 12 := .close 41 0x81a6a1959175a584a57385738173a7638463864363727532547187b084b085a6a486a38691b56574a764736486b380b3b5736573b5325371806186b084b0b670b470b370b2703270764073407140b1307130
private theorem box20987_4_gram29_checked : box20987_4_gram29.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box20987_4_gram29_run (by decide +kernel)

private def box20987_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram28_right.bind (run row20987Orientation.signs 32 0x98a698758573753297b196b19871537187b086b0b670b160b640764071406140b130321085b997b591b5917580b3b573217380736072b53275327032537132b0b470b370b27076407140b13071307320))).map Grid.toRows)
private def box20987_4_gram30_run0 : Option (Grid 12) := box20987_4_gram30_run0Rows.map Grid.ofRows
private theorem box20987_4_gram30_run0_eq : (box20987_4_gram28_right.bind (run row20987Orientation.signs 32 0x98a698758573753297b196b19871537187b086b0b670b160b640764071406140b130321085b997b591b5917580b3b573217380736072b53275327032537132b0b470b370b27076407140b13071307320)) = box20987_4_gram30_run0 := by decide +kernel

private def box20987_4_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram30_run0.bind (run row20987Orientation.signs 8 0x98a698758573753297b196b198715371))).map Grid.toRows)
private def box20987_4_gram30_run32 : Option (Grid 12) := box20987_4_gram30_run32Rows.map Grid.ofRows
private theorem box20987_4_gram30_run32_eq : (box20987_4_gram30_run0.bind (run row20987Orientation.signs 8 0x98a698758573753297b196b198715371)) = box20987_4_gram30_run32 := by decide +kernel

private theorem box20987_4_gram30_run : box20987_4_gram28_right.bind (run row20987Orientation.signs 40 0x98a698758573753297b196b19871537187b086b0b670b160b640764071406140b130321085b997b591b5917580b3b573217380736072b53275327032537132b0b470b370b27076407140b13071307320) = box20987_4_gram30_run32 :=
  run_from_eq row20987Orientation.signs 32 8 0x98a698758573753297b196b19871537187b086b0b670b160b640764071406140b130321085b997b591b5917580b3b573217380736072b53275327032537132b0b470b370b27076407140b13071307320 box20987_4_gram30_run0_eq (box20987_4_gram30_run32_eq)

def box20987_4_gram30 : Tree 12 := .close 40 0x98a698758573753297b196b19871537187b086b0b670b160b640764071406140b130321085b997b591b5917580b3b573217380736072b53275327032537132b0b470b370b27076407140b13071307320
private theorem box20987_4_gram30_checked : box20987_4_gram30.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box20987_4_gram30_run (by decide +kernel)

def box20987_4_gram28 : Tree 12 := .split 43 0xb3402130703232b0b470b37080b3b273703232b0b370b270b340b273703232b0b470b340b273703232b0b470b270b340b273703232b0b470b3707364b273703232b0b370b27076407364703232b0b370b270b460b670 0 7 (119588060879948) box20987_4_gram29 box20987_4_gram30
private theorem box20987_4_gram28_checked : box20987_4_gram28.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram27_left = true :=
  Tree.checkToFrom_split_eq box20987_4_gram28_run box20987_4_gram28_left_eq box20987_4_gram28_right_eq box20987_4_gram29_checked box20987_4_gram30_checked

private def box20987_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram27_right.bind (run row20987Orientation.signs 32 0xa4868073806187b086b081738073b681806187b086b081738073b681806187b086b081738073b681806187b086b081738073b681806187b086b0b13081738073b681806187b086b0b370b4607130736481738073b681806187b086b0b6707640b1307364817380737032b681806187b086b032b0b670b370b27076407140b1307130736481738073703287b1b681806187b032b0b370b27076407140b1307130703232b0b370b2707364))).map Grid.toRows)
private def box20987_4_gram31_run0 : Option (Grid 12) := box20987_4_gram31_run0Rows.map Grid.ofRows
private theorem box20987_4_gram31_run0_eq : (box20987_4_gram27_right.bind (run row20987Orientation.signs 32 0xa4868073806187b086b081738073b681806187b086b081738073b681806187b086b081738073b681806187b086b081738073b681806187b086b0b13081738073b681806187b086b0b370b4607130736481738073b681806187b086b0b6707640b1307364817380737032b681806187b086b032b0b670b370b27076407140b1307130736481738073703287b1b681806187b032b0b370b27076407140b1307130703232b0b370b2707364)) = box20987_4_gram31_run0 := by decide +kernel

private def box20987_4_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram31_run0.bind (run row20987Orientation.signs 32 0xa4868073806187b086b081738073b681806187b086b081738073b681806187b086b081738073b681806187b086b081738073b681806187b086b0b13081738073b681806187b086b0b370b4607130736481738073b681806187b086b0b6707640b1307364817380737032))).map Grid.toRows)
private def box20987_4_gram31_run32 : Option (Grid 12) := box20987_4_gram31_run32Rows.map Grid.ofRows
private theorem box20987_4_gram31_run32_eq : (box20987_4_gram31_run0.bind (run row20987Orientation.signs 32 0xa4868073806187b086b081738073b681806187b086b081738073b681806187b086b081738073b681806187b086b081738073b681806187b086b0b13081738073b681806187b086b0b370b4607130736481738073b681806187b086b0b6707640b1307364817380737032)) = box20987_4_gram31_run32 := by decide +kernel

private def box20987_4_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram31_run32.bind (run row20987Orientation.signs 21 0xa4868073806187b086b081738073b681806187b086b081738073b681806187b086b081738073b6818061))).map Grid.toRows)
private def box20987_4_gram31_run64 : Option (Grid 12) := box20987_4_gram31_run64Rows.map Grid.ofRows
private theorem box20987_4_gram31_run64_eq : (box20987_4_gram31_run32.bind (run row20987Orientation.signs 21 0xa4868073806187b086b081738073b681806187b086b081738073b681806187b086b081738073b6818061)) = box20987_4_gram31_run64 := by decide +kernel

private theorem box20987_4_gram31_run : box20987_4_gram27_right.bind (run row20987Orientation.signs 85 0xa4868073806187b086b081738073b681806187b086b081738073b681806187b086b081738073b681806187b086b081738073b681806187b086b0b13081738073b681806187b086b0b370b4607130736481738073b681806187b086b0b6707640b1307364817380737032b681806187b086b032b0b670b370b27076407140b1307130736481738073703287b1b681806187b032b0b370b27076407140b1307130703232b0b370b2707364) = box20987_4_gram31_run64 :=
  run_from_eq row20987Orientation.signs 32 53 0xa4868073806187b086b081738073b681806187b086b081738073b681806187b086b081738073b681806187b086b081738073b681806187b086b0b13081738073b681806187b086b0b370b4607130736481738073b681806187b086b0b6707640b1307364817380737032b681806187b086b032b0b670b370b27076407140b1307130736481738073703287b1b681806187b032b0b370b27076407140b1307130703232b0b370b2707364 box20987_4_gram31_run0_eq (run_from_eq row20987Orientation.signs 32 21 0xa4868073806187b086b081738073b681806187b086b081738073b681806187b086b081738073b681806187b086b081738073b681806187b086b0b13081738073b681806187b086b0b370b4607130736481738073b681806187b086b0b6707640b1307364817380737032 box20987_4_gram31_run32_eq (box20987_4_gram31_run64_eq))

private def box20987_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram31_run64 0 0 0 7 (119823488336404) false).map Grid.toRows)
private def box20987_4_gram31_left : Option (Grid 12) := box20987_4_gram31_leftRows.map Grid.ofRows
private theorem box20987_4_gram31_left_eq : splitChild? row20987Orientation.signs box20987_4_gram31_run64 0 0 0 7 (119823488336404) false = box20987_4_gram31_left := by decide +kernel

private def box20987_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram31_run64 0 0 0 7 (119823488336404) true).map Grid.toRows)
private def box20987_4_gram31_right : Option (Grid 12) := box20987_4_gram31_rightRows.map Grid.ofRows
private theorem box20987_4_gram31_right_eq : splitChild? row20987Orientation.signs box20987_4_gram31_run64 0 0 0 7 (119823488336404) true = box20987_4_gram31_right := by decide +kernel

private def box20987_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram31_left.bind (run row20987Orientation.signs 32 0xa795a785a765a5848573a763846363727532547187b032707640634085a6a486a38697b56574a7647364b57365738643804363726072b5327532537184b0b470b370b2703270764073407140))).map Grid.toRows)
private def box20987_4_gram32_run0 : Option (Grid 12) := box20987_4_gram32_run0Rows.map Grid.ofRows
private theorem box20987_4_gram32_run0_eq : (box20987_4_gram31_left.bind (run row20987Orientation.signs 32 0xa795a785a765a5848573a763846363727532547187b032707640634085a6a486a38697b56574a7647364b57365738643804363726072b5327532537184b0b470b370b2703270764073407140)) = box20987_4_gram32_run0 := by decide +kernel

private def box20987_4_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram32_run0.bind (run row20987Orientation.signs 6 0xa795a785a765a5848573a763))).map Grid.toRows)
private def box20987_4_gram32_run32 : Option (Grid 12) := box20987_4_gram32_run32Rows.map Grid.ofRows
private theorem box20987_4_gram32_run32_eq : (box20987_4_gram32_run0.bind (run row20987Orientation.signs 6 0xa795a785a765a5848573a763)) = box20987_4_gram32_run32 := by decide +kernel

private theorem box20987_4_gram32_run : box20987_4_gram31_left.bind (run row20987Orientation.signs 38 0xa795a785a765a5848573a763846363727532547187b032707640634085a6a486a38697b56574a7647364b57365738643804363726072b5327532537184b0b470b370b2703270764073407140) = box20987_4_gram32_run32 :=
  run_from_eq row20987Orientation.signs 32 6 0xa795a785a765a5848573a763846363727532547187b032707640634085a6a486a38697b56574a7647364b57365738643804363726072b5327532537184b0b470b370b2703270764073407140 box20987_4_gram32_run0_eq (box20987_4_gram32_run32_eq)

def box20987_4_gram32 : Tree 12 := .close 38 0xa795a785a765a5848573a763846363727532547187b032707640634085a6a486a38697b56574a7647364b57365738643804363726072b5327532537184b0b470b370b2703270764073407140
private theorem box20987_4_gram32_checked : box20987_4_gram32.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram31_left = true :=
  Tree.checkToFrom_close_eq box20987_4_gram32_run (by decide +kernel)

private def box20987_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram31_right.bind (run row20987Orientation.signs 25 0x85b98573b532753287b19871b57153717140b130b32097b591b591758173b5327532703287b1b571b370b270327071407320))).map Grid.toRows)
private def box20987_4_gram33_run0 : Option (Grid 12) := box20987_4_gram33_run0Rows.map Grid.ofRows
private theorem box20987_4_gram33_run0_eq : (box20987_4_gram31_right.bind (run row20987Orientation.signs 25 0x85b98573b532753287b19871b57153717140b130b32097b591b591758173b5327532703287b1b571b370b270327071407320)) = box20987_4_gram33_run0 := by decide +kernel

private theorem box20987_4_gram33_run : box20987_4_gram31_right.bind (run row20987Orientation.signs 25 0x85b98573b532753287b19871b57153717140b130b32097b591b591758173b5327532703287b1b571b370b270327071407320) = box20987_4_gram33_run0 :=
  box20987_4_gram33_run0_eq

def box20987_4_gram33 : Tree 12 := .close 25 0x85b98573b532753287b19871b57153717140b130b32097b591b591758173b5327532703287b1b571b370b270327071407320
private theorem box20987_4_gram33_checked : box20987_4_gram33.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box20987_4_gram33_run (by decide +kernel)

def box20987_4_gram31 : Tree 12 := .split 85 0xa4868073806187b086b081738073b681806187b086b081738073b681806187b086b081738073b681806187b086b081738073b681806187b086b0b13081738073b681806187b086b0b370b4607130736481738073b681806187b086b0b6707640b1307364817380737032b681806187b086b032b0b670b370b27076407140b1307130736481738073703287b1b681806187b032b0b370b27076407140b1307130703232b0b370b2707364 0 7 (119823488336404) box20987_4_gram32 box20987_4_gram33
private theorem box20987_4_gram31_checked : box20987_4_gram31.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram27_right = true :=
  Tree.checkToFrom_split_eq box20987_4_gram31_run box20987_4_gram31_left_eq box20987_4_gram31_right_eq box20987_4_gram32_checked box20987_4_gram33_checked

def box20987_4_gram27 : Tree 12 := .split 19 0x8463864360727640634061406072703232707640607276407340607270323270764073407320 0 11 (115043996635758) box20987_4_gram28 box20987_4_gram31
private theorem box20987_4_gram27_checked : box20987_4_gram27.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box20987_4_gram27_run box20987_4_gram27_left_eq box20987_4_gram27_right_eq box20987_4_gram28_checked box20987_4_gram31_checked

def box20987_4_gram25 : Tree 12 := .split 2 0xb672b270 0 7 (107838212023309) box20987_4_gram26 box20987_4_gram27
private theorem box20987_4_gram25_checked : box20987_4_gram25.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box20987_4_gram25_run box20987_4_gram25_left_eq box20987_4_gram25_right_eq box20987_4_gram26_checked box20987_4_gram27_checked

def box20987_4_gram17 : Tree 12 := .split 1 0x7640 0 11 (96925783428275) box20987_4_gram18 box20987_4_gram25
private theorem box20987_4_gram17_checked : box20987_4_gram17.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box20987_4_gram17_run box20987_4_gram17_left_eq box20987_4_gram17_right_eq box20987_4_gram18_checked box20987_4_gram25_checked

def box20987_4_gram15 : Tree 12 := .split 0 0x0 0 7 (82698574514024) box20987_4_gram16 box20987_4_gram17
theorem box20987_4_gram15_checked : box20987_4_gram15.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box20987_4_gram15_run box20987_4_gram15_left_eq box20987_4_gram15_right_eq box20987_4_gram16_checked box20987_4_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

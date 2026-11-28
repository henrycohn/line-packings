module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box12.Bounds

/-! # Gram checks for row 5188 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5188_12_gram15_run : box5188_12_gram1_right.bind (run row5188Orientation.signs 0 0x0) = box5188_12_gram1_right :=
  run_from_zero row5188Orientation.signs 0 box5188_12_gram1_right

private def box5188_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram1_right 0 0 2 9 (70861200318567) false).map Grid.toRows)
private def box5188_12_gram15_left : Option (Grid 12) := box5188_12_gram15_leftRows.map Grid.ofRows
private theorem box5188_12_gram15_left_eq : splitChild? row5188Orientation.signs box5188_12_gram1_right 0 0 2 9 (70861200318567) false = box5188_12_gram15_left := by decide +kernel

private def box5188_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram1_right 0 0 2 9 (70861200318567) true).map Grid.toRows)
private def box5188_12_gram15_right : Option (Grid 12) := box5188_12_gram15_rightRows.map Grid.ofRows
private theorem box5188_12_gram15_right_eq : splitChild? row5188Orientation.signs box5188_12_gram1_right 0 0 2 9 (70861200318567) true = box5188_12_gram15_right := by decide +kernel

private theorem box5188_12_gram16_run : box5188_12_gram15_left.bind (run row5188Orientation.signs 0 0x0) = box5188_12_gram15_left :=
  run_from_zero row5188Orientation.signs 0 box5188_12_gram15_left

private def box5188_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram15_left 0 0 3 9 (-68431087637817) false).map Grid.toRows)
private def box5188_12_gram16_left : Option (Grid 12) := box5188_12_gram16_leftRows.map Grid.ofRows
private theorem box5188_12_gram16_left_eq : splitChild? row5188Orientation.signs box5188_12_gram15_left 0 0 3 9 (-68431087637817) false = box5188_12_gram16_left := by decide +kernel

private def box5188_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram15_left 0 0 3 9 (-68431087637817) true).map Grid.toRows)
private def box5188_12_gram16_right : Option (Grid 12) := box5188_12_gram16_rightRows.map Grid.ofRows
private theorem box5188_12_gram16_right_eq : splitChild? row5188Orientation.signs box5188_12_gram15_left 0 0 3 9 (-68431087637817) true = box5188_12_gram16_right := by decide +kernel

private def box5188_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram16_left.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_12_gram17_run0 : Option (Grid 12) := box5188_12_gram17_run0Rows.map Grid.ofRows
private theorem box5188_12_gram17_run0_eq : (box5188_12_gram16_left.bind (run row5188Orientation.signs 1 0x5397)) = box5188_12_gram17_run0 := by decide +kernel

private theorem box5188_12_gram17_run : box5188_12_gram16_left.bind (run row5188Orientation.signs 1 0x5397) = box5188_12_gram17_run0 :=
  box5188_12_gram17_run0_eq

private def box5188_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram17_run0 0 0 2 3 (85844007689691) false).map Grid.toRows)
private def box5188_12_gram17_left : Option (Grid 12) := box5188_12_gram17_leftRows.map Grid.ofRows
private theorem box5188_12_gram17_left_eq : splitChild? row5188Orientation.signs box5188_12_gram17_run0 0 0 2 3 (85844007689691) false = box5188_12_gram17_left := by decide +kernel

private def box5188_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram17_run0 0 0 2 3 (85844007689691) true).map Grid.toRows)
private def box5188_12_gram17_right : Option (Grid 12) := box5188_12_gram17_rightRows.map Grid.ofRows
private theorem box5188_12_gram17_right_eq : splitChild? row5188Orientation.signs box5188_12_gram17_run0 0 0 2 3 (85844007689691) true = box5188_12_gram17_right := by decide +kernel

private def box5188_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram17_left.bind (run row5188Orientation.signs 8 0x61302130512053625062603232616521613021305120506260323261652161302130512050626032326165216130213051209063519250629632913260323261613021636032326172302130))).map Grid.toRows)
private def box5188_12_gram18_run0 : Option (Grid 12) := box5188_12_gram18_run0Rows.map Grid.ofRows
private theorem box5188_12_gram18_run0_eq : (box5188_12_gram17_left.bind (run row5188Orientation.signs 8 0x61302130512053625062603232616521613021305120506260323261652161302130512050626032326165216130213051209063519250629632913260323261613021636032326172302130)) = box5188_12_gram18_run0 := by decide +kernel

private def box5188_12_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram18_run0.bind (run row5188Orientation.signs 8 0x613021305120536250626032326165216130213051205062603232616521613021305120506260323261652161302130512090635192506296329132))).map Grid.toRows)
private def box5188_12_gram18_run8 : Option (Grid 12) := box5188_12_gram18_run8Rows.map Grid.ofRows
private theorem box5188_12_gram18_run8_eq : (box5188_12_gram18_run0.bind (run row5188Orientation.signs 8 0x613021305120536250626032326165216130213051205062603232616521613021305120506260323261652161302130512090635192506296329132)) = box5188_12_gram18_run8 := by decide +kernel

private def box5188_12_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram18_run8.bind (run row5188Orientation.signs 8 0x6130213051205362506260323261652161302130512050626032326165216130213051205062603232616521))).map Grid.toRows)
private def box5188_12_gram18_run16 : Option (Grid 12) := box5188_12_gram18_run16Rows.map Grid.ofRows
private theorem box5188_12_gram18_run16_eq : (box5188_12_gram18_run8.bind (run row5188Orientation.signs 8 0x6130213051205362506260323261652161302130512050626032326165216130213051205062603232616521)) = box5188_12_gram18_run16 := by decide +kernel

private def box5188_12_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram18_run16.bind (run row5188Orientation.signs 8 0x61302130512053625062603232616521613021305120506260323261))).map Grid.toRows)
private def box5188_12_gram18_run24 : Option (Grid 12) := box5188_12_gram18_run24Rows.map Grid.ofRows
private theorem box5188_12_gram18_run24_eq : (box5188_12_gram18_run16.bind (run row5188Orientation.signs 8 0x61302130512053625062603232616521613021305120506260323261)) = box5188_12_gram18_run24 := by decide +kernel

private def box5188_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram18_run24.bind (run row5188Orientation.signs 6 0x613021305120536250626032))).map Grid.toRows)
private def box5188_12_gram18_run32 : Option (Grid 12) := box5188_12_gram18_run32Rows.map Grid.ofRows
private theorem box5188_12_gram18_run32_eq : (box5188_12_gram18_run24.bind (run row5188Orientation.signs 6 0x613021305120536250626032)) = box5188_12_gram18_run32 := by decide +kernel

private theorem box5188_12_gram18_run : box5188_12_gram17_left.bind (run row5188Orientation.signs 38 0x61302130512053625062603232616521613021305120506260323261652161302130512050626032326165216130213051209063519250629632913260323261613021636032326172302130) = box5188_12_gram18_run32 :=
  run_from_eq row5188Orientation.signs 8 30 0x61302130512053625062603232616521613021305120506260323261652161302130512050626032326165216130213051209063519250629632913260323261613021636032326172302130 box5188_12_gram18_run0_eq (run_from_eq row5188Orientation.signs 8 22 0x613021305120536250626032326165216130213051205062603232616521613021305120506260323261652161302130512090635192506296329132 box5188_12_gram18_run8_eq (run_from_eq row5188Orientation.signs 8 14 0x6130213051205362506260323261652161302130512050626032326165216130213051205062603232616521 box5188_12_gram18_run16_eq (run_from_eq row5188Orientation.signs 8 6 0x61302130512053625062603232616521613021305120506260323261 box5188_12_gram18_run24_eq (box5188_12_gram18_run32_eq))))

private def box5188_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram18_run32 0 0 2 9 (48724680901512) false).map Grid.toRows)
private def box5188_12_gram18_left : Option (Grid 12) := box5188_12_gram18_leftRows.map Grid.ofRows
private theorem box5188_12_gram18_left_eq : splitChild? row5188Orientation.signs box5188_12_gram18_run32 0 0 2 9 (48724680901512) false = box5188_12_gram18_left := by decide +kernel

private def box5188_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram18_run32 0 0 2 9 (48724680901512) true).map Grid.toRows)
private def box5188_12_gram18_right : Option (Grid 12) := box5188_12_gram18_rightRows.map Grid.ofRows
private theorem box5188_12_gram18_right_eq : splitChild? row5188Orientation.signs box5188_12_gram18_run32 0 0 2 9 (48724680901512) true = box5188_12_gram18_right := by decide +kernel

private def box5188_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram18_left.bind (run row5188Orientation.signs 8 0xb265b06551635362b06250626521b265b293516353626521b3655163536265215397516353626521751051635362506265215163536265215163536265215163536265215163536265215163536265215120506265215192509291329032))).map Grid.toRows)
private def box5188_12_gram19_run0 : Option (Grid 12) := box5188_12_gram19_run0Rows.map Grid.ofRows
private theorem box5188_12_gram19_run0_eq : (box5188_12_gram18_left.bind (run row5188Orientation.signs 8 0xb265b06551635362b06250626521b265b293516353626521b3655163536265215397516353626521751051635362506265215163536265215163536265215163536265215163536265215163536265215120506265215192509291329032)) = box5188_12_gram19_run0 := by decide +kernel

private def box5188_12_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram19_run0.bind (run row5188Orientation.signs 8 0xb265b06551635362b06250626521b265b293516353626521b36551635362652153975163536265217510516353625062652151635362652151635362652151635362652151635362652151635362))).map Grid.toRows)
private def box5188_12_gram19_run8 : Option (Grid 12) := box5188_12_gram19_run8Rows.map Grid.ofRows
private theorem box5188_12_gram19_run8_eq : (box5188_12_gram19_run0.bind (run row5188Orientation.signs 8 0xb265b06551635362b06250626521b265b293516353626521b36551635362652153975163536265217510516353625062652151635362652151635362652151635362652151635362652151635362)) = box5188_12_gram19_run8 := by decide +kernel

private def box5188_12_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram19_run8.bind (run row5188Orientation.signs 8 0xb265b06551635362b06250626521b265b293516353626521b365516353626521539751635362652175105163536250626521516353626521516353626521))).map Grid.toRows)
private def box5188_12_gram19_run16 : Option (Grid 12) := box5188_12_gram19_run16Rows.map Grid.ofRows
private theorem box5188_12_gram19_run16_eq : (box5188_12_gram19_run8.bind (run row5188Orientation.signs 8 0xb265b06551635362b06250626521b265b293516353626521b365516353626521539751635362652175105163536250626521516353626521516353626521)) = box5188_12_gram19_run16 := by decide +kernel

private def box5188_12_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram19_run16.bind (run row5188Orientation.signs 8 0xb265b06551635362b06250626521b265b293516353626521b3655163536265215397516353626521751051635362))).map Grid.toRows)
private def box5188_12_gram19_run24 : Option (Grid 12) := box5188_12_gram19_run24Rows.map Grid.ofRows
private theorem box5188_12_gram19_run24_eq : (box5188_12_gram19_run16.bind (run row5188Orientation.signs 8 0xb265b06551635362b06250626521b265b293516353626521b3655163536265215397516353626521751051635362)) = box5188_12_gram19_run24 := by decide +kernel

private def box5188_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram19_run24.bind (run row5188Orientation.signs 8 0xb265b06551635362b06250626521b265b293516353626521b36551635362))).map Grid.toRows)
private def box5188_12_gram19_run32 : Option (Grid 12) := box5188_12_gram19_run32Rows.map Grid.ofRows
private theorem box5188_12_gram19_run32_eq : (box5188_12_gram19_run24.bind (run row5188Orientation.signs 8 0xb265b06551635362b06250626521b265b293516353626521b36551635362)) = box5188_12_gram19_run32 := by decide +kernel

private def box5188_12_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram19_run32.bind (run row5188Orientation.signs 7 0xb265b06551635362b06250626521))).map Grid.toRows)
private def box5188_12_gram19_run40 : Option (Grid 12) := box5188_12_gram19_run40Rows.map Grid.ofRows
private theorem box5188_12_gram19_run40_eq : (box5188_12_gram19_run32.bind (run row5188Orientation.signs 7 0xb265b06551635362b06250626521)) = box5188_12_gram19_run40 := by decide +kernel

private theorem box5188_12_gram19_run : box5188_12_gram18_left.bind (run row5188Orientation.signs 47 0xb265b06551635362b06250626521b265b293516353626521b3655163536265215397516353626521751051635362506265215163536265215163536265215163536265215163536265215163536265215120506265215192509291329032) = box5188_12_gram19_run40 :=
  run_from_eq row5188Orientation.signs 8 39 0xb265b06551635362b06250626521b265b293516353626521b3655163536265215397516353626521751051635362506265215163536265215163536265215163536265215163536265215163536265215120506265215192509291329032 box5188_12_gram19_run0_eq (run_from_eq row5188Orientation.signs 8 31 0xb265b06551635362b06250626521b265b293516353626521b36551635362652153975163536265217510516353625062652151635362652151635362652151635362652151635362652151635362 box5188_12_gram19_run8_eq (run_from_eq row5188Orientation.signs 8 23 0xb265b06551635362b06250626521b265b293516353626521b365516353626521539751635362652175105163536250626521516353626521516353626521 box5188_12_gram19_run16_eq (run_from_eq row5188Orientation.signs 8 15 0xb265b06551635362b06250626521b265b293516353626521b3655163536265215397516353626521751051635362 box5188_12_gram19_run24_eq (run_from_eq row5188Orientation.signs 8 7 0xb265b06551635362b06250626521b265b293516353626521b36551635362 box5188_12_gram19_run32_eq (box5188_12_gram19_run40_eq)))))

private def box5188_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram19_run40 0 0 3 9 (-89352550714497) false).map Grid.toRows)
private def box5188_12_gram19_left : Option (Grid 12) := box5188_12_gram19_leftRows.map Grid.ofRows
private theorem box5188_12_gram19_left_eq : splitChild? row5188Orientation.signs box5188_12_gram19_run40 0 0 3 9 (-89352550714497) false = box5188_12_gram19_left := by decide +kernel

private def box5188_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram19_run40 0 0 3 9 (-89352550714497) true).map Grid.toRows)
private def box5188_12_gram19_right : Option (Grid 12) := box5188_12_gram19_rightRows.map Grid.ofRows
private theorem box5188_12_gram19_right_eq : splitChild? row5188Orientation.signs box5188_12_gram19_run40 0 0 3 9 (-89352550714497) true = box5188_12_gram19_right := by decide +kernel

private def box5188_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram19_left.bind (run row5188Orientation.signs 8 0x21b991b6b194b162b2619621b470b194b793b293b1529132b470))).map Grid.toRows)
private def box5188_12_gram20_run0 : Option (Grid 12) := box5188_12_gram20_run0Rows.map Grid.ofRows
private theorem box5188_12_gram20_run0_eq : (box5188_12_gram19_left.bind (run row5188Orientation.signs 8 0x21b991b6b194b162b2619621b470b194b793b293b1529132b470)) = box5188_12_gram20_run0 := by decide +kernel

private def box5188_12_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram20_run0.bind (run row5188Orientation.signs 5 0x21b991b6b194b162b261))).map Grid.toRows)
private def box5188_12_gram20_run8 : Option (Grid 12) := box5188_12_gram20_run8Rows.map Grid.ofRows
private theorem box5188_12_gram20_run8_eq : (box5188_12_gram20_run0.bind (run row5188Orientation.signs 5 0x21b991b6b194b162b261)) = box5188_12_gram20_run8 := by decide +kernel

private theorem box5188_12_gram20_run : box5188_12_gram19_left.bind (run row5188Orientation.signs 13 0x21b991b6b194b162b2619621b470b194b793b293b1529132b470) = box5188_12_gram20_run8 :=
  run_from_eq row5188Orientation.signs 8 5 0x21b991b6b194b162b2619621b470b194b793b293b1529132b470 box5188_12_gram20_run0_eq (box5188_12_gram20_run8_eq)

def box5188_12_gram20 : Tree 12 := .close 13 0x21b991b6b194b162b2619621b470b194b793b293b1529132b470
private theorem box5188_12_gram20_checked : box5188_12_gram20.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box5188_12_gram20_run (by decide +kernel)

private def box5188_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram19_right.bind (run row5188Orientation.signs 8 0x21b991b6b165b1945163965391b25362b162b26196216521b4705397b065b194b2935163519250925362b152913290326521b470))).map Grid.toRows)
private def box5188_12_gram21_run0 : Option (Grid 12) := box5188_12_gram21_run0Rows.map Grid.ofRows
private theorem box5188_12_gram21_run0_eq : (box5188_12_gram19_right.bind (run row5188Orientation.signs 8 0x21b991b6b165b1945163965391b25362b162b26196216521b4705397b065b194b2935163519250925362b152913290326521b470)) = box5188_12_gram21_run0 := by decide +kernel

private def box5188_12_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram21_run0.bind (run row5188Orientation.signs 8 0x21b991b6b165b1945163965391b25362b162b26196216521b4705397b065b194b2935163))).map Grid.toRows)
private def box5188_12_gram21_run8 : Option (Grid 12) := box5188_12_gram21_run8Rows.map Grid.ofRows
private theorem box5188_12_gram21_run8_eq : (box5188_12_gram21_run0.bind (run row5188Orientation.signs 8 0x21b991b6b165b1945163965391b25362b162b26196216521b4705397b065b194b2935163)) = box5188_12_gram21_run8 := by decide +kernel

private def box5188_12_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram21_run8.bind (run row5188Orientation.signs 8 0x21b991b6b165b1945163965391b25362b162b261))).map Grid.toRows)
private def box5188_12_gram21_run16 : Option (Grid 12) := box5188_12_gram21_run16Rows.map Grid.ofRows
private theorem box5188_12_gram21_run16_eq : (box5188_12_gram21_run8.bind (run row5188Orientation.signs 8 0x21b991b6b165b1945163965391b25362b162b261)) = box5188_12_gram21_run16 := by decide +kernel

private def box5188_12_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram21_run16.bind (run row5188Orientation.signs 2 0x21b991b6))).map Grid.toRows)
private def box5188_12_gram21_run24 : Option (Grid 12) := box5188_12_gram21_run24Rows.map Grid.ofRows
private theorem box5188_12_gram21_run24_eq : (box5188_12_gram21_run16.bind (run row5188Orientation.signs 2 0x21b991b6)) = box5188_12_gram21_run24 := by decide +kernel

private theorem box5188_12_gram21_run : box5188_12_gram19_right.bind (run row5188Orientation.signs 26 0x21b991b6b165b1945163965391b25362b162b26196216521b4705397b065b194b2935163519250925362b152913290326521b470) = box5188_12_gram21_run24 :=
  run_from_eq row5188Orientation.signs 8 18 0x21b991b6b165b1945163965391b25362b162b26196216521b4705397b065b194b2935163519250925362b152913290326521b470 box5188_12_gram21_run0_eq (run_from_eq row5188Orientation.signs 8 10 0x21b991b6b165b1945163965391b25362b162b26196216521b4705397b065b194b2935163 box5188_12_gram21_run8_eq (run_from_eq row5188Orientation.signs 8 2 0x21b991b6b165b1945163965391b25362b162b261 box5188_12_gram21_run16_eq (box5188_12_gram21_run24_eq)))

def box5188_12_gram21 : Tree 12 := .close 26 0x21b991b6b165b1945163965391b25362b162b26196216521b4705397b065b194b2935163519250925362b152913290326521b470
private theorem box5188_12_gram21_checked : box5188_12_gram21.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box5188_12_gram21_run (by decide +kernel)

def box5188_12_gram19 : Tree 12 := .split 47 0xb265b06551635362b06250626521b265b293516353626521b3655163536265215397516353626521751051635362506265215163536265215163536265215163536265215163536265215163536265215120506265215192509291329032 3 9 (-89352550714497) box5188_12_gram20 box5188_12_gram21
private theorem box5188_12_gram19_checked : box5188_12_gram19.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box5188_12_gram19_run box5188_12_gram19_left_eq box5188_12_gram19_right_eq box5188_12_gram20_checked box5188_12_gram21_checked

private def box5188_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram18_right.bind (run row5188Orientation.signs 8 0x615261325132213053973297729575637263536276216521539772957132513275215397729575217693519271325132962172955163539251929132))).map Grid.toRows)
private def box5188_12_gram22_run0 : Option (Grid 12) := box5188_12_gram22_run0Rows.map Grid.ofRows
private theorem box5188_12_gram22_run0_eq : (box5188_12_gram18_right.bind (run row5188Orientation.signs 8 0x615261325132213053973297729575637263536276216521539772957132513275215397729575217693519271325132962172955163539251929132)) = box5188_12_gram22_run0 := by decide +kernel

private def box5188_12_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram22_run0.bind (run row5188Orientation.signs 8 0x6152613251322130539732977295756372635362762165215397729571325132752153977295752176935192))).map Grid.toRows)
private def box5188_12_gram22_run8 : Option (Grid 12) := box5188_12_gram22_run8Rows.map Grid.ofRows
private theorem box5188_12_gram22_run8_eq : (box5188_12_gram22_run0.bind (run row5188Orientation.signs 8 0x6152613251322130539732977295756372635362762165215397729571325132752153977295752176935192)) = box5188_12_gram22_run8 := by decide +kernel

private def box5188_12_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram22_run8.bind (run row5188Orientation.signs 8 0x61526132513221305397329772957563726353627621652153977295))).map Grid.toRows)
private def box5188_12_gram22_run16 : Option (Grid 12) := box5188_12_gram22_run16Rows.map Grid.ofRows
private theorem box5188_12_gram22_run16_eq : (box5188_12_gram22_run8.bind (run row5188Orientation.signs 8 0x61526132513221305397329772957563726353627621652153977295)) = box5188_12_gram22_run16 := by decide +kernel

private def box5188_12_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram22_run16.bind (run row5188Orientation.signs 6 0x615261325132213053973297))).map Grid.toRows)
private def box5188_12_gram22_run24 : Option (Grid 12) := box5188_12_gram22_run24Rows.map Grid.ofRows
private theorem box5188_12_gram22_run24_eq : (box5188_12_gram22_run16.bind (run row5188Orientation.signs 6 0x615261325132213053973297)) = box5188_12_gram22_run24 := by decide +kernel

private theorem box5188_12_gram22_run : box5188_12_gram18_right.bind (run row5188Orientation.signs 30 0x615261325132213053973297729575637263536276216521539772957132513275215397729575217693519271325132962172955163539251929132) = box5188_12_gram22_run24 :=
  run_from_eq row5188Orientation.signs 8 22 0x615261325132213053973297729575637263536276216521539772957132513275215397729575217693519271325132962172955163539251929132 box5188_12_gram22_run0_eq (run_from_eq row5188Orientation.signs 8 14 0x6152613251322130539732977295756372635362762165215397729571325132752153977295752176935192 box5188_12_gram22_run8_eq (run_from_eq row5188Orientation.signs 8 6 0x61526132513221305397329772957563726353627621652153977295 box5188_12_gram22_run16_eq (box5188_12_gram22_run24_eq)))

def box5188_12_gram22 : Tree 12 := .close 30 0x615261325132213053973297729575637263536276216521539772957132513275215397729575217693519271325132962172955163539251929132
private theorem box5188_12_gram22_checked : box5188_12_gram22.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box5188_12_gram22_run (by decide +kernel)

def box5188_12_gram18 : Tree 12 := .split 38 0x61302130512053625062603232616521613021305120506260323261652161302130512050626032326165216130213051209063519250629632913260323261613021636032326172302130 2 9 (48724680901512) box5188_12_gram19 box5188_12_gram22
private theorem box5188_12_gram18_checked : box5188_12_gram18.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box5188_12_gram18_run box5188_12_gram18_left_eq box5188_12_gram18_right_eq box5188_12_gram19_checked box5188_12_gram22_checked

private def box5188_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram17_right.bind (run row5188Orientation.signs 8 0x61326032213051203210b2655362506260324031652143214230213051204210321051925062913260324031432121304210321042932130))).map Grid.toRows)
private def box5188_12_gram23_run0 : Option (Grid 12) := box5188_12_gram23_run0Rows.map Grid.ofRows
private theorem box5188_12_gram23_run0_eq : (box5188_12_gram17_right.bind (run row5188Orientation.signs 8 0x61326032213051203210b2655362506260324031652143214230213051204210321051925062913260324031432121304210321042932130)) = box5188_12_gram23_run0 := by decide +kernel

private def box5188_12_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram23_run0.bind (run row5188Orientation.signs 8 0x61326032213051203210b26553625062603240316521432142302130512042103210519250629132))).map Grid.toRows)
private def box5188_12_gram23_run8 : Option (Grid 12) := box5188_12_gram23_run8Rows.map Grid.ofRows
private theorem box5188_12_gram23_run8_eq : (box5188_12_gram23_run0.bind (run row5188Orientation.signs 8 0x61326032213051203210b26553625062603240316521432142302130512042103210519250629132)) = box5188_12_gram23_run8 := by decide +kernel

private def box5188_12_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram23_run8.bind (run row5188Orientation.signs 8 0x61326032213051203210b265536250626032403165214321))).map Grid.toRows)
private def box5188_12_gram23_run16 : Option (Grid 12) := box5188_12_gram23_run16Rows.map Grid.ofRows
private theorem box5188_12_gram23_run16_eq : (box5188_12_gram23_run8.bind (run row5188Orientation.signs 8 0x61326032213051203210b265536250626032403165214321)) = box5188_12_gram23_run16 := by decide +kernel

private def box5188_12_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram23_run16.bind (run row5188Orientation.signs 4 0x6132603221305120))).map Grid.toRows)
private def box5188_12_gram23_run24 : Option (Grid 12) := box5188_12_gram23_run24Rows.map Grid.ofRows
private theorem box5188_12_gram23_run24_eq : (box5188_12_gram23_run16.bind (run row5188Orientation.signs 4 0x6132603221305120)) = box5188_12_gram23_run24 := by decide +kernel

private theorem box5188_12_gram23_run : box5188_12_gram17_right.bind (run row5188Orientation.signs 28 0x61326032213051203210b2655362506260324031652143214230213051204210321051925062913260324031432121304210321042932130) = box5188_12_gram23_run24 :=
  run_from_eq row5188Orientation.signs 8 20 0x61326032213051203210b2655362506260324031652143214230213051204210321051925062913260324031432121304210321042932130 box5188_12_gram23_run0_eq (run_from_eq row5188Orientation.signs 8 12 0x61326032213051203210b26553625062603240316521432142302130512042103210519250629132 box5188_12_gram23_run8_eq (run_from_eq row5188Orientation.signs 8 4 0x61326032213051203210b265536250626032403165214321 box5188_12_gram23_run16_eq (box5188_12_gram23_run24_eq)))

private def box5188_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram23_run24 0 0 2 9 (48724680901512) false).map Grid.toRows)
private def box5188_12_gram23_left : Option (Grid 12) := box5188_12_gram23_leftRows.map Grid.ofRows
private theorem box5188_12_gram23_left_eq : splitChild? row5188Orientation.signs box5188_12_gram23_run24 0 0 2 9 (48724680901512) false = box5188_12_gram23_left := by decide +kernel

private def box5188_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram23_run24 0 0 2 9 (48724680901512) true).map Grid.toRows)
private def box5188_12_gram23_right : Option (Grid 12) := box5188_12_gram23_rightRows.map Grid.ofRows
private theorem box5188_12_gram23_right_eq : splitChild? row5188Orientation.signs box5188_12_gram23_run24 0 0 2 9 (48724680901512) true = box5188_12_gram23_right := by decide +kernel

private def box5188_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram23_left.bind (run row5188Orientation.signs 8 0x21b991b661b5b194b453b392b192b362b291b261652151205397b1655062b15265217540b1945492519296329132403143214230))).map Grid.toRows)
private def box5188_12_gram24_run0 : Option (Grid 12) := box5188_12_gram24_run0Rows.map Grid.ofRows
private theorem box5188_12_gram24_run0_eq : (box5188_12_gram23_left.bind (run row5188Orientation.signs 8 0x21b991b661b5b194b453b392b192b362b291b261652151205397b1655062b15265217540b1945492519296329132403143214230)) = box5188_12_gram24_run0 := by decide +kernel

private def box5188_12_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram24_run0.bind (run row5188Orientation.signs 8 0x21b991b661b5b194b453b392b192b362b291b261652151205397b1655062b15265217540))).map Grid.toRows)
private def box5188_12_gram24_run8 : Option (Grid 12) := box5188_12_gram24_run8Rows.map Grid.ofRows
private theorem box5188_12_gram24_run8_eq : (box5188_12_gram24_run0.bind (run row5188Orientation.signs 8 0x21b991b661b5b194b453b392b192b362b291b261652151205397b1655062b15265217540)) = box5188_12_gram24_run8 := by decide +kernel

private def box5188_12_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram24_run8.bind (run row5188Orientation.signs 8 0x21b991b661b5b194b453b392b192b362b291b261))).map Grid.toRows)
private def box5188_12_gram24_run16 : Option (Grid 12) := box5188_12_gram24_run16Rows.map Grid.ofRows
private theorem box5188_12_gram24_run16_eq : (box5188_12_gram24_run8.bind (run row5188Orientation.signs 8 0x21b991b661b5b194b453b392b192b362b291b261)) = box5188_12_gram24_run16 := by decide +kernel

private def box5188_12_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram24_run16.bind (run row5188Orientation.signs 2 0x21b991b6))).map Grid.toRows)
private def box5188_12_gram24_run24 : Option (Grid 12) := box5188_12_gram24_run24Rows.map Grid.ofRows
private theorem box5188_12_gram24_run24_eq : (box5188_12_gram24_run16.bind (run row5188Orientation.signs 2 0x21b991b6)) = box5188_12_gram24_run24 := by decide +kernel

private theorem box5188_12_gram24_run : box5188_12_gram23_left.bind (run row5188Orientation.signs 26 0x21b991b661b5b194b453b392b192b362b291b261652151205397b1655062b15265217540b1945492519296329132403143214230) = box5188_12_gram24_run24 :=
  run_from_eq row5188Orientation.signs 8 18 0x21b991b661b5b194b453b392b192b362b291b261652151205397b1655062b15265217540b1945492519296329132403143214230 box5188_12_gram24_run0_eq (run_from_eq row5188Orientation.signs 8 10 0x21b991b661b5b194b453b392b192b362b291b261652151205397b1655062b15265217540 box5188_12_gram24_run8_eq (run_from_eq row5188Orientation.signs 8 2 0x21b991b661b5b194b453b392b192b362b291b261 box5188_12_gram24_run16_eq (box5188_12_gram24_run24_eq)))

def box5188_12_gram24 : Tree 12 := .close 26 0x21b991b661b5b194b453b392b192b362b291b261652151205397b1655062b15265217540b1945492519296329132403143214230
private theorem box5188_12_gram24_checked : box5188_12_gram24.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box5188_12_gram24_run (by decide +kernel)

private def box5188_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram23_right.bind (run row5188Orientation.signs 8 0xb165b194b4539172b152615265329132713251325397329772957293754372435492432175404230429354925392519243214230))).map Grid.toRows)
private def box5188_12_gram25_run0 : Option (Grid 12) := box5188_12_gram25_run0Rows.map Grid.ofRows
private theorem box5188_12_gram25_run0_eq : (box5188_12_gram23_right.bind (run row5188Orientation.signs 8 0xb165b194b4539172b152615265329132713251325397329772957293754372435492432175404230429354925392519243214230)) = box5188_12_gram25_run0 := by decide +kernel

private def box5188_12_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram25_run0.bind (run row5188Orientation.signs 8 0xb165b194b4539172b1526152653291327132513253973297729572937543724354924321))).map Grid.toRows)
private def box5188_12_gram25_run8 : Option (Grid 12) := box5188_12_gram25_run8Rows.map Grid.ofRows
private theorem box5188_12_gram25_run8_eq : (box5188_12_gram25_run0.bind (run row5188Orientation.signs 8 0xb165b194b4539172b1526152653291327132513253973297729572937543724354924321)) = box5188_12_gram25_run8 := by decide +kernel

private def box5188_12_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram25_run8.bind (run row5188Orientation.signs 8 0xb165b194b4539172b15261526532913271325132))).map Grid.toRows)
private def box5188_12_gram25_run16 : Option (Grid 12) := box5188_12_gram25_run16Rows.map Grid.ofRows
private theorem box5188_12_gram25_run16_eq : (box5188_12_gram25_run8.bind (run row5188Orientation.signs 8 0xb165b194b4539172b15261526532913271325132)) = box5188_12_gram25_run16 := by decide +kernel

private def box5188_12_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram25_run16.bind (run row5188Orientation.signs 2 0xb165b194))).map Grid.toRows)
private def box5188_12_gram25_run24 : Option (Grid 12) := box5188_12_gram25_run24Rows.map Grid.ofRows
private theorem box5188_12_gram25_run24_eq : (box5188_12_gram25_run16.bind (run row5188Orientation.signs 2 0xb165b194)) = box5188_12_gram25_run24 := by decide +kernel

private theorem box5188_12_gram25_run : box5188_12_gram23_right.bind (run row5188Orientation.signs 26 0xb165b194b4539172b152615265329132713251325397329772957293754372435492432175404230429354925392519243214230) = box5188_12_gram25_run24 :=
  run_from_eq row5188Orientation.signs 8 18 0xb165b194b4539172b152615265329132713251325397329772957293754372435492432175404230429354925392519243214230 box5188_12_gram25_run0_eq (run_from_eq row5188Orientation.signs 8 10 0xb165b194b4539172b1526152653291327132513253973297729572937543724354924321 box5188_12_gram25_run8_eq (run_from_eq row5188Orientation.signs 8 2 0xb165b194b4539172b15261526532913271325132 box5188_12_gram25_run16_eq (box5188_12_gram25_run24_eq)))

def box5188_12_gram25 : Tree 12 := .close 26 0xb165b194b4539172b152615265329132713251325397329772957293754372435492432175404230429354925392519243214230
private theorem box5188_12_gram25_checked : box5188_12_gram25.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box5188_12_gram25_run (by decide +kernel)

def box5188_12_gram23 : Tree 12 := .split 28 0x61326032213051203210b2655362506260324031652143214230213051204210321051925062913260324031432121304210321042932130 2 9 (48724680901512) box5188_12_gram24 box5188_12_gram25
private theorem box5188_12_gram23_checked : box5188_12_gram23.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box5188_12_gram23_run box5188_12_gram23_left_eq box5188_12_gram23_right_eq box5188_12_gram24_checked box5188_12_gram25_checked

def box5188_12_gram17 : Tree 12 := .split 1 0x5397 2 3 (85844007689691) box5188_12_gram18 box5188_12_gram23
private theorem box5188_12_gram17_checked : box5188_12_gram17.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box5188_12_gram17_run box5188_12_gram17_left_eq box5188_12_gram17_right_eq box5188_12_gram18_checked box5188_12_gram23_checked

private def box5188_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram16_right.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_12_gram26_run0 : Option (Grid 12) := box5188_12_gram26_run0Rows.map Grid.ofRows
private theorem box5188_12_gram26_run0_eq : (box5188_12_gram16_right.bind (run row5188Orientation.signs 1 0x5397)) = box5188_12_gram26_run0 := by decide +kernel

private theorem box5188_12_gram26_run : box5188_12_gram16_right.bind (run row5188Orientation.signs 1 0x5397) = box5188_12_gram26_run0 :=
  box5188_12_gram26_run0_eq

private def box5188_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram26_run0 0 0 2 3 (85844007689691) false).map Grid.toRows)
private def box5188_12_gram26_left : Option (Grid 12) := box5188_12_gram26_leftRows.map Grid.ofRows
private theorem box5188_12_gram26_left_eq : splitChild? row5188Orientation.signs box5188_12_gram26_run0 0 0 2 3 (85844007689691) false = box5188_12_gram26_left := by decide +kernel

private def box5188_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram26_run0 0 0 2 3 (85844007689691) true).map Grid.toRows)
private def box5188_12_gram26_right : Option (Grid 12) := box5188_12_gram26_rightRows.map Grid.ofRows
private theorem box5188_12_gram26_right_eq : splitChild? row5188Orientation.signs box5188_12_gram26_run0 0 0 2 3 (85844007689691) true = box5188_12_gram26_right := by decide +kernel

private def box5188_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram26_left.bind (run row5188Orientation.signs 8 0x506232616521613021305120519250629132603232616521213051205062326161306032326165216130512021639063519250629632913260322130))).map Grid.toRows)
private def box5188_12_gram27_run0 : Option (Grid 12) := box5188_12_gram27_run0Rows.map Grid.ofRows
private theorem box5188_12_gram27_run0_eq : (box5188_12_gram26_left.bind (run row5188Orientation.signs 8 0x506232616521613021305120519250629132603232616521213051205062326161306032326165216130512021639063519250629632913260322130)) = box5188_12_gram27_run0 := by decide +kernel

private def box5188_12_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram27_run0.bind (run row5188Orientation.signs 8 0x5062326165216130213051205192506291326032326165212130512050623261613060323261652161305120))).map Grid.toRows)
private def box5188_12_gram27_run8 : Option (Grid 12) := box5188_12_gram27_run8Rows.map Grid.ofRows
private theorem box5188_12_gram27_run8_eq : (box5188_12_gram27_run0.bind (run row5188Orientation.signs 8 0x5062326165216130213051205192506291326032326165212130512050623261613060323261652161305120)) = box5188_12_gram27_run8 := by decide +kernel

private def box5188_12_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram27_run8.bind (run row5188Orientation.signs 8 0x50623261652161302130512051925062913260323261652121305120))).map Grid.toRows)
private def box5188_12_gram27_run16 : Option (Grid 12) := box5188_12_gram27_run16Rows.map Grid.ofRows
private theorem box5188_12_gram27_run16_eq : (box5188_12_gram27_run8.bind (run row5188Orientation.signs 8 0x50623261652161302130512051925062913260323261652121305120)) = box5188_12_gram27_run16 := by decide +kernel

private def box5188_12_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram27_run16.bind (run row5188Orientation.signs 6 0x506232616521613021305120))).map Grid.toRows)
private def box5188_12_gram27_run24 : Option (Grid 12) := box5188_12_gram27_run24Rows.map Grid.ofRows
private theorem box5188_12_gram27_run24_eq : (box5188_12_gram27_run16.bind (run row5188Orientation.signs 6 0x506232616521613021305120)) = box5188_12_gram27_run24 := by decide +kernel

private theorem box5188_12_gram27_run : box5188_12_gram26_left.bind (run row5188Orientation.signs 30 0x506232616521613021305120519250629132603232616521213051205062326161306032326165216130512021639063519250629632913260322130) = box5188_12_gram27_run24 :=
  run_from_eq row5188Orientation.signs 8 22 0x506232616521613021305120519250629132603232616521213051205062326161306032326165216130512021639063519250629632913260322130 box5188_12_gram27_run0_eq (run_from_eq row5188Orientation.signs 8 14 0x5062326165216130213051205192506291326032326165212130512050623261613060323261652161305120 box5188_12_gram27_run8_eq (run_from_eq row5188Orientation.signs 8 6 0x50623261652161302130512051925062913260323261652121305120 box5188_12_gram27_run16_eq (box5188_12_gram27_run24_eq)))

private def box5188_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram27_run24 0 0 2 9 (48724680901512) false).map Grid.toRows)
private def box5188_12_gram27_left : Option (Grid 12) := box5188_12_gram27_leftRows.map Grid.ofRows
private theorem box5188_12_gram27_left_eq : splitChild? row5188Orientation.signs box5188_12_gram27_run24 0 0 2 9 (48724680901512) false = box5188_12_gram27_left := by decide +kernel

private def box5188_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram27_run24 0 0 2 9 (48724680901512) true).map Grid.toRows)
private def box5188_12_gram27_right : Option (Grid 12) := box5188_12_gram27_rightRows.map Grid.ofRows
private theorem box5188_12_gram27_right_eq : splitChild? row5188Orientation.signs box5188_12_gram27_run24 0 0 2 9 (48724680901512) true = box5188_12_gram27_right := by decide +kernel

private def box5188_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram27_left.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b365b165b065b194516396535362b0625062965290526521b487b793b293516353625062b15240916521b396b365b265539251925092536296529052913290325120))).map Grid.toRows)
private def box5188_12_gram28_run0 : Option (Grid 12) := box5188_12_gram28_run0Rows.map Grid.ofRows
private theorem box5188_12_gram28_run0_eq : (box5188_12_gram27_left.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b365b165b065b194516396535362b0625062965290526521b487b793b293516353625062b15240916521b396b365b265539251925092536296529052913290325120)) = box5188_12_gram28_run0 := by decide +kernel

private def box5188_12_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram28_run0.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b365b165b065b194516396535362b0625062965290526521b487b793b293516353625062b15240916521b396b365b2655392))).map Grid.toRows)
private def box5188_12_gram28_run8 : Option (Grid 12) := box5188_12_gram28_run8Rows.map Grid.ofRows
private theorem box5188_12_gram28_run8_eq : (box5188_12_gram28_run0.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b365b165b065b194516396535362b0625062965290526521b487b793b293516353625062b15240916521b396b365b2655392)) = box5188_12_gram28_run8 := by decide +kernel

private def box5188_12_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram28_run8.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b365b165b065b194516396535362b0625062965290526521b487b793b29351635362))).map Grid.toRows)
private def box5188_12_gram28_run16 : Option (Grid 12) := box5188_12_gram28_run16Rows.map Grid.ofRows
private theorem box5188_12_gram28_run16_eq : (box5188_12_gram28_run8.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b365b165b065b194516396535362b0625062965290526521b487b793b29351635362)) = box5188_12_gram28_run16 := by decide +kernel

private def box5188_12_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram28_run16.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b365b165b065b194516396535362b0625062))).map Grid.toRows)
private def box5188_12_gram28_run24 : Option (Grid 12) := box5188_12_gram28_run24Rows.map Grid.ofRows
private theorem box5188_12_gram28_run24_eq : (box5188_12_gram28_run16.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b365b165b065b194516396535362b0625062)) = box5188_12_gram28_run24 := by decide +kernel

private def box5188_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram28_run24.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b365))).map Grid.toRows)
private def box5188_12_gram28_run32 : Option (Grid 12) := box5188_12_gram28_run32Rows.map Grid.ofRows
private theorem box5188_12_gram28_run32_eq : (box5188_12_gram28_run24.bind (run row5188Orientation.signs 8 0x21b6b194b293b4515490b470b396b365)) = box5188_12_gram28_run32 := by decide +kernel

private theorem box5188_12_gram28_run : box5188_12_gram27_left.bind (run row5188Orientation.signs 40 0x21b6b194b293b4515490b470b396b365b165b065b194516396535362b0625062965290526521b487b793b293516353625062b15240916521b396b365b265539251925092536296529052913290325120) = box5188_12_gram28_run32 :=
  run_from_eq row5188Orientation.signs 8 32 0x21b6b194b293b4515490b470b396b365b165b065b194516396535362b0625062965290526521b487b793b293516353625062b15240916521b396b365b265539251925092536296529052913290325120 box5188_12_gram28_run0_eq (run_from_eq row5188Orientation.signs 8 24 0x21b6b194b293b4515490b470b396b365b165b065b194516396535362b0625062965290526521b487b793b293516353625062b15240916521b396b365b2655392 box5188_12_gram28_run8_eq (run_from_eq row5188Orientation.signs 8 16 0x21b6b194b293b4515490b470b396b365b165b065b194516396535362b0625062965290526521b487b793b29351635362 box5188_12_gram28_run16_eq (run_from_eq row5188Orientation.signs 8 8 0x21b6b194b293b4515490b470b396b365b165b065b194516396535362b0625062 box5188_12_gram28_run24_eq (box5188_12_gram28_run32_eq))))

def box5188_12_gram28 : Tree 12 := .close 40 0x21b6b194b293b4515490b470b396b365b165b065b194516396535362b0625062965290526521b487b793b293516353625062b15240916521b396b365b265539251925092536296529052913290325120
private theorem box5188_12_gram28_checked : box5188_12_gram28.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box5188_12_gram28_run (by decide +kernel)

private def box5188_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram27_right.bind (run row5188Orientation.signs 8 0xb265b1947540b4955493549253624031652143215120429343214293432142904295519291329032))).map Grid.toRows)
private def box5188_12_gram29_run0 : Option (Grid 12) := box5188_12_gram29_run0Rows.map Grid.ofRows
private theorem box5188_12_gram29_run0_eq : (box5188_12_gram27_right.bind (run row5188Orientation.signs 8 0xb265b1947540b4955493549253624031652143215120429343214293432142904295519291329032)) = box5188_12_gram29_run0 := by decide +kernel

private def box5188_12_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram29_run0.bind (run row5188Orientation.signs 8 0xb265b1947540b49554935492536240316521432151204293))).map Grid.toRows)
private def box5188_12_gram29_run8 : Option (Grid 12) := box5188_12_gram29_run8Rows.map Grid.ofRows
private theorem box5188_12_gram29_run8_eq : (box5188_12_gram29_run0.bind (run row5188Orientation.signs 8 0xb265b1947540b49554935492536240316521432151204293)) = box5188_12_gram29_run8 := by decide +kernel

private def box5188_12_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram29_run8.bind (run row5188Orientation.signs 4 0xb265b1947540b495))).map Grid.toRows)
private def box5188_12_gram29_run16 : Option (Grid 12) := box5188_12_gram29_run16Rows.map Grid.ofRows
private theorem box5188_12_gram29_run16_eq : (box5188_12_gram29_run8.bind (run row5188Orientation.signs 4 0xb265b1947540b495)) = box5188_12_gram29_run16 := by decide +kernel

private theorem box5188_12_gram29_run : box5188_12_gram27_right.bind (run row5188Orientation.signs 20 0xb265b1947540b4955493549253624031652143215120429343214293432142904295519291329032) = box5188_12_gram29_run16 :=
  run_from_eq row5188Orientation.signs 8 12 0xb265b1947540b4955493549253624031652143215120429343214293432142904295519291329032 box5188_12_gram29_run0_eq (run_from_eq row5188Orientation.signs 8 4 0xb265b1947540b49554935492536240316521432151204293 box5188_12_gram29_run8_eq (box5188_12_gram29_run16_eq))

private def box5188_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram29_run16 0 0 3 9 (-47509624561138) false).map Grid.toRows)
private def box5188_12_gram29_left : Option (Grid 12) := box5188_12_gram29_leftRows.map Grid.ofRows
private theorem box5188_12_gram29_left_eq : splitChild? row5188Orientation.signs box5188_12_gram29_run16 0 0 3 9 (-47509624561138) false = box5188_12_gram29_left := by decide +kernel

private def box5188_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram29_run16 0 0 3 9 (-47509624561138) true).map Grid.toRows)
private def box5188_12_gram29_right : Option (Grid 12) := box5188_12_gram29_rightRows.map Grid.ofRows
private theorem box5188_12_gram29_right_eq : splitChild? row5188Orientation.signs box5188_12_gram29_run16 0 0 3 9 (-47509624561138) true = box5188_12_gram29_right := by decide +kernel

private def box5188_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram29_left.bind (run row5188Orientation.signs 8 0x51b6b154549351635362b152615251326521539751929132))).map Grid.toRows)
private def box5188_12_gram30_run0 : Option (Grid 12) := box5188_12_gram30_run0Rows.map Grid.ofRows
private theorem box5188_12_gram30_run0_eq : (box5188_12_gram29_left.bind (run row5188Orientation.signs 8 0x51b6b154549351635362b152615251326521539751929132)) = box5188_12_gram30_run0 := by decide +kernel

private def box5188_12_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram30_run0.bind (run row5188Orientation.signs 4 0x51b6b15454935163))).map Grid.toRows)
private def box5188_12_gram30_run8 : Option (Grid 12) := box5188_12_gram30_run8Rows.map Grid.ofRows
private theorem box5188_12_gram30_run8_eq : (box5188_12_gram30_run0.bind (run row5188Orientation.signs 4 0x51b6b15454935163)) = box5188_12_gram30_run8 := by decide +kernel

private theorem box5188_12_gram30_run : box5188_12_gram29_left.bind (run row5188Orientation.signs 12 0x51b6b154549351635362b152615251326521539751929132) = box5188_12_gram30_run8 :=
  run_from_eq row5188Orientation.signs 8 4 0x51b6b154549351635362b152615251326521539751929132 box5188_12_gram30_run0_eq (box5188_12_gram30_run8_eq)

def box5188_12_gram30 : Tree 12 := .close 12 0x51b6b154549351635362b152615251326521539751929132
private theorem box5188_12_gram30_checked : box5188_12_gram30.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box5188_12_gram30_run (by decide +kernel)

private def box5188_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram29_right.bind (run row5188Orientation.signs 8 0xb541b52151b6b165b15454935362b2616521b1955194b1545493539251929132))).map Grid.toRows)
private def box5188_12_gram31_run0 : Option (Grid 12) := box5188_12_gram31_run0Rows.map Grid.ofRows
private theorem box5188_12_gram31_run0_eq : (box5188_12_gram29_right.bind (run row5188Orientation.signs 8 0xb541b52151b6b165b15454935362b2616521b1955194b1545493539251929132)) = box5188_12_gram31_run0 := by decide +kernel

private def box5188_12_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram31_run0.bind (run row5188Orientation.signs 8 0xb541b52151b6b165b15454935362b261))).map Grid.toRows)
private def box5188_12_gram31_run8 : Option (Grid 12) := box5188_12_gram31_run8Rows.map Grid.ofRows
private theorem box5188_12_gram31_run8_eq : (box5188_12_gram31_run0.bind (run row5188Orientation.signs 8 0xb541b52151b6b165b15454935362b261)) = box5188_12_gram31_run8 := by decide +kernel

private theorem box5188_12_gram31_run : box5188_12_gram29_right.bind (run row5188Orientation.signs 16 0xb541b52151b6b165b15454935362b2616521b1955194b1545493539251929132) = box5188_12_gram31_run8 :=
  run_from_eq row5188Orientation.signs 8 8 0xb541b52151b6b165b15454935362b2616521b1955194b1545493539251929132 box5188_12_gram31_run0_eq (box5188_12_gram31_run8_eq)

def box5188_12_gram31 : Tree 12 := .close 16 0xb541b52151b6b165b15454935362b2616521b1955194b1545493539251929132
private theorem box5188_12_gram31_checked : box5188_12_gram31.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box5188_12_gram31_run (by decide +kernel)

def box5188_12_gram29 : Tree 12 := .split 20 0xb265b1947540b4955493549253624031652143215120429343214293432142904295519291329032 3 9 (-47509624561138) box5188_12_gram30 box5188_12_gram31
private theorem box5188_12_gram29_checked : box5188_12_gram29.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box5188_12_gram29_run box5188_12_gram29_left_eq box5188_12_gram29_right_eq box5188_12_gram30_checked box5188_12_gram31_checked

def box5188_12_gram27 : Tree 12 := .split 30 0x506232616521613021305120519250629132603232616521213051205062326161306032326165216130512021639063519250629632913260322130 2 9 (48724680901512) box5188_12_gram28 box5188_12_gram29
private theorem box5188_12_gram27_checked : box5188_12_gram27.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box5188_12_gram27_run box5188_12_gram27_left_eq box5188_12_gram27_right_eq box5188_12_gram28_checked box5188_12_gram29_checked

private def box5188_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram26_right.bind (run row5188Orientation.signs 8 0x425140314321423053205120506261326032403143214230432121303210425140314321429051205192509250629052913290326032425140316521432121305120421032105062603240316521432121305120421032109063519250629632913260322130321042932130))).map Grid.toRows)
private def box5188_12_gram32_run0 : Option (Grid 12) := box5188_12_gram32_run0Rows.map Grid.ofRows
private theorem box5188_12_gram32_run0_eq : (box5188_12_gram26_right.bind (run row5188Orientation.signs 8 0x425140314321423053205120506261326032403143214230432121303210425140314321429051205192509250629052913290326032425140316521432121305120421032105062603240316521432121305120421032109063519250629632913260322130321042932130)) = box5188_12_gram32_run0 := by decide +kernel

private def box5188_12_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram32_run0.bind (run row5188Orientation.signs 8 0x4251403143214230532051205062613260324031432142304321213032104251403143214290512051925092506290529132903260324251403165214321213051204210321050626032403165214321213051204210321090635192))).map Grid.toRows)
private def box5188_12_gram32_run8 : Option (Grid 12) := box5188_12_gram32_run8Rows.map Grid.ofRows
private theorem box5188_12_gram32_run8_eq : (box5188_12_gram32_run0.bind (run row5188Orientation.signs 8 0x4251403143214230532051205062613260324031432142304321213032104251403143214290512051925092506290529132903260324251403165214321213051204210321050626032403165214321213051204210321090635192)) = box5188_12_gram32_run8 := by decide +kernel

private def box5188_12_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram32_run8.bind (run row5188Orientation.signs 8 0x42514031432142305320512050626132603240314321423043212130321042514031432142905120519250925062905291329032603242514031652143212130512042103210506260324031))).map Grid.toRows)
private def box5188_12_gram32_run16 : Option (Grid 12) := box5188_12_gram32_run16Rows.map Grid.ofRows
private theorem box5188_12_gram32_run16_eq : (box5188_12_gram32_run8.bind (run row5188Orientation.signs 8 0x42514031432142305320512050626132603240314321423043212130321042514031432142905120519250925062905291329032603242514031652143212130512042103210506260324031)) = box5188_12_gram32_run16 := by decide +kernel

private def box5188_12_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram32_run16.bind (run row5188Orientation.signs 8 0x425140314321423053205120506261326032403143214230432121303210425140314321429051205192509250629052913290326032425140316521))).map Grid.toRows)
private def box5188_12_gram32_run24 : Option (Grid 12) := box5188_12_gram32_run24Rows.map Grid.ofRows
private theorem box5188_12_gram32_run24_eq : (box5188_12_gram32_run16.bind (run row5188Orientation.signs 8 0x425140314321423053205120506261326032403143214230432121303210425140314321429051205192509250629052913290326032425140316521)) = box5188_12_gram32_run24 := by decide +kernel

private def box5188_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram32_run24.bind (run row5188Orientation.signs 8 0x4251403143214230532051205062613260324031432142304321213032104251403143214290512051925092))).map Grid.toRows)
private def box5188_12_gram32_run32 : Option (Grid 12) := box5188_12_gram32_run32Rows.map Grid.ofRows
private theorem box5188_12_gram32_run32_eq : (box5188_12_gram32_run24.bind (run row5188Orientation.signs 8 0x4251403143214230532051205062613260324031432142304321213032104251403143214290512051925092)) = box5188_12_gram32_run32 := by decide +kernel

private def box5188_12_gram32_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram32_run32.bind (run row5188Orientation.signs 8 0x42514031432142305320512050626132603240314321423043212130))).map Grid.toRows)
private def box5188_12_gram32_run40 : Option (Grid 12) := box5188_12_gram32_run40Rows.map Grid.ofRows
private theorem box5188_12_gram32_run40_eq : (box5188_12_gram32_run32.bind (run row5188Orientation.signs 8 0x42514031432142305320512050626132603240314321423043212130)) = box5188_12_gram32_run40 := by decide +kernel

private def box5188_12_gram32_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram32_run40.bind (run row5188Orientation.signs 6 0x425140314321423053205120))).map Grid.toRows)
private def box5188_12_gram32_run48 : Option (Grid 12) := box5188_12_gram32_run48Rows.map Grid.ofRows
private theorem box5188_12_gram32_run48_eq : (box5188_12_gram32_run40.bind (run row5188Orientation.signs 6 0x425140314321423053205120)) = box5188_12_gram32_run48 := by decide +kernel

private theorem box5188_12_gram32_run : box5188_12_gram26_right.bind (run row5188Orientation.signs 54 0x425140314321423053205120506261326032403143214230432121303210425140314321429051205192509250629052913290326032425140316521432121305120421032105062603240316521432121305120421032109063519250629632913260322130321042932130) = box5188_12_gram32_run48 :=
  run_from_eq row5188Orientation.signs 8 46 0x425140314321423053205120506261326032403143214230432121303210425140314321429051205192509250629052913290326032425140316521432121305120421032105062603240316521432121305120421032109063519250629632913260322130321042932130 box5188_12_gram32_run0_eq (run_from_eq row5188Orientation.signs 8 38 0x4251403143214230532051205062613260324031432142304321213032104251403143214290512051925092506290529132903260324251403165214321213051204210321050626032403165214321213051204210321090635192 box5188_12_gram32_run8_eq (run_from_eq row5188Orientation.signs 8 30 0x42514031432142305320512050626132603240314321423043212130321042514031432142905120519250925062905291329032603242514031652143212130512042103210506260324031 box5188_12_gram32_run16_eq (run_from_eq row5188Orientation.signs 8 22 0x425140314321423053205120506261326032403143214230432121303210425140314321429051205192509250629052913290326032425140316521 box5188_12_gram32_run24_eq (run_from_eq row5188Orientation.signs 8 14 0x4251403143214230532051205062613260324031432142304321213032104251403143214290512051925092 box5188_12_gram32_run32_eq (run_from_eq row5188Orientation.signs 8 6 0x42514031432142305320512050626132603240314321423043212130 box5188_12_gram32_run40_eq (box5188_12_gram32_run48_eq))))))

private def box5188_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram32_run48 0 0 2 9 (48724680901512) false).map Grid.toRows)
private def box5188_12_gram32_left : Option (Grid 12) := box5188_12_gram32_leftRows.map Grid.ofRows
private theorem box5188_12_gram32_left_eq : splitChild? row5188Orientation.signs box5188_12_gram32_run48 0 0 2 9 (48724680901512) false = box5188_12_gram32_left := by decide +kernel

private def box5188_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram32_run48 0 0 2 9 (48724680901512) true).map Grid.toRows)
private def box5188_12_gram32_right : Option (Grid 12) := box5188_12_gram32_rightRows.map Grid.ofRows
private theorem box5188_12_gram32_right_eq : splitChild? row5188Orientation.signs box5188_12_gram32_run48 0 0 2 9 (48724680901512) true = box5188_12_gram32_right := by decide +kernel

private def box5188_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram32_left.bind (run row5188Orientation.signs 8 0xb165b194b4536152913265214321549042909320b195b36553925192905291329032))).map Grid.toRows)
private def box5188_12_gram33_run0 : Option (Grid 12) := box5188_12_gram33_run0Rows.map Grid.ofRows
private theorem box5188_12_gram33_run0_eq : (box5188_12_gram32_left.bind (run row5188Orientation.signs 8 0xb165b194b4536152913265214321549042909320b195b36553925192905291329032)) = box5188_12_gram33_run0 := by decide +kernel

private def box5188_12_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram33_run0.bind (run row5188Orientation.signs 8 0xb165b194b453615291326521432154904290))).map Grid.toRows)
private def box5188_12_gram33_run8 : Option (Grid 12) := box5188_12_gram33_run8Rows.map Grid.ofRows
private theorem box5188_12_gram33_run8_eq : (box5188_12_gram33_run0.bind (run row5188Orientation.signs 8 0xb165b194b453615291326521432154904290)) = box5188_12_gram33_run8 := by decide +kernel

private def box5188_12_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram33_run8.bind (run row5188Orientation.signs 1 0xb165))).map Grid.toRows)
private def box5188_12_gram33_run16 : Option (Grid 12) := box5188_12_gram33_run16Rows.map Grid.ofRows
private theorem box5188_12_gram33_run16_eq : (box5188_12_gram33_run8.bind (run row5188Orientation.signs 1 0xb165)) = box5188_12_gram33_run16 := by decide +kernel

private theorem box5188_12_gram33_run : box5188_12_gram32_left.bind (run row5188Orientation.signs 17 0xb165b194b4536152913265214321549042909320b195b36553925192905291329032) = box5188_12_gram33_run16 :=
  run_from_eq row5188Orientation.signs 8 9 0xb165b194b4536152913265214321549042909320b195b36553925192905291329032 box5188_12_gram33_run0_eq (run_from_eq row5188Orientation.signs 8 1 0xb165b194b453615291326521432154904290 box5188_12_gram33_run8_eq (box5188_12_gram33_run16_eq))

def box5188_12_gram33 : Tree 12 := .close 17 0xb165b194b4536152913265214321549042909320b195b36553925192905291329032
private theorem box5188_12_gram33_checked : box5188_12_gram33.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box5188_12_gram33_run (by decide +kernel)

private def box5188_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram32_right.bind (run row5188Orientation.signs 8 0x312032b993b6b293b263b392b261b251b321b194b453b1524321423053205120b365b265549354925062403165214321423053204295539251925092963291329032403143214230))).map Grid.toRows)
private def box5188_12_gram34_run0 : Option (Grid 12) := box5188_12_gram34_run0Rows.map Grid.ofRows
private theorem box5188_12_gram34_run0_eq : (box5188_12_gram32_right.bind (run row5188Orientation.signs 8 0x312032b993b6b293b263b392b261b251b321b194b453b1524321423053205120b365b265549354925062403165214321423053204295539251925092963291329032403143214230)) = box5188_12_gram34_run0 := by decide +kernel

private def box5188_12_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram34_run0.bind (run row5188Orientation.signs 8 0x312032b993b6b293b263b392b261b251b321b194b453b1524321423053205120b365b2655493549250624031652143214230532042955392))).map Grid.toRows)
private def box5188_12_gram34_run8 : Option (Grid 12) := box5188_12_gram34_run8Rows.map Grid.ofRows
private theorem box5188_12_gram34_run8_eq : (box5188_12_gram34_run0.bind (run row5188Orientation.signs 8 0x312032b993b6b293b263b392b261b251b321b194b453b1524321423053205120b365b2655493549250624031652143214230532042955392)) = box5188_12_gram34_run8 := by decide +kernel

private def box5188_12_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram34_run8.bind (run row5188Orientation.signs 8 0x312032b993b6b293b263b392b261b251b321b194b453b1524321423053205120b365b26554935492))).map Grid.toRows)
private def box5188_12_gram34_run16 : Option (Grid 12) := box5188_12_gram34_run16Rows.map Grid.ofRows
private theorem box5188_12_gram34_run16_eq : (box5188_12_gram34_run8.bind (run row5188Orientation.signs 8 0x312032b993b6b293b263b392b261b251b321b194b453b1524321423053205120b365b26554935492)) = box5188_12_gram34_run16 := by decide +kernel

private def box5188_12_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram34_run16.bind (run row5188Orientation.signs 8 0x312032b993b6b293b263b392b261b251b321b194b453b152))).map Grid.toRows)
private def box5188_12_gram34_run24 : Option (Grid 12) := box5188_12_gram34_run24Rows.map Grid.ofRows
private theorem box5188_12_gram34_run24_eq : (box5188_12_gram34_run16.bind (run row5188Orientation.signs 8 0x312032b993b6b293b263b392b261b251b321b194b453b152)) = box5188_12_gram34_run24 := by decide +kernel

private def box5188_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram34_run24.bind (run row5188Orientation.signs 4 0x312032b993b6b293))).map Grid.toRows)
private def box5188_12_gram34_run32 : Option (Grid 12) := box5188_12_gram34_run32Rows.map Grid.ofRows
private theorem box5188_12_gram34_run32_eq : (box5188_12_gram34_run24.bind (run row5188Orientation.signs 4 0x312032b993b6b293)) = box5188_12_gram34_run32 := by decide +kernel

private theorem box5188_12_gram34_run : box5188_12_gram32_right.bind (run row5188Orientation.signs 36 0x312032b993b6b293b263b392b261b251b321b194b453b1524321423053205120b365b265549354925062403165214321423053204295539251925092963291329032403143214230) = box5188_12_gram34_run32 :=
  run_from_eq row5188Orientation.signs 8 28 0x312032b993b6b293b263b392b261b251b321b194b453b1524321423053205120b365b265549354925062403165214321423053204295539251925092963291329032403143214230 box5188_12_gram34_run0_eq (run_from_eq row5188Orientation.signs 8 20 0x312032b993b6b293b263b392b261b251b321b194b453b1524321423053205120b365b2655493549250624031652143214230532042955392 box5188_12_gram34_run8_eq (run_from_eq row5188Orientation.signs 8 12 0x312032b993b6b293b263b392b261b251b321b194b453b1524321423053205120b365b26554935492 box5188_12_gram34_run16_eq (run_from_eq row5188Orientation.signs 8 4 0x312032b993b6b293b263b392b261b251b321b194b453b152 box5188_12_gram34_run24_eq (box5188_12_gram34_run32_eq))))

def box5188_12_gram34 : Tree 12 := .close 36 0x312032b993b6b293b263b392b261b251b321b194b453b1524321423053205120b365b265549354925062403165214321423053204295539251925092963291329032403143214230
private theorem box5188_12_gram34_checked : box5188_12_gram34.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box5188_12_gram34_run (by decide +kernel)

def box5188_12_gram32 : Tree 12 := .split 54 0x425140314321423053205120506261326032403143214230432121303210425140314321429051205192509250629052913290326032425140316521432121305120421032105062603240316521432121305120421032109063519250629632913260322130321042932130 2 9 (48724680901512) box5188_12_gram33 box5188_12_gram34
private theorem box5188_12_gram32_checked : box5188_12_gram32.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box5188_12_gram32_run box5188_12_gram32_left_eq box5188_12_gram32_right_eq box5188_12_gram33_checked box5188_12_gram34_checked

def box5188_12_gram26 : Tree 12 := .split 1 0x5397 2 3 (85844007689691) box5188_12_gram27 box5188_12_gram32
private theorem box5188_12_gram26_checked : box5188_12_gram26.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box5188_12_gram26_run box5188_12_gram26_left_eq box5188_12_gram26_right_eq box5188_12_gram27_checked box5188_12_gram32_checked

def box5188_12_gram16 : Tree 12 := .split 0 0x0 3 9 (-68431087637817) box5188_12_gram17 box5188_12_gram26
private theorem box5188_12_gram16_checked : box5188_12_gram16.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box5188_12_gram16_run box5188_12_gram16_left_eq box5188_12_gram16_right_eq box5188_12_gram17_checked box5188_12_gram26_checked

private def box5188_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram15_right.bind (run row5188Orientation.signs 2 0x72954295))).map Grid.toRows)
private def box5188_12_gram35_run0 : Option (Grid 12) := box5188_12_gram35_run0Rows.map Grid.ofRows
private theorem box5188_12_gram35_run0_eq : (box5188_12_gram15_right.bind (run row5188Orientation.signs 2 0x72954295)) = box5188_12_gram35_run0 := by decide +kernel

private theorem box5188_12_gram35_run : box5188_12_gram15_right.bind (run row5188Orientation.signs 2 0x72954295) = box5188_12_gram35_run0 :=
  box5188_12_gram35_run0_eq

private def box5188_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram35_run0 0 0 3 9 (-68431087637817) false).map Grid.toRows)
private def box5188_12_gram35_left : Option (Grid 12) := box5188_12_gram35_leftRows.map Grid.ofRows
private theorem box5188_12_gram35_left_eq : splitChild? row5188Orientation.signs box5188_12_gram35_run0 0 0 3 9 (-68431087637817) false = box5188_12_gram35_left := by decide +kernel

private def box5188_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram35_run0 0 0 3 9 (-68431087637817) true).map Grid.toRows)
private def box5188_12_gram35_right : Option (Grid 12) := box5188_12_gram35_rightRows.map Grid.ofRows
private theorem box5188_12_gram35_right_eq : splitChild? row5188Orientation.signs box5188_12_gram35_run0 0 0 3 9 (-68431087637817) true = box5188_12_gram35_right := by decide +kernel

private def box5188_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram35_left.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_12_gram36_run0 : Option (Grid 12) := box5188_12_gram36_run0Rows.map Grid.ofRows
private theorem box5188_12_gram36_run0_eq : (box5188_12_gram35_left.bind (run row5188Orientation.signs 1 0x5397)) = box5188_12_gram36_run0 := by decide +kernel

private theorem box5188_12_gram36_run : box5188_12_gram35_left.bind (run row5188Orientation.signs 1 0x5397) = box5188_12_gram36_run0 :=
  box5188_12_gram36_run0_eq

private def box5188_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram36_run0 0 0 2 3 (85844007689691) false).map Grid.toRows)
private def box5188_12_gram36_left : Option (Grid 12) := box5188_12_gram36_leftRows.map Grid.ofRows
private theorem box5188_12_gram36_left_eq : splitChild? row5188Orientation.signs box5188_12_gram36_run0 0 0 2 3 (85844007689691) false = box5188_12_gram36_left := by decide +kernel

private def box5188_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram36_run0 0 0 2 3 (85844007689691) true).map Grid.toRows)
private def box5188_12_gram36_right : Option (Grid 12) := box5188_12_gram36_rightRows.map Grid.ofRows
private theorem box5188_12_gram36_right_eq : splitChild? row5188Orientation.signs box5188_12_gram36_run0 0 0 2 3 (85844007689691) true = box5188_12_gram36_right := by decide +kernel

private def box5188_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram36_left.bind (run row5188Orientation.signs 8 0x9273329772959273937275403297729572935492754042307243549250624031432142303261403143214270613021304210603232614031432161304210216360327230))).map Grid.toRows)
private def box5188_12_gram37_run0 : Option (Grid 12) := box5188_12_gram37_run0Rows.map Grid.ofRows
private theorem box5188_12_gram37_run0_eq : (box5188_12_gram36_left.bind (run row5188Orientation.signs 8 0x9273329772959273937275403297729572935492754042307243549250624031432142303261403143214270613021304210603232614031432161304210216360327230)) = box5188_12_gram37_run0 := by decide +kernel

private def box5188_12_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram37_run0.bind (run row5188Orientation.signs 8 0x92733297729592739372754032977295729354927540423072435492506240314321423032614031432142706130213042106032))).map Grid.toRows)
private def box5188_12_gram37_run8 : Option (Grid 12) := box5188_12_gram37_run8Rows.map Grid.ofRows
private theorem box5188_12_gram37_run8_eq : (box5188_12_gram37_run0.bind (run row5188Orientation.signs 8 0x92733297729592739372754032977295729354927540423072435492506240314321423032614031432142706130213042106032)) = box5188_12_gram37_run8 := by decide +kernel

private def box5188_12_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram37_run8.bind (run row5188Orientation.signs 8 0x927332977295927393727540329772957293549275404230724354925062403143214230))).map Grid.toRows)
private def box5188_12_gram37_run16 : Option (Grid 12) := box5188_12_gram37_run16Rows.map Grid.ofRows
private theorem box5188_12_gram37_run16_eq : (box5188_12_gram37_run8.bind (run row5188Orientation.signs 8 0x927332977295927393727540329772957293549275404230724354925062403143214230)) = box5188_12_gram37_run16 := by decide +kernel

private def box5188_12_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram37_run16.bind (run row5188Orientation.signs 8 0x9273329772959273937275403297729572935492))).map Grid.toRows)
private def box5188_12_gram37_run24 : Option (Grid 12) := box5188_12_gram37_run24Rows.map Grid.ofRows
private theorem box5188_12_gram37_run24_eq : (box5188_12_gram37_run16.bind (run row5188Orientation.signs 8 0x9273329772959273937275403297729572935492)) = box5188_12_gram37_run24 := by decide +kernel

private def box5188_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram37_run24.bind (run row5188Orientation.signs 2 0x92733297))).map Grid.toRows)
private def box5188_12_gram37_run32 : Option (Grid 12) := box5188_12_gram37_run32Rows.map Grid.ofRows
private theorem box5188_12_gram37_run32_eq : (box5188_12_gram37_run24.bind (run row5188Orientation.signs 2 0x92733297)) = box5188_12_gram37_run32 := by decide +kernel

private theorem box5188_12_gram37_run : box5188_12_gram36_left.bind (run row5188Orientation.signs 34 0x9273329772959273937275403297729572935492754042307243549250624031432142303261403143214270613021304210603232614031432161304210216360327230) = box5188_12_gram37_run32 :=
  run_from_eq row5188Orientation.signs 8 26 0x9273329772959273937275403297729572935492754042307243549250624031432142303261403143214270613021304210603232614031432161304210216360327230 box5188_12_gram37_run0_eq (run_from_eq row5188Orientation.signs 8 18 0x92733297729592739372754032977295729354927540423072435492506240314321423032614031432142706130213042106032 box5188_12_gram37_run8_eq (run_from_eq row5188Orientation.signs 8 10 0x927332977295927393727540329772957293549275404230724354925062403143214230 box5188_12_gram37_run16_eq (run_from_eq row5188Orientation.signs 8 2 0x9273329772959273937275403297729572935492 box5188_12_gram37_run24_eq (box5188_12_gram37_run32_eq))))

def box5188_12_gram37 : Tree 12 := .close 34 0x9273329772959273937275403297729572935492754042307243549250624031432142303261403143214270613021304210603232614031432161304210216360327230
private theorem box5188_12_gram37_checked : box5188_12_gram37.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box5188_12_gram37_run (by decide +kernel)

private def box5188_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram36_right.bind (run row5188Orientation.signs 8 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b354549372934293b4539253754353925192937253629142514291326132403165215421432142302130321053977295729375437243549251925362514291324031652143214230213051203210519250626032403143214021213042103210403143212130))).map Grid.toRows)
private def box5188_12_gram38_run0 : Option (Grid 12) := box5188_12_gram38_run0Rows.map Grid.ofRows
private theorem box5188_12_gram38_run0_eq : (box5188_12_gram36_right.bind (run row5188Orientation.signs 8 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b354549372934293b4539253754353925192937253629142514291326132403165215421432142302130321053977295729375437243549251925362514291324031652143214230213051203210519250626032403143214021213042103210403143212130)) = box5188_12_gram38_run0 := by decide +kernel

private def box5188_12_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram38_run0.bind (run row5188Orientation.signs 8 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b354549372934293b45392537543539251929372536291425142913261324031652154214321423021303210539772957293754372435492519253625142913240316521432142302130512032105192506260324031))).map Grid.toRows)
private def box5188_12_gram38_run8 : Option (Grid 12) := box5188_12_gram38_run8Rows.map Grid.ofRows
private theorem box5188_12_gram38_run8_eq : (box5188_12_gram38_run0.bind (run row5188Orientation.signs 8 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b354549372934293b45392537543539251929372536291425142913261324031652154214321423021303210539772957293754372435492519253625142913240316521432142302130512032105192506260324031)) = box5188_12_gram38_run8 := by decide +kernel

private def box5188_12_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram38_run8.bind (run row5188Orientation.signs 8 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b354549372934293b453925375435392519293725362914251429132613240316521542143214230213032105397729572937543724354925192536251429132403165214321))).map Grid.toRows)
private def box5188_12_gram38_run16 : Option (Grid 12) := box5188_12_gram38_run16Rows.map Grid.ofRows
private theorem box5188_12_gram38_run16_eq : (box5188_12_gram38_run8.bind (run row5188Orientation.signs 8 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b354549372934293b453925375435392519293725362914251429132613240316521542143214230213032105397729572937543724354925192536251429132403165214321)) = box5188_12_gram38_run16 := by decide +kernel

private def box5188_12_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram38_run16.bind (run row5188Orientation.signs 8 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b354549372934293b4539253754353925192937253629142514291326132403165215421432142302130321053977295729375437243))).map Grid.toRows)
private def box5188_12_gram38_run24 : Option (Grid 12) := box5188_12_gram38_run24Rows.map Grid.ofRows
private theorem box5188_12_gram38_run24_eq : (box5188_12_gram38_run16.bind (run row5188Orientation.signs 8 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b354549372934293b4539253754353925192937253629142514291326132403165215421432142302130321053977295729375437243)) = box5188_12_gram38_run24 := by decide +kernel

private def box5188_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram38_run24.bind (run row5188Orientation.signs 8 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b354549372934293b45392537543539251929372536291425142913261324031652154214321))).map Grid.toRows)
private def box5188_12_gram38_run32 : Option (Grid 12) := box5188_12_gram38_run32Rows.map Grid.ofRows
private theorem box5188_12_gram38_run32_eq : (box5188_12_gram38_run24.bind (run row5188Orientation.signs 8 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b354549372934293b45392537543539251929372536291425142913261324031652154214321)) = box5188_12_gram38_run32 := by decide +kernel

private def box5188_12_gram38_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram38_run32.bind (run row5188Orientation.signs 8 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b354549372934293b453925375435392519293725362))).map Grid.toRows)
private def box5188_12_gram38_run40 : Option (Grid 12) := box5188_12_gram38_run40Rows.map Grid.ofRows
private theorem box5188_12_gram38_run40_eq : (box5188_12_gram38_run32.bind (run row5188Orientation.signs 8 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b354549372934293b453925375435392519293725362)) = box5188_12_gram38_run40 := by decide +kernel

private def box5188_12_gram38_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram38_run40.bind (run row5188Orientation.signs 8 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b35454937293))).map Grid.toRows)
private def box5188_12_gram38_run48 : Option (Grid 12) := box5188_12_gram38_run48Rows.map Grid.ofRows
private theorem box5188_12_gram38_run48_eq : (box5188_12_gram38_run40.bind (run row5188Orientation.signs 8 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b35454937293)) = box5188_12_gram38_run48 := by decide +kernel

private def box5188_12_gram38_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram38_run48.bind (run row5188Orientation.signs 8 0xb152b142b4325132b261b251432142302130321053973297))).map Grid.toRows)
private def box5188_12_gram38_run56 : Option (Grid 12) := box5188_12_gram38_run56Rows.map Grid.ofRows
private theorem box5188_12_gram38_run56_eq : (box5188_12_gram38_run48.bind (run row5188Orientation.signs 8 0xb152b142b4325132b261b251432142302130321053973297)) = box5188_12_gram38_run56 := by decide +kernel

private def box5188_12_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram38_run56.bind (run row5188Orientation.signs 4 0xb152b142b4325132))).map Grid.toRows)
private def box5188_12_gram38_run64 : Option (Grid 12) := box5188_12_gram38_run64Rows.map Grid.ofRows
private theorem box5188_12_gram38_run64_eq : (box5188_12_gram38_run56.bind (run row5188Orientation.signs 4 0xb152b142b4325132)) = box5188_12_gram38_run64 := by decide +kernel

private theorem box5188_12_gram38_run : box5188_12_gram36_right.bind (run row5188Orientation.signs 68 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b354549372934293b4539253754353925192937253629142514291326132403165215421432142302130321053977295729375437243549251925362514291324031652143214230213051203210519250626032403143214021213042103210403143212130) = box5188_12_gram38_run64 :=
  run_from_eq row5188Orientation.signs 8 60 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b354549372934293b4539253754353925192937253629142514291326132403165215421432142302130321053977295729375437243549251925362514291324031652143214230213051203210519250626032403143214021213042103210403143212130 box5188_12_gram38_run0_eq (run_from_eq row5188Orientation.signs 8 52 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b354549372934293b45392537543539251929372536291425142913261324031652154214321423021303210539772957293754372435492519253625142913240316521432142302130512032105192506260324031 box5188_12_gram38_run8_eq (run_from_eq row5188Orientation.signs 8 44 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b354549372934293b453925375435392519293725362914251429132613240316521542143214230213032105397729572937543724354925192536251429132403165214321 box5188_12_gram38_run16_eq (run_from_eq row5188Orientation.signs 8 36 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b354549372934293b4539253754353925192937253629142514291326132403165215421432142302130321053977295729375437243 box5188_12_gram38_run24_eq (run_from_eq row5188Orientation.signs 8 28 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b354549372934293b45392537543539251929372536291425142913261324031652154214321 box5188_12_gram38_run32_eq (run_from_eq row5188Orientation.signs 8 20 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b354549372934293b453925375435392519293725362 box5188_12_gram38_run40_eq (run_from_eq row5188Orientation.signs 8 12 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b35454937293 box5188_12_gram38_run48_eq (run_from_eq row5188Orientation.signs 8 4 0xb152b142b4325132b261b251432142302130321053973297 box5188_12_gram38_run56_eq (box5188_12_gram38_run64_eq))))))))

def box5188_12_gram38 : Tree 12 := .close 68 0xb152b142b4325132b261b2514321423021303210539732977295b195b365b265b194b354549372934293b4539253754353925192937253629142514291326132403165215421432142302130321053977295729375437243549251925362514291324031652143214230213051203210519250626032403143214021213042103210403143212130
private theorem box5188_12_gram38_checked : box5188_12_gram38.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box5188_12_gram38_run (by decide +kernel)

def box5188_12_gram36 : Tree 12 := .split 1 0x5397 2 3 (85844007689691) box5188_12_gram37 box5188_12_gram38
private theorem box5188_12_gram36_checked : box5188_12_gram36.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box5188_12_gram36_run box5188_12_gram36_left_eq box5188_12_gram36_right_eq box5188_12_gram37_checked box5188_12_gram38_checked

private def box5188_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram35_right.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_12_gram39_run0 : Option (Grid 12) := box5188_12_gram39_run0Rows.map Grid.ofRows
private theorem box5188_12_gram39_run0_eq : (box5188_12_gram35_right.bind (run row5188Orientation.signs 1 0x5397)) = box5188_12_gram39_run0 := by decide +kernel

private theorem box5188_12_gram39_run : box5188_12_gram35_right.bind (run row5188Orientation.signs 1 0x5397) = box5188_12_gram39_run0 :=
  box5188_12_gram39_run0_eq

private def box5188_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram39_run0 0 0 2 3 (85844007689691) false).map Grid.toRows)
private def box5188_12_gram39_left : Option (Grid 12) := box5188_12_gram39_leftRows.map Grid.ofRows
private theorem box5188_12_gram39_left_eq : splitChild? row5188Orientation.signs box5188_12_gram39_run0 0 0 2 3 (85844007689691) false = box5188_12_gram39_left := by decide +kernel

private def box5188_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram39_run0 0 0 2 3 (85844007689691) true).map Grid.toRows)
private def box5188_12_gram39_right : Option (Grid 12) := box5188_12_gram39_rightRows.map Grid.ofRows
private theorem box5188_12_gram39_right_eq : splitChild? row5188Orientation.signs box5188_12_gram39_run0 0 0 2 3 (85844007689691) true = box5188_12_gram39_right := by decide +kernel

private def box5188_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram39_left.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394437271427132603242713261b4957295b19453745493754372439632913271324321427061302130b495729575945493516372435492539260323261403143214293536265214321613051204210519421635062913260323261403143212130))).map Grid.toRows)
private def box5188_12_gram40_run0 : Option (Grid 12) := box5188_12_gram40_run0Rows.map Grid.ofRows
private theorem box5188_12_gram40_run0_eq : (box5188_12_gram39_left.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394437271427132603242713261b4957295b19453745493754372439632913271324321427061302130b495729575945493516372435492539260323261403143214293536265214321613051204210519421635062913260323261403143212130)) = box5188_12_gram40_run0 := by decide +kernel

private def box5188_12_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram40_run0.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394437271427132603242713261b4957295b19453745493754372439632913271324321427061302130b4957295759454935163724354925392603232614031432142935362652143216130512042105194))).map Grid.toRows)
private def box5188_12_gram40_run8 : Option (Grid 12) := box5188_12_gram40_run8Rows.map Grid.ofRows
private theorem box5188_12_gram40_run8_eq : (box5188_12_gram40_run0.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394437271427132603242713261b4957295b19453745493754372439632913271324321427061302130b4957295759454935163724354925392603232614031432142935362652143216130512042105194)) = box5188_12_gram40_run8 := by decide +kernel

private def box5188_12_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram40_run8.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394437271427132603242713261b4957295b19453745493754372439632913271324321427061302130b49572957594549351637243549253926032326140314321))).map Grid.toRows)
private def box5188_12_gram40_run16 : Option (Grid 12) := box5188_12_gram40_run16Rows.map Grid.ofRows
private theorem box5188_12_gram40_run16_eq : (box5188_12_gram40_run8.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394437271427132603242713261b4957295b19453745493754372439632913271324321427061302130b49572957594549351637243549253926032326140314321)) = box5188_12_gram40_run16 := by decide +kernel

private def box5188_12_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram40_run16.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394437271427132603242713261b4957295b19453745493754372439632913271324321427061302130b495729575945493))).map Grid.toRows)
private def box5188_12_gram40_run24 : Option (Grid 12) := box5188_12_gram40_run24Rows.map Grid.ofRows
private theorem box5188_12_gram40_run24_eq : (box5188_12_gram40_run16.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394437271427132603242713261b4957295b19453745493754372439632913271324321427061302130b495729575945493)) = box5188_12_gram40_run24 := by decide +kernel

private def box5188_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram40_run24.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394437271427132603242713261b4957295b1945374549375437243963291327132))).map Grid.toRows)
private def box5188_12_gram40_run32 : Option (Grid 12) := box5188_12_gram40_run32Rows.map Grid.ofRows
private theorem box5188_12_gram40_run32_eq : (box5188_12_gram40_run24.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394437271427132603242713261b4957295b1945374549375437243963291327132)) = box5188_12_gram40_run32 := by decide +kernel

private def box5188_12_gram40_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram40_run32.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394437271427132603242713261b4957295))).map Grid.toRows)
private def box5188_12_gram40_run40 : Option (Grid 12) := box5188_12_gram40_run40Rows.map Grid.ofRows
private theorem box5188_12_gram40_run40_eq : (box5188_12_gram40_run32.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394437271427132603242713261b4957295)) = box5188_12_gram40_run40 := by decide +kernel

private def box5188_12_gram40_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram40_run40.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394))).map Grid.toRows)
private def box5188_12_gram40_run48 : Option (Grid 12) := box5188_12_gram40_run48Rows.map Grid.ofRows
private theorem box5188_12_gram40_run48_eq : (box5188_12_gram40_run40.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394)) = box5188_12_gram40_run48 := by decide +kernel

private def box5188_12_gram40_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram40_run48.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071))).map Grid.toRows)
private def box5188_12_gram40_run56 : Option (Grid 12) := box5188_12_gram40_run56Rows.map Grid.ofRows
private theorem box5188_12_gram40_run56_eq : (box5188_12_gram40_run48.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071)) = box5188_12_gram40_run56 := by decide +kernel

private def box5188_12_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram40_run56.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173))).map Grid.toRows)
private def box5188_12_gram40_run64 : Option (Grid 12) := box5188_12_gram40_run64Rows.map Grid.ofRows
private theorem box5188_12_gram40_run64_eq : (box5188_12_gram40_run56.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173)) = box5188_12_gram40_run64 := by decide +kernel

private def box5188_12_gram40_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram40_run64.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321))).map Grid.toRows)
private def box5188_12_gram40_run72 : Option (Grid 12) := box5188_12_gram40_run72Rows.map Grid.ofRows
private theorem box5188_12_gram40_run72_eq : (box5188_12_gram40_run64.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321)) = box5188_12_gram40_run72 := by decide +kernel

private def box5188_12_gram40_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram40_run72.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b1545493))).map Grid.toRows)
private def box5188_12_gram40_run80 : Option (Grid 12) := box5188_12_gram40_run80Rows.map Grid.ofRows
private theorem box5188_12_gram40_run80_eq : (box5188_12_gram40_run72.bind (run row5188Orientation.signs 8 0xb261b2516130213051b6b1655174b1545493)) = box5188_12_gram40_run80 := by decide +kernel

private def box5188_12_gram40_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram40_run80.bind (run row5188Orientation.signs 1 0xb261))).map Grid.toRows)
private def box5188_12_gram40_run88 : Option (Grid 12) := box5188_12_gram40_run88Rows.map Grid.ofRows
private theorem box5188_12_gram40_run88_eq : (box5188_12_gram40_run80.bind (run row5188Orientation.signs 1 0xb261)) = box5188_12_gram40_run88 := by decide +kernel

private theorem box5188_12_gram40_run : box5188_12_gram39_left.bind (run row5188Orientation.signs 89 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394437271427132603242713261b4957295b19453745493754372439632913271324321427061302130b495729575945493516372435492539260323261403143214293536265214321613051204210519421635062913260323261403143212130) = box5188_12_gram40_run88 :=
  run_from_eq row5188Orientation.signs 8 81 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394437271427132603242713261b4957295b19453745493754372439632913271324321427061302130b495729575945493516372435492539260323261403143214293536265214321613051204210519421635062913260323261403143212130 box5188_12_gram40_run0_eq (run_from_eq row5188Orientation.signs 8 73 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394437271427132603242713261b4957295b19453745493754372439632913271324321427061302130b4957295759454935163724354925392603232614031432142935362652143216130512042105194 box5188_12_gram40_run8_eq (run_from_eq row5188Orientation.signs 8 65 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394437271427132603242713261b4957295b19453745493754372439632913271324321427061302130b49572957594549351637243549253926032326140314321 box5188_12_gram40_run16_eq (run_from_eq row5188Orientation.signs 8 57 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394437271427132603242713261b4957295b19453745493754372439632913271324321427061302130b495729575945493 box5188_12_gram40_run24_eq (run_from_eq row5188Orientation.signs 8 49 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394437271427132603242713261b4957295b1945374549375437243963291327132 box5188_12_gram40_run32_eq (run_from_eq row5188Orientation.signs 8 41 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394437271427132603242713261b4957295 box5188_12_gram40_run40_eq (run_from_eq row5188Orientation.signs 8 33 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394 box5188_12_gram40_run48_eq (run_from_eq row5188Orientation.signs 8 25 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071 box5188_12_gram40_run56_eq (run_from_eq row5188Orientation.signs 8 17 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173 box5188_12_gram40_run64_eq (run_from_eq row5188Orientation.signs 8 9 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321 box5188_12_gram40_run72_eq (run_from_eq row5188Orientation.signs 8 1 0xb261b2516130213051b6b1655174b1545493 box5188_12_gram40_run80_eq (box5188_12_gram40_run88_eq)))))))))))

def box5188_12_gram40 : Tree 12 := .close 89 0xb261b2516130213051b6b1655174b15454935142b13251326032b261652174214321b470b265b3945374b154b0545493b173b763b063407271425142713242714071326176217421432161302130b396b394437271427132603242713261b4957295b19453745493754372439632913271324321427061302130b495729575945493516372435492539260323261403143214293536265214321613051204210519421635062913260323261403143212130
private theorem box5188_12_gram40_checked : box5188_12_gram40.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box5188_12_gram40_run (by decide +kernel)

private def box5188_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram39_right.bind (run row5188Orientation.signs 8 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b4537543519291727142514240317621652143214230213032107295b394b19453747142514271326132403143217540423021303210b396b4957295759454937243539251925362913240319621652154214321402142302130512032105194506291326032403143212130421032102130))).map Grid.toRows)
private def box5188_12_gram41_run0 : Option (Grid 12) := box5188_12_gram41_run0Rows.map Grid.ofRows
private theorem box5188_12_gram41_run0_eq : (box5188_12_gram39_right.bind (run row5188Orientation.signs 8 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b4537543519291727142514240317621652143214230213032107295b394b19453747142514271326132403143217540423021303210b396b4957295759454937243539251925362913240319621652154214321402142302130512032105194506291326032403143212130421032102130)) = box5188_12_gram41_run0 := by decide +kernel

private def box5188_12_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram41_run0.bind (run row5188Orientation.signs 8 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b4537543519291727142514240317621652143214230213032107295b394b19453747142514271326132403143217540423021303210b396b49572957594549372435392519253629132403196216521542143214021423021305120321051945062))).map Grid.toRows)
private def box5188_12_gram41_run8 : Option (Grid 12) := box5188_12_gram41_run8Rows.map Grid.ofRows
private theorem box5188_12_gram41_run8_eq : (box5188_12_gram41_run0.bind (run row5188Orientation.signs 8 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b4537543519291727142514240317621652143214230213032107295b394b19453747142514271326132403143217540423021303210b396b49572957594549372435392519253629132403196216521542143214021423021305120321051945062)) = box5188_12_gram41_run8 := by decide +kernel

private def box5188_12_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram41_run8.bind (run row5188Orientation.signs 8 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b4537543519291727142514240317621652143214230213032107295b394b19453747142514271326132403143217540423021303210b396b495729575945493724353925192536291324031962165215421))).map Grid.toRows)
private def box5188_12_gram41_run16 : Option (Grid 12) := box5188_12_gram41_run16Rows.map Grid.ofRows
private theorem box5188_12_gram41_run16_eq : (box5188_12_gram41_run8.bind (run row5188Orientation.signs 8 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b4537543519291727142514240317621652143214230213032107295b394b19453747142514271326132403143217540423021303210b396b495729575945493724353925192536291324031962165215421)) = box5188_12_gram41_run16 := by decide +kernel

private def box5188_12_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram41_run16.bind (run row5188Orientation.signs 8 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b4537543519291727142514240317621652143214230213032107295b394b19453747142514271326132403143217540423021303210b396b4957295759454937243))).map Grid.toRows)
private def box5188_12_gram41_run24 : Option (Grid 12) := box5188_12_gram41_run24Rows.map Grid.ofRows
private theorem box5188_12_gram41_run24_eq : (box5188_12_gram41_run16.bind (run row5188Orientation.signs 8 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b4537543519291727142514240317621652143214230213032107295b394b19453747142514271326132403143217540423021303210b396b4957295759454937243)) = box5188_12_gram41_run24 := by decide +kernel

private def box5188_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram41_run24.bind (run row5188Orientation.signs 8 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b4537543519291727142514240317621652143214230213032107295b394b194537471425142713261324031432175404230))).map Grid.toRows)
private def box5188_12_gram41_run32 : Option (Grid 12) := box5188_12_gram41_run32Rows.map Grid.ofRows
private theorem box5188_12_gram41_run32_eq : (box5188_12_gram41_run24.bind (run row5188Orientation.signs 8 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b4537543519291727142514240317621652143214230213032107295b394b194537471425142713261324031432175404230)) = box5188_12_gram41_run32 := by decide +kernel

private def box5188_12_gram41_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram41_run32.bind (run row5188Orientation.signs 8 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b4537543519291727142514240317621652143214230213032107295b394b1945374))).map Grid.toRows)
private def box5188_12_gram41_run40 : Option (Grid 12) := box5188_12_gram41_run40Rows.map Grid.ofRows
private theorem box5188_12_gram41_run40_eq : (box5188_12_gram41_run32.bind (run row5188Orientation.signs 8 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b4537543519291727142514240317621652143214230213032107295b394b1945374)) = box5188_12_gram41_run40 := by decide +kernel

private def box5188_12_gram41_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram41_run40.bind (run row5188Orientation.signs 8 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b45375435192917271425142403176216521))).map Grid.toRows)
private def box5188_12_gram41_run48 : Option (Grid 12) := box5188_12_gram41_run48Rows.map Grid.ofRows
private theorem box5188_12_gram41_run48_eq : (box5188_12_gram41_run40.bind (run row5188Orientation.signs 8 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b45375435192917271425142403176216521)) = box5188_12_gram41_run48 := by decide +kernel

private def box5188_12_gram41_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram41_run48.bind (run row5188Orientation.signs 8 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b453))).map Grid.toRows)
private def box5188_12_gram41_run56 : Option (Grid 12) := box5188_12_gram41_run56Rows.map Grid.ofRows
private theorem box5188_12_gram41_run56_eq : (box5188_12_gram41_run48.bind (run row5188Orientation.signs 8 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b453)) = box5188_12_gram41_run56 := by decide +kernel

private def box5188_12_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram41_run56.bind (run row5188Orientation.signs 8 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b394))).map Grid.toRows)
private def box5188_12_gram41_run64 : Option (Grid 12) := box5188_12_gram41_run64Rows.map Grid.ofRows
private theorem box5188_12_gram41_run64_eq : (box5188_12_gram41_run56.bind (run row5188Orientation.signs 8 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b394)) = box5188_12_gram41_run64 := by decide +kernel

private def box5188_12_gram41_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram41_run64.bind (run row5188Orientation.signs 8 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b2))).map Grid.toRows)
private def box5188_12_gram41_run72 : Option (Grid 12) := box5188_12_gram41_run72Rows.map Grid.ofRows
private theorem box5188_12_gram41_run72_eq : (box5188_12_gram41_run64.bind (run row5188Orientation.signs 8 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b2)) = box5188_12_gram41_run72 := by decide +kernel

private def box5188_12_gram41_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram41_run72.bind (run row5188Orientation.signs 7 0xb0626052503265b1b261b251b165))).map Grid.toRows)
private def box5188_12_gram41_run80 : Option (Grid 12) := box5188_12_gram41_run80Rows.map Grid.ofRows
private theorem box5188_12_gram41_run80_eq : (box5188_12_gram41_run72.bind (run row5188Orientation.signs 7 0xb0626052503265b1b261b251b165)) = box5188_12_gram41_run80 := by decide +kernel

private theorem box5188_12_gram41_run : box5188_12_gram39_right.bind (run row5188Orientation.signs 87 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b4537543519291727142514240317621652143214230213032107295b394b19453747142514271326132403143217540423021303210b396b4957295759454937243539251925362913240319621652154214321402142302130512032105194506291326032403143212130421032102130) = box5188_12_gram41_run80 :=
  run_from_eq row5188Orientation.signs 8 79 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b4537543519291727142514240317621652143214230213032107295b394b19453747142514271326132403143217540423021303210b396b4957295759454937243539251925362913240319621652154214321402142302130512032105194506291326032403143212130421032102130 box5188_12_gram41_run0_eq (run_from_eq row5188Orientation.signs 8 71 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b4537543519291727142514240317621652143214230213032107295b394b19453747142514271326132403143217540423021303210b396b49572957594549372435392519253629132403196216521542143214021423021305120321051945062 box5188_12_gram41_run8_eq (run_from_eq row5188Orientation.signs 8 63 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b4537543519291727142514240317621652143214230213032107295b394b19453747142514271326132403143217540423021303210b396b495729575945493724353925192536291324031962165215421 box5188_12_gram41_run16_eq (run_from_eq row5188Orientation.signs 8 55 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b4537543519291727142514240317621652143214230213032107295b394b19453747142514271326132403143217540423021303210b396b4957295759454937243 box5188_12_gram41_run24_eq (run_from_eq row5188Orientation.signs 8 47 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b4537543519291727142514240317621652143214230213032107295b394b194537471425142713261324031432175404230 box5188_12_gram41_run32_eq (run_from_eq row5188Orientation.signs 8 39 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b4537543519291727142514240317621652143214230213032107295b394b1945374 box5188_12_gram41_run40_eq (run_from_eq row5188Orientation.signs 8 31 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b45375435192917271425142403176216521 box5188_12_gram41_run48_eq (run_from_eq row5188Orientation.signs 8 23 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b453 box5188_12_gram41_run56_eq (run_from_eq row5188Orientation.signs 8 15 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b394 box5188_12_gram41_run64_eq (run_from_eq row5188Orientation.signs 8 7 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b2 box5188_12_gram41_run72_eq (box5188_12_gram41_run80_eq))))))))))

def box5188_12_gram41 : Tree 12 := .close 87 0xb0626052503265b1b261b251b1655374b154b054b49354937543504351b250b251324032b26153b6b365b165b3945374b154b0545493b173b763b063b4537543519291727142514240317621652143214230213032107295b394b19453747142514271326132403143217540423021303210b396b4957295759454937243539251925362913240319621652154214321402142302130512032105194506291326032403143212130421032102130
private theorem box5188_12_gram41_checked : box5188_12_gram41.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box5188_12_gram41_run (by decide +kernel)

def box5188_12_gram39 : Tree 12 := .split 1 0x5397 2 3 (85844007689691) box5188_12_gram40 box5188_12_gram41
private theorem box5188_12_gram39_checked : box5188_12_gram39.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box5188_12_gram39_run box5188_12_gram39_left_eq box5188_12_gram39_right_eq box5188_12_gram40_checked box5188_12_gram41_checked

def box5188_12_gram35 : Tree 12 := .split 2 0x72954295 3 9 (-68431087637817) box5188_12_gram36 box5188_12_gram39
private theorem box5188_12_gram35_checked : box5188_12_gram35.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box5188_12_gram35_run box5188_12_gram35_left_eq box5188_12_gram35_right_eq box5188_12_gram36_checked box5188_12_gram39_checked

def box5188_12_gram15 : Tree 12 := .split 0 0x0 2 9 (70861200318567) box5188_12_gram16 box5188_12_gram35
theorem box5188_12_gram15_checked : box5188_12_gram15.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box5188_12_gram15_run box5188_12_gram15_left_eq box5188_12_gram15_right_eq box5188_12_gram16_checked box5188_12_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

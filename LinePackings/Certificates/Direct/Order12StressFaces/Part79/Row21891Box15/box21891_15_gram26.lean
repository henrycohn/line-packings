module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box15.Bounds

/-! # Gram checks for row 21891 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram12_right.bind (run row21891Orientation.signs 3 0x764254314321))).map Grid.toRows)
private def box21891_15_gram26_run0 : Option (Grid 12) := box21891_15_gram26_run0Rows.map Grid.ofRows
private theorem box21891_15_gram26_run0_eq : (box21891_15_gram12_right.bind (run row21891Orientation.signs 3 0x764254314321)) = box21891_15_gram26_run0 := by decide +kernel

private theorem box21891_15_gram26_run : box21891_15_gram12_right.bind (run row21891Orientation.signs 3 0x764254314321) = box21891_15_gram26_run0 :=
  box21891_15_gram26_run0_eq

private def box21891_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram26_run0 0 0 1 2 (73438564056865) false).map Grid.toRows)
private def box21891_15_gram26_left : Option (Grid 12) := box21891_15_gram26_leftRows.map Grid.ofRows
private theorem box21891_15_gram26_left_eq : splitChild? row21891Orientation.signs box21891_15_gram26_run0 0 0 1 2 (73438564056865) false = box21891_15_gram26_left := by decide +kernel

private def box21891_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram26_run0 0 0 1 2 (73438564056865) true).map Grid.toRows)
private def box21891_15_gram26_right : Option (Grid 12) := box21891_15_gram26_rightRows.map Grid.ofRows
private theorem box21891_15_gram26_right_eq : splitChild? row21891Orientation.signs box21891_15_gram26_run0 0 0 1 2 (73438564056865) true = box21891_15_gram26_right := by decide +kernel

private def box21891_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram26_left.bind (run row21891Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21891_15_gram27_run0 : Option (Grid 12) := box21891_15_gram27_run0Rows.map Grid.ofRows
private theorem box21891_15_gram27_run0_eq : (box21891_15_gram26_left.bind (run row21891Orientation.signs 2 0x10323251)) = box21891_15_gram27_run0 := by decide +kernel

private theorem box21891_15_gram27_run : box21891_15_gram26_left.bind (run row21891Orientation.signs 2 0x10323251) = box21891_15_gram27_run0 :=
  box21891_15_gram27_run0_eq

def box21891_15_gram27 : Tree 12 := .close 2 0x10323251
private theorem box21891_15_gram27_checked : box21891_15_gram27.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box21891_15_gram27_run (by decide +kernel)

private def box21891_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram26_right.bind (run row21891Orientation.signs 4 0x61727142a3413210))).map Grid.toRows)
private def box21891_15_gram28_run0 : Option (Grid 12) := box21891_15_gram28_run0Rows.map Grid.ofRows
private theorem box21891_15_gram28_run0_eq : (box21891_15_gram26_right.bind (run row21891Orientation.signs 4 0x61727142a3413210)) = box21891_15_gram28_run0 := by decide +kernel

private theorem box21891_15_gram28_run : box21891_15_gram26_right.bind (run row21891Orientation.signs 4 0x61727142a3413210) = box21891_15_gram28_run0 :=
  box21891_15_gram28_run0_eq

private def box21891_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram28_run0 0 0 2 4 (-77326814621216) false).map Grid.toRows)
private def box21891_15_gram28_left : Option (Grid 12) := box21891_15_gram28_leftRows.map Grid.ofRows
private theorem box21891_15_gram28_left_eq : splitChild? row21891Orientation.signs box21891_15_gram28_run0 0 0 2 4 (-77326814621216) false = box21891_15_gram28_left := by decide +kernel

private def box21891_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram28_run0 0 0 2 4 (-77326814621216) true).map Grid.toRows)
private def box21891_15_gram28_right : Option (Grid 12) := box21891_15_gram28_rightRows.map Grid.ofRows
private theorem box21891_15_gram28_right_eq : splitChild? row21891Orientation.signs box21891_15_gram28_run0 0 0 2 4 (-77326814621216) true = box21891_15_gram28_right := by decide +kernel

private def box21891_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram28_left.bind (run row21891Orientation.signs 7 0xa051946060727642a142a0427042))).map Grid.toRows)
private def box21891_15_gram29_run0 : Option (Grid 12) := box21891_15_gram29_run0Rows.map Grid.ofRows
private theorem box21891_15_gram29_run0_eq : (box21891_15_gram28_left.bind (run row21891Orientation.signs 7 0xa051946060727642a142a0427042)) = box21891_15_gram29_run0 := by decide +kernel

private theorem box21891_15_gram29_run : box21891_15_gram28_left.bind (run row21891Orientation.signs 7 0xa051946060727642a142a0427042) = box21891_15_gram29_run0 :=
  box21891_15_gram29_run0_eq

private def box21891_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram29_run0 0 0 1 2 (81032679906177) false).map Grid.toRows)
private def box21891_15_gram29_left : Option (Grid 12) := box21891_15_gram29_leftRows.map Grid.ofRows
private theorem box21891_15_gram29_left_eq : splitChild? row21891Orientation.signs box21891_15_gram29_run0 0 0 1 2 (81032679906177) false = box21891_15_gram29_left := by decide +kernel

private def box21891_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram29_run0 0 0 1 2 (81032679906177) true).map Grid.toRows)
private def box21891_15_gram29_right : Option (Grid 12) := box21891_15_gram29_rightRows.map Grid.ofRows
private theorem box21891_15_gram29_right_eq : splitChild? row21891Orientation.signs box21891_15_gram29_run0 0 0 1 2 (81032679906177) true = box21891_15_gram29_right := by decide +kernel

private def box21891_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram29_left.bind (run row21891Orientation.signs 32 0xb6858675b5a485a3b583b3a2a3826541b4a0b690b490b24085ba54baa0b9a9b6a8b6b0a6b586b086b5a486b1b690b490a940a640a0b9a9b6b1a6b0a6b186b086b1a586758671b690b5a6b0a6b6909460a940b0a6b065b193b583b083b3a2853281328271a821b690b065b583b2839043b3a28132b6909460b065b583b283b690b0839043b3a2853280328271a3219460a640a240b6a9b296b283924391439043b3a2753281328271a05165419460a240b296a354a154a054b2839243904386726072a3427342714261427042813282715421732153214321502140213210))).map Grid.toRows)
private def box21891_15_gram30_run0 : Option (Grid 12) := box21891_15_gram30_run0Rows.map Grid.ofRows
private theorem box21891_15_gram30_run0_eq : (box21891_15_gram29_left.bind (run row21891Orientation.signs 32 0xb6858675b5a485a3b583b3a2a3826541b4a0b690b490b24085ba54baa0b9a9b6a8b6b0a6b586b086b5a486b1b690b490a940a640a0b9a9b6b1a6b0a6b186b086b1a586758671b690b5a6b0a6b6909460a940b0a6b065b193b583b083b3a2853281328271a821b690b065b583b2839043b3a28132b6909460b065b583b283b690b0839043b3a2853280328271a3219460a640a240b6a9b296b283924391439043b3a2753281328271a05165419460a240b296a354a154a054b2839243904386726072a3427342714261427042813282715421732153214321502140213210)) = box21891_15_gram30_run0 := by decide +kernel

private def box21891_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram30_run0.bind (run row21891Orientation.signs 32 0xb6858675b5a485a3b583b3a2a3826541b4a0b690b490b24085ba54baa0b9a9b6a8b6b0a6b586b086b5a486b1b690b490a940a640a0b9a9b6b1a6b0a6b186b086b1a586758671b690b5a6b0a6b6909460a940b0a6b065b193b583b083b3a2853281328271a821b690b065b583b2839043b3a28132b6909460b065b583b283b690b0839043b3a2853280328271a3219460a640a240b6a9b296b28392439143))).map Grid.toRows)
private def box21891_15_gram30_run32 : Option (Grid 12) := box21891_15_gram30_run32Rows.map Grid.ofRows
private theorem box21891_15_gram30_run32_eq : (box21891_15_gram30_run0.bind (run row21891Orientation.signs 32 0xb6858675b5a485a3b583b3a2a3826541b4a0b690b490b24085ba54baa0b9a9b6a8b6b0a6b586b086b5a486b1b690b490a940a640a0b9a9b6b1a6b0a6b186b086b1a586758671b690b5a6b0a6b6909460a940b0a6b065b193b583b083b3a2853281328271a821b690b065b583b2839043b3a28132b6909460b065b583b283b690b0839043b3a2853280328271a3219460a640a240b6a9b296b28392439143)) = box21891_15_gram30_run32 := by decide +kernel

private def box21891_15_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram30_run32.bind (run row21891Orientation.signs 32 0xb6858675b5a485a3b583b3a2a3826541b4a0b690b490b24085ba54baa0b9a9b6a8b6b0a6b586b086b5a486b1b690b490a940a640a0b9a9b6b1a6b0a6b186b086b1a586758671b690b5a6b0a6b6909460a940b0a6b065b193b583b083b3a2))).map Grid.toRows)
private def box21891_15_gram30_run64 : Option (Grid 12) := box21891_15_gram30_run64Rows.map Grid.ofRows
private theorem box21891_15_gram30_run64_eq : (box21891_15_gram30_run32.bind (run row21891Orientation.signs 32 0xb6858675b5a485a3b583b3a2a3826541b4a0b690b490b24085ba54baa0b9a9b6a8b6b0a6b586b086b5a486b1b690b490a940a640a0b9a9b6b1a6b0a6b186b086b1a586758671b690b5a6b0a6b6909460a940b0a6b065b193b583b083b3a2)) = box21891_15_gram30_run64 := by decide +kernel

private def box21891_15_gram30_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram30_run64.bind (run row21891Orientation.signs 15 0xb6858675b5a485a3b583b3a2a3826541b4a0b690b490b24085ba54baa0b9))).map Grid.toRows)
private def box21891_15_gram30_run96 : Option (Grid 12) := box21891_15_gram30_run96Rows.map Grid.ofRows
private theorem box21891_15_gram30_run96_eq : (box21891_15_gram30_run64.bind (run row21891Orientation.signs 15 0xb6858675b5a485a3b583b3a2a3826541b4a0b690b490b24085ba54baa0b9)) = box21891_15_gram30_run96 := by decide +kernel

private theorem box21891_15_gram30_run : box21891_15_gram29_left.bind (run row21891Orientation.signs 111 0xb6858675b5a485a3b583b3a2a3826541b4a0b690b490b24085ba54baa0b9a9b6a8b6b0a6b586b086b5a486b1b690b490a940a640a0b9a9b6b1a6b0a6b186b086b1a586758671b690b5a6b0a6b6909460a940b0a6b065b193b583b083b3a2853281328271a821b690b065b583b2839043b3a28132b6909460b065b583b283b690b0839043b3a2853280328271a3219460a640a240b6a9b296b283924391439043b3a2753281328271a05165419460a240b296a354a154a054b2839243904386726072a3427342714261427042813282715421732153214321502140213210) = box21891_15_gram30_run96 :=
  run_from_eq row21891Orientation.signs 32 79 0xb6858675b5a485a3b583b3a2a3826541b4a0b690b490b24085ba54baa0b9a9b6a8b6b0a6b586b086b5a486b1b690b490a940a640a0b9a9b6b1a6b0a6b186b086b1a586758671b690b5a6b0a6b6909460a940b0a6b065b193b583b083b3a2853281328271a821b690b065b583b2839043b3a28132b6909460b065b583b283b690b0839043b3a2853280328271a3219460a640a240b6a9b296b283924391439043b3a2753281328271a05165419460a240b296a354a154a054b2839243904386726072a3427342714261427042813282715421732153214321502140213210 box21891_15_gram30_run0_eq (run_from_eq row21891Orientation.signs 32 47 0xb6858675b5a485a3b583b3a2a3826541b4a0b690b490b24085ba54baa0b9a9b6a8b6b0a6b586b086b5a486b1b690b490a940a640a0b9a9b6b1a6b0a6b186b086b1a586758671b690b5a6b0a6b6909460a940b0a6b065b193b583b083b3a2853281328271a821b690b065b583b2839043b3a28132b6909460b065b583b283b690b0839043b3a2853280328271a3219460a640a240b6a9b296b28392439143 box21891_15_gram30_run32_eq (run_from_eq row21891Orientation.signs 32 15 0xb6858675b5a485a3b583b3a2a3826541b4a0b690b490b24085ba54baa0b9a9b6a8b6b0a6b586b086b5a486b1b690b490a940a640a0b9a9b6b1a6b0a6b186b086b1a586758671b690b5a6b0a6b6909460a940b0a6b065b193b583b083b3a2 box21891_15_gram30_run64_eq (box21891_15_gram30_run96_eq)))

def box21891_15_gram30 : Tree 12 := .close 111 0xb6858675b5a485a3b583b3a2a3826541b4a0b690b490b24085ba54baa0b9a9b6a8b6b0a6b586b086b5a486b1b690b490a940a640a0b9a9b6b1a6b0a6b186b086b1a586758671b690b5a6b0a6b6909460a940b0a6b065b193b583b083b3a2853281328271a821b690b065b583b2839043b3a28132b6909460b065b583b283b690b0839043b3a2853280328271a3219460a640a240b6a9b296b283924391439043b3a2753281328271a05165419460a240b296a354a154a054b2839243904386726072a3427342714261427042813282715421732153214321502140213210
private theorem box21891_15_gram30_checked : box21891_15_gram30.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box21891_15_gram30_run (by decide +kernel)

private def box21891_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram29_right.bind (run row21891Orientation.signs 32 0x54bab5a8a8b685b6b58686b5b5a4a851b4a0b690b490a64085baa8b6a0b6b0a6b586b086b5a486b1a851b4a0b690b490b1a6b0a6b186b086b1a4b690b490b0a6b0868675b690b0a6b083b3a2853286718271b690b283b083b3a28132803282719460a640b6a9b296b283a25392439043b3a281328271a251a0519460b296a354a154b28392439043867260726542a34271426142704275328132827182315421732153214321502140213210))).map Grid.toRows)
private def box21891_15_gram31_run0 : Option (Grid 12) := box21891_15_gram31_run0Rows.map Grid.ofRows
private theorem box21891_15_gram31_run0_eq : (box21891_15_gram29_right.bind (run row21891Orientation.signs 32 0x54bab5a8a8b685b6b58686b5b5a4a851b4a0b690b490a64085baa8b6a0b6b0a6b586b086b5a486b1a851b4a0b690b490b1a6b0a6b186b086b1a4b690b490b0a6b0868675b690b0a6b083b3a2853286718271b690b283b083b3a28132803282719460a640b6a9b296b283a25392439043b3a281328271a251a0519460b296a354a154b28392439043867260726542a34271426142704275328132827182315421732153214321502140213210)) = box21891_15_gram31_run0 := by decide +kernel

private def box21891_15_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram31_run0.bind (run row21891Orientation.signs 32 0x54bab5a8a8b685b6b58686b5b5a4a851b4a0b690b490a64085baa8b6a0b6b0a6b586b086b5a486b1a851b4a0b690b490b1a6b0a6b186b086b1a4b690b490b0a6b0868675b690b0a6b083b3a2853286718271b690b283b083b3a28132803282719460a640b6a9b296b283a253))).map Grid.toRows)
private def box21891_15_gram31_run32 : Option (Grid 12) := box21891_15_gram31_run32Rows.map Grid.ofRows
private theorem box21891_15_gram31_run32_eq : (box21891_15_gram31_run0.bind (run row21891Orientation.signs 32 0x54bab5a8a8b685b6b58686b5b5a4a851b4a0b690b490a64085baa8b6a0b6b0a6b586b086b5a486b1a851b4a0b690b490b1a6b0a6b186b086b1a4b690b490b0a6b0868675b690b0a6b083b3a2853286718271b690b283b083b3a28132803282719460a640b6a9b296b283a253)) = box21891_15_gram31_run32 := by decide +kernel

private def box21891_15_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram31_run32.bind (run row21891Orientation.signs 22 0x54bab5a8a8b685b6b58686b5b5a4a851b4a0b690b490a64085baa8b6a0b6b0a6b586b086b5a486b1a851b4a0))).map Grid.toRows)
private def box21891_15_gram31_run64 : Option (Grid 12) := box21891_15_gram31_run64Rows.map Grid.ofRows
private theorem box21891_15_gram31_run64_eq : (box21891_15_gram31_run32.bind (run row21891Orientation.signs 22 0x54bab5a8a8b685b6b58686b5b5a4a851b4a0b690b490a64085baa8b6a0b6b0a6b586b086b5a486b1a851b4a0)) = box21891_15_gram31_run64 := by decide +kernel

private theorem box21891_15_gram31_run : box21891_15_gram29_right.bind (run row21891Orientation.signs 86 0x54bab5a8a8b685b6b58686b5b5a4a851b4a0b690b490a64085baa8b6a0b6b0a6b586b086b5a486b1a851b4a0b690b490b1a6b0a6b186b086b1a4b690b490b0a6b0868675b690b0a6b083b3a2853286718271b690b283b083b3a28132803282719460a640b6a9b296b283a25392439043b3a281328271a251a0519460b296a354a154b28392439043867260726542a34271426142704275328132827182315421732153214321502140213210) = box21891_15_gram31_run64 :=
  run_from_eq row21891Orientation.signs 32 54 0x54bab5a8a8b685b6b58686b5b5a4a851b4a0b690b490a64085baa8b6a0b6b0a6b586b086b5a486b1a851b4a0b690b490b1a6b0a6b186b086b1a4b690b490b0a6b0868675b690b0a6b083b3a2853286718271b690b283b083b3a28132803282719460a640b6a9b296b283a25392439043b3a281328271a251a0519460b296a354a154b28392439043867260726542a34271426142704275328132827182315421732153214321502140213210 box21891_15_gram31_run0_eq (run_from_eq row21891Orientation.signs 32 22 0x54bab5a8a8b685b6b58686b5b5a4a851b4a0b690b490a64085baa8b6a0b6b0a6b586b086b5a486b1a851b4a0b690b490b1a6b0a6b186b086b1a4b690b490b0a6b0868675b690b0a6b083b3a2853286718271b690b283b083b3a28132803282719460a640b6a9b296b283a253 box21891_15_gram31_run32_eq (box21891_15_gram31_run64_eq))

def box21891_15_gram31 : Tree 12 := .close 86 0x54bab5a8a8b685b6b58686b5b5a4a851b4a0b690b490a64085baa8b6a0b6b0a6b586b086b5a486b1a851b4a0b690b490b1a6b0a6b186b086b1a4b690b490b0a6b0868675b690b0a6b083b3a2853286718271b690b283b083b3a28132803282719460a640b6a9b296b283a25392439043b3a281328271a251a0519460b296a354a154b28392439043867260726542a34271426142704275328132827182315421732153214321502140213210
private theorem box21891_15_gram31_checked : box21891_15_gram31.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box21891_15_gram31_run (by decide +kernel)

def box21891_15_gram29 : Tree 12 := .split 7 0xa051946060727642a142a0427042 1 2 (81032679906177) box21891_15_gram30 box21891_15_gram31
private theorem box21891_15_gram29_checked : box21891_15_gram29.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box21891_15_gram29_run box21891_15_gram29_left_eq box21891_15_gram29_right_eq box21891_15_gram30_checked box21891_15_gram31_checked

private def box21891_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram28_right.bind (run row21891Orientation.signs 23 0xb6a9b3869460a940b6a99043813286718271a0519460a9407164a1546072764263426142a0427042405154214321))).map Grid.toRows)
private def box21891_15_gram32_run0 : Option (Grid 12) := box21891_15_gram32_run0Rows.map Grid.ofRows
private theorem box21891_15_gram32_run0_eq : (box21891_15_gram28_right.bind (run row21891Orientation.signs 23 0xb6a9b3869460a940b6a99043813286718271a0519460a9407164a1546072764263426142a0427042405154214321)) = box21891_15_gram32_run0 := by decide +kernel

private theorem box21891_15_gram32_run : box21891_15_gram28_right.bind (run row21891Orientation.signs 23 0xb6a9b3869460a940b6a99043813286718271a0519460a9407164a1546072764263426142a0427042405154214321) = box21891_15_gram32_run0 :=
  box21891_15_gram32_run0_eq

private def box21891_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram32_run0 0 0 1 2 (81032679906177) false).map Grid.toRows)
private def box21891_15_gram32_left : Option (Grid 12) := box21891_15_gram32_leftRows.map Grid.ofRows
private theorem box21891_15_gram32_left_eq : splitChild? row21891Orientation.signs box21891_15_gram32_run0 0 0 1 2 (81032679906177) false = box21891_15_gram32_left := by decide +kernel

private def box21891_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram32_run0 0 0 1 2 (81032679906177) true).map Grid.toRows)
private def box21891_15_gram32_right : Option (Grid 12) := box21891_15_gram32_rightRows.map Grid.ofRows
private theorem box21891_15_gram32_right_eq : splitChild? row21891Orientation.signs box21891_15_gram32_run0 0 0 1 2 (81032679906177) true = box21891_15_gram32_right := by decide +kernel

private def box21891_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram32_left.bind (run row21891Orientation.signs 32 0xb685867585b4b5a48493b4a0b690b490a0b9b0a6b586b08698718671b690b0a9b0a68675b065b6909460a940a640b065b583b08391439043b3a29762853275328432813280328271a0516541a32194609260a240b2967164a354a154a054b283924390436072734261427042813282714051542173215321432150213210))).map Grid.toRows)
private def box21891_15_gram33_run0 : Option (Grid 12) := box21891_15_gram33_run0Rows.map Grid.ofRows
private theorem box21891_15_gram33_run0_eq : (box21891_15_gram32_left.bind (run row21891Orientation.signs 32 0xb685867585b4b5a48493b4a0b690b490a0b9b0a6b586b08698718671b690b0a9b0a68675b065b6909460a940a640b065b583b08391439043b3a29762853275328432813280328271a0516541a32194609260a240b2967164a354a154a054b283924390436072734261427042813282714051542173215321432150213210)) = box21891_15_gram33_run0 := by decide +kernel

private def box21891_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram33_run0.bind (run row21891Orientation.signs 31 0xb685867585b4b5a48493b4a0b690b490a0b9b0a6b586b08698718671b690b0a9b0a68675b065b6909460a940a640b065b583b08391439043b3a297628532))).map Grid.toRows)
private def box21891_15_gram33_run32 : Option (Grid 12) := box21891_15_gram33_run32Rows.map Grid.ofRows
private theorem box21891_15_gram33_run32_eq : (box21891_15_gram33_run0.bind (run row21891Orientation.signs 31 0xb685867585b4b5a48493b4a0b690b490a0b9b0a6b586b08698718671b690b0a9b0a68675b065b6909460a940a640b065b583b08391439043b3a297628532)) = box21891_15_gram33_run32 := by decide +kernel

private theorem box21891_15_gram33_run : box21891_15_gram32_left.bind (run row21891Orientation.signs 63 0xb685867585b4b5a48493b4a0b690b490a0b9b0a6b586b08698718671b690b0a9b0a68675b065b6909460a940a640b065b583b08391439043b3a29762853275328432813280328271a0516541a32194609260a240b2967164a354a154a054b283924390436072734261427042813282714051542173215321432150213210) = box21891_15_gram33_run32 :=
  run_from_eq row21891Orientation.signs 32 31 0xb685867585b4b5a48493b4a0b690b490a0b9b0a6b586b08698718671b690b0a9b0a68675b065b6909460a940a640b065b583b08391439043b3a29762853275328432813280328271a0516541a32194609260a240b2967164a354a154a054b283924390436072734261427042813282714051542173215321432150213210 box21891_15_gram33_run0_eq (box21891_15_gram33_run32_eq)

def box21891_15_gram33 : Tree 12 := .close 63 0xb685867585b4b5a48493b4a0b690b490a0b9b0a6b586b08698718671b690b0a9b0a68675b065b6909460a940a640b065b583b08391439043b3a29762853275328432813280328271a0516541a32194609260a240b2967164a354a154a054b283924390436072734261427042813282714051542173215321432150213210
private theorem box21891_15_gram33_checked : box21891_15_gram33.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box21891_15_gram33_run (by decide +kernel)

private def box21891_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram32_right.bind (run row21891Orientation.signs 32 0x907697b5b78585b4b5a48493b5839583954385328432b7818271b4a0b49098baa0b9b7a8a9b6a8b6b3a6b1a6b0a6b0868675b1a497628532813286718271b690b490a86098609460a940b0a6b0868675b0839043b3a285328132803286718271a751b6909460a640b193b283b08391439043b3a27532813280328271a251a0519460b29686757164a354a154b28392439043637260726542a342734261427042853275328132827182315421732153214321502140213210))).map Grid.toRows)
private def box21891_15_gram34_run0 : Option (Grid 12) := box21891_15_gram34_run0Rows.map Grid.ofRows
private theorem box21891_15_gram34_run0_eq : (box21891_15_gram32_right.bind (run row21891Orientation.signs 32 0x907697b5b78585b4b5a48493b5839583954385328432b7818271b4a0b49098baa0b9b7a8a9b6a8b6b3a6b1a6b0a6b0868675b1a497628532813286718271b690b490a86098609460a940b0a6b0868675b0839043b3a285328132803286718271a751b6909460a640b193b283b08391439043b3a27532813280328271a251a0519460b29686757164a354a154b28392439043637260726542a342734261427042853275328132827182315421732153214321502140213210)) = box21891_15_gram34_run0 := by decide +kernel

private def box21891_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram34_run0.bind (run row21891Orientation.signs 32 0x907697b5b78585b4b5a48493b5839583954385328432b7818271b4a0b49098baa0b9b7a8a9b6a8b6b3a6b1a6b0a6b0868675b1a497628532813286718271b690b490a86098609460a940b0a6b0868675b0839043b3a285328132803286718271a751b6909460a640b193b283b08391439043b3a275328132))).map Grid.toRows)
private def box21891_15_gram34_run32 : Option (Grid 12) := box21891_15_gram34_run32Rows.map Grid.ofRows
private theorem box21891_15_gram34_run32_eq : (box21891_15_gram34_run0.bind (run row21891Orientation.signs 32 0x907697b5b78585b4b5a48493b5839583954385328432b7818271b4a0b49098baa0b9b7a8a9b6a8b6b3a6b1a6b0a6b0868675b1a497628532813286718271b690b490a86098609460a940b0a6b0868675b0839043b3a285328132803286718271a751b6909460a640b193b283b08391439043b3a275328132)) = box21891_15_gram34_run32 := by decide +kernel

private def box21891_15_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram34_run32.bind (run row21891Orientation.signs 28 0x907697b5b78585b4b5a48493b5839583954385328432b7818271b4a0b49098baa0b9b7a8a9b6a8b6b3a6b1a6b0a6b0868675b1a497628532))).map Grid.toRows)
private def box21891_15_gram34_run64 : Option (Grid 12) := box21891_15_gram34_run64Rows.map Grid.ofRows
private theorem box21891_15_gram34_run64_eq : (box21891_15_gram34_run32.bind (run row21891Orientation.signs 28 0x907697b5b78585b4b5a48493b5839583954385328432b7818271b4a0b49098baa0b9b7a8a9b6a8b6b3a6b1a6b0a6b0868675b1a497628532)) = box21891_15_gram34_run64 := by decide +kernel

private theorem box21891_15_gram34_run : box21891_15_gram32_right.bind (run row21891Orientation.signs 92 0x907697b5b78585b4b5a48493b5839583954385328432b7818271b4a0b49098baa0b9b7a8a9b6a8b6b3a6b1a6b0a6b0868675b1a497628532813286718271b690b490a86098609460a940b0a6b0868675b0839043b3a285328132803286718271a751b6909460a640b193b283b08391439043b3a27532813280328271a251a0519460b29686757164a354a154b28392439043637260726542a342734261427042853275328132827182315421732153214321502140213210) = box21891_15_gram34_run64 :=
  run_from_eq row21891Orientation.signs 32 60 0x907697b5b78585b4b5a48493b5839583954385328432b7818271b4a0b49098baa0b9b7a8a9b6a8b6b3a6b1a6b0a6b0868675b1a497628532813286718271b690b490a86098609460a940b0a6b0868675b0839043b3a285328132803286718271a751b6909460a640b193b283b08391439043b3a27532813280328271a251a0519460b29686757164a354a154b28392439043637260726542a342734261427042853275328132827182315421732153214321502140213210 box21891_15_gram34_run0_eq (run_from_eq row21891Orientation.signs 32 28 0x907697b5b78585b4b5a48493b5839583954385328432b7818271b4a0b49098baa0b9b7a8a9b6a8b6b3a6b1a6b0a6b0868675b1a497628532813286718271b690b490a86098609460a940b0a6b0868675b0839043b3a285328132803286718271a751b6909460a640b193b283b08391439043b3a275328132 box21891_15_gram34_run32_eq (box21891_15_gram34_run64_eq))

def box21891_15_gram34 : Tree 12 := .close 92 0x907697b5b78585b4b5a48493b5839583954385328432b7818271b4a0b49098baa0b9b7a8a9b6a8b6b3a6b1a6b0a6b0868675b1a497628532813286718271b690b490a86098609460a940b0a6b0868675b0839043b3a285328132803286718271a751b6909460a640b193b283b08391439043b3a27532813280328271a251a0519460b29686757164a354a154b28392439043637260726542a342734261427042853275328132827182315421732153214321502140213210
private theorem box21891_15_gram34_checked : box21891_15_gram34.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box21891_15_gram34_run (by decide +kernel)

def box21891_15_gram32 : Tree 12 := .split 23 0xb6a9b3869460a940b6a99043813286718271a0519460a9407164a1546072764263426142a0427042405154214321 1 2 (81032679906177) box21891_15_gram33 box21891_15_gram34
private theorem box21891_15_gram32_checked : box21891_15_gram32.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box21891_15_gram32_run box21891_15_gram32_left_eq box21891_15_gram32_right_eq box21891_15_gram33_checked box21891_15_gram34_checked

def box21891_15_gram28 : Tree 12 := .split 4 0x61727142a3413210 2 4 (-77326814621216) box21891_15_gram29 box21891_15_gram32
private theorem box21891_15_gram28_checked : box21891_15_gram28.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box21891_15_gram28_run box21891_15_gram28_left_eq box21891_15_gram28_right_eq box21891_15_gram29_checked box21891_15_gram32_checked

def box21891_15_gram26 : Tree 12 := .split 3 0x764254314321 1 2 (73438564056865) box21891_15_gram27 box21891_15_gram28
theorem box21891_15_gram26_checked : box21891_15_gram26.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box21891_15_gram26_run box21891_15_gram26_left_eq box21891_15_gram26_right_eq box21891_15_gram27_checked box21891_15_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box13.Bounds

/-! # Gram checks for row 21891 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram10_right.bind (run row21891Orientation.signs 3 0x764254314321))).map Grid.toRows)
private def box21891_13_gram22_run0 : Option (Grid 12) := box21891_13_gram22_run0Rows.map Grid.ofRows
private theorem box21891_13_gram22_run0_eq : (box21891_13_gram10_right.bind (run row21891Orientation.signs 3 0x764254314321)) = box21891_13_gram22_run0 := by decide +kernel

private theorem box21891_13_gram22_run : box21891_13_gram10_right.bind (run row21891Orientation.signs 3 0x764254314321) = box21891_13_gram22_run0 :=
  box21891_13_gram22_run0_eq

private def box21891_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram22_run0 0 0 1 2 (71708405539838) false).map Grid.toRows)
private def box21891_13_gram22_left : Option (Grid 12) := box21891_13_gram22_leftRows.map Grid.ofRows
private theorem box21891_13_gram22_left_eq : splitChild? row21891Orientation.signs box21891_13_gram22_run0 0 0 1 2 (71708405539838) false = box21891_13_gram22_left := by decide +kernel

private def box21891_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram22_run0 0 0 1 2 (71708405539838) true).map Grid.toRows)
private def box21891_13_gram22_right : Option (Grid 12) := box21891_13_gram22_rightRows.map Grid.ofRows
private theorem box21891_13_gram22_right_eq : splitChild? row21891Orientation.signs box21891_13_gram22_run0 0 0 1 2 (71708405539838) true = box21891_13_gram22_right := by decide +kernel

private def box21891_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram22_left.bind (run row21891Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21891_13_gram23_run0 : Option (Grid 12) := box21891_13_gram23_run0Rows.map Grid.ofRows
private theorem box21891_13_gram23_run0_eq : (box21891_13_gram22_left.bind (run row21891Orientation.signs 2 0x10323251)) = box21891_13_gram23_run0 := by decide +kernel

private theorem box21891_13_gram23_run : box21891_13_gram22_left.bind (run row21891Orientation.signs 2 0x10323251) = box21891_13_gram23_run0 :=
  box21891_13_gram23_run0_eq

def box21891_13_gram23 : Tree 12 := .close 2 0x10323251
private theorem box21891_13_gram23_checked : box21891_13_gram23.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box21891_13_gram23_run (by decide +kernel)

private def box21891_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram22_right.bind (run row21891Orientation.signs 4 0x6172a34150213210))).map Grid.toRows)
private def box21891_13_gram24_run0 : Option (Grid 12) := box21891_13_gram24_run0Rows.map Grid.ofRows
private theorem box21891_13_gram24_run0_eq : (box21891_13_gram22_right.bind (run row21891Orientation.signs 4 0x6172a34150213210)) = box21891_13_gram24_run0 := by decide +kernel

private theorem box21891_13_gram24_run : box21891_13_gram22_right.bind (run row21891Orientation.signs 4 0x6172a34150213210) = box21891_13_gram24_run0 :=
  box21891_13_gram24_run0_eq

private def box21891_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram24_run0 0 0 2 4 (-76844296824412) false).map Grid.toRows)
private def box21891_13_gram24_left : Option (Grid 12) := box21891_13_gram24_leftRows.map Grid.ofRows
private theorem box21891_13_gram24_left_eq : splitChild? row21891Orientation.signs box21891_13_gram24_run0 0 0 2 4 (-76844296824412) false = box21891_13_gram24_left := by decide +kernel

private def box21891_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram24_run0 0 0 2 4 (-76844296824412) true).map Grid.toRows)
private def box21891_13_gram24_right : Option (Grid 12) := box21891_13_gram24_rightRows.map Grid.ofRows
private theorem box21891_13_gram24_right_eq : splitChild? row21891Orientation.signs box21891_13_gram24_run0 0 0 2 4 (-76844296824412) true = box21891_13_gram24_right := by decide +kernel

private def box21891_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram24_left.bind (run row21891Orientation.signs 12 0x94609043a051946060727642a1427142a042704243214021))).map Grid.toRows)
private def box21891_13_gram25_run0 : Option (Grid 12) := box21891_13_gram25_run0Rows.map Grid.ofRows
private theorem box21891_13_gram25_run0_eq : (box21891_13_gram24_left.bind (run row21891Orientation.signs 12 0x94609043a051946060727642a1427142a042704243214021)) = box21891_13_gram25_run0 := by decide +kernel

private theorem box21891_13_gram25_run : box21891_13_gram24_left.bind (run row21891Orientation.signs 12 0x94609043a051946060727642a1427142a042704243214021) = box21891_13_gram25_run0 :=
  box21891_13_gram25_run0_eq

private def box21891_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram25_run0 0 0 1 2 (79316586079542) false).map Grid.toRows)
private def box21891_13_gram25_left : Option (Grid 12) := box21891_13_gram25_leftRows.map Grid.ofRows
private theorem box21891_13_gram25_left_eq : splitChild? row21891Orientation.signs box21891_13_gram25_run0 0 0 1 2 (79316586079542) false = box21891_13_gram25_left := by decide +kernel

private def box21891_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram25_run0 0 0 1 2 (79316586079542) true).map Grid.toRows)
private def box21891_13_gram25_right : Option (Grid 12) := box21891_13_gram25_rightRows.map Grid.ofRows
private theorem box21891_13_gram25_right_eq : splitChild? row21891Orientation.signs box21891_13_gram25_run0 0 0 1 2 (79316586079542) true = box21891_13_gram25_right := by decide +kernel

private def box21891_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram25_left.bind (run row21891Orientation.signs 32 0xa185a175a7b485b4b7a4b5a48493b583a753b7819871b4a0b49098ba85baa0b9a9b6a8b6b5a6b3a6b1a6b0a6b586b186b08686939183b69098baa8b9b0a9b0a6b1a5b083b3a298718671a821b6909460a94098baa8b9b5a9b065b193b583b283b083954391439043b3a29762853284328132803298718271a821a3219460a940a640a2409240951098bab6a9b283924391439043b3a29762a832753281328271a0516541a3219460a940a2409240b296a354a154a054b2839243904386726372734271426142813282714051542173215321432150213210))).map Grid.toRows)
private def box21891_13_gram26_run0 : Option (Grid 12) := box21891_13_gram26_run0Rows.map Grid.ofRows
private theorem box21891_13_gram26_run0_eq : (box21891_13_gram25_left.bind (run row21891Orientation.signs 32 0xa185a175a7b485b4b7a4b5a48493b583a753b7819871b4a0b49098ba85baa0b9a9b6a8b6b5a6b3a6b1a6b0a6b586b186b08686939183b69098baa8b9b0a9b0a6b1a5b083b3a298718671a821b6909460a94098baa8b9b5a9b065b193b583b283b083954391439043b3a29762853284328132803298718271a821a3219460a940a640a2409240951098bab6a9b283924391439043b3a29762a832753281328271a0516541a3219460a940a2409240b296a354a154a054b2839243904386726372734271426142813282714051542173215321432150213210)) = box21891_13_gram26_run0 := by decide +kernel

private def box21891_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram26_run0.bind (run row21891Orientation.signs 32 0xa185a175a7b485b4b7a4b5a48493b583a753b7819871b4a0b49098ba85baa0b9a9b6a8b6b5a6b3a6b1a6b0a6b586b186b08686939183b69098baa8b9b0a9b0a6b1a5b083b3a298718671a821b6909460a94098baa8b9b5a9b065b193b583b283b083954391439043b3a29762853284328132803298718271a821a3219460a940a640a2409240951098bab6a9b283924391439043b3a29762))).map Grid.toRows)
private def box21891_13_gram26_run32 : Option (Grid 12) := box21891_13_gram26_run32Rows.map Grid.ofRows
private theorem box21891_13_gram26_run32_eq : (box21891_13_gram26_run0.bind (run row21891Orientation.signs 32 0xa185a175a7b485b4b7a4b5a48493b583a753b7819871b4a0b49098ba85baa0b9a9b6a8b6b5a6b3a6b1a6b0a6b586b186b08686939183b69098baa8b9b0a9b0a6b1a5b083b3a298718671a821b6909460a94098baa8b9b5a9b065b193b583b283b083954391439043b3a29762853284328132803298718271a821a3219460a940a640a2409240951098bab6a9b283924391439043b3a29762)) = box21891_13_gram26_run32 := by decide +kernel

private def box21891_13_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram26_run32.bind (run row21891Orientation.signs 32 0xa185a175a7b485b4b7a4b5a48493b583a753b7819871b4a0b49098ba85baa0b9a9b6a8b6b5a6b3a6b1a6b0a6b586b186b08686939183b69098baa8b9b0a9b0a6b1a5b083b3a298718671a821b6909460a94098baa8b9b5a9))).map Grid.toRows)
private def box21891_13_gram26_run64 : Option (Grid 12) := box21891_13_gram26_run64Rows.map Grid.ofRows
private theorem box21891_13_gram26_run64_eq : (box21891_13_gram26_run32.bind (run row21891Orientation.signs 32 0xa185a175a7b485b4b7a4b5a48493b583a753b7819871b4a0b49098ba85baa0b9a9b6a8b6b5a6b3a6b1a6b0a6b586b186b08686939183b69098baa8b9b0a9b0a6b1a5b083b3a298718671a821b6909460a94098baa8b9b5a9)) = box21891_13_gram26_run64 := by decide +kernel

private def box21891_13_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram26_run64.bind (run row21891Orientation.signs 12 0xa185a175a7b485b4b7a4b5a48493b583a753b7819871b4a0))).map Grid.toRows)
private def box21891_13_gram26_run96 : Option (Grid 12) := box21891_13_gram26_run96Rows.map Grid.ofRows
private theorem box21891_13_gram26_run96_eq : (box21891_13_gram26_run64.bind (run row21891Orientation.signs 12 0xa185a175a7b485b4b7a4b5a48493b583a753b7819871b4a0)) = box21891_13_gram26_run96 := by decide +kernel

private theorem box21891_13_gram26_run : box21891_13_gram25_left.bind (run row21891Orientation.signs 108 0xa185a175a7b485b4b7a4b5a48493b583a753b7819871b4a0b49098ba85baa0b9a9b6a8b6b5a6b3a6b1a6b0a6b586b186b08686939183b69098baa8b9b0a9b0a6b1a5b083b3a298718671a821b6909460a94098baa8b9b5a9b065b193b583b283b083954391439043b3a29762853284328132803298718271a821a3219460a940a640a2409240951098bab6a9b283924391439043b3a29762a832753281328271a0516541a3219460a940a2409240b296a354a154a054b2839243904386726372734271426142813282714051542173215321432150213210) = box21891_13_gram26_run96 :=
  run_from_eq row21891Orientation.signs 32 76 0xa185a175a7b485b4b7a4b5a48493b583a753b7819871b4a0b49098ba85baa0b9a9b6a8b6b5a6b3a6b1a6b0a6b586b186b08686939183b69098baa8b9b0a9b0a6b1a5b083b3a298718671a821b6909460a94098baa8b9b5a9b065b193b583b283b083954391439043b3a29762853284328132803298718271a821a3219460a940a640a2409240951098bab6a9b283924391439043b3a29762a832753281328271a0516541a3219460a940a2409240b296a354a154a054b2839243904386726372734271426142813282714051542173215321432150213210 box21891_13_gram26_run0_eq (run_from_eq row21891Orientation.signs 32 44 0xa185a175a7b485b4b7a4b5a48493b583a753b7819871b4a0b49098ba85baa0b9a9b6a8b6b5a6b3a6b1a6b0a6b586b186b08686939183b69098baa8b9b0a9b0a6b1a5b083b3a298718671a821b6909460a94098baa8b9b5a9b065b193b583b283b083954391439043b3a29762853284328132803298718271a821a3219460a940a640a2409240951098bab6a9b283924391439043b3a29762 box21891_13_gram26_run32_eq (run_from_eq row21891Orientation.signs 32 12 0xa185a175a7b485b4b7a4b5a48493b583a753b7819871b4a0b49098ba85baa0b9a9b6a8b6b5a6b3a6b1a6b0a6b586b186b08686939183b69098baa8b9b0a9b0a6b1a5b083b3a298718671a821b6909460a94098baa8b9b5a9 box21891_13_gram26_run64_eq (box21891_13_gram26_run96_eq)))

def box21891_13_gram26 : Tree 12 := .close 108 0xa185a175a7b485b4b7a4b5a48493b583a753b7819871b4a0b49098ba85baa0b9a9b6a8b6b5a6b3a6b1a6b0a6b586b186b08686939183b69098baa8b9b0a9b0a6b1a5b083b3a298718671a821b6909460a94098baa8b9b5a9b065b193b583b283b083954391439043b3a29762853284328132803298718271a821a3219460a940a640a2409240951098bab6a9b283924391439043b3a29762a832753281328271a0516541a3219460a940a2409240b296a354a154a054b2839243904386726372734271426142813282714051542173215321432150213210
private theorem box21891_13_gram26_checked : box21891_13_gram26.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box21891_13_gram26_run (by decide +kernel)

private def box21891_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram25_right.bind (run row21891Orientation.signs 32 0x54bab5a8a8b685b6b58686b5b5a4b4a0b690b490a640a0b9b0a6b086b690b0a6b065b583b5a6a821b690b083b3a2b283b3a286728532803286718271b283b3a281328271a940a640a240b6a9b283b3a28672813285718271a251a0519460b296a354a154b283924390436542a342714261427532813282715421732153214321502140213210))).map Grid.toRows)
private def box21891_13_gram27_run0 : Option (Grid 12) := box21891_13_gram27_run0Rows.map Grid.ofRows
private theorem box21891_13_gram27_run0_eq : (box21891_13_gram25_right.bind (run row21891Orientation.signs 32 0x54bab5a8a8b685b6b58686b5b5a4b4a0b690b490a640a0b9b0a6b086b690b0a6b065b583b5a6a821b690b083b3a2b283b3a286728532803286718271b283b3a281328271a940a640a240b6a9b283b3a28672813285718271a251a0519460b296a354a154b283924390436542a342714261427532813282715421732153214321502140213210)) = box21891_13_gram27_run0 := by decide +kernel

private def box21891_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram27_run0.bind (run row21891Orientation.signs 32 0x54bab5a8a8b685b6b58686b5b5a4b4a0b690b490a640a0b9b0a6b086b690b0a6b065b583b5a6a821b690b083b3a2b283b3a286728532803286718271b283b3a281328271a940))).map Grid.toRows)
private def box21891_13_gram27_run32 : Option (Grid 12) := box21891_13_gram27_run32Rows.map Grid.ofRows
private theorem box21891_13_gram27_run32_eq : (box21891_13_gram27_run0.bind (run row21891Orientation.signs 32 0x54bab5a8a8b685b6b58686b5b5a4b4a0b690b490a640a0b9b0a6b086b690b0a6b065b583b5a6a821b690b083b3a2b283b3a286728532803286718271b283b3a281328271a940)) = box21891_13_gram27_run32 := by decide +kernel

private def box21891_13_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram27_run32.bind (run row21891Orientation.signs 3 0x54bab5a8a8b6))).map Grid.toRows)
private def box21891_13_gram27_run64 : Option (Grid 12) := box21891_13_gram27_run64Rows.map Grid.ofRows
private theorem box21891_13_gram27_run64_eq : (box21891_13_gram27_run32.bind (run row21891Orientation.signs 3 0x54bab5a8a8b6)) = box21891_13_gram27_run64 := by decide +kernel

private theorem box21891_13_gram27_run : box21891_13_gram25_right.bind (run row21891Orientation.signs 67 0x54bab5a8a8b685b6b58686b5b5a4b4a0b690b490a640a0b9b0a6b086b690b0a6b065b583b5a6a821b690b083b3a2b283b3a286728532803286718271b283b3a281328271a940a640a240b6a9b283b3a28672813285718271a251a0519460b296a354a154b283924390436542a342714261427532813282715421732153214321502140213210) = box21891_13_gram27_run64 :=
  run_from_eq row21891Orientation.signs 32 35 0x54bab5a8a8b685b6b58686b5b5a4b4a0b690b490a640a0b9b0a6b086b690b0a6b065b583b5a6a821b690b083b3a2b283b3a286728532803286718271b283b3a281328271a940a640a240b6a9b283b3a28672813285718271a251a0519460b296a354a154b283924390436542a342714261427532813282715421732153214321502140213210 box21891_13_gram27_run0_eq (run_from_eq row21891Orientation.signs 32 3 0x54bab5a8a8b685b6b58686b5b5a4b4a0b690b490a640a0b9b0a6b086b690b0a6b065b583b5a6a821b690b083b3a2b283b3a286728532803286718271b283b3a281328271a940 box21891_13_gram27_run32_eq (box21891_13_gram27_run64_eq))

def box21891_13_gram27 : Tree 12 := .close 67 0x54bab5a8a8b685b6b58686b5b5a4b4a0b690b490a640a0b9b0a6b086b690b0a6b065b583b5a6a821b690b083b3a2b283b3a286728532803286718271b283b3a281328271a940a640a240b6a9b283b3a28672813285718271a251a0519460b296a354a154b283924390436542a342714261427532813282715421732153214321502140213210
private theorem box21891_13_gram27_checked : box21891_13_gram27.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box21891_13_gram27_run (by decide +kernel)

def box21891_13_gram25 : Tree 12 := .split 12 0x94609043a051946060727642a1427142a042704243214021 1 2 (79316586079542) box21891_13_gram26 box21891_13_gram27
private theorem box21891_13_gram25_checked : box21891_13_gram25.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box21891_13_gram25_run box21891_13_gram25_left_eq box21891_13_gram25_right_eq box21891_13_gram26_checked box21891_13_gram27_checked

private def box21891_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram24_right.bind (run row21891Orientation.signs 14 0x946090439460904394607164a1546072764261427042405154214321))).map Grid.toRows)
private def box21891_13_gram28_run0 : Option (Grid 12) := box21891_13_gram28_run0Rows.map Grid.ofRows
private theorem box21891_13_gram28_run0_eq : (box21891_13_gram24_right.bind (run row21891Orientation.signs 14 0x946090439460904394607164a1546072764261427042405154214321)) = box21891_13_gram28_run0 := by decide +kernel

private theorem box21891_13_gram28_run : box21891_13_gram24_right.bind (run row21891Orientation.signs 14 0x946090439460904394607164a1546072764261427042405154214321) = box21891_13_gram28_run0 :=
  box21891_13_gram28_run0_eq

private def box21891_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram28_run0 0 0 1 2 (79316586079542) false).map Grid.toRows)
private def box21891_13_gram28_left : Option (Grid 12) := box21891_13_gram28_leftRows.map Grid.ofRows
private theorem box21891_13_gram28_left_eq : splitChild? row21891Orientation.signs box21891_13_gram28_run0 0 0 1 2 (79316586079542) false = box21891_13_gram28_left := by decide +kernel

private def box21891_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram28_run0 0 0 1 2 (79316586079542) true).map Grid.toRows)
private def box21891_13_gram28_right : Option (Grid 12) := box21891_13_gram28_rightRows.map Grid.ofRows
private theorem box21891_13_gram28_right_eq : splitChild? row21891Orientation.signs box21891_13_gram28_run0 0 0 1 2 (79316586079542) true = box21891_13_gram28_right := by decide +kernel

private def box21891_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram28_left.bind (run row21891Orientation.signs 32 0x54a8a8b685b6b5a6843286718271a821b690869098baa8b9b0a9b0a6b0658493b583b0839043b3a285329871b6909460a940a640a24098bab6a9b5a9b283b083954391439043b3a29762813280328271a0516541a821a3219460a940a2409240b2967164a354a154a054b28392439043867260726142704281328271a051405154215321432150213210))).map Grid.toRows)
private def box21891_13_gram29_run0 : Option (Grid 12) := box21891_13_gram29_run0Rows.map Grid.ofRows
private theorem box21891_13_gram29_run0_eq : (box21891_13_gram28_left.bind (run row21891Orientation.signs 32 0x54a8a8b685b6b5a6843286718271a821b690869098baa8b9b0a9b0a6b0658493b583b0839043b3a285329871b6909460a940a640a24098bab6a9b5a9b283b083954391439043b3a29762813280328271a0516541a821a3219460a940a2409240b2967164a354a154a054b28392439043867260726142704281328271a051405154215321432150213210)) = box21891_13_gram29_run0 := by decide +kernel

private def box21891_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram29_run0.bind (run row21891Orientation.signs 32 0x54a8a8b685b6b5a6843286718271a821b690869098baa8b9b0a9b0a6b0658493b583b0839043b3a285329871b6909460a940a640a24098bab6a9b5a9b283b083954391439043b3a29762))).map Grid.toRows)
private def box21891_13_gram29_run32 : Option (Grid 12) := box21891_13_gram29_run32Rows.map Grid.ofRows
private theorem box21891_13_gram29_run32_eq : (box21891_13_gram29_run0.bind (run row21891Orientation.signs 32 0x54a8a8b685b6b5a6843286718271a821b690869098baa8b9b0a9b0a6b0658493b583b0839043b3a285329871b6909460a940a640a24098bab6a9b5a9b283b083954391439043b3a29762)) = box21891_13_gram29_run32 := by decide +kernel

private def box21891_13_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram29_run32.bind (run row21891Orientation.signs 5 0x54a8a8b685b6b5a68432))).map Grid.toRows)
private def box21891_13_gram29_run64 : Option (Grid 12) := box21891_13_gram29_run64Rows.map Grid.ofRows
private theorem box21891_13_gram29_run64_eq : (box21891_13_gram29_run32.bind (run row21891Orientation.signs 5 0x54a8a8b685b6b5a68432)) = box21891_13_gram29_run64 := by decide +kernel

private theorem box21891_13_gram29_run : box21891_13_gram28_left.bind (run row21891Orientation.signs 69 0x54a8a8b685b6b5a6843286718271a821b690869098baa8b9b0a9b0a6b0658493b583b0839043b3a285329871b6909460a940a640a24098bab6a9b5a9b283b083954391439043b3a29762813280328271a0516541a821a3219460a940a2409240b2967164a354a154a054b28392439043867260726142704281328271a051405154215321432150213210) = box21891_13_gram29_run64 :=
  run_from_eq row21891Orientation.signs 32 37 0x54a8a8b685b6b5a6843286718271a821b690869098baa8b9b0a9b0a6b0658493b583b0839043b3a285329871b6909460a940a640a24098bab6a9b5a9b283b083954391439043b3a29762813280328271a0516541a821a3219460a940a2409240b2967164a354a154a054b28392439043867260726142704281328271a051405154215321432150213210 box21891_13_gram29_run0_eq (run_from_eq row21891Orientation.signs 32 5 0x54a8a8b685b6b5a6843286718271a821b690869098baa8b9b0a9b0a6b0658493b583b0839043b3a285329871b6909460a940a640a24098bab6a9b5a9b283b083954391439043b3a29762 box21891_13_gram29_run32_eq (box21891_13_gram29_run64_eq))

def box21891_13_gram29 : Tree 12 := .close 69 0x54a8a8b685b6b5a6843286718271a821b690869098baa8b9b0a9b0a6b0658493b583b0839043b3a285329871b6909460a940a640a24098bab6a9b5a9b283b083954391439043b3a29762813280328271a0516541a821a3219460a940a2409240b2967164a354a154a054b28392439043867260726142704281328271a051405154215321432150213210
private theorem box21891_13_gram29_checked : box21891_13_gram29.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box21891_13_gram29_run (by decide +kernel)

private def box21891_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram28_right.bind (run row21891Orientation.signs 32 0x54a8a8b685b6b5a6b586849398718671b690a640a0b9b0a9b0a6b0868675b0839143b3a2976285328432813286718271a821b690a940a640a2409240b6a9b283b0839043b3a28132803285718271a251a05165419460b29686757164a354a154b2839243904360726542a3426142704285327532813282715421732153214321502140213210))).map Grid.toRows)
private def box21891_13_gram30_run0 : Option (Grid 12) := box21891_13_gram30_run0Rows.map Grid.ofRows
private theorem box21891_13_gram30_run0_eq : (box21891_13_gram28_right.bind (run row21891Orientation.signs 32 0x54a8a8b685b6b5a6b586849398718671b690a640a0b9b0a9b0a6b0868675b0839143b3a2976285328432813286718271a821b690a940a640a2409240b6a9b283b0839043b3a28132803285718271a251a05165419460b29686757164a354a154b2839243904360726542a3426142704285327532813282715421732153214321502140213210)) = box21891_13_gram30_run0 := by decide +kernel

private def box21891_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram30_run0.bind (run row21891Orientation.signs 32 0x54a8a8b685b6b5a6b586849398718671b690a640a0b9b0a9b0a6b0868675b0839143b3a2976285328432813286718271a821b690a940a640a2409240b6a9b283b0839043b3a2))).map Grid.toRows)
private def box21891_13_gram30_run32 : Option (Grid 12) := box21891_13_gram30_run32Rows.map Grid.ofRows
private theorem box21891_13_gram30_run32_eq : (box21891_13_gram30_run0.bind (run row21891Orientation.signs 32 0x54a8a8b685b6b5a6b586849398718671b690a640a0b9b0a9b0a6b0868675b0839143b3a2976285328432813286718271a821b690a940a640a2409240b6a9b283b0839043b3a2)) = box21891_13_gram30_run32 := by decide +kernel

private def box21891_13_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram30_run32.bind (run row21891Orientation.signs 3 0x54a8a8b685b6))).map Grid.toRows)
private def box21891_13_gram30_run64 : Option (Grid 12) := box21891_13_gram30_run64Rows.map Grid.ofRows
private theorem box21891_13_gram30_run64_eq : (box21891_13_gram30_run32.bind (run row21891Orientation.signs 3 0x54a8a8b685b6)) = box21891_13_gram30_run64 := by decide +kernel

private theorem box21891_13_gram30_run : box21891_13_gram28_right.bind (run row21891Orientation.signs 67 0x54a8a8b685b6b5a6b586849398718671b690a640a0b9b0a9b0a6b0868675b0839143b3a2976285328432813286718271a821b690a940a640a2409240b6a9b283b0839043b3a28132803285718271a251a05165419460b29686757164a354a154b2839243904360726542a3426142704285327532813282715421732153214321502140213210) = box21891_13_gram30_run64 :=
  run_from_eq row21891Orientation.signs 32 35 0x54a8a8b685b6b5a6b586849398718671b690a640a0b9b0a9b0a6b0868675b0839143b3a2976285328432813286718271a821b690a940a640a2409240b6a9b283b0839043b3a28132803285718271a251a05165419460b29686757164a354a154b2839243904360726542a3426142704285327532813282715421732153214321502140213210 box21891_13_gram30_run0_eq (run_from_eq row21891Orientation.signs 32 3 0x54a8a8b685b6b5a6b586849398718671b690a640a0b9b0a9b0a6b0868675b0839143b3a2976285328432813286718271a821b690a940a640a2409240b6a9b283b0839043b3a2 box21891_13_gram30_run32_eq (box21891_13_gram30_run64_eq))

def box21891_13_gram30 : Tree 12 := .close 67 0x54a8a8b685b6b5a6b586849398718671b690a640a0b9b0a9b0a6b0868675b0839143b3a2976285328432813286718271a821b690a940a640a2409240b6a9b283b0839043b3a28132803285718271a251a05165419460b29686757164a354a154b2839243904360726542a3426142704285327532813282715421732153214321502140213210
private theorem box21891_13_gram30_checked : box21891_13_gram30.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box21891_13_gram30_run (by decide +kernel)

def box21891_13_gram28 : Tree 12 := .split 14 0x946090439460904394607164a1546072764261427042405154214321 1 2 (79316586079542) box21891_13_gram29 box21891_13_gram30
private theorem box21891_13_gram28_checked : box21891_13_gram28.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box21891_13_gram28_run box21891_13_gram28_left_eq box21891_13_gram28_right_eq box21891_13_gram29_checked box21891_13_gram30_checked

def box21891_13_gram24 : Tree 12 := .split 4 0x6172a34150213210 2 4 (-76844296824412) box21891_13_gram25 box21891_13_gram28
private theorem box21891_13_gram24_checked : box21891_13_gram24.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box21891_13_gram24_run box21891_13_gram24_left_eq box21891_13_gram24_right_eq box21891_13_gram25_checked box21891_13_gram28_checked

def box21891_13_gram22 : Tree 12 := .split 3 0x764254314321 1 2 (71708405539838) box21891_13_gram23 box21891_13_gram24
theorem box21891_13_gram22_checked : box21891_13_gram22.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box21891_13_gram22_run box21891_13_gram22_left_eq box21891_13_gram22_right_eq box21891_13_gram23_checked box21891_13_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

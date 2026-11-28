module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box07.Bounds

/-! # Gram checks for row 21891 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram11_right.bind (run row21891Orientation.signs 25 0x753281327132803270328271823173215321502121303210813282712130321021303210a341823121303210a14221303210))).map Grid.toRows)
private def box21891_7_gram25_run0 : Option (Grid 12) := box21891_7_gram25_run0Rows.map Grid.ofRows
private theorem box21891_7_gram25_run0_eq : (box21891_7_gram11_right.bind (run row21891Orientation.signs 25 0x753281327132803270328271823173215321502121303210813282712130321021303210a341823121303210a14221303210)) = box21891_7_gram25_run0 := by decide +kernel

private theorem box21891_7_gram25_run : box21891_7_gram11_right.bind (run row21891Orientation.signs 25 0x753281327132803270328271823173215321502121303210813282712130321021303210a341823121303210a14221303210) = box21891_7_gram25_run0 :=
  box21891_7_gram25_run0_eq

private def box21891_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram25_run0 0 0 2 4 (-85085031512430) false).map Grid.toRows)
private def box21891_7_gram25_left : Option (Grid 12) := box21891_7_gram25_leftRows.map Grid.ofRows
private theorem box21891_7_gram25_left_eq : splitChild? row21891Orientation.signs box21891_7_gram25_run0 0 0 2 4 (-85085031512430) false = box21891_7_gram25_left := by decide +kernel

private def box21891_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram25_run0 0 0 2 4 (-85085031512430) true).map Grid.toRows)
private def box21891_7_gram25_right : Option (Grid 12) := box21891_7_gram25_rightRows.map Grid.ofRows
private theorem box21891_7_gram25_right_eq : splitChild? row21891Orientation.signs box21891_7_gram25_run0 0 0 2 4 (-85085031512430) true = box21891_7_gram25_right := by decide +kernel

private def box21891_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram25_left.bind (run row21891Orientation.signs 12 0xa05140319260921091636372437260727642a14261424321))).map Grid.toRows)
private def box21891_7_gram26_run0 : Option (Grid 12) := box21891_7_gram26_run0Rows.map Grid.ofRows
private theorem box21891_7_gram26_run0_eq : (box21891_7_gram25_left.bind (run row21891Orientation.signs 12 0xa05140319260921091636372437260727642a14261424321)) = box21891_7_gram26_run0 := by decide +kernel

private theorem box21891_7_gram26_run : box21891_7_gram25_left.bind (run row21891Orientation.signs 12 0xa05140319260921091636372437260727642a14261424321) = box21891_7_gram26_run0 :=
  box21891_7_gram26_run0_eq

private def box21891_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram26_run0 0 0 2 4 (-95741436519038) false).map Grid.toRows)
private def box21891_7_gram26_left : Option (Grid 12) := box21891_7_gram26_leftRows.map Grid.ofRows
private theorem box21891_7_gram26_left_eq : splitChild? row21891Orientation.signs box21891_7_gram26_run0 0 0 2 4 (-95741436519038) false = box21891_7_gram26_left := by decide +kernel

private def box21891_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram26_run0 0 0 2 4 (-95741436519038) true).map Grid.toRows)
private def box21891_7_gram26_right : Option (Grid 12) := box21891_7_gram26_rightRows.map Grid.ofRows
private theorem box21891_7_gram26_right_eq : splitChild? row21891Orientation.signs box21891_7_gram26_run0 0 0 2 4 (-95741436519038) true = box21891_7_gram26_right := by decide +kernel

private def box21891_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram26_left.bind (run row21891Orientation.signs 32 0x81768674716486938493619391838491987197609460916098baa8b9a9b871a491839083a76297819871a960a86098baa8b971a4a67486939163a762a73297819871a8216190a960976098baa8b971a4a6749163a25397627042a7329871a0514031a821a3216190a96097609260916061409210a6749163a753a2536372437261726072a76297627642a342a1426142a04270424031a3214321a240))).map Grid.toRows)
private def box21891_7_gram27_run0 : Option (Grid 12) := box21891_7_gram27_run0Rows.map Grid.ofRows
private theorem box21891_7_gram27_run0_eq : (box21891_7_gram26_left.bind (run row21891Orientation.signs 32 0x81768674716486938493619391838491987197609460916098baa8b9a9b871a491839083a76297819871a960a86098baa8b971a4a67486939163a762a73297819871a8216190a960976098baa8b971a4a6749163a25397627042a7329871a0514031a821a3216190a96097609260916061409210a6749163a753a2536372437261726072a76297627642a342a1426142a04270424031a3214321a240)) = box21891_7_gram27_run0 := by decide +kernel

private def box21891_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram27_run0.bind (run row21891Orientation.signs 32 0x81768674716486938493619391838491987197609460916098baa8b9a9b871a491839083a76297819871a960a86098baa8b971a4a67486939163a762a73297819871a8216190a960976098baa8b971a4a6749163a25397627042a732))).map Grid.toRows)
private def box21891_7_gram27_run32 : Option (Grid 12) := box21891_7_gram27_run32Rows.map Grid.ofRows
private theorem box21891_7_gram27_run32_eq : (box21891_7_gram27_run0.bind (run row21891Orientation.signs 32 0x81768674716486938493619391838491987197609460916098baa8b9a9b871a491839083a76297819871a960a86098baa8b971a4a67486939163a762a73297819871a8216190a960976098baa8b971a4a6749163a25397627042a732)) = box21891_7_gram27_run32 := by decide +kernel

private def box21891_7_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram27_run32.bind (run row21891Orientation.signs 14 0x81768674716486938493619391838491987197609460916098baa8b9))).map Grid.toRows)
private def box21891_7_gram27_run64 : Option (Grid 12) := box21891_7_gram27_run64Rows.map Grid.ofRows
private theorem box21891_7_gram27_run64_eq : (box21891_7_gram27_run32.bind (run row21891Orientation.signs 14 0x81768674716486938493619391838491987197609460916098baa8b9)) = box21891_7_gram27_run64 := by decide +kernel

private theorem box21891_7_gram27_run : box21891_7_gram26_left.bind (run row21891Orientation.signs 78 0x81768674716486938493619391838491987197609460916098baa8b9a9b871a491839083a76297819871a960a86098baa8b971a4a67486939163a762a73297819871a8216190a960976098baa8b971a4a6749163a25397627042a7329871a0514031a821a3216190a96097609260916061409210a6749163a753a2536372437261726072a76297627642a342a1426142a04270424031a3214321a240) = box21891_7_gram27_run64 :=
  run_from_eq row21891Orientation.signs 32 46 0x81768674716486938493619391838491987197609460916098baa8b9a9b871a491839083a76297819871a960a86098baa8b971a4a67486939163a762a73297819871a8216190a960976098baa8b971a4a6749163a25397627042a7329871a0514031a821a3216190a96097609260916061409210a6749163a753a2536372437261726072a76297627642a342a1426142a04270424031a3214321a240 box21891_7_gram27_run0_eq (run_from_eq row21891Orientation.signs 32 14 0x81768674716486938493619391838491987197609460916098baa8b9a9b871a491839083a76297819871a960a86098baa8b971a4a67486939163a762a73297819871a8216190a960976098baa8b971a4a6749163a25397627042a732 box21891_7_gram27_run32_eq (box21891_7_gram27_run64_eq))

def box21891_7_gram27 : Tree 12 := .close 78 0x81768674716486938493619391838491987197609460916098baa8b9a9b871a491839083a76297819871a960a86098baa8b971a4a67486939163a762a73297819871a8216190a960976098baa8b971a4a6749163a25397627042a7329871a0514031a821a3216190a96097609260916061409210a6749163a753a2536372437261726072a76297627642a342a1426142a04270424031a3214321a240
private theorem box21891_7_gram27_checked : box21891_7_gram27.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box21891_7_gram27_run (by decide +kernel)

private def box21891_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram26_right.bind (run row21891Orientation.signs 15 0xb6a9a940a96094606172607297627642a3427142a0427042543240314321))).map Grid.toRows)
private def box21891_7_gram28_run0 : Option (Grid 12) := box21891_7_gram28_run0Rows.map Grid.ofRows
private theorem box21891_7_gram28_run0_eq : (box21891_7_gram26_right.bind (run row21891Orientation.signs 15 0xb6a9a940a96094606172607297627642a3427142a0427042543240314321)) = box21891_7_gram28_run0 := by decide +kernel

private theorem box21891_7_gram28_run : box21891_7_gram26_right.bind (run row21891Orientation.signs 15 0xb6a9a940a96094606172607297627642a3427142a0427042543240314321) = box21891_7_gram28_run0 :=
  box21891_7_gram28_run0_eq

private def box21891_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram28_run0 0 0 1 2 (92165845478062) false).map Grid.toRows)
private def box21891_7_gram28_left : Option (Grid 12) := box21891_7_gram28_leftRows.map Grid.ofRows
private theorem box21891_7_gram28_left_eq : splitChild? row21891Orientation.signs box21891_7_gram28_run0 0 0 1 2 (92165845478062) false = box21891_7_gram28_left := by decide +kernel

private def box21891_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram28_run0 0 0 1 2 (92165845478062) true).map Grid.toRows)
private def box21891_7_gram28_right : Option (Grid 12) := box21891_7_gram28_rightRows.map Grid.ofRows
private theorem box21891_7_gram28_right_eq : splitChild? row21891Orientation.signs box21891_7_gram28_run0 0 0 1 2 (92165845478062) true = box21891_7_gram28_right := by decide +kernel

private def box21891_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram28_left.bind (run row21891Orientation.signs 32 0x986098ba86ba90baa8b9a0b9b6a9a9b8b0a6b086a6748693987186719761a821b690a94098baa8b9b0658693b583b083a2539143b3a265729762a732853281328032987182719761a051a8219460a9409240b5a6b2a6b296a6747164a754a354a154a0549163a753a253924363726542a34273426142a73275328132a34182314031542173215321432150213210))).map Grid.toRows)
private def box21891_7_gram29_run0 : Option (Grid 12) := box21891_7_gram29_run0Rows.map Grid.ofRows
private theorem box21891_7_gram29_run0_eq : (box21891_7_gram28_left.bind (run row21891Orientation.signs 32 0x986098ba86ba90baa8b9a0b9b6a9a9b8b0a6b086a6748693987186719761a821b690a94098baa8b9b0658693b583b083a2539143b3a265729762a732853281328032987182719761a051a8219460a9409240b5a6b2a6b296a6747164a754a354a154a0549163a753a253924363726542a34273426142a73275328132a34182314031542173215321432150213210)) = box21891_7_gram29_run0 := by decide +kernel

private def box21891_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram29_run0.bind (run row21891Orientation.signs 32 0x986098ba86ba90baa8b9a0b9b6a9a9b8b0a6b086a6748693987186719761a821b690a94098baa8b9b0658693b583b083a2539143b3a265729762a732853281328032987182719761a051a8219460))).map Grid.toRows)
private def box21891_7_gram29_run32 : Option (Grid 12) := box21891_7_gram29_run32Rows.map Grid.ofRows
private theorem box21891_7_gram29_run32_eq : (box21891_7_gram29_run0.bind (run row21891Orientation.signs 32 0x986098ba86ba90baa8b9a0b9b6a9a9b8b0a6b086a6748693987186719761a821b690a94098baa8b9b0658693b583b083a2539143b3a265729762a732853281328032987182719761a051a8219460)) = box21891_7_gram29_run32 := by decide +kernel

private def box21891_7_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram29_run32.bind (run row21891Orientation.signs 7 0x986098ba86ba90baa8b9a0b9b6a9))).map Grid.toRows)
private def box21891_7_gram29_run64 : Option (Grid 12) := box21891_7_gram29_run64Rows.map Grid.ofRows
private theorem box21891_7_gram29_run64_eq : (box21891_7_gram29_run32.bind (run row21891Orientation.signs 7 0x986098ba86ba90baa8b9a0b9b6a9)) = box21891_7_gram29_run64 := by decide +kernel

private theorem box21891_7_gram29_run : box21891_7_gram28_left.bind (run row21891Orientation.signs 71 0x986098ba86ba90baa8b9a0b9b6a9a9b8b0a6b086a6748693987186719761a821b690a94098baa8b9b0658693b583b083a2539143b3a265729762a732853281328032987182719761a051a8219460a9409240b5a6b2a6b296a6747164a754a354a154a0549163a753a253924363726542a34273426142a73275328132a34182314031542173215321432150213210) = box21891_7_gram29_run64 :=
  run_from_eq row21891Orientation.signs 32 39 0x986098ba86ba90baa8b9a0b9b6a9a9b8b0a6b086a6748693987186719761a821b690a94098baa8b9b0658693b583b083a2539143b3a265729762a732853281328032987182719761a051a8219460a9409240b5a6b2a6b296a6747164a754a354a154a0549163a753a253924363726542a34273426142a73275328132a34182314031542173215321432150213210 box21891_7_gram29_run0_eq (run_from_eq row21891Orientation.signs 32 7 0x986098ba86ba90baa8b9a0b9b6a9a9b8b0a6b086a6748693987186719761a821b690a94098baa8b9b0658693b583b083a2539143b3a265729762a732853281328032987182719761a051a8219460 box21891_7_gram29_run32_eq (box21891_7_gram29_run64_eq))

def box21891_7_gram29 : Tree 12 := .close 71 0x986098ba86ba90baa8b9a0b9b6a9a9b8b0a6b086a6748693987186719761a821b690a94098baa8b9b0658693b583b083a2539143b3a265729762a732853281328032987182719761a051a8219460a9409240b5a6b2a6b296a6747164a754a354a154a0549163a753a253924363726542a34273426142a73275328132a34182314031542173215321432150213210
private theorem box21891_7_gram29_checked : box21891_7_gram29.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box21891_7_gram29_run (by decide +kernel)

private def box21891_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram28_right.bind (run row21891Orientation.signs 32 0x6193918398baa8b9a9b898719761a821a960a6749163a753a25363726172a342a14271426142a73275328132a251a051a3418231732153214321502121303210))).map Grid.toRows)
private def box21891_7_gram30_run0 : Option (Grid 12) := box21891_7_gram30_run0Rows.map Grid.ofRows
private theorem box21891_7_gram30_run0_eq : (box21891_7_gram28_right.bind (run row21891Orientation.signs 32 0x6193918398baa8b9a9b898719761a821a960a6749163a753a25363726172a342a14271426142a73275328132a251a051a3418231732153214321502121303210)) = box21891_7_gram30_run0 := by decide +kernel

private theorem box21891_7_gram30_run : box21891_7_gram28_right.bind (run row21891Orientation.signs 32 0x6193918398baa8b9a9b898719761a821a960a6749163a753a25363726172a342a14271426142a73275328132a251a051a3418231732153214321502121303210) = box21891_7_gram30_run0 :=
  box21891_7_gram30_run0_eq

def box21891_7_gram30 : Tree 12 := .close 32 0x6193918398baa8b9a9b898719761a821a960a6749163a753a25363726172a342a14271426142a73275328132a251a051a3418231732153214321502121303210
private theorem box21891_7_gram30_checked : box21891_7_gram30.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box21891_7_gram30_run (by decide +kernel)

def box21891_7_gram28 : Tree 12 := .split 15 0xb6a9a940a96094606172607297627642a3427142a0427042543240314321 1 2 (92165845478062) box21891_7_gram29 box21891_7_gram30
private theorem box21891_7_gram28_checked : box21891_7_gram28.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram26_right = true :=
  Tree.checkToFrom_split_eq box21891_7_gram28_run box21891_7_gram28_left_eq box21891_7_gram28_right_eq box21891_7_gram29_checked box21891_7_gram30_checked

def box21891_7_gram26 : Tree 12 := .split 12 0xa05140319260921091636372437260727642a14261424321 2 4 (-95741436519038) box21891_7_gram27 box21891_7_gram28
private theorem box21891_7_gram26_checked : box21891_7_gram26.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram25_left = true :=
  Tree.checkToFrom_split_eq box21891_7_gram26_run box21891_7_gram26_left_eq box21891_7_gram26_right_eq box21891_7_gram27_checked box21891_7_gram28_checked

private def box21891_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram25_right.bind (run row21891Orientation.signs 2 0x54314321))).map Grid.toRows)
private def box21891_7_gram31_run0 : Option (Grid 12) := box21891_7_gram31_run0Rows.map Grid.ofRows
private theorem box21891_7_gram31_run0_eq : (box21891_7_gram25_right.bind (run row21891Orientation.signs 2 0x54314321)) = box21891_7_gram31_run0 := by decide +kernel

private theorem box21891_7_gram31_run : box21891_7_gram25_right.bind (run row21891Orientation.signs 2 0x54314321) = box21891_7_gram31_run0 :=
  box21891_7_gram31_run0_eq

private def box21891_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram31_run0 0 0 2 4 (-74428626505822) false).map Grid.toRows)
private def box21891_7_gram31_left : Option (Grid 12) := box21891_7_gram31_leftRows.map Grid.ofRows
private theorem box21891_7_gram31_left_eq : splitChild? row21891Orientation.signs box21891_7_gram31_run0 0 0 2 4 (-74428626505822) false = box21891_7_gram31_left := by decide +kernel

private def box21891_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram31_run0 0 0 2 4 (-74428626505822) true).map Grid.toRows)
private def box21891_7_gram31_right : Option (Grid 12) := box21891_7_gram31_rightRows.map Grid.ofRows
private theorem box21891_7_gram31_right_eq : splitChild? row21891Orientation.signs box21891_7_gram31_run0 0 0 2 4 (-74428626505822) true = box21891_7_gram31_right := by decide +kernel

private def box21891_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram31_left.bind (run row21891Orientation.signs 13 0xb6a9a940a051946060727642a342a142a0427042405154214321))).map Grid.toRows)
private def box21891_7_gram32_run0 : Option (Grid 12) := box21891_7_gram32_run0Rows.map Grid.ofRows
private theorem box21891_7_gram32_run0_eq : (box21891_7_gram31_left.bind (run row21891Orientation.signs 13 0xb6a9a940a051946060727642a342a142a0427042405154214321)) = box21891_7_gram32_run0 := by decide +kernel

private theorem box21891_7_gram32_run : box21891_7_gram31_left.bind (run row21891Orientation.signs 13 0xb6a9a940a051946060727642a342a142a0427042405154214321) = box21891_7_gram32_run0 :=
  box21891_7_gram32_run0_eq

private def box21891_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram32_run0 0 0 1 2 (92165845478062) false).map Grid.toRows)
private def box21891_7_gram32_left : Option (Grid 12) := box21891_7_gram32_leftRows.map Grid.ofRows
private theorem box21891_7_gram32_left_eq : splitChild? row21891Orientation.signs box21891_7_gram32_run0 0 0 1 2 (92165845478062) false = box21891_7_gram32_left := by decide +kernel

private def box21891_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram32_run0 0 0 1 2 (92165845478062) true).map Grid.toRows)
private def box21891_7_gram32_right : Option (Grid 12) := box21891_7_gram32_rightRows.map Grid.ofRows
private theorem box21891_7_gram32_right_eq : splitChild? row21891Orientation.signs box21891_7_gram32_run0 0 0 1 2 (92165845478062) true = box21891_7_gram32_right := by decide +kernel

private def box21891_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram32_left.bind (run row21891Orientation.signs 32 0x918771966193918397629781928198baa8b9a9b8813298718271a821a940924098baa25391439043976281328271a051a8219460a9409240a354a154a054a253924390436072a34263427142614270424051a341823154215321432150213210))).map Grid.toRows)
private def box21891_7_gram33_run0 : Option (Grid 12) := box21891_7_gram33_run0Rows.map Grid.ofRows
private theorem box21891_7_gram33_run0_eq : (box21891_7_gram32_left.bind (run row21891Orientation.signs 32 0x918771966193918397629781928198baa8b9a9b8813298718271a821a940924098baa25391439043976281328271a051a8219460a9409240a354a154a054a253924390436072a34263427142614270424051a341823154215321432150213210)) = box21891_7_gram33_run0 := by decide +kernel

private def box21891_7_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram33_run0.bind (run row21891Orientation.signs 16 0x918771966193918397629781928198baa8b9a9b8813298718271a821a9409240))).map Grid.toRows)
private def box21891_7_gram33_run32 : Option (Grid 12) := box21891_7_gram33_run32Rows.map Grid.ofRows
private theorem box21891_7_gram33_run32_eq : (box21891_7_gram33_run0.bind (run row21891Orientation.signs 16 0x918771966193918397629781928198baa8b9a9b8813298718271a821a9409240)) = box21891_7_gram33_run32 := by decide +kernel

private theorem box21891_7_gram33_run : box21891_7_gram32_left.bind (run row21891Orientation.signs 48 0x918771966193918397629781928198baa8b9a9b8813298718271a821a940924098baa25391439043976281328271a051a8219460a9409240a354a154a054a253924390436072a34263427142614270424051a341823154215321432150213210) = box21891_7_gram33_run32 :=
  run_from_eq row21891Orientation.signs 32 16 0x918771966193918397629781928198baa8b9a9b8813298718271a821a940924098baa25391439043976281328271a051a8219460a9409240a354a154a054a253924390436072a34263427142614270424051a341823154215321432150213210 box21891_7_gram33_run0_eq (box21891_7_gram33_run32_eq)

def box21891_7_gram33 : Tree 12 := .close 48 0x918771966193918397629781928198baa8b9a9b8813298718271a821a940924098baa25391439043976281328271a051a8219460a9409240a354a154a054a253924390436072a34263427142614270424051a341823154215321432150213210
private theorem box21891_7_gram33_checked : box21891_7_gram33.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box21891_7_gram33_run (by decide +kernel)

private def box21891_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram32_right.bind (run row21891Orientation.signs 32 0xb38585b4b5a4b584849384329871827182318521542153214321b4a0b49094602130321098bab4a5b065b583b0839143b3a26572607297626542a3428132703285718271a0514051a3418231a82154217321532143215021a940924021303210b2a6b296a674a754a154a054a2539243a342a14271427042a732753281328271a2514051a34182315421732153214321502121303210))).map Grid.toRows)
private def box21891_7_gram34_run0 : Option (Grid 12) := box21891_7_gram34_run0Rows.map Grid.ofRows
private theorem box21891_7_gram34_run0_eq : (box21891_7_gram32_right.bind (run row21891Orientation.signs 32 0xb38585b4b5a4b584849384329871827182318521542153214321b4a0b49094602130321098bab4a5b065b583b0839143b3a26572607297626542a3428132703285718271a0514051a3418231a82154217321532143215021a940924021303210b2a6b296a674a754a154a054a2539243a342a14271427042a732753281328271a2514051a34182315421732153214321502121303210)) = box21891_7_gram34_run0 := by decide +kernel

private def box21891_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram34_run0.bind (run row21891Orientation.signs 32 0xb38585b4b5a4b584849384329871827182318521542153214321b4a0b49094602130321098bab4a5b065b583b0839143b3a26572607297626542a3428132703285718271a0514051a3418231a8215421732153214321))).map Grid.toRows)
private def box21891_7_gram34_run32 : Option (Grid 12) := box21891_7_gram34_run32Rows.map Grid.ofRows
private theorem box21891_7_gram34_run32_eq : (box21891_7_gram34_run0.bind (run row21891Orientation.signs 32 0xb38585b4b5a4b584849384329871827182318521542153214321b4a0b49094602130321098bab4a5b065b583b0839143b3a26572607297626542a3428132703285718271a0514051a3418231a8215421732153214321)) = box21891_7_gram34_run32 := by decide +kernel

private def box21891_7_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram34_run32.bind (run row21891Orientation.signs 11 0xb38585b4b5a4b5848493843298718271823185215421))).map Grid.toRows)
private def box21891_7_gram34_run64 : Option (Grid 12) := box21891_7_gram34_run64Rows.map Grid.ofRows
private theorem box21891_7_gram34_run64_eq : (box21891_7_gram34_run32.bind (run row21891Orientation.signs 11 0xb38585b4b5a4b5848493843298718271823185215421)) = box21891_7_gram34_run64 := by decide +kernel

private theorem box21891_7_gram34_run : box21891_7_gram32_right.bind (run row21891Orientation.signs 75 0xb38585b4b5a4b584849384329871827182318521542153214321b4a0b49094602130321098bab4a5b065b583b0839143b3a26572607297626542a3428132703285718271a0514051a3418231a82154217321532143215021a940924021303210b2a6b296a674a754a154a054a2539243a342a14271427042a732753281328271a2514051a34182315421732153214321502121303210) = box21891_7_gram34_run64 :=
  run_from_eq row21891Orientation.signs 32 43 0xb38585b4b5a4b584849384329871827182318521542153214321b4a0b49094602130321098bab4a5b065b583b0839143b3a26572607297626542a3428132703285718271a0514051a3418231a82154217321532143215021a940924021303210b2a6b296a674a754a154a054a2539243a342a14271427042a732753281328271a2514051a34182315421732153214321502121303210 box21891_7_gram34_run0_eq (run_from_eq row21891Orientation.signs 32 11 0xb38585b4b5a4b584849384329871827182318521542153214321b4a0b49094602130321098bab4a5b065b583b0839143b3a26572607297626542a3428132703285718271a0514051a3418231a8215421732153214321 box21891_7_gram34_run32_eq (box21891_7_gram34_run64_eq))

def box21891_7_gram34 : Tree 12 := .close 75 0xb38585b4b5a4b584849384329871827182318521542153214321b4a0b49094602130321098bab4a5b065b583b0839143b3a26572607297626542a3428132703285718271a0514051a3418231a82154217321532143215021a940924021303210b2a6b296a674a754a154a054a2539243a342a14271427042a732753281328271a2514051a34182315421732153214321502121303210
private theorem box21891_7_gram34_checked : box21891_7_gram34.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box21891_7_gram34_run (by decide +kernel)

def box21891_7_gram32 : Tree 12 := .split 13 0xb6a9a940a051946060727642a342a142a0427042405154214321 1 2 (92165845478062) box21891_7_gram33 box21891_7_gram34
private theorem box21891_7_gram32_checked : box21891_7_gram32.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram31_left = true :=
  Tree.checkToFrom_split_eq box21891_7_gram32_run box21891_7_gram32_left_eq box21891_7_gram32_right_eq box21891_7_gram33_checked box21891_7_gram34_checked

private def box21891_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram31_right.bind (run row21891Orientation.signs 9 0x9460b6a9617260727642a042704240515421))).map Grid.toRows)
private def box21891_7_gram35_run0 : Option (Grid 12) := box21891_7_gram35_run0Rows.map Grid.ofRows
private theorem box21891_7_gram35_run0_eq : (box21891_7_gram31_right.bind (run row21891Orientation.signs 9 0x9460b6a9617260727642a042704240515421)) = box21891_7_gram35_run0 := by decide +kernel

private theorem box21891_7_gram35_run : box21891_7_gram31_right.bind (run row21891Orientation.signs 9 0x9460b6a9617260727642a042704240515421) = box21891_7_gram35_run0 :=
  box21891_7_gram35_run0_eq

private def box21891_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram35_run0 0 0 1 2 (92165845478062) false).map Grid.toRows)
private def box21891_7_gram35_left : Option (Grid 12) := box21891_7_gram35_leftRows.map Grid.ofRows
private theorem box21891_7_gram35_left_eq : splitChild? row21891Orientation.signs box21891_7_gram35_run0 0 0 1 2 (92165845478062) false = box21891_7_gram35_left := by decide +kernel

private def box21891_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_7_gram35_run0 0 0 1 2 (92165845478062) true).map Grid.toRows)
private def box21891_7_gram35_right : Option (Grid 12) := box21891_7_gram35_rightRows.map Grid.ofRows
private theorem box21891_7_gram35_right_eq : splitChild? row21891Orientation.signs box21891_7_gram35_run0 0 0 1 2 (92165845478062) true = box21891_7_gram35_right := by decide +kernel

private def box21891_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram35_left.bind (run row21891Orientation.signs 31 0x98baa8b9a9b89871a821a94098ba9143976281328271a821a9609460a940a640a24092407164a154a054924390436142a051405182315421432150213210))).map Grid.toRows)
private def box21891_7_gram36_run0 : Option (Grid 12) := box21891_7_gram36_run0Rows.map Grid.ofRows
private theorem box21891_7_gram36_run0_eq : (box21891_7_gram35_left.bind (run row21891Orientation.signs 31 0x98baa8b9a9b89871a821a94098ba9143976281328271a821a9609460a940a640a24092407164a154a054924390436142a051405182315421432150213210)) = box21891_7_gram36_run0 := by decide +kernel

private theorem box21891_7_gram36_run : box21891_7_gram35_left.bind (run row21891Orientation.signs 31 0x98baa8b9a9b89871a821a94098ba9143976281328271a821a9609460a940a640a24092407164a154a054924390436142a051405182315421432150213210) = box21891_7_gram36_run0 :=
  box21891_7_gram36_run0_eq

def box21891_7_gram36 : Tree 12 := .close 31 0x98baa8b9a9b89871a821a94098ba9143976281328271a821a9609460a940a640a24092407164a154a054924390436142a051405182315421432150213210
private theorem box21891_7_gram36_checked : box21891_7_gram36.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box21891_7_gram36_run (by decide +kernel)

private def box21891_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram35_right.bind (run row21891Orientation.signs 32 0xba74b764a7547532b781a75154217321b4a0b690b490946021303210b1a5b065a154a054b583b0839043b3a2657260726542a3428532753270328571827140515421a3217321532143219460a24021303210b296a154a054b28392436072a14271427042753281328271a0514051542173215321502121303210))).map Grid.toRows)
private def box21891_7_gram37_run0 : Option (Grid 12) := box21891_7_gram37_run0Rows.map Grid.ofRows
private theorem box21891_7_gram37_run0_eq : (box21891_7_gram35_right.bind (run row21891Orientation.signs 32 0xba74b764a7547532b781a75154217321b4a0b690b490946021303210b1a5b065a154a054b583b0839043b3a2657260726542a3428532753270328571827140515421a3217321532143219460a24021303210b296a154a054b28392436072a14271427042753281328271a0514051542173215321502121303210)) = box21891_7_gram37_run0 := by decide +kernel

private def box21891_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_7_gram37_run0.bind (run row21891Orientation.signs 29 0xba74b764a7547532b781a75154217321b4a0b690b490946021303210b1a5b065a154a054b583b0839043b3a2657260726542a342853275327032))).map Grid.toRows)
private def box21891_7_gram37_run32 : Option (Grid 12) := box21891_7_gram37_run32Rows.map Grid.ofRows
private theorem box21891_7_gram37_run32_eq : (box21891_7_gram37_run0.bind (run row21891Orientation.signs 29 0xba74b764a7547532b781a75154217321b4a0b690b490946021303210b1a5b065a154a054b583b0839043b3a2657260726542a342853275327032)) = box21891_7_gram37_run32 := by decide +kernel

private theorem box21891_7_gram37_run : box21891_7_gram35_right.bind (run row21891Orientation.signs 61 0xba74b764a7547532b781a75154217321b4a0b690b490946021303210b1a5b065a154a054b583b0839043b3a2657260726542a3428532753270328571827140515421a3217321532143219460a24021303210b296a154a054b28392436072a14271427042753281328271a0514051542173215321502121303210) = box21891_7_gram37_run32 :=
  run_from_eq row21891Orientation.signs 32 29 0xba74b764a7547532b781a75154217321b4a0b690b490946021303210b1a5b065a154a054b583b0839043b3a2657260726542a3428532753270328571827140515421a3217321532143219460a24021303210b296a154a054b28392436072a14271427042753281328271a0514051542173215321502121303210 box21891_7_gram37_run0_eq (box21891_7_gram37_run32_eq)

def box21891_7_gram37 : Tree 12 := .close 61 0xba74b764a7547532b781a75154217321b4a0b690b490946021303210b1a5b065a154a054b583b0839043b3a2657260726542a3428532753270328571827140515421a3217321532143219460a24021303210b296a154a054b28392436072a14271427042753281328271a0514051542173215321502121303210
private theorem box21891_7_gram37_checked : box21891_7_gram37.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box21891_7_gram37_run (by decide +kernel)

def box21891_7_gram35 : Tree 12 := .split 9 0x9460b6a9617260727642a042704240515421 1 2 (92165845478062) box21891_7_gram36 box21891_7_gram37
private theorem box21891_7_gram35_checked : box21891_7_gram35.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box21891_7_gram35_run box21891_7_gram35_left_eq box21891_7_gram35_right_eq box21891_7_gram36_checked box21891_7_gram37_checked

def box21891_7_gram31 : Tree 12 := .split 2 0x54314321 2 4 (-74428626505822) box21891_7_gram32 box21891_7_gram35
private theorem box21891_7_gram31_checked : box21891_7_gram31.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box21891_7_gram31_run box21891_7_gram31_left_eq box21891_7_gram31_right_eq box21891_7_gram32_checked box21891_7_gram35_checked

def box21891_7_gram25 : Tree 12 := .split 25 0x753281327132803270328271823173215321502121303210813282712130321021303210a341823121303210a14221303210 2 4 (-85085031512430) box21891_7_gram26 box21891_7_gram31
theorem box21891_7_gram25_checked : box21891_7_gram25.checkToFrom row21891Orientation.signs (fun _ => false) box21891_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box21891_7_gram25_run box21891_7_gram25_left_eq box21891_7_gram25_right_eq box21891_7_gram26_checked box21891_7_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

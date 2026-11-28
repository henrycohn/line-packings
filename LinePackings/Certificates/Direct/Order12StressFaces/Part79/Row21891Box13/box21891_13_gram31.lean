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
private def box21891_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram9_right.bind (run row21891Orientation.signs 26 0x8132827181328271813270328271823173212130321081328271a051823150212130321021303210437221303210a14221303210))).map Grid.toRows)
private def box21891_13_gram31_run0 : Option (Grid 12) := box21891_13_gram31_run0Rows.map Grid.ofRows
private theorem box21891_13_gram31_run0_eq : (box21891_13_gram9_right.bind (run row21891Orientation.signs 26 0x8132827181328271813270328271823173212130321081328271a051823150212130321021303210437221303210a14221303210)) = box21891_13_gram31_run0 := by decide +kernel

private theorem box21891_13_gram31_run : box21891_13_gram9_right.bind (run row21891Orientation.signs 26 0x8132827181328271813270328271823173212130321081328271a051823150212130321021303210437221303210a14221303210) = box21891_13_gram31_run0 :=
  box21891_13_gram31_run0_eq

private def box21891_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram31_run0 0 0 2 4 (-86676697768829) false).map Grid.toRows)
private def box21891_13_gram31_left : Option (Grid 12) := box21891_13_gram31_leftRows.map Grid.ofRows
private theorem box21891_13_gram31_left_eq : splitChild? row21891Orientation.signs box21891_13_gram31_run0 0 0 2 4 (-86676697768829) false = box21891_13_gram31_left := by decide +kernel

private def box21891_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram31_run0 0 0 2 4 (-86676697768829) true).map Grid.toRows)
private def box21891_13_gram31_right : Option (Grid 12) := box21891_13_gram31_rightRows.map Grid.ofRows
private theorem box21891_13_gram31_right_eq : splitChild? row21891Orientation.signs box21891_13_gram31_run0 0 0 2 4 (-86676697768829) true = box21891_13_gram31_right := by decide +kernel

private def box21891_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram31_left.bind (run row21891Orientation.signs 21 0xb6a9a94094608271a0514031a321a960a253437260727642a342a142a0427042813280328271a3414321))).map Grid.toRows)
private def box21891_13_gram32_run0 : Option (Grid 12) := box21891_13_gram32_run0Rows.map Grid.ofRows
private theorem box21891_13_gram32_run0_eq : (box21891_13_gram31_left.bind (run row21891Orientation.signs 21 0xb6a9a94094608271a0514031a321a960a253437260727642a342a142a0427042813280328271a3414321)) = box21891_13_gram32_run0 := by decide +kernel

private theorem box21891_13_gram32_run : box21891_13_gram31_left.bind (run row21891Orientation.signs 21 0xb6a9a94094608271a0514031a321a960a253437260727642a342a142a0427042813280328271a3414321) = box21891_13_gram32_run0 :=
  box21891_13_gram32_run0_eq

private def box21891_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram32_run0 0 0 2 4 (-96509098713246) false).map Grid.toRows)
private def box21891_13_gram32_left : Option (Grid 12) := box21891_13_gram32_leftRows.map Grid.ofRows
private theorem box21891_13_gram32_left_eq : splitChild? row21891Orientation.signs box21891_13_gram32_run0 0 0 2 4 (-96509098713246) false = box21891_13_gram32_left := by decide +kernel

private def box21891_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram32_run0 0 0 2 4 (-96509098713246) true).map Grid.toRows)
private def box21891_13_gram32_right : Option (Grid 12) := box21891_13_gram32_rightRows.map Grid.ofRows
private theorem box21891_13_gram32_right_eq : splitChild? row21891Orientation.signs box21891_13_gram32_run0 0 0 2 4 (-96509098713246) true = box21891_13_gram32_right := by decide +kernel

private def box21891_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram32_left.bind (run row21891Orientation.signs 32 0xb0a8a8b6a0b680b6b0a6b086b690a86086bab0a6b086a674a732a821b690b0a6a674b083a253b3a2a7325371b6a9b2a671a4a674a25360727042a732a051a3414031a960a674a2538672437260727642a342a142a0427042a732a34140314321a240))).map Grid.toRows)
private def box21891_13_gram33_run0 : Option (Grid 12) := box21891_13_gram33_run0Rows.map Grid.ofRows
private theorem box21891_13_gram33_run0_eq : (box21891_13_gram32_left.bind (run row21891Orientation.signs 32 0xb0a8a8b6a0b680b6b0a6b086b690a86086bab0a6b086a674a732a821b690b0a6a674b083a253b3a2a7325371b6a9b2a671a4a674a25360727042a732a051a3414031a960a674a2538672437260727642a342a142a0427042a732a34140314321a240)) = box21891_13_gram33_run0 := by decide +kernel

private def box21891_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram33_run0.bind (run row21891Orientation.signs 17 0xb0a8a8b6a0b680b6b0a6b086b690a86086bab0a6b086a674a732a821b690b0a6a674))).map Grid.toRows)
private def box21891_13_gram33_run32 : Option (Grid 12) := box21891_13_gram33_run32Rows.map Grid.ofRows
private theorem box21891_13_gram33_run32_eq : (box21891_13_gram33_run0.bind (run row21891Orientation.signs 17 0xb0a8a8b6a0b680b6b0a6b086b690a86086bab0a6b086a674a732a821b690b0a6a674)) = box21891_13_gram33_run32 := by decide +kernel

private theorem box21891_13_gram33_run : box21891_13_gram32_left.bind (run row21891Orientation.signs 49 0xb0a8a8b6a0b680b6b0a6b086b690a86086bab0a6b086a674a732a821b690b0a6a674b083a253b3a2a7325371b6a9b2a671a4a674a25360727042a732a051a3414031a960a674a2538672437260727642a342a142a0427042a732a34140314321a240) = box21891_13_gram33_run32 :=
  run_from_eq row21891Orientation.signs 32 17 0xb0a8a8b6a0b680b6b0a6b086b690a86086bab0a6b086a674a732a821b690b0a6a674b083a253b3a2a7325371b6a9b2a671a4a674a25360727042a732a051a3414031a960a674a2538672437260727642a342a142a0427042a732a34140314321a240 box21891_13_gram33_run0_eq (box21891_13_gram33_run32_eq)

def box21891_13_gram33 : Tree 12 := .close 49 0xb0a8a8b6a0b680b6b0a6b086b690a86086bab0a6b086a674a732a821b690b0a6a674b083a253b3a2a7325371b6a9b2a671a4a674a25360727042a732a051a3414031a960a674a2538672437260727642a342a142a0427042a732a34140314321a240
private theorem box21891_13_gram33_checked : box21891_13_gram33.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box21891_13_gram33_run (by decide +kernel)

private def box21891_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram32_right.bind (run row21891Orientation.signs 6 0xb283b3a2b2a6b28343727642))).map Grid.toRows)
private def box21891_13_gram34_run0 : Option (Grid 12) := box21891_13_gram34_run0Rows.map Grid.ofRows
private theorem box21891_13_gram34_run0_eq : (box21891_13_gram32_right.bind (run row21891Orientation.signs 6 0xb283b3a2b2a6b28343727642)) = box21891_13_gram34_run0 := by decide +kernel

private theorem box21891_13_gram34_run : box21891_13_gram32_right.bind (run row21891Orientation.signs 6 0xb283b3a2b2a6b28343727642) = box21891_13_gram34_run0 :=
  box21891_13_gram34_run0_eq

private def box21891_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram34_run0 0 0 1 2 (96742472096119) false).map Grid.toRows)
private def box21891_13_gram34_left : Option (Grid 12) := box21891_13_gram34_leftRows.map Grid.ofRows
private theorem box21891_13_gram34_left_eq : splitChild? row21891Orientation.signs box21891_13_gram34_run0 0 0 1 2 (96742472096119) false = box21891_13_gram34_left := by decide +kernel

private def box21891_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram34_run0 0 0 1 2 (96742472096119) true).map Grid.toRows)
private def box21891_13_gram34_right : Option (Grid 12) := box21891_13_gram34_rightRows.map Grid.ofRows
private theorem box21891_13_gram34_right_eq : splitChild? row21891Orientation.signs box21891_13_gram34_run0 0 0 1 2 (96742472096119) true = box21891_13_gram34_right := by decide +kernel

private def box21891_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram34_left.bind (run row21891Orientation.signs 32 0xb0a8a8b6a0b6b0a680a6b086a674a753a3828672a732b690a860a34086baa8b6a0b6b0a6b086b690b0a6b0868271a821b690b0a6b083b3a2867281328032b6a9b283b3a28271a940a674b283a732813282719460a253b3a26072a342704275328132a05182314031a32173215321432150213210))).map Grid.toRows)
private def box21891_13_gram35_run0 : Option (Grid 12) := box21891_13_gram35_run0Rows.map Grid.ofRows
private theorem box21891_13_gram35_run0_eq : (box21891_13_gram34_left.bind (run row21891Orientation.signs 32 0xb0a8a8b6a0b6b0a680a6b086a674a753a3828672a732b690a860a34086baa8b6a0b6b0a6b086b690b0a6b0868271a821b690b0a6b083b3a2867281328032b6a9b283b3a28271a940a674b283a732813282719460a253b3a26072a342704275328132a05182314031a32173215321432150213210)) = box21891_13_gram35_run0 := by decide +kernel

private def box21891_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram35_run0.bind (run row21891Orientation.signs 26 0xb0a8a8b6a0b6b0a680a6b086a674a753a3828672a732b690a860a34086baa8b6a0b6b0a6b086b690b0a6b0868271a821b690b0a6))).map Grid.toRows)
private def box21891_13_gram35_run32 : Option (Grid 12) := box21891_13_gram35_run32Rows.map Grid.ofRows
private theorem box21891_13_gram35_run32_eq : (box21891_13_gram35_run0.bind (run row21891Orientation.signs 26 0xb0a8a8b6a0b6b0a680a6b086a674a753a3828672a732b690a860a34086baa8b6a0b6b0a6b086b690b0a6b0868271a821b690b0a6)) = box21891_13_gram35_run32 := by decide +kernel

private theorem box21891_13_gram35_run : box21891_13_gram34_left.bind (run row21891Orientation.signs 58 0xb0a8a8b6a0b6b0a680a6b086a674a753a3828672a732b690a860a34086baa8b6a0b6b0a6b086b690b0a6b0868271a821b690b0a6b083b3a2867281328032b6a9b283b3a28271a940a674b283a732813282719460a253b3a26072a342704275328132a05182314031a32173215321432150213210) = box21891_13_gram35_run32 :=
  run_from_eq row21891Orientation.signs 32 26 0xb0a8a8b6a0b6b0a680a6b086a674a753a3828672a732b690a860a34086baa8b6a0b6b0a6b086b690b0a6b0868271a821b690b0a6b083b3a2867281328032b6a9b283b3a28271a940a674b283a732813282719460a253b3a26072a342704275328132a05182314031a32173215321432150213210 box21891_13_gram35_run0_eq (box21891_13_gram35_run32_eq)

def box21891_13_gram35 : Tree 12 := .close 58 0xb0a8a8b6a0b6b0a680a6b086a674a753a3828672a732b690a860a34086baa8b6a0b6b0a6b086b690b0a6b0868271a821b690b0a6b083b3a2867281328032b6a9b283b3a28271a940a674b283a732813282719460a253b3a26072a342704275328132a05182314031a32173215321432150213210
private theorem box21891_13_gram35_checked : box21891_13_gram35.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box21891_13_gram35_run (by decide +kernel)

private def box21891_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram34_right.bind (run row21891Orientation.signs 32 0xb4a0b490946090baa0b9a9b8a8b6b0a6b086a67486726072a832a732703282719861a05182314031a8215021b690a96021303210b0a6b086a674b08380739163a753a253b3a286726372437261726072a342a14261427042a73275328132713270328271a251a051a34182314031732153214321502121303210))).map Grid.toRows)
private def box21891_13_gram36_run0 : Option (Grid 12) := box21891_13_gram36_run0Rows.map Grid.ofRows
private theorem box21891_13_gram36_run0_eq : (box21891_13_gram34_right.bind (run row21891Orientation.signs 32 0xb4a0b490946090baa0b9a9b8a8b6b0a6b086a67486726072a832a732703282719861a05182314031a8215021b690a96021303210b0a6b086a674b08380739163a753a253b3a286726372437261726072a342a14261427042a73275328132713270328271a251a051a34182314031732153214321502121303210)) = box21891_13_gram36_run0 := by decide +kernel

private def box21891_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram36_run0.bind (run row21891Orientation.signs 29 0xb4a0b490946090baa0b9a9b8a8b6b0a6b086a67486726072a832a732703282719861a05182314031a8215021b690a96021303210b0a6b086a674))).map Grid.toRows)
private def box21891_13_gram36_run32 : Option (Grid 12) := box21891_13_gram36_run32Rows.map Grid.ofRows
private theorem box21891_13_gram36_run32_eq : (box21891_13_gram36_run0.bind (run row21891Orientation.signs 29 0xb4a0b490946090baa0b9a9b8a8b6b0a6b086a67486726072a832a732703282719861a05182314031a8215021b690a96021303210b0a6b086a674)) = box21891_13_gram36_run32 := by decide +kernel

private theorem box21891_13_gram36_run : box21891_13_gram34_right.bind (run row21891Orientation.signs 61 0xb4a0b490946090baa0b9a9b8a8b6b0a6b086a67486726072a832a732703282719861a05182314031a8215021b690a96021303210b0a6b086a674b08380739163a753a253b3a286726372437261726072a342a14261427042a73275328132713270328271a251a051a34182314031732153214321502121303210) = box21891_13_gram36_run32 :=
  run_from_eq row21891Orientation.signs 32 29 0xb4a0b490946090baa0b9a9b8a8b6b0a6b086a67486726072a832a732703282719861a05182314031a8215021b690a96021303210b0a6b086a674b08380739163a753a253b3a286726372437261726072a342a14261427042a73275328132713270328271a251a051a34182314031732153214321502121303210 box21891_13_gram36_run0_eq (box21891_13_gram36_run32_eq)

def box21891_13_gram36 : Tree 12 := .close 61 0xb4a0b490946090baa0b9a9b8a8b6b0a6b086a67486726072a832a732703282719861a05182314031a8215021b690a96021303210b0a6b086a674b08380739163a753a253b3a286726372437261726072a342a14261427042a73275328132713270328271a251a051a34182314031732153214321502121303210
private theorem box21891_13_gram36_checked : box21891_13_gram36.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box21891_13_gram36_run (by decide +kernel)

def box21891_13_gram34 : Tree 12 := .split 6 0xb283b3a2b2a6b28343727642 1 2 (96742472096119) box21891_13_gram35 box21891_13_gram36
private theorem box21891_13_gram34_checked : box21891_13_gram34.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box21891_13_gram34_run box21891_13_gram34_left_eq box21891_13_gram34_right_eq box21891_13_gram35_checked box21891_13_gram36_checked

def box21891_13_gram32 : Tree 12 := .split 21 0xb6a9a94094608271a0514031a321a960a253437260727642a342a142a0427042813280328271a3414321 2 4 (-96509098713246) box21891_13_gram33 box21891_13_gram34
private theorem box21891_13_gram32_checked : box21891_13_gram32.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box21891_13_gram32_run box21891_13_gram32_left_eq box21891_13_gram32_right_eq box21891_13_gram33_checked box21891_13_gram34_checked

private def box21891_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram31_right.bind (run row21891Orientation.signs 5 0x82715432813282714321))).map Grid.toRows)
private def box21891_13_gram37_run0 : Option (Grid 12) := box21891_13_gram37_run0Rows.map Grid.ofRows
private theorem box21891_13_gram37_run0_eq : (box21891_13_gram31_right.bind (run row21891Orientation.signs 5 0x82715432813282714321)) = box21891_13_gram37_run0 := by decide +kernel

private theorem box21891_13_gram37_run : box21891_13_gram31_right.bind (run row21891Orientation.signs 5 0x82715432813282714321) = box21891_13_gram37_run0 :=
  box21891_13_gram37_run0_eq

private def box21891_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram37_run0 0 0 2 4 (-76844296824412) false).map Grid.toRows)
private def box21891_13_gram37_left : Option (Grid 12) := box21891_13_gram37_leftRows.map Grid.ofRows
private theorem box21891_13_gram37_left_eq : splitChild? row21891Orientation.signs box21891_13_gram37_run0 0 0 2 4 (-76844296824412) false = box21891_13_gram37_left := by decide +kernel

private def box21891_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram37_run0 0 0 2 4 (-76844296824412) true).map Grid.toRows)
private def box21891_13_gram37_right : Option (Grid 12) := box21891_13_gram37_rightRows.map Grid.ofRows
private theorem box21891_13_gram37_right_eq : splitChild? row21891Orientation.signs box21891_13_gram37_run0 0 0 2 4 (-76844296824412) true = box21891_13_gram37_right := by decide +kernel

private def box21891_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram37_left.bind (run row21891Orientation.signs 11 0xb6a9a940a051a960946060727642a142a04270424021))).map Grid.toRows)
private def box21891_13_gram38_run0 : Option (Grid 12) := box21891_13_gram38_run0Rows.map Grid.ofRows
private theorem box21891_13_gram38_run0_eq : (box21891_13_gram37_left.bind (run row21891Orientation.signs 11 0xb6a9a940a051a960946060727642a142a04270424021)) = box21891_13_gram38_run0 := by decide +kernel

private theorem box21891_13_gram38_run : box21891_13_gram37_left.bind (run row21891Orientation.signs 11 0xb6a9a940a051a960946060727642a142a04270424021) = box21891_13_gram38_run0 :=
  box21891_13_gram38_run0_eq

private def box21891_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram38_run0 0 0 1 2 (96742472096119) false).map Grid.toRows)
private def box21891_13_gram38_left : Option (Grid 12) := box21891_13_gram38_leftRows.map Grid.ofRows
private theorem box21891_13_gram38_left_eq : splitChild? row21891Orientation.signs box21891_13_gram38_run0 0 0 1 2 (96742472096119) false = box21891_13_gram38_left := by decide +kernel

private def box21891_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram38_run0 0 0 1 2 (96742472096119) true).map Grid.toRows)
private def box21891_13_gram38_right : Option (Grid 12) := box21891_13_gram38_rightRows.map Grid.ofRows
private theorem box21891_13_gram38_right_eq : splitChild? row21891Orientation.signs box21891_13_gram38_run0 0 0 1 2 (96742472096119) true = box21891_13_gram38_right := by decide +kernel

private def box21891_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram38_left.bind (run row21891Orientation.signs 29 0xb283b3a281328271b283b3a2a73281328271b2a6b283a25381328271a354a1546172a342714275328132a3418231542173215321432150213210))).map Grid.toRows)
private def box21891_13_gram39_run0 : Option (Grid 12) := box21891_13_gram39_run0Rows.map Grid.ofRows
private theorem box21891_13_gram39_run0_eq : (box21891_13_gram38_left.bind (run row21891Orientation.signs 29 0xb283b3a281328271b283b3a2a73281328271b2a6b283a25381328271a354a1546172a342714275328132a3418231542173215321432150213210)) = box21891_13_gram39_run0 := by decide +kernel

private theorem box21891_13_gram39_run : box21891_13_gram38_left.bind (run row21891Orientation.signs 29 0xb283b3a281328271b283b3a2a73281328271b2a6b283a25381328271a354a1546172a342714275328132a3418231542173215321432150213210) = box21891_13_gram39_run0 :=
  box21891_13_gram39_run0_eq

private def box21891_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram39_run0 0 0 2 4 (-81760497296621) false).map Grid.toRows)
private def box21891_13_gram39_left : Option (Grid 12) := box21891_13_gram39_leftRows.map Grid.ofRows
private theorem box21891_13_gram39_left_eq : splitChild? row21891Orientation.signs box21891_13_gram39_run0 0 0 2 4 (-81760497296621) false = box21891_13_gram39_left := by decide +kernel

private def box21891_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram39_run0 0 0 2 4 (-81760497296621) true).map Grid.toRows)
private def box21891_13_gram39_right : Option (Grid 12) := box21891_13_gram39_rightRows.map Grid.ofRows
private theorem box21891_13_gram39_right_eq : splitChild? row21891Orientation.signs box21891_13_gram39_run0 0 0 2 4 (-81760497296621) true = box21891_13_gram39_right := by decide +kernel

private def box21891_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram39_left.bind (run row21891Orientation.signs 32 0xb764b781b4a0b690b490946090baa0b9a9b6b1a6b0a6b186b086b1a4b690b490a940b0a6b086a6749043a7328671a051b6909460a754a154b083a2539043b3a2867260727642a342a14271426142a042704280328271a341403154214321))).map Grid.toRows)
private def box21891_13_gram40_run0 : Option (Grid 12) := box21891_13_gram40_run0Rows.map Grid.ofRows
private theorem box21891_13_gram40_run0_eq : (box21891_13_gram39_left.bind (run row21891Orientation.signs 32 0xb764b781b4a0b690b490946090baa0b9a9b6b1a6b0a6b186b086b1a4b690b490a940b0a6b086a6749043a7328671a051b6909460a754a154b083a2539043b3a2867260727642a342a14271426142a042704280328271a341403154214321)) = box21891_13_gram40_run0 := by decide +kernel

private def box21891_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram40_run0.bind (run row21891Orientation.signs 15 0xb764b781b4a0b690b490946090baa0b9a9b6b1a6b0a6b186b086b1a4b690))).map Grid.toRows)
private def box21891_13_gram40_run32 : Option (Grid 12) := box21891_13_gram40_run32Rows.map Grid.ofRows
private theorem box21891_13_gram40_run32_eq : (box21891_13_gram40_run0.bind (run row21891Orientation.signs 15 0xb764b781b4a0b690b490946090baa0b9a9b6b1a6b0a6b186b086b1a4b690)) = box21891_13_gram40_run32 := by decide +kernel

private theorem box21891_13_gram40_run : box21891_13_gram39_left.bind (run row21891Orientation.signs 47 0xb764b781b4a0b690b490946090baa0b9a9b6b1a6b0a6b186b086b1a4b690b490a940b0a6b086a6749043a7328671a051b6909460a754a154b083a2539043b3a2867260727642a342a14271426142a042704280328271a341403154214321) = box21891_13_gram40_run32 :=
  run_from_eq row21891Orientation.signs 32 15 0xb764b781b4a0b690b490946090baa0b9a9b6b1a6b0a6b186b086b1a4b690b490a940b0a6b086a6749043a7328671a051b6909460a754a154b083a2539043b3a2867260727642a342a14271426142a042704280328271a341403154214321 box21891_13_gram40_run0_eq (box21891_13_gram40_run32_eq)

def box21891_13_gram40 : Tree 12 := .close 47 0xb764b781b4a0b690b490946090baa0b9a9b6b1a6b0a6b186b086b1a4b690b490a940b0a6b086a6749043a7328671a051b6909460a754a154b083a2539043b3a2867260727642a342a14271426142a042704280328271a341403154214321
private theorem box21891_13_gram40_checked : box21891_13_gram40.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box21891_13_gram40_run (by decide +kernel)

private def box21891_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram39_right.bind (run row21891Orientation.signs 32 0xb4a0b490946090baa0b9b0a6b086b690a940b0a6b0839043b3a28671a051a341b6909460a640a154a054b0839043b3a28672607276427142614270428032542143214021))).map Grid.toRows)
private def box21891_13_gram41_run0 : Option (Grid 12) := box21891_13_gram41_run0Rows.map Grid.ofRows
private theorem box21891_13_gram41_run0_eq : (box21891_13_gram39_right.bind (run row21891Orientation.signs 32 0xb4a0b490946090baa0b9b0a6b086b690a940b0a6b0839043b3a28671a051a341b6909460a640a154a054b0839043b3a28672607276427142614270428032542143214021)) = box21891_13_gram41_run0 := by decide +kernel

private def box21891_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram41_run0.bind (run row21891Orientation.signs 2 0xb4a0b490))).map Grid.toRows)
private def box21891_13_gram41_run32 : Option (Grid 12) := box21891_13_gram41_run32Rows.map Grid.ofRows
private theorem box21891_13_gram41_run32_eq : (box21891_13_gram41_run0.bind (run row21891Orientation.signs 2 0xb4a0b490)) = box21891_13_gram41_run32 := by decide +kernel

private theorem box21891_13_gram41_run : box21891_13_gram39_right.bind (run row21891Orientation.signs 34 0xb4a0b490946090baa0b9b0a6b086b690a940b0a6b0839043b3a28671a051a341b6909460a640a154a054b0839043b3a28672607276427142614270428032542143214021) = box21891_13_gram41_run32 :=
  run_from_eq row21891Orientation.signs 32 2 0xb4a0b490946090baa0b9b0a6b086b690a940b0a6b0839043b3a28671a051a341b6909460a640a154a054b0839043b3a28672607276427142614270428032542143214021 box21891_13_gram41_run0_eq (box21891_13_gram41_run32_eq)

def box21891_13_gram41 : Tree 12 := .close 34 0xb4a0b490946090baa0b9b0a6b086b690a940b0a6b0839043b3a28671a051a341b6909460a640a154a054b0839043b3a28672607276427142614270428032542143214021
private theorem box21891_13_gram41_checked : box21891_13_gram41.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box21891_13_gram41_run (by decide +kernel)

def box21891_13_gram39 : Tree 12 := .split 29 0xb283b3a281328271b283b3a2a73281328271b2a6b283a25381328271a354a1546172a342714275328132a3418231542173215321432150213210 2 4 (-81760497296621) box21891_13_gram40 box21891_13_gram41
private theorem box21891_13_gram39_checked : box21891_13_gram39.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box21891_13_gram39_run box21891_13_gram39_left_eq box21891_13_gram39_right_eq box21891_13_gram40_checked box21891_13_gram41_checked

private def box21891_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram38_right.bind (run row21891Orientation.signs 32 0xb096b685b5a4b0a4b584b4a2867285718271a051403185215421b490946021303210b2a6b0a6b086b284a674a154a253b4a2867265728472437260726542a342a7327532843281327132703253718271a051a3418231403154217321532143215021b69021303210b086b4a57385a154b583b283b083a253b3a2867243726072a342704285327532813271327032537182718231403185215421732153214321802121303210b2a67385b2838273a253a342a1427532813271328271a3418531823173215321432121303210))).map Grid.toRows)
private def box21891_13_gram42_run0 : Option (Grid 12) := box21891_13_gram42_run0Rows.map Grid.ofRows
private theorem box21891_13_gram42_run0_eq : (box21891_13_gram38_right.bind (run row21891Orientation.signs 32 0xb096b685b5a4b0a4b584b4a2867285718271a051403185215421b490946021303210b2a6b0a6b086b284a674a154a253b4a2867265728472437260726542a342a7327532843281327132703253718271a051a3418231403154217321532143215021b69021303210b086b4a57385a154b583b283b083a253b3a2867243726072a342704285327532813271327032537182718231403185215421732153214321802121303210b2a67385b2838273a253a342a1427532813271328271a3418531823173215321432121303210)) = box21891_13_gram42_run0 := by decide +kernel

private def box21891_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram42_run0.bind (run row21891Orientation.signs 32 0xb096b685b5a4b0a4b584b4a2867285718271a051403185215421b490946021303210b2a6b0a6b086b284a674a154a253b4a2867265728472437260726542a342a7327532843281327132703253718271a051a3418231403154217321532143215021b69021303210b086b4a57385a154b583b283b083a253b3a2867243726072a34270428532753281327132))).map Grid.toRows)
private def box21891_13_gram42_run32 : Option (Grid 12) := box21891_13_gram42_run32Rows.map Grid.ofRows
private theorem box21891_13_gram42_run32_eq : (box21891_13_gram42_run0.bind (run row21891Orientation.signs 32 0xb096b685b5a4b0a4b584b4a2867285718271a051403185215421b490946021303210b2a6b0a6b086b284a674a154a253b4a2867265728472437260726542a342a7327532843281327132703253718271a051a3418231403154217321532143215021b69021303210b086b4a57385a154b583b283b083a253b3a2867243726072a34270428532753281327132)) = box21891_13_gram42_run32 := by decide +kernel

private def box21891_13_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram42_run32.bind (run row21891Orientation.signs 32 0xb096b685b5a4b0a4b584b4a2867285718271a051403185215421b490946021303210b2a6b0a6b086b284a674a154a253b4a2867265728472437260726542a342a73275328432813271327032))).map Grid.toRows)
private def box21891_13_gram42_run64 : Option (Grid 12) := box21891_13_gram42_run64Rows.map Grid.ofRows
private theorem box21891_13_gram42_run64_eq : (box21891_13_gram42_run32.bind (run row21891Orientation.signs 32 0xb096b685b5a4b0a4b584b4a2867285718271a051403185215421b490946021303210b2a6b0a6b086b284a674a154a253b4a2867265728472437260726542a342a73275328432813271327032)) = box21891_13_gram42_run64 := by decide +kernel

private def box21891_13_gram42_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram42_run64.bind (run row21891Orientation.signs 6 0xb096b685b5a4b0a4b584b4a2))).map Grid.toRows)
private def box21891_13_gram42_run96 : Option (Grid 12) := box21891_13_gram42_run96Rows.map Grid.ofRows
private theorem box21891_13_gram42_run96_eq : (box21891_13_gram42_run64.bind (run row21891Orientation.signs 6 0xb096b685b5a4b0a4b584b4a2)) = box21891_13_gram42_run96 := by decide +kernel

private theorem box21891_13_gram42_run : box21891_13_gram38_right.bind (run row21891Orientation.signs 102 0xb096b685b5a4b0a4b584b4a2867285718271a051403185215421b490946021303210b2a6b0a6b086b284a674a154a253b4a2867265728472437260726542a342a7327532843281327132703253718271a051a3418231403154217321532143215021b69021303210b086b4a57385a154b583b283b083a253b3a2867243726072a342704285327532813271327032537182718231403185215421732153214321802121303210b2a67385b2838273a253a342a1427532813271328271a3418531823173215321432121303210) = box21891_13_gram42_run96 :=
  run_from_eq row21891Orientation.signs 32 70 0xb096b685b5a4b0a4b584b4a2867285718271a051403185215421b490946021303210b2a6b0a6b086b284a674a154a253b4a2867265728472437260726542a342a7327532843281327132703253718271a051a3418231403154217321532143215021b69021303210b086b4a57385a154b583b283b083a253b3a2867243726072a342704285327532813271327032537182718231403185215421732153214321802121303210b2a67385b2838273a253a342a1427532813271328271a3418531823173215321432121303210 box21891_13_gram42_run0_eq (run_from_eq row21891Orientation.signs 32 38 0xb096b685b5a4b0a4b584b4a2867285718271a051403185215421b490946021303210b2a6b0a6b086b284a674a154a253b4a2867265728472437260726542a342a7327532843281327132703253718271a051a3418231403154217321532143215021b69021303210b086b4a57385a154b583b283b083a253b3a2867243726072a34270428532753281327132 box21891_13_gram42_run32_eq (run_from_eq row21891Orientation.signs 32 6 0xb096b685b5a4b0a4b584b4a2867285718271a051403185215421b490946021303210b2a6b0a6b086b284a674a154a253b4a2867265728472437260726542a342a73275328432813271327032 box21891_13_gram42_run64_eq (box21891_13_gram42_run96_eq)))

def box21891_13_gram42 : Tree 12 := .close 102 0xb096b685b5a4b0a4b584b4a2867285718271a051403185215421b490946021303210b2a6b0a6b086b284a674a154a253b4a2867265728472437260726542a342a7327532843281327132703253718271a051a3418231403154217321532143215021b69021303210b086b4a57385a154b583b283b083a253b3a2867243726072a342704285327532813271327032537182718231403185215421732153214321802121303210b2a67385b2838273a253a342a1427532813271328271a3418531823173215321432121303210
private theorem box21891_13_gram42_checked : box21891_13_gram42.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box21891_13_gram42_run (by decide +kernel)

def box21891_13_gram38 : Tree 12 := .split 11 0xb6a9a940a051a960946060727642a142a04270424021 1 2 (96742472096119) box21891_13_gram39 box21891_13_gram42
private theorem box21891_13_gram38_checked : box21891_13_gram38.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box21891_13_gram38_run box21891_13_gram38_left_eq box21891_13_gram38_right_eq box21891_13_gram39_checked box21891_13_gram42_checked

private def box21891_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram37_right.bind (run row21891Orientation.signs 14 0xb386b6a9a9409460867263726172607276427142a042704240515421))).map Grid.toRows)
private def box21891_13_gram43_run0 : Option (Grid 12) := box21891_13_gram43_run0Rows.map Grid.ofRows
private theorem box21891_13_gram43_run0_eq : (box21891_13_gram37_right.bind (run row21891Orientation.signs 14 0xb386b6a9a9409460867263726172607276427142a042704240515421)) = box21891_13_gram43_run0 := by decide +kernel

private theorem box21891_13_gram43_run : box21891_13_gram37_right.bind (run row21891Orientation.signs 14 0xb386b6a9a9409460867263726172607276427142a042704240515421) = box21891_13_gram43_run0 :=
  box21891_13_gram43_run0_eq

private def box21891_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram43_run0 0 0 1 2 (96742472096119) false).map Grid.toRows)
private def box21891_13_gram43_left : Option (Grid 12) := box21891_13_gram43_leftRows.map Grid.ofRows
private theorem box21891_13_gram43_left_eq : splitChild? row21891Orientation.signs box21891_13_gram43_run0 0 0 1 2 (96742472096119) false = box21891_13_gram43_left := by decide +kernel

private def box21891_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram43_run0 0 0 1 2 (96742472096119) true).map Grid.toRows)
private def box21891_13_gram43_right : Option (Grid 12) := box21891_13_gram43_rightRows.map Grid.ofRows
private theorem box21891_13_gram43_right_eq : splitChild? row21891Orientation.signs box21891_13_gram43_run0 0 0 1 2 (96742472096119) true = box21891_13_gram43_right := by decide +kernel

private def box21891_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram43_left.bind (run row21891Orientation.signs 32 0xb764b781b4a0b690b490946090baa0b9a9b6b1a6b0a6b186b086b690a940a640a0b9a9b6b0a6b0868671b690a940b086b1a58675b065b583b083b3a281328032867185718271b690a240b296b283b08392439043b3a2813280328271a251a0519460a640b296a354a154a054b28392439043657260726542a342714261427042753281324051a34185318231542173215321432150213210))).map Grid.toRows)
private def box21891_13_gram44_run0 : Option (Grid 12) := box21891_13_gram44_run0Rows.map Grid.ofRows
private theorem box21891_13_gram44_run0_eq : (box21891_13_gram43_left.bind (run row21891Orientation.signs 32 0xb764b781b4a0b690b490946090baa0b9a9b6b1a6b0a6b186b086b690a940a640a0b9a9b6b0a6b0868671b690a940b086b1a58675b065b583b083b3a281328032867185718271b690a240b296b283b08392439043b3a2813280328271a251a0519460a640b296a354a154a054b28392439043657260726542a342714261427042753281324051a34185318231542173215321432150213210)) = box21891_13_gram44_run0 := by decide +kernel

private def box21891_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram44_run0.bind (run row21891Orientation.signs 32 0xb764b781b4a0b690b490946090baa0b9a9b6b1a6b0a6b186b086b690a940a640a0b9a9b6b0a6b0868671b690a940b086b1a58675b065b583b083b3a281328032867185718271b690a240b296b283b08392439043b3a28132))).map Grid.toRows)
private def box21891_13_gram44_run32 : Option (Grid 12) := box21891_13_gram44_run32Rows.map Grid.ofRows
private theorem box21891_13_gram44_run32_eq : (box21891_13_gram44_run0.bind (run row21891Orientation.signs 32 0xb764b781b4a0b690b490946090baa0b9a9b6b1a6b0a6b186b086b690a940a640a0b9a9b6b0a6b0868671b690a940b086b1a58675b065b583b083b3a281328032867185718271b690a240b296b283b08392439043b3a28132)) = box21891_13_gram44_run32 := by decide +kernel

private def box21891_13_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram44_run32.bind (run row21891Orientation.signs 12 0xb764b781b4a0b690b490946090baa0b9a9b6b1a6b0a6b186))).map Grid.toRows)
private def box21891_13_gram44_run64 : Option (Grid 12) := box21891_13_gram44_run64Rows.map Grid.ofRows
private theorem box21891_13_gram44_run64_eq : (box21891_13_gram44_run32.bind (run row21891Orientation.signs 12 0xb764b781b4a0b690b490946090baa0b9a9b6b1a6b0a6b186)) = box21891_13_gram44_run64 := by decide +kernel

private theorem box21891_13_gram44_run : box21891_13_gram43_left.bind (run row21891Orientation.signs 76 0xb764b781b4a0b690b490946090baa0b9a9b6b1a6b0a6b186b086b690a940a640a0b9a9b6b0a6b0868671b690a940b086b1a58675b065b583b083b3a281328032867185718271b690a240b296b283b08392439043b3a2813280328271a251a0519460a640b296a354a154a054b28392439043657260726542a342714261427042753281324051a34185318231542173215321432150213210) = box21891_13_gram44_run64 :=
  run_from_eq row21891Orientation.signs 32 44 0xb764b781b4a0b690b490946090baa0b9a9b6b1a6b0a6b186b086b690a940a640a0b9a9b6b0a6b0868671b690a940b086b1a58675b065b583b083b3a281328032867185718271b690a240b296b283b08392439043b3a2813280328271a251a0519460a640b296a354a154a054b28392439043657260726542a342714261427042753281324051a34185318231542173215321432150213210 box21891_13_gram44_run0_eq (run_from_eq row21891Orientation.signs 32 12 0xb764b781b4a0b690b490946090baa0b9a9b6b1a6b0a6b186b086b690a940a640a0b9a9b6b0a6b0868671b690a940b086b1a58675b065b583b083b3a281328032867185718271b690a240b296b283b08392439043b3a28132 box21891_13_gram44_run32_eq (box21891_13_gram44_run64_eq))

def box21891_13_gram44 : Tree 12 := .close 76 0xb764b781b4a0b690b490946090baa0b9a9b6b1a6b0a6b186b086b690a940a640a0b9a9b6b0a6b0868671b690a940b086b1a58675b065b583b083b3a281328032867185718271b690a240b296b283b08392439043b3a2813280328271a251a0519460a640b296a354a154a054b28392439043657260726542a342714261427042753281324051a34185318231542173215321432150213210
private theorem box21891_13_gram44_checked : box21891_13_gram44.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram43_left = true :=
  Tree.checkToFrom_close_eq box21891_13_gram44_run (by decide +kernel)

private def box21891_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram43_right.bind (run row21891Orientation.signs 32 0xb396b685b385b375b5a4b583b4a2b78185715371b721852154215321b690b490946021303210b086b4a5b1a57385b693b583b283b0838073a2539043b3a286726572637260726542a342813271327032537182714051a3418231852154217321532143215021946021303210b2967385a154b2838273a25392436072a342a14270427532813282714051a341853182315421732153214321502121303210))).map Grid.toRows)
private def box21891_13_gram45_run0 : Option (Grid 12) := box21891_13_gram45_run0Rows.map Grid.ofRows
private theorem box21891_13_gram45_run0_eq : (box21891_13_gram43_right.bind (run row21891Orientation.signs 32 0xb396b685b385b375b5a4b583b4a2b78185715371b721852154215321b690b490946021303210b086b4a5b1a57385b693b583b283b0838073a2539043b3a286726572637260726542a342813271327032537182714051a3418231852154217321532143215021946021303210b2967385a154b2838273a25392436072a342a14270427532813282714051a341853182315421732153214321502121303210)) = box21891_13_gram45_run0 := by decide +kernel

private def box21891_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram45_run0.bind (run row21891Orientation.signs 32 0xb396b685b385b375b5a4b583b4a2b78185715371b721852154215321b690b490946021303210b086b4a5b1a57385b693b583b283b0838073a2539043b3a286726572637260726542a342813271327032537182714051a341823185215421))).map Grid.toRows)
private def box21891_13_gram45_run32 : Option (Grid 12) := box21891_13_gram45_run32Rows.map Grid.ofRows
private theorem box21891_13_gram45_run32_eq : (box21891_13_gram45_run0.bind (run row21891Orientation.signs 32 0xb396b685b385b375b5a4b583b4a2b78185715371b721852154215321b690b490946021303210b086b4a5b1a57385b693b583b283b0838073a2539043b3a286726572637260726542a342813271327032537182714051a341823185215421)) = box21891_13_gram45_run32 := by decide +kernel

private def box21891_13_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram45_run32.bind (run row21891Orientation.signs 15 0xb396b685b385b375b5a4b583b4a2b78185715371b721852154215321b690))).map Grid.toRows)
private def box21891_13_gram45_run64 : Option (Grid 12) := box21891_13_gram45_run64Rows.map Grid.ofRows
private theorem box21891_13_gram45_run64_eq : (box21891_13_gram45_run32.bind (run row21891Orientation.signs 15 0xb396b685b385b375b5a4b583b4a2b78185715371b721852154215321b690)) = box21891_13_gram45_run64 := by decide +kernel

private theorem box21891_13_gram45_run : box21891_13_gram43_right.bind (run row21891Orientation.signs 79 0xb396b685b385b375b5a4b583b4a2b78185715371b721852154215321b690b490946021303210b086b4a5b1a57385b693b583b283b0838073a2539043b3a286726572637260726542a342813271327032537182714051a3418231852154217321532143215021946021303210b2967385a154b2838273a25392436072a342a14270427532813282714051a341853182315421732153214321502121303210) = box21891_13_gram45_run64 :=
  run_from_eq row21891Orientation.signs 32 47 0xb396b685b385b375b5a4b583b4a2b78185715371b721852154215321b690b490946021303210b086b4a5b1a57385b693b583b283b0838073a2539043b3a286726572637260726542a342813271327032537182714051a3418231852154217321532143215021946021303210b2967385a154b2838273a25392436072a342a14270427532813282714051a341853182315421732153214321502121303210 box21891_13_gram45_run0_eq (run_from_eq row21891Orientation.signs 32 15 0xb396b685b385b375b5a4b583b4a2b78185715371b721852154215321b690b490946021303210b086b4a5b1a57385b693b583b283b0838073a2539043b3a286726572637260726542a342813271327032537182714051a341823185215421 box21891_13_gram45_run32_eq (box21891_13_gram45_run64_eq))

def box21891_13_gram45 : Tree 12 := .close 79 0xb396b685b385b375b5a4b583b4a2b78185715371b721852154215321b690b490946021303210b086b4a5b1a57385b693b583b283b0838073a2539043b3a286726572637260726542a342813271327032537182714051a3418231852154217321532143215021946021303210b2967385a154b2838273a25392436072a342a14270427532813282714051a341853182315421732153214321502121303210
private theorem box21891_13_gram45_checked : box21891_13_gram45.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box21891_13_gram45_run (by decide +kernel)

def box21891_13_gram43 : Tree 12 := .split 14 0xb386b6a9a9409460867263726172607276427142a042704240515421 1 2 (96742472096119) box21891_13_gram44 box21891_13_gram45
private theorem box21891_13_gram43_checked : box21891_13_gram43.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box21891_13_gram43_run box21891_13_gram43_left_eq box21891_13_gram43_right_eq box21891_13_gram44_checked box21891_13_gram45_checked

def box21891_13_gram37 : Tree 12 := .split 5 0x82715432813282714321 2 4 (-76844296824412) box21891_13_gram38 box21891_13_gram43
private theorem box21891_13_gram37_checked : box21891_13_gram37.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram31_right = true :=
  Tree.checkToFrom_split_eq box21891_13_gram37_run box21891_13_gram37_left_eq box21891_13_gram37_right_eq box21891_13_gram38_checked box21891_13_gram43_checked

def box21891_13_gram31 : Tree 12 := .split 26 0x8132827181328271813270328271823173212130321081328271a051823150212130321021303210437221303210a14221303210 2 4 (-86676697768829) box21891_13_gram32 box21891_13_gram37
theorem box21891_13_gram31_checked : box21891_13_gram31.checkToFrom row21891Orientation.signs (fun _ => false) box21891_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box21891_13_gram31_run box21891_13_gram31_left_eq box21891_13_gram31_right_eq box21891_13_gram32_checked box21891_13_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

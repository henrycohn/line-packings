module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box12.Bounds

/-! # Gram checks for row 21891 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram11_right.bind (run row21891Orientation.signs 16 0x7321502121303210813270328271823121303210213032104372a14221303210))).map Grid.toRows)
private def box21891_12_gram33_run0 : Option (Grid 12) := box21891_12_gram33_run0Rows.map Grid.ofRows
private theorem box21891_12_gram33_run0_eq : (box21891_12_gram11_right.bind (run row21891Orientation.signs 16 0x7321502121303210813270328271823121303210213032104372a14221303210)) = box21891_12_gram33_run0 := by decide +kernel

private theorem box21891_12_gram33_run : box21891_12_gram11_right.bind (run row21891Orientation.signs 16 0x7321502121303210813270328271823121303210213032104372a14221303210) = box21891_12_gram33_run0 :=
  box21891_12_gram33_run0_eq

private def box21891_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram33_run0 0 0 2 4 (-86522636882455) false).map Grid.toRows)
private def box21891_12_gram33_left : Option (Grid 12) := box21891_12_gram33_leftRows.map Grid.ofRows
private theorem box21891_12_gram33_left_eq : splitChild? row21891Orientation.signs box21891_12_gram33_run0 0 0 2 4 (-86522636882455) false = box21891_12_gram33_left := by decide +kernel

private def box21891_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram33_run0 0 0 2 4 (-86522636882455) true).map Grid.toRows)
private def box21891_12_gram33_right : Option (Grid 12) := box21891_12_gram33_rightRows.map Grid.ofRows
private theorem box21891_12_gram33_right_eq : splitChild? row21891Orientation.signs box21891_12_gram33_run0 0 0 2 4 (-86522636882455) true = box21891_12_gram33_right := by decide +kernel

private def box21891_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram33_left.bind (run row21891Orientation.signs 21 0xb6a9a94094608271a0514031a321a960a253437260727642a342a142a0427042813280328271a3414321))).map Grid.toRows)
private def box21891_12_gram34_run0 : Option (Grid 12) := box21891_12_gram34_run0Rows.map Grid.ofRows
private theorem box21891_12_gram34_run0_eq : (box21891_12_gram33_left.bind (run row21891Orientation.signs 21 0xb6a9a94094608271a0514031a321a960a253437260727642a342a142a0427042813280328271a3414321)) = box21891_12_gram34_run0 := by decide +kernel

private theorem box21891_12_gram34_run : box21891_12_gram33_left.bind (run row21891Orientation.signs 21 0xb6a9a94094608271a0514031a321a960a253437260727642a342a142a0427042813280328271a3414321) = box21891_12_gram34_run0 :=
  box21891_12_gram34_run0_eq

private def box21891_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram34_run0 0 0 2 4 (-96511716115454) false).map Grid.toRows)
private def box21891_12_gram34_left : Option (Grid 12) := box21891_12_gram34_leftRows.map Grid.ofRows
private theorem box21891_12_gram34_left_eq : splitChild? row21891Orientation.signs box21891_12_gram34_run0 0 0 2 4 (-96511716115454) false = box21891_12_gram34_left := by decide +kernel

private def box21891_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram34_run0 0 0 2 4 (-96511716115454) true).map Grid.toRows)
private def box21891_12_gram34_right : Option (Grid 12) := box21891_12_gram34_rightRows.map Grid.ofRows
private theorem box21891_12_gram34_right_eq : splitChild? row21891Orientation.signs box21891_12_gram34_run0 0 0 2 4 (-96511716115454) true = box21891_12_gram34_right := by decide +kernel

private def box21891_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram34_left.bind (run row21891Orientation.signs 32 0xb0a6b086b69086bab0a6b086a6748693a7329871a821b69098baa8b9b0a6a674b0839163a253b3a29762a73298715371a8216190a96092609210b6a9b2a671a4a6749163a253a732a051a341a9609760a6749764a2538672637260727642a342a1426142a0427042a732a34140314321a240))).map Grid.toRows)
private def box21891_12_gram35_run0 : Option (Grid 12) := box21891_12_gram35_run0Rows.map Grid.ofRows
private theorem box21891_12_gram35_run0_eq : (box21891_12_gram34_left.bind (run row21891Orientation.signs 32 0xb0a6b086b69086bab0a6b086a6748693a7329871a821b69098baa8b9b0a6a674b0839163a253b3a29762a73298715371a8216190a96092609210b6a9b2a671a4a6749163a253a732a051a341a9609760a6749764a2538672637260727642a342a1426142a0427042a732a34140314321a240)) = box21891_12_gram35_run0 := by decide +kernel

private def box21891_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram35_run0.bind (run row21891Orientation.signs 25 0xb0a6b086b69086bab0a6b086a6748693a7329871a821b69098baa8b9b0a6a674b0839163a253b3a29762a73298715371a821))).map Grid.toRows)
private def box21891_12_gram35_run32 : Option (Grid 12) := box21891_12_gram35_run32Rows.map Grid.ofRows
private theorem box21891_12_gram35_run32_eq : (box21891_12_gram35_run0.bind (run row21891Orientation.signs 25 0xb0a6b086b69086bab0a6b086a6748693a7329871a821b69098baa8b9b0a6a674b0839163a253b3a29762a73298715371a821)) = box21891_12_gram35_run32 := by decide +kernel

private theorem box21891_12_gram35_run : box21891_12_gram34_left.bind (run row21891Orientation.signs 57 0xb0a6b086b69086bab0a6b086a6748693a7329871a821b69098baa8b9b0a6a674b0839163a253b3a29762a73298715371a8216190a96092609210b6a9b2a671a4a6749163a253a732a051a341a9609760a6749764a2538672637260727642a342a1426142a0427042a732a34140314321a240) = box21891_12_gram35_run32 :=
  run_from_eq row21891Orientation.signs 32 25 0xb0a6b086b69086bab0a6b086a6748693a7329871a821b69098baa8b9b0a6a674b0839163a253b3a29762a73298715371a8216190a96092609210b6a9b2a671a4a6749163a253a732a051a341a9609760a6749764a2538672637260727642a342a1426142a0427042a732a34140314321a240 box21891_12_gram35_run0_eq (box21891_12_gram35_run32_eq)

def box21891_12_gram35 : Tree 12 := .close 57 0xb0a6b086b69086bab0a6b086a6748693a7329871a821b69098baa8b9b0a6a674b0839163a253b3a29762a73298715371a8216190a96092609210b6a9b2a671a4a6749163a253a732a051a341a9609760a6749764a2538672637260727642a342a1426142a0427042a732a34140314321a240
private theorem box21891_12_gram35_checked : box21891_12_gram35.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box21891_12_gram35_run (by decide +kernel)

private def box21891_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram34_right.bind (run row21891Orientation.signs 10 0xb283b3a2b6a9b283a940946060727642a0425432))).map Grid.toRows)
private def box21891_12_gram36_run0 : Option (Grid 12) := box21891_12_gram36_run0Rows.map Grid.ofRows
private theorem box21891_12_gram36_run0_eq : (box21891_12_gram34_right.bind (run row21891Orientation.signs 10 0xb283b3a2b6a9b283a940946060727642a0425432)) = box21891_12_gram36_run0 := by decide +kernel

private theorem box21891_12_gram36_run : box21891_12_gram34_right.bind (run row21891Orientation.signs 10 0xb283b3a2b6a9b283a940946060727642a0425432) = box21891_12_gram36_run0 :=
  box21891_12_gram36_run0_eq

private def box21891_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram36_run0 0 0 1 2 (95969622563708) false).map Grid.toRows)
private def box21891_12_gram36_left : Option (Grid 12) := box21891_12_gram36_leftRows.map Grid.ofRows
private theorem box21891_12_gram36_left_eq : splitChild? row21891Orientation.signs box21891_12_gram36_run0 0 0 1 2 (95969622563708) false = box21891_12_gram36_left := by decide +kernel

private def box21891_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram36_run0 0 0 1 2 (95969622563708) true).map Grid.toRows)
private def box21891_12_gram36_right : Option (Grid 12) := box21891_12_gram36_rightRows.map Grid.ofRows
private theorem box21891_12_gram36_right_eq : splitChild? row21891Orientation.signs box21891_12_gram36_run0 0 0 1 2 (95969622563708) true = box21891_12_gram36_right := by decide +kernel

private def box21891_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram36_left.bind (run row21891Orientation.signs 32 0x81328271b283b3a281328271b2a6b283b3a281328271b6a9b283b3a281328271a940a674b283a73281328271a9609460a25361726072a3427142704275328132a05182314031a32173215321432150213210))).map Grid.toRows)
private def box21891_12_gram37_run0 : Option (Grid 12) := box21891_12_gram37_run0Rows.map Grid.ofRows
private theorem box21891_12_gram37_run0_eq : (box21891_12_gram36_left.bind (run row21891Orientation.signs 32 0x81328271b283b3a281328271b2a6b283b3a281328271b6a9b283b3a281328271a940a674b283a73281328271a9609460a25361726072a3427142704275328132a05182314031a32173215321432150213210)) = box21891_12_gram37_run0 := by decide +kernel

private def box21891_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram37_run0.bind (run row21891Orientation.signs 9 0x81328271b283b3a281328271b2a6b283b3a2))).map Grid.toRows)
private def box21891_12_gram37_run32 : Option (Grid 12) := box21891_12_gram37_run32Rows.map Grid.ofRows
private theorem box21891_12_gram37_run32_eq : (box21891_12_gram37_run0.bind (run row21891Orientation.signs 9 0x81328271b283b3a281328271b2a6b283b3a2)) = box21891_12_gram37_run32 := by decide +kernel

private theorem box21891_12_gram37_run : box21891_12_gram36_left.bind (run row21891Orientation.signs 41 0x81328271b283b3a281328271b2a6b283b3a281328271b6a9b283b3a281328271a940a674b283a73281328271a9609460a25361726072a3427142704275328132a05182314031a32173215321432150213210) = box21891_12_gram37_run32 :=
  run_from_eq row21891Orientation.signs 32 9 0x81328271b283b3a281328271b2a6b283b3a281328271b6a9b283b3a281328271a940a674b283a73281328271a9609460a25361726072a3427142704275328132a05182314031a32173215321432150213210 box21891_12_gram37_run0_eq (box21891_12_gram37_run32_eq)

private def box21891_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram37_run32 0 0 2 4 (-91517176498955) false).map Grid.toRows)
private def box21891_12_gram37_left : Option (Grid 12) := box21891_12_gram37_leftRows.map Grid.ofRows
private theorem box21891_12_gram37_left_eq : splitChild? row21891Orientation.signs box21891_12_gram37_run32 0 0 2 4 (-91517176498955) false = box21891_12_gram37_left := by decide +kernel

private def box21891_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram37_run32 0 0 2 4 (-91517176498955) true).map Grid.toRows)
private def box21891_12_gram37_right : Option (Grid 12) := box21891_12_gram37_rightRows.map Grid.ofRows
private theorem box21891_12_gram37_right_eq : splitChild? row21891Orientation.signs box21891_12_gram37_run32 0 0 2 4 (-91517176498955) true = box21891_12_gram37_right := by decide +kernel

private def box21891_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram37_left.bind (run row21891Orientation.signs 28 0xb0a8a8b6a0b680b6b0a6b0868671a051a821b690b0a6b086a674a754b083a253b3a2867260727642a342a142714261427042803254214321))).map Grid.toRows)
private def box21891_12_gram38_run0 : Option (Grid 12) := box21891_12_gram38_run0Rows.map Grid.ofRows
private theorem box21891_12_gram38_run0_eq : (box21891_12_gram37_left.bind (run row21891Orientation.signs 28 0xb0a8a8b6a0b680b6b0a6b0868671a051a821b690b0a6b086a674a754b083a253b3a2867260727642a342a142714261427042803254214321)) = box21891_12_gram38_run0 := by decide +kernel

private theorem box21891_12_gram38_run : box21891_12_gram37_left.bind (run row21891Orientation.signs 28 0xb0a8a8b6a0b680b6b0a6b0868671a051a821b690b0a6b086a674a754b083a253b3a2867260727642a342a142714261427042803254214321) = box21891_12_gram38_run0 :=
  box21891_12_gram38_run0_eq

def box21891_12_gram38 : Tree 12 := .close 28 0xb0a8a8b6a0b680b6b0a6b0868671a051a821b690b0a6b086a674a754b083a253b3a2867260727642a342a142714261427042803254214321
private theorem box21891_12_gram38_checked : box21891_12_gram38.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box21891_12_gram38_run (by decide +kernel)

private def box21891_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram37_right.bind (run row21891Orientation.signs 32 0xb274b764b264b781b4a0b690b490946090baa0b6b1a6b0a6b186b086b1a5a674b583b3a2a73286718571a051a341b690a960b2a6b0a6a674a754a154a054b083b3a2867260727642a34273427142614270428032a341403154214321))).map Grid.toRows)
private def box21891_12_gram39_run0 : Option (Grid 12) := box21891_12_gram39_run0Rows.map Grid.ofRows
private theorem box21891_12_gram39_run0_eq : (box21891_12_gram37_right.bind (run row21891Orientation.signs 32 0xb274b764b264b781b4a0b690b490946090baa0b6b1a6b0a6b186b086b1a5a674b583b3a2a73286718571a051a341b690a960b2a6b0a6a674a754a154a054b083b3a2867260727642a34273427142614270428032a341403154214321)) = box21891_12_gram39_run0 := by decide +kernel

private def box21891_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram39_run0.bind (run row21891Orientation.signs 14 0xb274b764b264b781b4a0b690b490946090baa0b6b1a6b0a6b186b086))).map Grid.toRows)
private def box21891_12_gram39_run32 : Option (Grid 12) := box21891_12_gram39_run32Rows.map Grid.ofRows
private theorem box21891_12_gram39_run32_eq : (box21891_12_gram39_run0.bind (run row21891Orientation.signs 14 0xb274b764b264b781b4a0b690b490946090baa0b6b1a6b0a6b186b086)) = box21891_12_gram39_run32 := by decide +kernel

private theorem box21891_12_gram39_run : box21891_12_gram37_right.bind (run row21891Orientation.signs 46 0xb274b764b264b781b4a0b690b490946090baa0b6b1a6b0a6b186b086b1a5a674b583b3a2a73286718571a051a341b690a960b2a6b0a6a674a754a154a054b083b3a2867260727642a34273427142614270428032a341403154214321) = box21891_12_gram39_run32 :=
  run_from_eq row21891Orientation.signs 32 14 0xb274b764b264b781b4a0b690b490946090baa0b6b1a6b0a6b186b086b1a5a674b583b3a2a73286718571a051a341b690a960b2a6b0a6a674a754a154a054b083b3a2867260727642a34273427142614270428032a341403154214321 box21891_12_gram39_run0_eq (box21891_12_gram39_run32_eq)

def box21891_12_gram39 : Tree 12 := .close 46 0xb274b764b264b781b4a0b690b490946090baa0b6b1a6b0a6b186b086b1a5a674b583b3a2a73286718571a051a341b690a960b2a6b0a6a674a754a154a054b083b3a2867260727642a34273427142614270428032a341403154214321
private theorem box21891_12_gram39_checked : box21891_12_gram39.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box21891_12_gram39_run (by decide +kernel)

def box21891_12_gram37 : Tree 12 := .split 41 0x81328271b283b3a281328271b2a6b283b3a281328271b6a9b283b3a281328271a940a674b283a73281328271a9609460a25361726072a3427142704275328132a05182314031a32173215321432150213210 2 4 (-91517176498955) box21891_12_gram38 box21891_12_gram39
private theorem box21891_12_gram37_checked : box21891_12_gram37.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box21891_12_gram37_run box21891_12_gram37_left_eq box21891_12_gram37_right_eq box21891_12_gram38_checked box21891_12_gram39_checked

private def box21891_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram36_right.bind (run row21891Orientation.signs 32 0xb4a0b490946090baa0b9a9b6b0a6b086a67486726072a73270328271a051823140317321432180215021b690a96021303210b0a6b086a674b083a753a253b3a2867243726072a342a1427042a73275328132803270328271a251a051a34182314031a321732153214321502121303210))).map Grid.toRows)
private def box21891_12_gram40_run0 : Option (Grid 12) := box21891_12_gram40_run0Rows.map Grid.ofRows
private theorem box21891_12_gram40_run0_eq : (box21891_12_gram36_right.bind (run row21891Orientation.signs 32 0xb4a0b490946090baa0b9a9b6b0a6b086a67486726072a73270328271a051823140317321432180215021b690a96021303210b0a6b086a674b083a753a253b3a2867243726072a342a1427042a73275328132803270328271a251a051a34182314031a321732153214321502121303210)) = box21891_12_gram40_run0 := by decide +kernel

private def box21891_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram40_run0.bind (run row21891Orientation.signs 24 0xb4a0b490946090baa0b9a9b6b0a6b086a67486726072a73270328271a051823140317321432180215021b690a9602130))).map Grid.toRows)
private def box21891_12_gram40_run32 : Option (Grid 12) := box21891_12_gram40_run32Rows.map Grid.ofRows
private theorem box21891_12_gram40_run32_eq : (box21891_12_gram40_run0.bind (run row21891Orientation.signs 24 0xb4a0b490946090baa0b9a9b6b0a6b086a67486726072a73270328271a051823140317321432180215021b690a9602130)) = box21891_12_gram40_run32 := by decide +kernel

private theorem box21891_12_gram40_run : box21891_12_gram36_right.bind (run row21891Orientation.signs 56 0xb4a0b490946090baa0b9a9b6b0a6b086a67486726072a73270328271a051823140317321432180215021b690a96021303210b0a6b086a674b083a753a253b3a2867243726072a342a1427042a73275328132803270328271a251a051a34182314031a321732153214321502121303210) = box21891_12_gram40_run32 :=
  run_from_eq row21891Orientation.signs 32 24 0xb4a0b490946090baa0b9a9b6b0a6b086a67486726072a73270328271a051823140317321432180215021b690a96021303210b0a6b086a674b083a753a253b3a2867243726072a342a1427042a73275328132803270328271a251a051a34182314031a321732153214321502121303210 box21891_12_gram40_run0_eq (box21891_12_gram40_run32_eq)

def box21891_12_gram40 : Tree 12 := .close 56 0xb4a0b490946090baa0b9a9b6b0a6b086a67486726072a73270328271a051823140317321432180215021b690a96021303210b0a6b086a674b083a753a253b3a2867243726072a342a1427042a73275328132803270328271a251a051a34182314031a321732153214321502121303210
private theorem box21891_12_gram40_checked : box21891_12_gram40.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box21891_12_gram40_run (by decide +kernel)

def box21891_12_gram36 : Tree 12 := .split 10 0xb283b3a2b6a9b283a940946060727642a0425432 1 2 (95969622563708) box21891_12_gram37 box21891_12_gram40
private theorem box21891_12_gram36_checked : box21891_12_gram36.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box21891_12_gram36_run box21891_12_gram36_left_eq box21891_12_gram36_right_eq box21891_12_gram37_checked box21891_12_gram40_checked

def box21891_12_gram34 : Tree 12 := .split 21 0xb6a9a94094608271a0514031a321a960a253437260727642a342a142a0427042813280328271a3414321 2 4 (-96511716115454) box21891_12_gram35 box21891_12_gram36
private theorem box21891_12_gram34_checked : box21891_12_gram34.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box21891_12_gram34_run box21891_12_gram34_left_eq box21891_12_gram34_right_eq box21891_12_gram35_checked box21891_12_gram36_checked

private def box21891_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram33_right.bind (run row21891Orientation.signs 5 0xb2835432813282714321))).map Grid.toRows)
private def box21891_12_gram41_run0 : Option (Grid 12) := box21891_12_gram41_run0Rows.map Grid.ofRows
private theorem box21891_12_gram41_run0_eq : (box21891_12_gram33_right.bind (run row21891Orientation.signs 5 0xb2835432813282714321)) = box21891_12_gram41_run0 := by decide +kernel

private theorem box21891_12_gram41_run : box21891_12_gram33_right.bind (run row21891Orientation.signs 5 0xb2835432813282714321) = box21891_12_gram41_run0 :=
  box21891_12_gram41_run0_eq

private def box21891_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram41_run0 0 0 2 4 (-76533557649456) false).map Grid.toRows)
private def box21891_12_gram41_left : Option (Grid 12) := box21891_12_gram41_leftRows.map Grid.ofRows
private theorem box21891_12_gram41_left_eq : splitChild? row21891Orientation.signs box21891_12_gram41_run0 0 0 2 4 (-76533557649456) false = box21891_12_gram41_left := by decide +kernel

private def box21891_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram41_run0 0 0 2 4 (-76533557649456) true).map Grid.toRows)
private def box21891_12_gram41_right : Option (Grid 12) := box21891_12_gram41_rightRows.map Grid.ofRows
private theorem box21891_12_gram41_right_eq : splitChild? row21891Orientation.signs box21891_12_gram41_run0 0 0 2 4 (-76533557649456) true = box21891_12_gram41_right := by decide +kernel

private def box21891_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram41_left.bind (run row21891Orientation.signs 11 0xb6a9a940a051946060727642a142a042704240314321))).map Grid.toRows)
private def box21891_12_gram42_run0 : Option (Grid 12) := box21891_12_gram42_run0Rows.map Grid.ofRows
private theorem box21891_12_gram42_run0_eq : (box21891_12_gram41_left.bind (run row21891Orientation.signs 11 0xb6a9a940a051946060727642a142a042704240314321)) = box21891_12_gram42_run0 := by decide +kernel

private theorem box21891_12_gram42_run : box21891_12_gram41_left.bind (run row21891Orientation.signs 11 0xb6a9a940a051946060727642a142a042704240314321) = box21891_12_gram42_run0 :=
  box21891_12_gram42_run0_eq

private def box21891_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram42_run0 0 0 1 2 (95969622563708) false).map Grid.toRows)
private def box21891_12_gram42_left : Option (Grid 12) := box21891_12_gram42_leftRows.map Grid.ofRows
private theorem box21891_12_gram42_left_eq : splitChild? row21891Orientation.signs box21891_12_gram42_run0 0 0 1 2 (95969622563708) false = box21891_12_gram42_left := by decide +kernel

private def box21891_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram42_run0 0 0 1 2 (95969622563708) true).map Grid.toRows)
private def box21891_12_gram42_right : Option (Grid 12) := box21891_12_gram42_rightRows.map Grid.ofRows
private theorem box21891_12_gram42_right_eq : splitChild? row21891Orientation.signs box21891_12_gram42_run0 0 0 1 2 (95969622563708) true = box21891_12_gram42_right := by decide +kernel

private def box21891_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram42_left.bind (run row21891Orientation.signs 32 0xb283b3a281328271b6a9b283b3a281328271a940b283a253b3a2a0519460a354a154a25390436172a342714275328132a341853182314031542173215321432150213210))).map Grid.toRows)
private def box21891_12_gram43_run0 : Option (Grid 12) := box21891_12_gram43_run0Rows.map Grid.ofRows
private theorem box21891_12_gram43_run0_eq : (box21891_12_gram42_left.bind (run row21891Orientation.signs 32 0xb283b3a281328271b6a9b283b3a281328271a940b283a253b3a2a0519460a354a154a25390436172a342714275328132a341853182314031542173215321432150213210)) = box21891_12_gram43_run0 := by decide +kernel

private def box21891_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram43_run0.bind (run row21891Orientation.signs 2 0xb283b3a2))).map Grid.toRows)
private def box21891_12_gram43_run32 : Option (Grid 12) := box21891_12_gram43_run32Rows.map Grid.ofRows
private theorem box21891_12_gram43_run32_eq : (box21891_12_gram43_run0.bind (run row21891Orientation.signs 2 0xb283b3a2)) = box21891_12_gram43_run32 := by decide +kernel

private theorem box21891_12_gram43_run : box21891_12_gram42_left.bind (run row21891Orientation.signs 34 0xb283b3a281328271b6a9b283b3a281328271a940b283a253b3a2a0519460a354a154a25390436172a342714275328132a341853182314031542173215321432150213210) = box21891_12_gram43_run32 :=
  run_from_eq row21891Orientation.signs 32 2 0xb283b3a281328271b6a9b283b3a281328271a940b283a253b3a2a0519460a354a154a25390436172a342714275328132a341853182314031542173215321432150213210 box21891_12_gram43_run0_eq (box21891_12_gram43_run32_eq)

private def box21891_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram43_run32 0 0 2 4 (-81528097265956) false).map Grid.toRows)
private def box21891_12_gram43_left : Option (Grid 12) := box21891_12_gram43_leftRows.map Grid.ofRows
private theorem box21891_12_gram43_left_eq : splitChild? row21891Orientation.signs box21891_12_gram43_run32 0 0 2 4 (-81528097265956) false = box21891_12_gram43_left := by decide +kernel

private def box21891_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram43_run32 0 0 2 4 (-81528097265956) true).map Grid.toRows)
private def box21891_12_gram43_right : Option (Grid 12) := box21891_12_gram43_rightRows.map Grid.ofRows
private theorem box21891_12_gram43_right_eq : splitChild? row21891Orientation.signs box21891_12_gram43_run32 0 0 2 4 (-81528097265956) true = box21891_12_gram43_right := by decide +kernel

private def box21891_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram43_left.bind (run row21891Orientation.signs 32 0x847686b584b5b685b48585b4b5a4b584849385718421b4a0b690b490946098baa8b9b0a6b0869043987186719761a051a821b690a9609460a640b065a154a054b583b083a25391439043b3a286726572607276426542a342a14271426142a042704280328571403154214321))).map Grid.toRows)
private def box21891_12_gram44_run0 : Option (Grid 12) := box21891_12_gram44_run0Rows.map Grid.ofRows
private theorem box21891_12_gram44_run0_eq : (box21891_12_gram43_left.bind (run row21891Orientation.signs 32 0x847686b584b5b685b48585b4b5a4b584849385718421b4a0b690b490946098baa8b9b0a6b0869043987186719761a051a821b690a9609460a640b065a154a054b583b083a25391439043b3a286726572607276426542a342a14271426142a042704280328571403154214321)) = box21891_12_gram44_run0 := by decide +kernel

private def box21891_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram44_run0.bind (run row21891Orientation.signs 22 0x847686b584b5b685b48585b4b5a4b584849385718421b4a0b690b490946098baa8b9b0a6b086904398718671))).map Grid.toRows)
private def box21891_12_gram44_run32 : Option (Grid 12) := box21891_12_gram44_run32Rows.map Grid.ofRows
private theorem box21891_12_gram44_run32_eq : (box21891_12_gram44_run0.bind (run row21891Orientation.signs 22 0x847686b584b5b685b48585b4b5a4b584849385718421b4a0b690b490946098baa8b9b0a6b086904398718671)) = box21891_12_gram44_run32 := by decide +kernel

private theorem box21891_12_gram44_run : box21891_12_gram43_left.bind (run row21891Orientation.signs 54 0x847686b584b5b685b48585b4b5a4b584849385718421b4a0b690b490946098baa8b9b0a6b0869043987186719761a051a821b690a9609460a640b065a154a054b583b083a25391439043b3a286726572607276426542a342a14271426142a042704280328571403154214321) = box21891_12_gram44_run32 :=
  run_from_eq row21891Orientation.signs 32 22 0x847686b584b5b685b48585b4b5a4b584849385718421b4a0b690b490946098baa8b9b0a6b0869043987186719761a051a821b690a9609460a640b065a154a054b583b083a25391439043b3a286726572607276426542a342a14271426142a042704280328571403154214321 box21891_12_gram44_run0_eq (box21891_12_gram44_run32_eq)

def box21891_12_gram44 : Tree 12 := .close 54 0x847686b584b5b685b48585b4b5a4b584849385718421b4a0b690b490946098baa8b9b0a6b0869043987186719761a051a821b690a9609460a640b065a154a054b583b083a25391439043b3a286726572607276426542a342a14271426142a042704280328571403154214321
private theorem box21891_12_gram44_checked : box21891_12_gram44.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box21891_12_gram44_run (by decide +kernel)

private def box21891_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram43_right.bind (run row21891Orientation.signs 32 0x76b5b785b68585b4b7a4b5a48493b583b3a28432867185718271b4a0b690b49098609460b24098baa9b6b0a6b086b283a2539043b3a265727532813286718271a751a051a341a821b690b490a9609460a640b065a154a054b583b283b083a2539043b3a286726572607276426542a342734271426142a042704280328571a341403154214321))).map Grid.toRows)
private def box21891_12_gram45_run0 : Option (Grid 12) := box21891_12_gram45_run0Rows.map Grid.ofRows
private theorem box21891_12_gram45_run0_eq : (box21891_12_gram43_right.bind (run row21891Orientation.signs 32 0x76b5b785b68585b4b7a4b5a48493b583b3a28432867185718271b4a0b690b49098609460b24098baa9b6b0a6b086b283a2539043b3a265727532813286718271a751a051a341a821b690b490a9609460a640b065a154a054b583b283b083a2539043b3a286726572607276426542a342734271426142a042704280328571a341403154214321)) = box21891_12_gram45_run0 := by decide +kernel

private def box21891_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram45_run0.bind (run row21891Orientation.signs 32 0x76b5b785b68585b4b7a4b5a48493b583b3a28432867185718271b4a0b690b49098609460b24098baa9b6b0a6b086b283a2539043b3a265727532813286718271a751a051a341))).map Grid.toRows)
private def box21891_12_gram45_run32 : Option (Grid 12) := box21891_12_gram45_run32Rows.map Grid.ofRows
private theorem box21891_12_gram45_run32_eq : (box21891_12_gram45_run0.bind (run row21891Orientation.signs 32 0x76b5b785b68585b4b7a4b5a48493b583b3a28432867185718271b4a0b690b49098609460b24098baa9b6b0a6b086b283a2539043b3a265727532813286718271a751a051a341)) = box21891_12_gram45_run32 := by decide +kernel

private def box21891_12_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram45_run32.bind (run row21891Orientation.signs 3 0x76b5b785b685))).map Grid.toRows)
private def box21891_12_gram45_run64 : Option (Grid 12) := box21891_12_gram45_run64Rows.map Grid.ofRows
private theorem box21891_12_gram45_run64_eq : (box21891_12_gram45_run32.bind (run row21891Orientation.signs 3 0x76b5b785b685)) = box21891_12_gram45_run64 := by decide +kernel

private theorem box21891_12_gram45_run : box21891_12_gram43_right.bind (run row21891Orientation.signs 67 0x76b5b785b68585b4b7a4b5a48493b583b3a28432867185718271b4a0b690b49098609460b24098baa9b6b0a6b086b283a2539043b3a265727532813286718271a751a051a341a821b690b490a9609460a640b065a154a054b583b283b083a2539043b3a286726572607276426542a342734271426142a042704280328571a341403154214321) = box21891_12_gram45_run64 :=
  run_from_eq row21891Orientation.signs 32 35 0x76b5b785b68585b4b7a4b5a48493b583b3a28432867185718271b4a0b690b49098609460b24098baa9b6b0a6b086b283a2539043b3a265727532813286718271a751a051a341a821b690b490a9609460a640b065a154a054b583b283b083a2539043b3a286726572607276426542a342734271426142a042704280328571a341403154214321 box21891_12_gram45_run0_eq (run_from_eq row21891Orientation.signs 32 3 0x76b5b785b68585b4b7a4b5a48493b583b3a28432867185718271b4a0b690b49098609460b24098baa9b6b0a6b086b283a2539043b3a265727532813286718271a751a051a341 box21891_12_gram45_run32_eq (box21891_12_gram45_run64_eq))

def box21891_12_gram45 : Tree 12 := .close 67 0x76b5b785b68585b4b7a4b5a48493b583b3a28432867185718271b4a0b690b49098609460b24098baa9b6b0a6b086b283a2539043b3a265727532813286718271a751a051a341a821b690b490a9609460a640b065a154a054b583b283b083a2539043b3a286726572607276426542a342734271426142a042704280328571a341403154214321
private theorem box21891_12_gram45_checked : box21891_12_gram45.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box21891_12_gram45_run (by decide +kernel)

def box21891_12_gram43 : Tree 12 := .split 34 0xb283b3a281328271b6a9b283b3a281328271a940b283a253b3a2a0519460a354a154a25390436172a342714275328132a341853182314031542173215321432150213210 2 4 (-81528097265956) box21891_12_gram44 box21891_12_gram45
private theorem box21891_12_gram43_checked : box21891_12_gram43.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram42_left = true :=
  Tree.checkToFrom_split_eq box21891_12_gram43_run box21891_12_gram43_left_eq box21891_12_gram43_right_eq box21891_12_gram44_checked box21891_12_gram45_checked

private def box21891_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram42_right.bind (run row21891Orientation.signs 32 0xb096b685b5a4b0a4b5849083b4a286728472607265426532843270328571537182719861a05182314031852154217321532143215021b49094602130321098bab2a6b0a6b0867385b284a674a1549163a253b4a28672847263726072a3426142a7327532843281327132703253718271a851a051a34182314031852154217321532143215021b690b490a94021303210b086b4a57385a154b583b283b083a253b3a286726072a3427042853281327132703253718271a051a3418231403185215421732153214321802150219460213032107385a154b2838273a253b3a261726072a342a1428132713270328271a251a341853182314031542173215321432121303210))).map Grid.toRows)
private def box21891_12_gram46_run0 : Option (Grid 12) := box21891_12_gram46_run0Rows.map Grid.ofRows
private theorem box21891_12_gram46_run0_eq : (box21891_12_gram42_right.bind (run row21891Orientation.signs 32 0xb096b685b5a4b0a4b5849083b4a286728472607265426532843270328571537182719861a05182314031852154217321532143215021b49094602130321098bab2a6b0a6b0867385b284a674a1549163a253b4a28672847263726072a3426142a7327532843281327132703253718271a851a051a34182314031852154217321532143215021b690b490a94021303210b086b4a57385a154b583b283b083a253b3a286726072a3427042853281327132703253718271a051a3418231403185215421732153214321802150219460213032107385a154b2838273a253b3a261726072a342a1428132713270328271a251a341853182314031542173215321432121303210)) = box21891_12_gram46_run0 := by decide +kernel

private def box21891_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram46_run0.bind (run row21891Orientation.signs 32 0xb096b685b5a4b0a4b5849083b4a286728472607265426532843270328571537182719861a05182314031852154217321532143215021b49094602130321098bab2a6b0a6b0867385b284a674a1549163a253b4a28672847263726072a3426142a7327532843281327132703253718271a851a051a34182314031852154217321532143215021b690b490a94021303210b086b4a57385a154b583b283b083a253b3a286726072a3427042853281327132703253718271a051a34182314031852154217321))).map Grid.toRows)
private def box21891_12_gram46_run32 : Option (Grid 12) := box21891_12_gram46_run32Rows.map Grid.ofRows
private theorem box21891_12_gram46_run32_eq : (box21891_12_gram46_run0.bind (run row21891Orientation.signs 32 0xb096b685b5a4b0a4b5849083b4a286728472607265426532843270328571537182719861a05182314031852154217321532143215021b49094602130321098bab2a6b0a6b0867385b284a674a1549163a253b4a28672847263726072a3426142a7327532843281327132703253718271a851a051a34182314031852154217321532143215021b690b490a94021303210b086b4a57385a154b583b283b083a253b3a286726072a3427042853281327132703253718271a051a34182314031852154217321)) = box21891_12_gram46_run32 := by decide +kernel

private def box21891_12_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram46_run32.bind (run row21891Orientation.signs 32 0xb096b685b5a4b0a4b5849083b4a286728472607265426532843270328571537182719861a05182314031852154217321532143215021b49094602130321098bab2a6b0a6b0867385b284a674a1549163a253b4a28672847263726072a3426142a7327532843281327132703253718271a851a051a3418231403185215421732153214321))).map Grid.toRows)
private def box21891_12_gram46_run64 : Option (Grid 12) := box21891_12_gram46_run64Rows.map Grid.ofRows
private theorem box21891_12_gram46_run64_eq : (box21891_12_gram46_run32.bind (run row21891Orientation.signs 32 0xb096b685b5a4b0a4b5849083b4a286728472607265426532843270328571537182719861a05182314031852154217321532143215021b49094602130321098bab2a6b0a6b0867385b284a674a1549163a253b4a28672847263726072a3426142a7327532843281327132703253718271a851a051a3418231403185215421732153214321)) = box21891_12_gram46_run64 := by decide +kernel

private def box21891_12_gram46_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram46_run64.bind (run row21891Orientation.signs 32 0xb096b685b5a4b0a4b5849083b4a286728472607265426532843270328571537182719861a05182314031852154217321532143215021b49094602130321098bab2a6b0a6))).map Grid.toRows)
private def box21891_12_gram46_run96 : Option (Grid 12) := box21891_12_gram46_run96Rows.map Grid.ofRows
private theorem box21891_12_gram46_run96_eq : (box21891_12_gram46_run64.bind (run row21891Orientation.signs 32 0xb096b685b5a4b0a4b5849083b4a286728472607265426532843270328571537182719861a05182314031852154217321532143215021b49094602130321098bab2a6b0a6)) = box21891_12_gram46_run96 := by decide +kernel

private def box21891_12_gram46_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram46_run96.bind (run row21891Orientation.signs 2 0xb096b685))).map Grid.toRows)
private def box21891_12_gram46_run128 : Option (Grid 12) := box21891_12_gram46_run128Rows.map Grid.ofRows
private theorem box21891_12_gram46_run128_eq : (box21891_12_gram46_run96.bind (run row21891Orientation.signs 2 0xb096b685)) = box21891_12_gram46_run128 := by decide +kernel

private theorem box21891_12_gram46_run : box21891_12_gram42_right.bind (run row21891Orientation.signs 130 0xb096b685b5a4b0a4b5849083b4a286728472607265426532843270328571537182719861a05182314031852154217321532143215021b49094602130321098bab2a6b0a6b0867385b284a674a1549163a253b4a28672847263726072a3426142a7327532843281327132703253718271a851a051a34182314031852154217321532143215021b690b490a94021303210b086b4a57385a154b583b283b083a253b3a286726072a3427042853281327132703253718271a051a3418231403185215421732153214321802150219460213032107385a154b2838273a253b3a261726072a342a1428132713270328271a251a341853182314031542173215321432121303210) = box21891_12_gram46_run128 :=
  run_from_eq row21891Orientation.signs 32 98 0xb096b685b5a4b0a4b5849083b4a286728472607265426532843270328571537182719861a05182314031852154217321532143215021b49094602130321098bab2a6b0a6b0867385b284a674a1549163a253b4a28672847263726072a3426142a7327532843281327132703253718271a851a051a34182314031852154217321532143215021b690b490a94021303210b086b4a57385a154b583b283b083a253b3a286726072a3427042853281327132703253718271a051a3418231403185215421732153214321802150219460213032107385a154b2838273a253b3a261726072a342a1428132713270328271a251a341853182314031542173215321432121303210 box21891_12_gram46_run0_eq (run_from_eq row21891Orientation.signs 32 66 0xb096b685b5a4b0a4b5849083b4a286728472607265426532843270328571537182719861a05182314031852154217321532143215021b49094602130321098bab2a6b0a6b0867385b284a674a1549163a253b4a28672847263726072a3426142a7327532843281327132703253718271a851a051a34182314031852154217321532143215021b690b490a94021303210b086b4a57385a154b583b283b083a253b3a286726072a3427042853281327132703253718271a051a34182314031852154217321 box21891_12_gram46_run32_eq (run_from_eq row21891Orientation.signs 32 34 0xb096b685b5a4b0a4b5849083b4a286728472607265426532843270328571537182719861a05182314031852154217321532143215021b49094602130321098bab2a6b0a6b0867385b284a674a1549163a253b4a28672847263726072a3426142a7327532843281327132703253718271a851a051a3418231403185215421732153214321 box21891_12_gram46_run64_eq (run_from_eq row21891Orientation.signs 32 2 0xb096b685b5a4b0a4b5849083b4a286728472607265426532843270328571537182719861a05182314031852154217321532143215021b49094602130321098bab2a6b0a6 box21891_12_gram46_run96_eq (box21891_12_gram46_run128_eq))))

def box21891_12_gram46 : Tree 12 := .close 130 0xb096b685b5a4b0a4b5849083b4a286728472607265426532843270328571537182719861a05182314031852154217321532143215021b49094602130321098bab2a6b0a6b0867385b284a674a1549163a253b4a28672847263726072a3426142a7327532843281327132703253718271a851a051a34182314031852154217321532143215021b690b490a94021303210b086b4a57385a154b583b283b083a253b3a286726072a3427042853281327132703253718271a051a3418231403185215421732153214321802150219460213032107385a154b2838273a253b3a261726072a342a1428132713270328271a251a341853182314031542173215321432121303210
private theorem box21891_12_gram46_checked : box21891_12_gram46.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box21891_12_gram46_run (by decide +kernel)

def box21891_12_gram42 : Tree 12 := .split 11 0xb6a9a940a051946060727642a142a042704240314321 1 2 (95969622563708) box21891_12_gram43 box21891_12_gram46
private theorem box21891_12_gram42_checked : box21891_12_gram42.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box21891_12_gram42_run box21891_12_gram42_left_eq box21891_12_gram42_right_eq box21891_12_gram43_checked box21891_12_gram46_checked

private def box21891_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram41_right.bind (run row21891Orientation.signs 12 0xb386b6a9a9609460867263726172607276427142a0427042))).map Grid.toRows)
private def box21891_12_gram47_run0 : Option (Grid 12) := box21891_12_gram47_run0Rows.map Grid.ofRows
private theorem box21891_12_gram47_run0_eq : (box21891_12_gram41_right.bind (run row21891Orientation.signs 12 0xb386b6a9a9609460867263726172607276427142a0427042)) = box21891_12_gram47_run0 := by decide +kernel

private theorem box21891_12_gram47_run : box21891_12_gram41_right.bind (run row21891Orientation.signs 12 0xb386b6a9a9609460867263726172607276427142a0427042) = box21891_12_gram47_run0 :=
  box21891_12_gram47_run0_eq

private def box21891_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram47_run0 0 0 1 2 (95969622563708) false).map Grid.toRows)
private def box21891_12_gram47_left : Option (Grid 12) := box21891_12_gram47_leftRows.map Grid.ofRows
private theorem box21891_12_gram47_left_eq : splitChild? row21891Orientation.signs box21891_12_gram47_run0 0 0 1 2 (95969622563708) false = box21891_12_gram47_left := by decide +kernel

private def box21891_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_12_gram47_run0 0 0 1 2 (95969622563708) true).map Grid.toRows)
private def box21891_12_gram47_right : Option (Grid 12) := box21891_12_gram47_rightRows.map Grid.ofRows
private theorem box21891_12_gram47_right_eq : splitChild? row21891Orientation.signs box21891_12_gram47_run0 0 0 1 2 (95969622563708) true = box21891_12_gram47_right := by decide +kernel

private def box21891_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram47_left.bind (run row21891Orientation.signs 32 0x54a8a8b685b6b58686b5b5a4867185718421b4a0b690b490a860a640a0b9a9b6b0a6b086867584938132867185718271b6909860a94098bab065b583b083b3a281328032867185718271b690a8609460a940a240b296b283b08392439043b3a2813280328271a0519460a640a240b296a354a154a054b2839243657260726542a34271426142704275328132a0514051a3418231542173215321432150213210))).map Grid.toRows)
private def box21891_12_gram48_run0 : Option (Grid 12) := box21891_12_gram48_run0Rows.map Grid.ofRows
private theorem box21891_12_gram48_run0_eq : (box21891_12_gram47_left.bind (run row21891Orientation.signs 32 0x54a8a8b685b6b58686b5b5a4867185718421b4a0b690b490a860a640a0b9a9b6b0a6b086867584938132867185718271b6909860a94098bab065b583b083b3a281328032867185718271b690a8609460a940a240b296b283b08392439043b3a2813280328271a0519460a640a240b296a354a154a054b2839243657260726542a34271426142704275328132a0514051a3418231542173215321432150213210)) = box21891_12_gram48_run0 := by decide +kernel

private def box21891_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram48_run0.bind (run row21891Orientation.signs 32 0x54a8a8b685b6b58686b5b5a4867185718421b4a0b690b490a860a640a0b9a9b6b0a6b086867584938132867185718271b6909860a94098bab065b583b083b3a281328032867185718271b690a8609460a940a240b296b283b08392439043b3a2))).map Grid.toRows)
private def box21891_12_gram48_run32 : Option (Grid 12) := box21891_12_gram48_run32Rows.map Grid.ofRows
private theorem box21891_12_gram48_run32_eq : (box21891_12_gram48_run0.bind (run row21891Orientation.signs 32 0x54a8a8b685b6b58686b5b5a4867185718421b4a0b690b490a860a640a0b9a9b6b0a6b086867584938132867185718271b6909860a94098bab065b583b083b3a281328032867185718271b690a8609460a940a240b296b283b08392439043b3a2)) = box21891_12_gram48_run32 := by decide +kernel

private def box21891_12_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram48_run32.bind (run row21891Orientation.signs 16 0x54a8a8b685b6b58686b5b5a4867185718421b4a0b690b490a860a640a0b9a9b6))).map Grid.toRows)
private def box21891_12_gram48_run64 : Option (Grid 12) := box21891_12_gram48_run64Rows.map Grid.ofRows
private theorem box21891_12_gram48_run64_eq : (box21891_12_gram48_run32.bind (run row21891Orientation.signs 16 0x54a8a8b685b6b58686b5b5a4867185718421b4a0b690b490a860a640a0b9a9b6)) = box21891_12_gram48_run64 := by decide +kernel

private theorem box21891_12_gram48_run : box21891_12_gram47_left.bind (run row21891Orientation.signs 80 0x54a8a8b685b6b58686b5b5a4867185718421b4a0b690b490a860a640a0b9a9b6b0a6b086867584938132867185718271b6909860a94098bab065b583b083b3a281328032867185718271b690a8609460a940a240b296b283b08392439043b3a2813280328271a0519460a640a240b296a354a154a054b2839243657260726542a34271426142704275328132a0514051a3418231542173215321432150213210) = box21891_12_gram48_run64 :=
  run_from_eq row21891Orientation.signs 32 48 0x54a8a8b685b6b58686b5b5a4867185718421b4a0b690b490a860a640a0b9a9b6b0a6b086867584938132867185718271b6909860a94098bab065b583b083b3a281328032867185718271b690a8609460a940a240b296b283b08392439043b3a2813280328271a0519460a640a240b296a354a154a054b2839243657260726542a34271426142704275328132a0514051a3418231542173215321432150213210 box21891_12_gram48_run0_eq (run_from_eq row21891Orientation.signs 32 16 0x54a8a8b685b6b58686b5b5a4867185718421b4a0b690b490a860a640a0b9a9b6b0a6b086867584938132867185718271b6909860a94098bab065b583b083b3a281328032867185718271b690a8609460a940a240b296b283b08392439043b3a2 box21891_12_gram48_run32_eq (box21891_12_gram48_run64_eq))

def box21891_12_gram48 : Tree 12 := .close 80 0x54a8a8b685b6b58686b5b5a4867185718421b4a0b690b490a860a640a0b9a9b6b0a6b086867584938132867185718271b6909860a94098bab065b583b083b3a281328032867185718271b690a8609460a940a240b296b283b08392439043b3a2813280328271a0519460a640a240b296a354a154a054b2839243657260726542a34271426142704275328132a0514051a3418231542173215321432150213210
private theorem box21891_12_gram48_checked : box21891_12_gram48.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box21891_12_gram48_run (by decide +kernel)

private def box21891_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram47_right.bind (run row21891Orientation.signs 32 0xb096b685b5a4b0a4b583b083b3a286728271a0514051a3418231803185215421b690b490946021303210b086b4a5a154b583b283b0838073a2539043b3a28672657260726542a3427042853275328132703282714051a3418231852154217321532143215021946021303210b2967385a154b2838273a25392436072a342a1427042813282714051a341853182315421732153214321502121303210))).map Grid.toRows)
private def box21891_12_gram49_run0 : Option (Grid 12) := box21891_12_gram49_run0Rows.map Grid.ofRows
private theorem box21891_12_gram49_run0_eq : (box21891_12_gram47_right.bind (run row21891Orientation.signs 32 0xb096b685b5a4b0a4b583b083b3a286728271a0514051a3418231803185215421b690b490946021303210b086b4a5a154b583b283b0838073a2539043b3a28672657260726542a3427042853275328132703282714051a3418231852154217321532143215021946021303210b2967385a154b2838273a25392436072a342a1427042813282714051a341853182315421732153214321502121303210)) = box21891_12_gram49_run0 := by decide +kernel

private def box21891_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram49_run0.bind (run row21891Orientation.signs 32 0xb096b685b5a4b0a4b583b083b3a286728271a0514051a3418231803185215421b690b490946021303210b086b4a5a154b583b283b0838073a2539043b3a28672657260726542a3427042853275328132703282714051a34182318521))).map Grid.toRows)
private def box21891_12_gram49_run32 : Option (Grid 12) := box21891_12_gram49_run32Rows.map Grid.ofRows
private theorem box21891_12_gram49_run32_eq : (box21891_12_gram49_run0.bind (run row21891Orientation.signs 32 0xb096b685b5a4b0a4b583b083b3a286728271a0514051a3418231803185215421b690b490946021303210b086b4a5a154b583b283b0838073a2539043b3a28672657260726542a3427042853275328132703282714051a34182318521)) = box21891_12_gram49_run32 := by decide +kernel

private def box21891_12_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_12_gram49_run32.bind (run row21891Orientation.signs 14 0xb096b685b5a4b0a4b583b083b3a286728271a0514051a34182318031))).map Grid.toRows)
private def box21891_12_gram49_run64 : Option (Grid 12) := box21891_12_gram49_run64Rows.map Grid.ofRows
private theorem box21891_12_gram49_run64_eq : (box21891_12_gram49_run32.bind (run row21891Orientation.signs 14 0xb096b685b5a4b0a4b583b083b3a286728271a0514051a34182318031)) = box21891_12_gram49_run64 := by decide +kernel

private theorem box21891_12_gram49_run : box21891_12_gram47_right.bind (run row21891Orientation.signs 78 0xb096b685b5a4b0a4b583b083b3a286728271a0514051a3418231803185215421b690b490946021303210b086b4a5a154b583b283b0838073a2539043b3a28672657260726542a3427042853275328132703282714051a3418231852154217321532143215021946021303210b2967385a154b2838273a25392436072a342a1427042813282714051a341853182315421732153214321502121303210) = box21891_12_gram49_run64 :=
  run_from_eq row21891Orientation.signs 32 46 0xb096b685b5a4b0a4b583b083b3a286728271a0514051a3418231803185215421b690b490946021303210b086b4a5a154b583b283b0838073a2539043b3a28672657260726542a3427042853275328132703282714051a3418231852154217321532143215021946021303210b2967385a154b2838273a25392436072a342a1427042813282714051a341853182315421732153214321502121303210 box21891_12_gram49_run0_eq (run_from_eq row21891Orientation.signs 32 14 0xb096b685b5a4b0a4b583b083b3a286728271a0514051a3418231803185215421b690b490946021303210b086b4a5a154b583b283b0838073a2539043b3a28672657260726542a3427042853275328132703282714051a34182318521 box21891_12_gram49_run32_eq (box21891_12_gram49_run64_eq))

def box21891_12_gram49 : Tree 12 := .close 78 0xb096b685b5a4b0a4b583b083b3a286728271a0514051a3418231803185215421b690b490946021303210b086b4a5a154b583b283b0838073a2539043b3a28672657260726542a3427042853275328132703282714051a3418231852154217321532143215021946021303210b2967385a154b2838273a25392436072a342a1427042813282714051a341853182315421732153214321502121303210
private theorem box21891_12_gram49_checked : box21891_12_gram49.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box21891_12_gram49_run (by decide +kernel)

def box21891_12_gram47 : Tree 12 := .split 12 0xb386b6a9a9609460867263726172607276427142a0427042 1 2 (95969622563708) box21891_12_gram48 box21891_12_gram49
private theorem box21891_12_gram47_checked : box21891_12_gram47.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram41_right = true :=
  Tree.checkToFrom_split_eq box21891_12_gram47_run box21891_12_gram47_left_eq box21891_12_gram47_right_eq box21891_12_gram48_checked box21891_12_gram49_checked

def box21891_12_gram41 : Tree 12 := .split 5 0xb2835432813282714321 2 4 (-76533557649456) box21891_12_gram42 box21891_12_gram47
private theorem box21891_12_gram41_checked : box21891_12_gram41.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram33_right = true :=
  Tree.checkToFrom_split_eq box21891_12_gram41_run box21891_12_gram41_left_eq box21891_12_gram41_right_eq box21891_12_gram42_checked box21891_12_gram47_checked

def box21891_12_gram33 : Tree 12 := .split 16 0x7321502121303210813270328271823121303210213032104372a14221303210 2 4 (-86522636882455) box21891_12_gram34 box21891_12_gram41
theorem box21891_12_gram33_checked : box21891_12_gram33.checkToFrom row21891Orientation.signs (fun _ => false) box21891_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box21891_12_gram33_run box21891_12_gram33_left_eq box21891_12_gram33_right_eq box21891_12_gram34_checked box21891_12_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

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
private def box21891_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram11_right.bind (run row21891Orientation.signs 13 0x7321502121303210703282312130321021303210a14221303210))).map Grid.toRows)
private def box21891_15_gram35_run0 : Option (Grid 12) := box21891_15_gram35_run0Rows.map Grid.ofRows
private theorem box21891_15_gram35_run0_eq : (box21891_15_gram11_right.bind (run row21891Orientation.signs 13 0x7321502121303210703282312130321021303210a14221303210)) = box21891_15_gram35_run0 := by decide +kernel

private theorem box21891_15_gram35_run : box21891_15_gram11_right.bind (run row21891Orientation.signs 13 0x7321502121303210703282312130321021303210a14221303210) = box21891_15_gram35_run0 :=
  box21891_15_gram35_run0_eq

private def box21891_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram35_run0 0 0 2 4 (-86816903154739) false).map Grid.toRows)
private def box21891_15_gram35_left : Option (Grid 12) := box21891_15_gram35_leftRows.map Grid.ofRows
private theorem box21891_15_gram35_left_eq : splitChild? row21891Orientation.signs box21891_15_gram35_run0 0 0 2 4 (-86816903154739) false = box21891_15_gram35_left := by decide +kernel

private def box21891_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram35_run0 0 0 2 4 (-86816903154739) true).map Grid.toRows)
private def box21891_15_gram35_right : Option (Grid 12) := box21891_15_gram35_rightRows.map Grid.ofRows
private theorem box21891_15_gram35_right_eq : splitChild? row21891Orientation.signs box21891_15_gram35_run0 0 0 2 4 (-86816903154739) true = box21891_15_gram35_right := by decide +kernel

private def box21891_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram35_left.bind (run row21891Orientation.signs 28 0xb6a9b283b3a28271a960b2a6a674b283a73281328271a25381328271a051a321a253437260727642a342a142a042704281328271a3414321))).map Grid.toRows)
private def box21891_15_gram36_run0 : Option (Grid 12) := box21891_15_gram36_run0Rows.map Grid.ofRows
private theorem box21891_15_gram36_run0_eq : (box21891_15_gram35_left.bind (run row21891Orientation.signs 28 0xb6a9b283b3a28271a960b2a6a674b283a73281328271a25381328271a051a321a253437260727642a342a142a042704281328271a3414321)) = box21891_15_gram36_run0 := by decide +kernel

private theorem box21891_15_gram36_run : box21891_15_gram35_left.bind (run row21891Orientation.signs 28 0xb6a9b283b3a28271a960b2a6a674b283a73281328271a25381328271a051a321a253437260727642a342a142a042704281328271a3414321) = box21891_15_gram36_run0 :=
  box21891_15_gram36_run0_eq

private def box21891_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram36_run0 0 0 1 2 (98301942399767) false).map Grid.toRows)
private def box21891_15_gram36_left : Option (Grid 12) := box21891_15_gram36_leftRows.map Grid.ofRows
private theorem box21891_15_gram36_left_eq : splitChild? row21891Orientation.signs box21891_15_gram36_run0 0 0 1 2 (98301942399767) false = box21891_15_gram36_left := by decide +kernel

private def box21891_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram36_run0 0 0 1 2 (98301942399767) true).map Grid.toRows)
private def box21891_15_gram36_right : Option (Grid 12) := box21891_15_gram36_rightRows.map Grid.ofRows
private theorem box21891_15_gram36_right_eq : splitChild? row21891Orientation.signs box21891_15_gram36_run0 0 0 1 2 (98301942399767) true = box21891_15_gram36_right := by decide +kernel

private def box21891_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram36_left.bind (run row21891Orientation.signs 32 0x86baa8b6b2a6b0a6b086b69086bab0a6b086b69086bab0a6b086b690b0a6b086b690b0a6b086a8518521b690b0a6b086b690b0a6b690b0a6b690b0a6b083b3a28672857182718031b6a9b283b3a2813282718021a960a674b283b3a26072a732813282717021a253a342753281327132a0518231a32173215321432150213210))).map Grid.toRows)
private def box21891_15_gram37_run0 : Option (Grid 12) := box21891_15_gram37_run0Rows.map Grid.ofRows
private theorem box21891_15_gram37_run0_eq : (box21891_15_gram36_left.bind (run row21891Orientation.signs 32 0x86baa8b6b2a6b0a6b086b69086bab0a6b086b69086bab0a6b086b690b0a6b086b690b0a6b086a8518521b690b0a6b086b690b0a6b690b0a6b690b0a6b083b3a28672857182718031b6a9b283b3a2813282718021a960a674b283b3a26072a732813282717021a253a342753281327132a0518231a32173215321432150213210)) = box21891_15_gram37_run0 := by decide +kernel

private def box21891_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram37_run0.bind (run row21891Orientation.signs 32 0x86baa8b6b2a6b0a6b086b69086bab0a6b086b69086bab0a6b086b690b0a6b086b690b0a6b086a8518521b690b0a6b086b690b0a6b690b0a6b690b0a6b083b3a2))).map Grid.toRows)
private def box21891_15_gram37_run32 : Option (Grid 12) := box21891_15_gram37_run32Rows.map Grid.ofRows
private theorem box21891_15_gram37_run32_eq : (box21891_15_gram37_run0.bind (run row21891Orientation.signs 32 0x86baa8b6b2a6b0a6b086b69086bab0a6b086b69086bab0a6b086b690b0a6b086b690b0a6b086a8518521b690b0a6b086b690b0a6b690b0a6b690b0a6b083b3a2)) = box21891_15_gram37_run32 := by decide +kernel

private theorem box21891_15_gram37_run : box21891_15_gram36_left.bind (run row21891Orientation.signs 64 0x86baa8b6b2a6b0a6b086b69086bab0a6b086b69086bab0a6b086b690b0a6b086b690b0a6b086a8518521b690b0a6b086b690b0a6b690b0a6b690b0a6b083b3a28672857182718031b6a9b283b3a2813282718021a960a674b283b3a26072a732813282717021a253a342753281327132a0518231a32173215321432150213210) = box21891_15_gram37_run32 :=
  run_from_eq row21891Orientation.signs 32 32 0x86baa8b6b2a6b0a6b086b69086bab0a6b086b69086bab0a6b086b690b0a6b086b690b0a6b086a8518521b690b0a6b086b690b0a6b690b0a6b690b0a6b083b3a28672857182718031b6a9b283b3a2813282718021a960a674b283b3a26072a732813282717021a253a342753281327132a0518231a32173215321432150213210 box21891_15_gram37_run0_eq (box21891_15_gram37_run32_eq)

private def box21891_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram37_run32 0 0 2 4 (-96306991688262) false).map Grid.toRows)
private def box21891_15_gram37_left : Option (Grid 12) := box21891_15_gram37_leftRows.map Grid.ofRows
private theorem box21891_15_gram37_left_eq : splitChild? row21891Orientation.signs box21891_15_gram37_run32 0 0 2 4 (-96306991688262) false = box21891_15_gram37_left := by decide +kernel

private def box21891_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram37_run32 0 0 2 4 (-96306991688262) true).map Grid.toRows)
private def box21891_15_gram37_right : Option (Grid 12) := box21891_15_gram37_rightRows.map Grid.ofRows
private theorem box21891_15_gram37_right_eq : splitChild? row21891Orientation.signs box21891_15_gram37_run32 0 0 2 4 (-96306991688262) true = box21891_15_gram37_right := by decide +kernel

private def box21891_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram37_left.bind (run row21891Orientation.signs 10 0x21a8a8b6a674a753a25386727642a3424321b690))).map Grid.toRows)
private def box21891_15_gram38_run0 : Option (Grid 12) := box21891_15_gram38_run0Rows.map Grid.ofRows
private theorem box21891_15_gram38_run0_eq : (box21891_15_gram37_left.bind (run row21891Orientation.signs 10 0x21a8a8b6a674a753a25386727642a3424321b690)) = box21891_15_gram38_run0 := by decide +kernel

private theorem box21891_15_gram38_run : box21891_15_gram37_left.bind (run row21891Orientation.signs 10 0x21a8a8b6a674a753a25386727642a3424321b690) = box21891_15_gram38_run0 :=
  box21891_15_gram38_run0_eq

def box21891_15_gram38 : Tree 12 := .close 10 0x21a8a8b6a674a753a25386727642a3424321b690
private theorem box21891_15_gram38_checked : box21891_15_gram38.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box21891_15_gram38_run (by decide +kernel)

private def box21891_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram37_right.bind (run row21891Orientation.signs 32 0xb0a6a674b083a753a3b2b3a2b382a732a051b321b690a120a0b6b2a6b0a6a396b086a674b283a753a253b3a2a382a732b321a9b0b69086baa8b6a0b6b2a6b0a6b186b086a674b283a253b3a2b1a2a38286726372607276426142704240314321b690))).map Grid.toRows)
private def box21891_15_gram39_run0 : Option (Grid 12) := box21891_15_gram39_run0Rows.map Grid.ofRows
private theorem box21891_15_gram39_run0_eq : (box21891_15_gram37_right.bind (run row21891Orientation.signs 32 0xb0a6a674b083a753a3b2b3a2b382a732a051b321b690a120a0b6b2a6b0a6a396b086a674b283a753a253b3a2a382a732b321a9b0b69086baa8b6a0b6b2a6b0a6b186b086a674b283a253b3a2b1a2a38286726372607276426142704240314321b690)) = box21891_15_gram39_run0 := by decide +kernel

private def box21891_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram39_run0.bind (run row21891Orientation.signs 17 0xb0a6a674b083a753a3b2b3a2b382a732a051b321b690a120a0b6b2a6b0a6a396b086))).map Grid.toRows)
private def box21891_15_gram39_run32 : Option (Grid 12) := box21891_15_gram39_run32Rows.map Grid.ofRows
private theorem box21891_15_gram39_run32_eq : (box21891_15_gram39_run0.bind (run row21891Orientation.signs 17 0xb0a6a674b083a753a3b2b3a2b382a732a051b321b690a120a0b6b2a6b0a6a396b086)) = box21891_15_gram39_run32 := by decide +kernel

private theorem box21891_15_gram39_run : box21891_15_gram37_right.bind (run row21891Orientation.signs 49 0xb0a6a674b083a753a3b2b3a2b382a732a051b321b690a120a0b6b2a6b0a6a396b086a674b283a753a253b3a2a382a732b321a9b0b69086baa8b6a0b6b2a6b0a6b186b086a674b283a253b3a2b1a2a38286726372607276426142704240314321b690) = box21891_15_gram39_run32 :=
  run_from_eq row21891Orientation.signs 32 17 0xb0a6a674b083a753a3b2b3a2b382a732a051b321b690a120a0b6b2a6b0a6a396b086a674b283a753a253b3a2a382a732b321a9b0b69086baa8b6a0b6b2a6b0a6b186b086a674b283a253b3a2b1a2a38286726372607276426142704240314321b690 box21891_15_gram39_run0_eq (box21891_15_gram39_run32_eq)

def box21891_15_gram39 : Tree 12 := .close 49 0xb0a6a674b083a753a3b2b3a2b382a732a051b321b690a120a0b6b2a6b0a6a396b086a674b283a753a253b3a2a382a732b321a9b0b69086baa8b6a0b6b2a6b0a6b186b086a674b283a253b3a2b1a2a38286726372607276426142704240314321b690
private theorem box21891_15_gram39_checked : box21891_15_gram39.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box21891_15_gram39_run (by decide +kernel)

def box21891_15_gram37 : Tree 12 := .split 64 0x86baa8b6b2a6b0a6b086b69086bab0a6b086b69086bab0a6b086b690b0a6b086b690b0a6b086a8518521b690b0a6b086b690b0a6b690b0a6b690b0a6b083b3a28672857182718031b6a9b283b3a2813282718021a960a674b283b3a26072a732813282717021a253a342753281327132a0518231a32173215321432150213210 2 4 (-96306991688262) box21891_15_gram38 box21891_15_gram39
private theorem box21891_15_gram37_checked : box21891_15_gram37.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box21891_15_gram37_run box21891_15_gram37_left_eq box21891_15_gram37_right_eq box21891_15_gram38_checked box21891_15_gram39_checked

private def box21891_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram36_right.bind (run row21891Orientation.signs 32 0xb0a6b086a6748672607286427642a73284328271a051a341823142317031732143215021b6a0b690213081203210b0a6b0867385a6748273a753a25386724372607286427642a7327532843281327132703253718271a051a34182314231703185217321532143215021b69021303210b0a67385a674b08382738073a753a253b3a28672437260727642a342a142a73275328132713270328271a251a051a341853182314231a321732153214321502121303210))).map Grid.toRows)
private def box21891_15_gram40_run0 : Option (Grid 12) := box21891_15_gram40_run0Rows.map Grid.ofRows
private theorem box21891_15_gram40_run0_eq : (box21891_15_gram36_right.bind (run row21891Orientation.signs 32 0xb0a6b086a6748672607286427642a73284328271a051a341823142317031732143215021b6a0b690213081203210b0a6b0867385a6748273a753a25386724372607286427642a7327532843281327132703253718271a051a34182314231703185217321532143215021b69021303210b0a67385a674b08382738073a753a253b3a28672437260727642a342a142a73275328132713270328271a251a051a341853182314231a321732153214321502121303210)) = box21891_15_gram40_run0 := by decide +kernel

private def box21891_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram40_run0.bind (run row21891Orientation.signs 32 0xb0a6b086a6748672607286427642a73284328271a051a341823142317031732143215021b6a0b690213081203210b0a6b0867385a6748273a753a25386724372607286427642a7327532843281327132703253718271a051a34182314231703185217321532143215021b69021303210b0a67385))).map Grid.toRows)
private def box21891_15_gram40_run32 : Option (Grid 12) := box21891_15_gram40_run32Rows.map Grid.ofRows
private theorem box21891_15_gram40_run32_eq : (box21891_15_gram40_run0.bind (run row21891Orientation.signs 32 0xb0a6b086a6748672607286427642a73284328271a051a341823142317031732143215021b6a0b690213081203210b0a6b0867385a6748273a753a25386724372607286427642a7327532843281327132703253718271a051a34182314231703185217321532143215021b69021303210b0a67385)) = box21891_15_gram40_run32 := by decide +kernel

private def box21891_15_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram40_run32.bind (run row21891Orientation.signs 26 0xb0a6b086a6748672607286427642a73284328271a051a341823142317031732143215021b6a0b690213081203210b0a6b0867385))).map Grid.toRows)
private def box21891_15_gram40_run64 : Option (Grid 12) := box21891_15_gram40_run64Rows.map Grid.ofRows
private theorem box21891_15_gram40_run64_eq : (box21891_15_gram40_run32.bind (run row21891Orientation.signs 26 0xb0a6b086a6748672607286427642a73284328271a051a341823142317031732143215021b6a0b690213081203210b0a6b0867385)) = box21891_15_gram40_run64 := by decide +kernel

private theorem box21891_15_gram40_run : box21891_15_gram36_right.bind (run row21891Orientation.signs 90 0xb0a6b086a6748672607286427642a73284328271a051a341823142317031732143215021b6a0b690213081203210b0a6b0867385a6748273a753a25386724372607286427642a7327532843281327132703253718271a051a34182314231703185217321532143215021b69021303210b0a67385a674b08382738073a753a253b3a28672437260727642a342a142a73275328132713270328271a251a051a341853182314231a321732153214321502121303210) = box21891_15_gram40_run64 :=
  run_from_eq row21891Orientation.signs 32 58 0xb0a6b086a6748672607286427642a73284328271a051a341823142317031732143215021b6a0b690213081203210b0a6b0867385a6748273a753a25386724372607286427642a7327532843281327132703253718271a051a34182314231703185217321532143215021b69021303210b0a67385a674b08382738073a753a253b3a28672437260727642a342a142a73275328132713270328271a251a051a341853182314231a321732153214321502121303210 box21891_15_gram40_run0_eq (run_from_eq row21891Orientation.signs 32 26 0xb0a6b086a6748672607286427642a73284328271a051a341823142317031732143215021b6a0b690213081203210b0a6b0867385a6748273a753a25386724372607286427642a7327532843281327132703253718271a051a34182314231703185217321532143215021b69021303210b0a67385 box21891_15_gram40_run32_eq (box21891_15_gram40_run64_eq))

def box21891_15_gram40 : Tree 12 := .close 90 0xb0a6b086a6748672607286427642a73284328271a051a341823142317031732143215021b6a0b690213081203210b0a6b0867385a6748273a753a25386724372607286427642a7327532843281327132703253718271a051a34182314231703185217321532143215021b69021303210b0a67385a674b08382738073a753a253b3a28672437260727642a342a142a73275328132713270328271a251a051a341853182314231a321732153214321502121303210
private theorem box21891_15_gram40_checked : box21891_15_gram40.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box21891_15_gram40_run (by decide +kernel)

def box21891_15_gram36 : Tree 12 := .split 28 0xb6a9b283b3a28271a960b2a6a674b283a73281328271a25381328271a051a321a253437260727642a342a142a042704281328271a3414321 1 2 (98301942399767) box21891_15_gram37 box21891_15_gram40
private theorem box21891_15_gram36_checked : box21891_15_gram36.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram35_left = true :=
  Tree.checkToFrom_split_eq box21891_15_gram36_run box21891_15_gram36_left_eq box21891_15_gram36_right_eq box21891_15_gram37_checked box21891_15_gram40_checked

private def box21891_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram35_right.bind (run row21891Orientation.signs 8 0x81328271543281328271437281328271))).map Grid.toRows)
private def box21891_15_gram41_run0 : Option (Grid 12) := box21891_15_gram41_run0Rows.map Grid.ofRows
private theorem box21891_15_gram41_run0_eq : (box21891_15_gram35_right.bind (run row21891Orientation.signs 8 0x81328271543281328271437281328271)) = box21891_15_gram41_run0 := by decide +kernel

private theorem box21891_15_gram41_run : box21891_15_gram35_right.bind (run row21891Orientation.signs 8 0x81328271543281328271437281328271) = box21891_15_gram41_run0 :=
  box21891_15_gram41_run0_eq

private def box21891_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram41_run0 0 0 1 2 (98301942399767) false).map Grid.toRows)
private def box21891_15_gram41_left : Option (Grid 12) := box21891_15_gram41_leftRows.map Grid.ofRows
private theorem box21891_15_gram41_left_eq : splitChild? row21891Orientation.signs box21891_15_gram41_run0 0 0 1 2 (98301942399767) false = box21891_15_gram41_left := by decide +kernel

private def box21891_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram41_run0 0 0 1 2 (98301942399767) true).map Grid.toRows)
private def box21891_15_gram41_right : Option (Grid 12) := box21891_15_gram41_rightRows.map Grid.ofRows
private theorem box21891_15_gram41_right_eq : splitChild? row21891Orientation.signs box21891_15_gram41_run0 0 0 1 2 (98301942399767) true = box21891_15_gram41_right := by decide +kernel

private def box21891_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram41_left.bind (run row21891Orientation.signs 18 0x81328271b6a9813282718021a9609460813282718132a051823173215321502140213210))).map Grid.toRows)
private def box21891_15_gram42_run0 : Option (Grid 12) := box21891_15_gram42_run0Rows.map Grid.ofRows
private theorem box21891_15_gram42_run0_eq : (box21891_15_gram41_left.bind (run row21891Orientation.signs 18 0x81328271b6a9813282718021a9609460813282718132a051823173215321502140213210)) = box21891_15_gram42_run0 := by decide +kernel

private theorem box21891_15_gram42_run : box21891_15_gram41_left.bind (run row21891Orientation.signs 18 0x81328271b6a9813282718021a9609460813282718132a051823173215321502140213210) = box21891_15_gram42_run0 :=
  box21891_15_gram42_run0_eq

private def box21891_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram42_run0 0 0 2 4 (-77326814621216) false).map Grid.toRows)
private def box21891_15_gram42_left : Option (Grid 12) := box21891_15_gram42_leftRows.map Grid.ofRows
private theorem box21891_15_gram42_left_eq : splitChild? row21891Orientation.signs box21891_15_gram42_run0 0 0 2 4 (-77326814621216) false = box21891_15_gram42_left := by decide +kernel

private def box21891_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram42_run0 0 0 2 4 (-77326814621216) true).map Grid.toRows)
private def box21891_15_gram42_right : Option (Grid 12) := box21891_15_gram42_rightRows.map Grid.ofRows
private theorem box21891_15_gram42_right_eq : splitChild? row21891Orientation.signs box21891_15_gram42_run0 0 0 2 4 (-77326814621216) true = box21891_15_gram42_right := by decide +kernel

private def box21891_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram42_left.bind (run row21891Orientation.signs 25 0xb6a9b2a6a674b283b3a2a732a940b2a6a253a051a9609460a354a154b28360727642a342a142a0427042a341403154214321))).map Grid.toRows)
private def box21891_15_gram43_run0 : Option (Grid 12) := box21891_15_gram43_run0Rows.map Grid.ofRows
private theorem box21891_15_gram43_run0_eq : (box21891_15_gram42_left.bind (run row21891Orientation.signs 25 0xb6a9b2a6a674b283b3a2a732a940b2a6a253a051a9609460a354a154b28360727642a342a142a0427042a341403154214321)) = box21891_15_gram43_run0 := by decide +kernel

private theorem box21891_15_gram43_run : box21891_15_gram42_left.bind (run row21891Orientation.signs 25 0xb6a9b2a6a674b283b3a2a732a940b2a6a253a051a9609460a354a154b28360727642a342a142a0427042a341403154214321) = box21891_15_gram43_run0 :=
  box21891_15_gram43_run0_eq

private def box21891_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram43_run0 0 0 1 2 (93464369077628) false).map Grid.toRows)
private def box21891_15_gram43_left : Option (Grid 12) := box21891_15_gram43_leftRows.map Grid.ofRows
private theorem box21891_15_gram43_left_eq : splitChild? row21891Orientation.signs box21891_15_gram43_run0 0 0 1 2 (93464369077628) false = box21891_15_gram43_left := by decide +kernel

private def box21891_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram43_run0 0 0 1 2 (93464369077628) true).map Grid.toRows)
private def box21891_15_gram43_right : Option (Grid 12) := box21891_15_gram43_rightRows.map Grid.ofRows
private theorem box21891_15_gram43_right_eq : splitChild? row21891Orientation.signs box21891_15_gram43_run0 0 0 1 2 (93464369077628) true = box21891_15_gram43_right := by decide +kernel

private def box21891_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram43_left.bind (run row21891Orientation.signs 32 0xb974b7649764b7819781976194b0b4a0b690b4909860946098ba86ba90baa0b9a9b6a8b6b0a6b086b1a5b5a4b583b4a2b3a286728271a851b4a0b690b4909460a940b0a6b283b083a2539143b3a2607281328271a051a3217021b6909460b086a674a754a154b283b083a2539043b3a28672a3427142a7328532753281328032a341853182314031542173215321432150213210))).map Grid.toRows)
private def box21891_15_gram44_run0 : Option (Grid 12) := box21891_15_gram44_run0Rows.map Grid.ofRows
private theorem box21891_15_gram44_run0_eq : (box21891_15_gram43_left.bind (run row21891Orientation.signs 32 0xb974b7649764b7819781976194b0b4a0b690b4909860946098ba86ba90baa0b9a9b6a8b6b0a6b086b1a5b5a4b583b4a2b3a286728271a851b4a0b690b4909460a940b0a6b283b083a2539143b3a2607281328271a051a3217021b6909460b086a674a754a154b283b083a2539043b3a28672a3427142a7328532753281328032a341853182314031542173215321432150213210)) = box21891_15_gram44_run0 := by decide +kernel

private def box21891_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram44_run0.bind (run row21891Orientation.signs 32 0xb974b7649764b7819781976194b0b4a0b690b4909860946098ba86ba90baa0b9a9b6a8b6b0a6b086b1a5b5a4b583b4a2b3a286728271a851b4a0b690b4909460a940b0a6b283b083a2539143b3a2607281328271))).map Grid.toRows)
private def box21891_15_gram44_run32 : Option (Grid 12) := box21891_15_gram44_run32Rows.map Grid.ofRows
private theorem box21891_15_gram44_run32_eq : (box21891_15_gram44_run0.bind (run row21891Orientation.signs 32 0xb974b7649764b7819781976194b0b4a0b690b4909860946098ba86ba90baa0b9a9b6a8b6b0a6b086b1a5b5a4b583b4a2b3a286728271a851b4a0b690b4909460a940b0a6b283b083a2539143b3a2607281328271)) = box21891_15_gram44_run32 := by decide +kernel

private def box21891_15_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram44_run32.bind (run row21891Orientation.signs 10 0xb974b7649764b7819781976194b0b4a0b690b490))).map Grid.toRows)
private def box21891_15_gram44_run64 : Option (Grid 12) := box21891_15_gram44_run64Rows.map Grid.ofRows
private theorem box21891_15_gram44_run64_eq : (box21891_15_gram44_run32.bind (run row21891Orientation.signs 10 0xb974b7649764b7819781976194b0b4a0b690b490)) = box21891_15_gram44_run64 := by decide +kernel

private theorem box21891_15_gram44_run : box21891_15_gram43_left.bind (run row21891Orientation.signs 74 0xb974b7649764b7819781976194b0b4a0b690b4909860946098ba86ba90baa0b9a9b6a8b6b0a6b086b1a5b5a4b583b4a2b3a286728271a851b4a0b690b4909460a940b0a6b283b083a2539143b3a2607281328271a051a3217021b6909460b086a674a754a154b283b083a2539043b3a28672a3427142a7328532753281328032a341853182314031542173215321432150213210) = box21891_15_gram44_run64 :=
  run_from_eq row21891Orientation.signs 32 42 0xb974b7649764b7819781976194b0b4a0b690b4909860946098ba86ba90baa0b9a9b6a8b6b0a6b086b1a5b5a4b583b4a2b3a286728271a851b4a0b690b4909460a940b0a6b283b083a2539143b3a2607281328271a051a3217021b6909460b086a674a754a154b283b083a2539043b3a28672a3427142a7328532753281328032a341853182314031542173215321432150213210 box21891_15_gram44_run0_eq (run_from_eq row21891Orientation.signs 32 10 0xb974b7649764b7819781976194b0b4a0b690b4909860946098ba86ba90baa0b9a9b6a8b6b0a6b086b1a5b5a4b583b4a2b3a286728271a851b4a0b690b4909460a940b0a6b283b083a2539143b3a2607281328271 box21891_15_gram44_run32_eq (box21891_15_gram44_run64_eq))

def box21891_15_gram44 : Tree 12 := .close 74 0xb974b7649764b7819781976194b0b4a0b690b4909860946098ba86ba90baa0b9a9b6a8b6b0a6b086b1a5b5a4b583b4a2b3a286728271a851b4a0b690b4909460a940b0a6b283b083a2539143b3a2607281328271a051a3217021b6909460b086a674a754a154b283b083a2539043b3a28672a3427142a7328532753281328032a341853182314031542173215321432150213210
private theorem box21891_15_gram44_checked : box21891_15_gram44.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box21891_15_gram44_run (by decide +kernel)

private def box21891_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram43_right.bind (run row21891Orientation.signs 32 0x54a8a8b6867285718271a8518521b690b0a6b086a674867284726072a732813285718271a0517021b690b0a6b086a674a754a154a054b0838073a2539043b3a28672a342a1427042a73275328432813271328271a34182314031542173215321432150213210))).map Grid.toRows)
private def box21891_15_gram45_run0 : Option (Grid 12) := box21891_15_gram45_run0Rows.map Grid.ofRows
private theorem box21891_15_gram45_run0_eq : (box21891_15_gram43_right.bind (run row21891Orientation.signs 32 0x54a8a8b6867285718271a8518521b690b0a6b086a674867284726072a732813285718271a0517021b690b0a6b086a674a754a154a054b0838073a2539043b3a28672a342a1427042a73275328432813271328271a34182314031542173215321432150213210)) = box21891_15_gram45_run0 := by decide +kernel

private def box21891_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram45_run0.bind (run row21891Orientation.signs 19 0x54a8a8b6867285718271a8518521b690b0a6b086a674867284726072a732813285718271a051))).map Grid.toRows)
private def box21891_15_gram45_run32 : Option (Grid 12) := box21891_15_gram45_run32Rows.map Grid.ofRows
private theorem box21891_15_gram45_run32_eq : (box21891_15_gram45_run0.bind (run row21891Orientation.signs 19 0x54a8a8b6867285718271a8518521b690b0a6b086a674867284726072a732813285718271a051)) = box21891_15_gram45_run32 := by decide +kernel

private theorem box21891_15_gram45_run : box21891_15_gram43_right.bind (run row21891Orientation.signs 51 0x54a8a8b6867285718271a8518521b690b0a6b086a674867284726072a732813285718271a0517021b690b0a6b086a674a754a154a054b0838073a2539043b3a28672a342a1427042a73275328432813271328271a34182314031542173215321432150213210) = box21891_15_gram45_run32 :=
  run_from_eq row21891Orientation.signs 32 19 0x54a8a8b6867285718271a8518521b690b0a6b086a674867284726072a732813285718271a0517021b690b0a6b086a674a754a154a054b0838073a2539043b3a28672a342a1427042a73275328432813271328271a34182314031542173215321432150213210 box21891_15_gram45_run0_eq (box21891_15_gram45_run32_eq)

def box21891_15_gram45 : Tree 12 := .close 51 0x54a8a8b6867285718271a8518521b690b0a6b086a674867284726072a732813285718271a0517021b690b0a6b086a674a754a154a054b0838073a2539043b3a28672a342a1427042a73275328432813271328271a34182314031542173215321432150213210
private theorem box21891_15_gram45_checked : box21891_15_gram45.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box21891_15_gram45_run (by decide +kernel)

def box21891_15_gram43 : Tree 12 := .split 25 0xb6a9b2a6a674b283b3a2a732a940b2a6a253a051a9609460a354a154b28360727642a342a142a0427042a341403154214321 1 2 (93464369077628) box21891_15_gram44 box21891_15_gram45
private theorem box21891_15_gram43_checked : box21891_15_gram43.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram42_left = true :=
  Tree.checkToFrom_split_eq box21891_15_gram43_run box21891_15_gram43_left_eq box21891_15_gram43_right_eq box21891_15_gram44_checked box21891_15_gram45_checked

private def box21891_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram42_right.bind (run row21891Orientation.signs 32 0x54bab5a8a8b685b6b586b5a4b4a0b690b490a860a640a0b9a9b6b0a6b086b690a940b0a6b08686728271b6909460a640b086b0839043a051803185219460b386a154904386726372607276426542a042704281328271405154214321))).map Grid.toRows)
private def box21891_15_gram46_run0 : Option (Grid 12) := box21891_15_gram46_run0Rows.map Grid.ofRows
private theorem box21891_15_gram46_run0_eq : (box21891_15_gram42_right.bind (run row21891Orientation.signs 32 0x54bab5a8a8b685b6b586b5a4b4a0b690b490a860a640a0b9a9b6b0a6b086b690a940b0a6b08686728271b6909460a640b086b0839043a051803185219460b386a154904386726372607276426542a042704281328271405154214321)) = box21891_15_gram46_run0 := by decide +kernel

private def box21891_15_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram46_run0.bind (run row21891Orientation.signs 14 0x54bab5a8a8b685b6b586b5a4b4a0b690b490a860a640a0b9a9b6b0a6))).map Grid.toRows)
private def box21891_15_gram46_run32 : Option (Grid 12) := box21891_15_gram46_run32Rows.map Grid.ofRows
private theorem box21891_15_gram46_run32_eq : (box21891_15_gram46_run0.bind (run row21891Orientation.signs 14 0x54bab5a8a8b685b6b586b5a4b4a0b690b490a860a640a0b9a9b6b0a6)) = box21891_15_gram46_run32 := by decide +kernel

private theorem box21891_15_gram46_run : box21891_15_gram42_right.bind (run row21891Orientation.signs 46 0x54bab5a8a8b685b6b586b5a4b4a0b690b490a860a640a0b9a9b6b0a6b086b690a940b0a6b08686728271b6909460a640b086b0839043a051803185219460b386a154904386726372607276426542a042704281328271405154214321) = box21891_15_gram46_run32 :=
  run_from_eq row21891Orientation.signs 32 14 0x54bab5a8a8b685b6b586b5a4b4a0b690b490a860a640a0b9a9b6b0a6b086b690a940b0a6b08686728271b6909460a640b086b0839043a051803185219460b386a154904386726372607276426542a042704281328271405154214321 box21891_15_gram46_run0_eq (box21891_15_gram46_run32_eq)

def box21891_15_gram46 : Tree 12 := .close 46 0x54bab5a8a8b685b6b586b5a4b4a0b690b490a860a640a0b9a9b6b0a6b086b690a940b0a6b08686728271b6909460a640b086b0839043a051803185219460b386a154904386726372607276426542a042704281328271405154214321
private theorem box21891_15_gram46_checked : box21891_15_gram46.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box21891_15_gram46_run (by decide +kernel)

def box21891_15_gram42 : Tree 12 := .split 18 0x81328271b6a9813282718021a9609460813282718132a051823173215321502140213210 2 4 (-77326814621216) box21891_15_gram43 box21891_15_gram46
private theorem box21891_15_gram42_checked : box21891_15_gram42.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box21891_15_gram42_run box21891_15_gram42_left_eq box21891_15_gram42_right_eq box21891_15_gram43_checked box21891_15_gram46_checked

private def box21891_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram41_right.bind (run row21891Orientation.signs 17 0x82318120321021838271321081328271823180212130321081328271823121303210))).map Grid.toRows)
private def box21891_15_gram47_run0 : Option (Grid 12) := box21891_15_gram47_run0Rows.map Grid.ofRows
private theorem box21891_15_gram47_run0_eq : (box21891_15_gram41_right.bind (run row21891Orientation.signs 17 0x82318120321021838271321081328271823180212130321081328271823121303210)) = box21891_15_gram47_run0 := by decide +kernel

private theorem box21891_15_gram47_run : box21891_15_gram41_right.bind (run row21891Orientation.signs 17 0x82318120321021838271321081328271823180212130321081328271823121303210) = box21891_15_gram47_run0 :=
  box21891_15_gram47_run0_eq

def box21891_15_gram47 : Tree 12 := .close 17 0x82318120321021838271321081328271823180212130321081328271823121303210
private theorem box21891_15_gram47_checked : box21891_15_gram47.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box21891_15_gram47_run (by decide +kernel)

def box21891_15_gram41 : Tree 12 := .split 8 0x81328271543281328271437281328271 1 2 (98301942399767) box21891_15_gram42 box21891_15_gram47
private theorem box21891_15_gram41_checked : box21891_15_gram41.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box21891_15_gram41_run box21891_15_gram41_left_eq box21891_15_gram41_right_eq box21891_15_gram42_checked box21891_15_gram47_checked

def box21891_15_gram35 : Tree 12 := .split 13 0x7321502121303210703282312130321021303210a14221303210 2 4 (-86816903154739) box21891_15_gram36 box21891_15_gram41
theorem box21891_15_gram35_checked : box21891_15_gram35.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box21891_15_gram35_run box21891_15_gram35_left_eq box21891_15_gram35_right_eq box21891_15_gram36_checked box21891_15_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

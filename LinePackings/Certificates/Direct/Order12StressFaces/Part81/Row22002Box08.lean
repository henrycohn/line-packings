module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22002Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22002 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22002_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22002Pattern row22002Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box22002_8_start : Option (Grid 12) := box22002_8_startRows.map Grid.ofRows
private theorem box22002_8_start_eq : (some (angleStart row22002Pattern row22002Cuts (208221114021707, 208590549928640))) = box22002_8_start := by decide +kernel

private def box22002_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_8_start.bind (run row22002Orientation.signs 16 0x73b9b3a8a3b8b3a873a887b9a3b8b3a898b3a3b8b3a8a3b8a597b3a995b75481))).map Grid.toRows)
private def box22002_8_gram0_run0 : Option (Grid 12) := box22002_8_gram0_run0Rows.map Grid.ofRows
private theorem box22002_8_gram0_run0_eq : (box22002_8_start.bind (run row22002Orientation.signs 16 0x73b9b3a8a3b8b3a873a887b9a3b8b3a898b3a3b8b3a8a3b8a597b3a995b75481)) = box22002_8_gram0_run0 := by decide +kernel

private theorem box22002_8_gram0_run : box22002_8_start.bind (run row22002Orientation.signs 16 0x73b9b3a8a3b8b3a873a887b9a3b8b3a898b3a3b8b3a8a3b8a597b3a995b75481) = box22002_8_gram0_run0 :=
  box22002_8_gram0_run0_eq

private def box22002_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_8_gram0_run0 0 0 1 6 (-117589355706549) false).map Grid.toRows)
private def box22002_8_gram0_left : Option (Grid 12) := box22002_8_gram0_leftRows.map Grid.ofRows
private theorem box22002_8_gram0_left_eq : splitChild? row22002Orientation.signs box22002_8_gram0_run0 0 0 1 6 (-117589355706549) false = box22002_8_gram0_left := by decide +kernel

private def box22002_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_8_gram0_run0 0 0 1 6 (-117589355706549) true).map Grid.toRows)
private def box22002_8_gram0_right : Option (Grid 12) := box22002_8_gram0_rightRows.map Grid.ofRows
private theorem box22002_8_gram0_right_eq : splitChild? row22002Orientation.signs box22002_8_gram0_run0 0 0 1 6 (-117589355706549) true = box22002_8_gram0_right := by decide +kernel

private def box22002_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_8_gram0_left.bind (run row22002Orientation.signs 11 0x82a321533210215386932130321098b3215363512130))).map Grid.toRows)
private def box22002_8_gram1_run0 : Option (Grid 12) := box22002_8_gram1_run0Rows.map Grid.ofRows
private theorem box22002_8_gram1_run0_eq : (box22002_8_gram0_left.bind (run row22002Orientation.signs 11 0x82a321533210215386932130321098b3215363512130)) = box22002_8_gram1_run0 := by decide +kernel

private theorem box22002_8_gram1_run : box22002_8_gram0_left.bind (run row22002Orientation.signs 11 0x82a321533210215386932130321098b3215363512130) = box22002_8_gram1_run0 :=
  box22002_8_gram1_run0_eq

private def box22002_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_8_gram1_run0 0 0 1 6 (-163089952817595) false).map Grid.toRows)
private def box22002_8_gram1_left : Option (Grid 12) := box22002_8_gram1_leftRows.map Grid.ofRows
private theorem box22002_8_gram1_left_eq : splitChild? row22002Orientation.signs box22002_8_gram1_run0 0 0 1 6 (-163089952817595) false = box22002_8_gram1_left := by decide +kernel

private def box22002_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_8_gram1_run0 0 0 1 6 (-163089952817595) true).map Grid.toRows)
private def box22002_8_gram1_right : Option (Grid 12) := box22002_8_gram1_rightRows.map Grid.ofRows
private theorem box22002_8_gram1_right_eq : splitChild? row22002Orientation.signs box22002_8_gram1_run0 0 0 1 6 (-163089952817595) true = box22002_8_gram1_right := by decide +kernel

private def box22002_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_8_gram1_left.bind (run row22002Orientation.signs 1 0x6510))).map Grid.toRows)
private def box22002_8_gram2_run0 : Option (Grid 12) := box22002_8_gram2_run0Rows.map Grid.ofRows
private theorem box22002_8_gram2_run0_eq : (box22002_8_gram1_left.bind (run row22002Orientation.signs 1 0x6510)) = box22002_8_gram2_run0 := by decide +kernel

private theorem box22002_8_gram2_run : box22002_8_gram1_left.bind (run row22002Orientation.signs 1 0x6510) = box22002_8_gram2_run0 :=
  box22002_8_gram2_run0_eq

def box22002_8_gram2 : Tree 12 := .close 1 0x6510
private theorem box22002_8_gram2_checked : box22002_8_gram2.checkToFrom row22002Orientation.signs (fun _ => false) box22002_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box22002_8_gram2_run (by decide +kernel)

private def box22002_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_8_gram1_right.bind (run row22002Orientation.signs 2 0x82648641))).map Grid.toRows)
private def box22002_8_gram3_run0 : Option (Grid 12) := box22002_8_gram3_run0Rows.map Grid.ofRows
private theorem box22002_8_gram3_run0_eq : (box22002_8_gram1_right.bind (run row22002Orientation.signs 2 0x82648641)) = box22002_8_gram3_run0 := by decide +kernel

private theorem box22002_8_gram3_run : box22002_8_gram1_right.bind (run row22002Orientation.signs 2 0x82648641) = box22002_8_gram3_run0 :=
  box22002_8_gram3_run0_eq

private def box22002_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_8_gram3_run0 0 0 1 2 (85844007696719) false).map Grid.toRows)
private def box22002_8_gram3_left : Option (Grid 12) := box22002_8_gram3_leftRows.map Grid.ofRows
private theorem box22002_8_gram3_left_eq : splitChild? row22002Orientation.signs box22002_8_gram3_run0 0 0 1 2 (85844007696719) false = box22002_8_gram3_left := by decide +kernel

private def box22002_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_8_gram3_run0 0 0 1 2 (85844007696719) true).map Grid.toRows)
private def box22002_8_gram3_right : Option (Grid 12) := box22002_8_gram3_rightRows.map Grid.ofRows
private theorem box22002_8_gram3_right_eq : splitChild? row22002Orientation.signs box22002_8_gram3_run0 0 0 1 2 (85844007696719) true = box22002_8_gram3_right := by decide +kernel

private def box22002_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_8_gram3_left.bind (run row22002Orientation.signs 9 0x825385438243325182415431532143213210))).map Grid.toRows)
private def box22002_8_gram4_run0 : Option (Grid 12) := box22002_8_gram4_run0Rows.map Grid.ofRows
private theorem box22002_8_gram4_run0_eq : (box22002_8_gram3_left.bind (run row22002Orientation.signs 9 0x825385438243325182415431532143213210)) = box22002_8_gram4_run0 := by decide +kernel

private theorem box22002_8_gram4_run : box22002_8_gram3_left.bind (run row22002Orientation.signs 9 0x825385438243325182415431532143213210) = box22002_8_gram4_run0 :=
  box22002_8_gram4_run0_eq

def box22002_8_gram4 : Tree 12 := .close 9 0x825385438243325182415431532143213210
private theorem box22002_8_gram4_checked : box22002_8_gram4.checkToFrom row22002Orientation.signs (fun _ => false) box22002_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box22002_8_gram4_run (by decide +kernel)

private def box22002_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_8_gram3_right.bind (run row22002Orientation.signs 1 0x6021))).map Grid.toRows)
private def box22002_8_gram5_run0 : Option (Grid 12) := box22002_8_gram5_run0Rows.map Grid.ofRows
private theorem box22002_8_gram5_run0_eq : (box22002_8_gram3_right.bind (run row22002Orientation.signs 1 0x6021)) = box22002_8_gram5_run0 := by decide +kernel

private theorem box22002_8_gram5_run : box22002_8_gram3_right.bind (run row22002Orientation.signs 1 0x6021) = box22002_8_gram5_run0 :=
  box22002_8_gram5_run0_eq

def box22002_8_gram5 : Tree 12 := .close 1 0x6021
private theorem box22002_8_gram5_checked : box22002_8_gram5.checkToFrom row22002Orientation.signs (fun _ => false) box22002_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box22002_8_gram5_run (by decide +kernel)

def box22002_8_gram3 : Tree 12 := .split 2 0x82648641 1 2 (85844007696719) box22002_8_gram4 box22002_8_gram5
private theorem box22002_8_gram3_checked : box22002_8_gram3.checkToFrom row22002Orientation.signs (fun _ => false) box22002_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box22002_8_gram3_run box22002_8_gram3_left_eq box22002_8_gram3_right_eq box22002_8_gram4_checked box22002_8_gram5_checked

def box22002_8_gram1 : Tree 12 := .split 11 0x82a321533210215386932130321098b3215363512130 1 6 (-163089952817595) box22002_8_gram2 box22002_8_gram3
private theorem box22002_8_gram1_checked : box22002_8_gram1.checkToFrom row22002Orientation.signs (fun _ => false) box22002_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box22002_8_gram1_run box22002_8_gram1_left_eq box22002_8_gram1_right_eq box22002_8_gram2_checked box22002_8_gram3_checked

private def box22002_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_8_gram0_right.bind (run row22002Orientation.signs 18 0x2130321082a3215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box22002_8_gram6_run0 : Option (Grid 12) := box22002_8_gram6_run0Rows.map Grid.ofRows
private theorem box22002_8_gram6_run0_eq : (box22002_8_gram0_right.bind (run row22002Orientation.signs 18 0x2130321082a3215321303210215321303210215321303210215321303210215321303210)) = box22002_8_gram6_run0 := by decide +kernel

private theorem box22002_8_gram6_run : box22002_8_gram0_right.bind (run row22002Orientation.signs 18 0x2130321082a3215321303210215321303210215321303210215321303210215321303210) = box22002_8_gram6_run0 :=
  box22002_8_gram6_run0_eq

private def box22002_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_8_gram6_run0 0 0 1 6 (-72088758595504) false).map Grid.toRows)
private def box22002_8_gram6_left : Option (Grid 12) := box22002_8_gram6_leftRows.map Grid.ofRows
private theorem box22002_8_gram6_left_eq : splitChild? row22002Orientation.signs box22002_8_gram6_run0 0 0 1 6 (-72088758595504) false = box22002_8_gram6_left := by decide +kernel

private def box22002_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_8_gram6_run0 0 0 1 6 (-72088758595504) true).map Grid.toRows)
private def box22002_8_gram6_right : Option (Grid 12) := box22002_8_gram6_rightRows.map Grid.ofRows
private theorem box22002_8_gram6_right_eq : splitChild? row22002Orientation.signs box22002_8_gram6_run0 0 0 1 6 (-72088758595504) true = box22002_8_gram6_right := by decide +kernel

private theorem box22002_8_gram7_run : box22002_8_gram6_left.bind (run row22002Orientation.signs 0 0x0) = box22002_8_gram6_left :=
  run_from_zero row22002Orientation.signs 0 box22002_8_gram6_left

private def box22002_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_8_gram6_left 0 0 1 2 (85844007696719) false).map Grid.toRows)
private def box22002_8_gram7_left : Option (Grid 12) := box22002_8_gram7_leftRows.map Grid.ofRows
private theorem box22002_8_gram7_left_eq : splitChild? row22002Orientation.signs box22002_8_gram6_left 0 0 1 2 (85844007696719) false = box22002_8_gram7_left := by decide +kernel

private def box22002_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_8_gram6_left 0 0 1 2 (85844007696719) true).map Grid.toRows)
private def box22002_8_gram7_right : Option (Grid 12) := box22002_8_gram7_rightRows.map Grid.ofRows
private theorem box22002_8_gram7_right_eq : splitChild? row22002Orientation.signs box22002_8_gram6_left 0 0 1 2 (85844007696719) true = box22002_8_gram7_right := by decide +kernel

private def box22002_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_8_gram7_left.bind (run row22002Orientation.signs 6 0xa253a543a243543143213210))).map Grid.toRows)
private def box22002_8_gram8_run0 : Option (Grid 12) := box22002_8_gram8_run0Rows.map Grid.ofRows
private theorem box22002_8_gram8_run0_eq : (box22002_8_gram7_left.bind (run row22002Orientation.signs 6 0xa253a543a243543143213210)) = box22002_8_gram8_run0 := by decide +kernel

private theorem box22002_8_gram8_run : box22002_8_gram7_left.bind (run row22002Orientation.signs 6 0xa253a543a243543143213210) = box22002_8_gram8_run0 :=
  box22002_8_gram8_run0_eq

def box22002_8_gram8 : Tree 12 := .close 6 0xa253a543a243543143213210
private theorem box22002_8_gram8_checked : box22002_8_gram8.checkToFrom row22002Orientation.signs (fun _ => false) box22002_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box22002_8_gram8_run (by decide +kernel)

private def box22002_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_8_gram7_right.bind (run row22002Orientation.signs 32 0x32a4a2b3a273b25373a9a3b8b3a8b2a3a3424231432121303210a2734382824173212130732071203210716470648253213074203210706474324051542154324321502121303210))).map Grid.toRows)
private def box22002_8_gram9_run0 : Option (Grid 12) := box22002_8_gram9_run0Rows.map Grid.ofRows
private theorem box22002_8_gram9_run0_eq : (box22002_8_gram7_right.bind (run row22002Orientation.signs 32 0x32a4a2b3a273b25373a9a3b8b3a8b2a3a3424231432121303210a2734382824173212130732071203210716470648253213074203210706474324051542154324321502121303210)) = box22002_8_gram9_run0 := by decide +kernel

private def box22002_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_8_gram9_run0.bind (run row22002Orientation.signs 4 0x32a4a2b3a273b253))).map Grid.toRows)
private def box22002_8_gram9_run32 : Option (Grid 12) := box22002_8_gram9_run32Rows.map Grid.ofRows
private theorem box22002_8_gram9_run32_eq : (box22002_8_gram9_run0.bind (run row22002Orientation.signs 4 0x32a4a2b3a273b253)) = box22002_8_gram9_run32 := by decide +kernel

private theorem box22002_8_gram9_run : box22002_8_gram7_right.bind (run row22002Orientation.signs 36 0x32a4a2b3a273b25373a9a3b8b3a8b2a3a3424231432121303210a2734382824173212130732071203210716470648253213074203210706474324051542154324321502121303210) = box22002_8_gram9_run32 :=
  run_from_eq row22002Orientation.signs 32 4 0x32a4a2b3a273b25373a9a3b8b3a8b2a3a3424231432121303210a2734382824173212130732071203210716470648253213074203210706474324051542154324321502121303210 box22002_8_gram9_run0_eq (box22002_8_gram9_run32_eq)

def box22002_8_gram9 : Tree 12 := .close 36 0x32a4a2b3a273b25373a9a3b8b3a8b2a3a3424231432121303210a2734382824173212130732071203210716470648253213074203210706474324051542154324321502121303210
private theorem box22002_8_gram9_checked : box22002_8_gram9.checkToFrom row22002Orientation.signs (fun _ => false) box22002_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box22002_8_gram9_run (by decide +kernel)

def box22002_8_gram7 : Tree 12 := .split 0 0x0 1 2 (85844007696719) box22002_8_gram8 box22002_8_gram9
private theorem box22002_8_gram7_checked : box22002_8_gram7.checkToFrom row22002Orientation.signs (fun _ => false) box22002_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box22002_8_gram7_run box22002_8_gram7_left_eq box22002_8_gram7_right_eq box22002_8_gram8_checked box22002_8_gram9_checked

private def box22002_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_8_gram6_right.bind (run row22002Orientation.signs 2 0x43616310))).map Grid.toRows)
private def box22002_8_gram10_run0 : Option (Grid 12) := box22002_8_gram10_run0Rows.map Grid.ofRows
private theorem box22002_8_gram10_run0_eq : (box22002_8_gram6_right.bind (run row22002Orientation.signs 2 0x43616310)) = box22002_8_gram10_run0 := by decide +kernel

private theorem box22002_8_gram10_run : box22002_8_gram6_right.bind (run row22002Orientation.signs 2 0x43616310) = box22002_8_gram10_run0 :=
  box22002_8_gram10_run0_eq

private def box22002_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_8_gram10_run0 0 0 1 2 (85844007696719) false).map Grid.toRows)
private def box22002_8_gram10_left : Option (Grid 12) := box22002_8_gram10_leftRows.map Grid.ofRows
private theorem box22002_8_gram10_left_eq : splitChild? row22002Orientation.signs box22002_8_gram10_run0 0 0 1 2 (85844007696719) false = box22002_8_gram10_left := by decide +kernel

private def box22002_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22002Orientation.signs box22002_8_gram10_run0 0 0 1 2 (85844007696719) true).map Grid.toRows)
private def box22002_8_gram10_right : Option (Grid 12) := box22002_8_gram10_rightRows.map Grid.ofRows
private theorem box22002_8_gram10_right_eq : splitChild? row22002Orientation.signs box22002_8_gram10_run0 0 0 1 2 (85844007696719) true = box22002_8_gram10_right := by decide +kernel

private def box22002_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_8_gram10_left.bind (run row22002Orientation.signs 2 0x42313210))).map Grid.toRows)
private def box22002_8_gram11_run0 : Option (Grid 12) := box22002_8_gram11_run0Rows.map Grid.ofRows
private theorem box22002_8_gram11_run0_eq : (box22002_8_gram10_left.bind (run row22002Orientation.signs 2 0x42313210)) = box22002_8_gram11_run0 := by decide +kernel

private theorem box22002_8_gram11_run : box22002_8_gram10_left.bind (run row22002Orientation.signs 2 0x42313210) = box22002_8_gram11_run0 :=
  box22002_8_gram11_run0_eq

def box22002_8_gram11 : Tree 12 := .close 2 0x42313210
private theorem box22002_8_gram11_checked : box22002_8_gram11.checkToFrom row22002Orientation.signs (fun _ => false) box22002_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box22002_8_gram11_run (by decide +kernel)

private def box22002_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22002_8_gram10_right.bind (run row22002Orientation.signs 16 0x64316321432121303210219692a3a27391637362613263416321432121303210))).map Grid.toRows)
private def box22002_8_gram12_run0 : Option (Grid 12) := box22002_8_gram12_run0Rows.map Grid.ofRows
private theorem box22002_8_gram12_run0_eq : (box22002_8_gram10_right.bind (run row22002Orientation.signs 16 0x64316321432121303210219692a3a27391637362613263416321432121303210)) = box22002_8_gram12_run0 := by decide +kernel

private theorem box22002_8_gram12_run : box22002_8_gram10_right.bind (run row22002Orientation.signs 16 0x64316321432121303210219692a3a27391637362613263416321432121303210) = box22002_8_gram12_run0 :=
  box22002_8_gram12_run0_eq

def box22002_8_gram12 : Tree 12 := .close 16 0x64316321432121303210219692a3a27391637362613263416321432121303210
private theorem box22002_8_gram12_checked : box22002_8_gram12.checkToFrom row22002Orientation.signs (fun _ => false) box22002_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box22002_8_gram12_run (by decide +kernel)

def box22002_8_gram10 : Tree 12 := .split 2 0x43616310 1 2 (85844007696719) box22002_8_gram11 box22002_8_gram12
private theorem box22002_8_gram10_checked : box22002_8_gram10.checkToFrom row22002Orientation.signs (fun _ => false) box22002_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box22002_8_gram10_run box22002_8_gram10_left_eq box22002_8_gram10_right_eq box22002_8_gram11_checked box22002_8_gram12_checked

def box22002_8_gram6 : Tree 12 := .split 18 0x2130321082a3215321303210215321303210215321303210215321303210215321303210 1 6 (-72088758595504) box22002_8_gram7 box22002_8_gram10
private theorem box22002_8_gram6_checked : box22002_8_gram6.checkToFrom row22002Orientation.signs (fun _ => false) box22002_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box22002_8_gram6_run box22002_8_gram6_left_eq box22002_8_gram6_right_eq box22002_8_gram7_checked box22002_8_gram10_checked

def box22002_8_gram0 : Tree 12 := .split 16 0x73b9b3a8a3b8b3a873a887b9a3b8b3a898b3a3b8b3a8a3b8a597b3a995b75481 1 6 (-117589355706549) box22002_8_gram1 box22002_8_gram6
private theorem box22002_8_gram0_checked : box22002_8_gram0.checkToFrom row22002Orientation.signs (fun _ => false) box22002_8_start = true :=
  Tree.checkToFrom_split_eq box22002_8_gram0_run box22002_8_gram0_left_eq box22002_8_gram0_right_eq box22002_8_gram1_checked box22002_8_gram6_checked

def box22002_8 : CoherenceTree 12 := .box box22002_8_gram0

theorem box22002_8_checked : box22002_8.withAngles row22002Pattern row22002Orientation.signs row22002Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22002Pattern) (s := row22002Orientation.signs) (cuts := row22002Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box22002_8_gram0)
    box22002_8_start_eq box22002_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

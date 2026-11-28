module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27958Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27958 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27958_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27958Pattern row27958Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box27958_0_start : Option (Grid 12) := box27958_0_startRows.map Grid.ofRows
private theorem box27958_0_start_eq : (some (angleStart row27958Pattern row27958Cuts (203787883138514, 205265626766245))) = box27958_0_start := by decide +kernel

private def box27958_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_0_start.bind (run row27958Orientation.signs 8 0x32102150502121505021a26585718541))).map Grid.toRows)
private def box27958_0_gram0_run0 : Option (Grid 12) := box27958_0_gram0_run0Rows.map Grid.ofRows
private theorem box27958_0_gram0_run0_eq : (box27958_0_start.bind (run row27958Orientation.signs 8 0x32102150502121505021a26585718541)) = box27958_0_gram0_run0 := by decide +kernel

private theorem box27958_0_gram0_run : box27958_0_start.bind (run row27958Orientation.signs 8 0x32102150502121505021a26585718541) = box27958_0_gram0_run0 :=
  box27958_0_gram0_run0_eq

private def box27958_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_0_gram0_run0 0 0 3 7 (106689481765986) false).map Grid.toRows)
private def box27958_0_gram0_left : Option (Grid 12) := box27958_0_gram0_leftRows.map Grid.ofRows
private theorem box27958_0_gram0_left_eq : splitChild? row27958Orientation.signs box27958_0_gram0_run0 0 0 3 7 (106689481765986) false = box27958_0_gram0_left := by decide +kernel

private def box27958_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_0_gram0_run0 0 0 3 7 (106689481765986) true).map Grid.toRows)
private def box27958_0_gram0_right : Option (Grid 12) := box27958_0_gram0_rightRows.map Grid.ofRows
private theorem box27958_0_gram0_right_eq : splitChild? row27958Orientation.signs box27958_0_gram0_run0 0 0 3 7 (106689481765986) true = box27958_0_gram0_right := by decide +kernel

private def box27958_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_0_gram0_left.bind (run row27958Orientation.signs 2 0x73b8b753))).map Grid.toRows)
private def box27958_0_gram1_run0 : Option (Grid 12) := box27958_0_gram1_run0Rows.map Grid.ofRows
private theorem box27958_0_gram1_run0_eq : (box27958_0_gram0_left.bind (run row27958Orientation.signs 2 0x73b8b753)) = box27958_0_gram1_run0 := by decide +kernel

private theorem box27958_0_gram1_run : box27958_0_gram0_left.bind (run row27958Orientation.signs 2 0x73b8b753) = box27958_0_gram1_run0 :=
  box27958_0_gram1_run0_eq

private def box27958_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_0_gram1_run0 0 0 3 7 (70225461381628) false).map Grid.toRows)
private def box27958_0_gram1_left : Option (Grid 12) := box27958_0_gram1_leftRows.map Grid.ofRows
private theorem box27958_0_gram1_left_eq : splitChild? row27958Orientation.signs box27958_0_gram1_run0 0 0 3 7 (70225461381628) false = box27958_0_gram1_left := by decide +kernel

private def box27958_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27958Orientation.signs box27958_0_gram1_run0 0 0 3 7 (70225461381628) true).map Grid.toRows)
private def box27958_0_gram1_right : Option (Grid 12) := box27958_0_gram1_rightRows.map Grid.ofRows
private theorem box27958_0_gram1_right_eq : splitChild? row27958Orientation.signs box27958_0_gram1_run0 0 0 3 7 (70225461381628) true = box27958_0_gram1_right := by decide +kernel

private def box27958_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_0_gram1_left.bind (run row27958Orientation.signs 5 0xb38773b5b783b7535371))).map Grid.toRows)
private def box27958_0_gram2_run0 : Option (Grid 12) := box27958_0_gram2_run0Rows.map Grid.ofRows
private theorem box27958_0_gram2_run0_eq : (box27958_0_gram1_left.bind (run row27958Orientation.signs 5 0xb38773b5b783b7535371)) = box27958_0_gram2_run0 := by decide +kernel

private theorem box27958_0_gram2_run : box27958_0_gram1_left.bind (run row27958Orientation.signs 5 0xb38773b5b783b7535371) = box27958_0_gram2_run0 :=
  box27958_0_gram2_run0_eq

def box27958_0_gram2 : Tree 12 := .close 5 0xb38773b5b783b7535371
private theorem box27958_0_gram2_checked : box27958_0_gram2.checkToFrom row27958Orientation.signs (fun _ => false) box27958_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27958_0_gram2_run (by decide +kernel)

private def box27958_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_0_gram1_right.bind (run row27958Orientation.signs 23 0xa532327153412130a2b632a5a3959573ba53b253a253a3524371327095b8a2b643759783b973ba53b25353717031))).map Grid.toRows)
private def box27958_0_gram3_run0 : Option (Grid 12) := box27958_0_gram3_run0Rows.map Grid.ofRows
private theorem box27958_0_gram3_run0_eq : (box27958_0_gram1_right.bind (run row27958Orientation.signs 23 0xa532327153412130a2b632a5a3959573ba53b253a253a3524371327095b8a2b643759783b973ba53b25353717031)) = box27958_0_gram3_run0 := by decide +kernel

private theorem box27958_0_gram3_run : box27958_0_gram1_right.bind (run row27958Orientation.signs 23 0xa532327153412130a2b632a5a3959573ba53b253a253a3524371327095b8a2b643759783b973ba53b25353717031) = box27958_0_gram3_run0 :=
  box27958_0_gram3_run0_eq

def box27958_0_gram3 : Tree 12 := .close 23 0xa532327153412130a2b632a5a3959573ba53b253a253a3524371327095b8a2b643759783b973ba53b25353717031
private theorem box27958_0_gram3_checked : box27958_0_gram3.checkToFrom row27958Orientation.signs (fun _ => false) box27958_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27958_0_gram3_run (by decide +kernel)

def box27958_0_gram1 : Tree 12 := .split 2 0x73b8b753 3 7 (70225461381628) box27958_0_gram2 box27958_0_gram3
private theorem box27958_0_gram1_checked : box27958_0_gram1.checkToFrom row27958Orientation.signs (fun _ => false) box27958_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27958_0_gram1_run box27958_0_gram1_left_eq box27958_0_gram1_right_eq box27958_0_gram2_checked box27958_0_gram3_checked

private def box27958_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_0_gram0_right.bind (run row27958Orientation.signs 32 0xb1a2ba82ba62b152a281b27182715271b751b721213021a83287a2b6b2a682a5b1758175a284a18452b3a893ba53b25385b253b2ba62b352a352a152b132a281b721a398a2b6b2a6a284a184a893ba53b253a352b152a152b132a2813210a398a2b6b2a6a284a184a893ba53b253a253a352a15282714271732121303210a398a2b6a893ba53b253a253a35221303210a398a2b6a893ba53b253a253a35221303210a398a893a253a35221303210a398a893a253a35221303210425121303271))).map Grid.toRows)
private def box27958_0_gram4_run0 : Option (Grid 12) := box27958_0_gram4_run0Rows.map Grid.ofRows
private theorem box27958_0_gram4_run0_eq : (box27958_0_gram0_right.bind (run row27958Orientation.signs 32 0xb1a2ba82ba62b152a281b27182715271b751b721213021a83287a2b6b2a682a5b1758175a284a18452b3a893ba53b25385b253b2ba62b352a352a152b132a281b721a398a2b6b2a6a284a184a893ba53b253a352b152a152b132a2813210a398a2b6b2a6a284a184a893ba53b253a253a352a15282714271732121303210a398a2b6a893ba53b253a253a35221303210a398a2b6a893ba53b253a253a35221303210a398a893a253a35221303210a398a893a253a35221303210425121303271)) = box27958_0_gram4_run0 := by decide +kernel

private def box27958_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_0_gram4_run0.bind (run row27958Orientation.signs 32 0xb1a2ba82ba62b152a281b27182715271b751b721213021a83287a2b6b2a682a5b1758175a284a18452b3a893ba53b25385b253b2ba62b352a352a152b132a281b721a398a2b6b2a6a284a184a893ba53b253a352b152a152b132a2813210a398a2b6b2a6a284a184a893ba53b253a253a352a15282714271732121303210a398))).map Grid.toRows)
private def box27958_0_gram4_run32 : Option (Grid 12) := box27958_0_gram4_run32Rows.map Grid.ofRows
private theorem box27958_0_gram4_run32_eq : (box27958_0_gram4_run0.bind (run row27958Orientation.signs 32 0xb1a2ba82ba62b152a281b27182715271b751b721213021a83287a2b6b2a682a5b1758175a284a18452b3a893ba53b25385b253b2ba62b352a352a152b132a281b721a398a2b6b2a6a284a184a893ba53b253a352b152a152b132a2813210a398a2b6b2a6a284a184a893ba53b253a253a352a15282714271732121303210a398)) = box27958_0_gram4_run32 := by decide +kernel

private def box27958_0_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27958_0_gram4_run32.bind (run row27958Orientation.signs 32 0xb1a2ba82ba62b152a281b27182715271b751b721213021a83287a2b6b2a682a5b1758175a284a18452b3a893ba53b25385b253b2ba62b352a352a152b132a281))).map Grid.toRows)
private def box27958_0_gram4_run64 : Option (Grid 12) := box27958_0_gram4_run64Rows.map Grid.ofRows
private theorem box27958_0_gram4_run64_eq : (box27958_0_gram4_run32.bind (run row27958Orientation.signs 32 0xb1a2ba82ba62b152a281b27182715271b751b721213021a83287a2b6b2a682a5b1758175a284a18452b3a893ba53b25385b253b2ba62b352a352a152b132a281)) = box27958_0_gram4_run64 := by decide +kernel

private theorem box27958_0_gram4_run : box27958_0_gram0_right.bind (run row27958Orientation.signs 96 0xb1a2ba82ba62b152a281b27182715271b751b721213021a83287a2b6b2a682a5b1758175a284a18452b3a893ba53b25385b253b2ba62b352a352a152b132a281b721a398a2b6b2a6a284a184a893ba53b253a352b152a152b132a2813210a398a2b6b2a6a284a184a893ba53b253a253a352a15282714271732121303210a398a2b6a893ba53b253a253a35221303210a398a2b6a893ba53b253a253a35221303210a398a893a253a35221303210a398a893a253a35221303210425121303271) = box27958_0_gram4_run64 :=
  run_from_eq row27958Orientation.signs 32 64 0xb1a2ba82ba62b152a281b27182715271b751b721213021a83287a2b6b2a682a5b1758175a284a18452b3a893ba53b25385b253b2ba62b352a352a152b132a281b721a398a2b6b2a6a284a184a893ba53b253a352b152a152b132a2813210a398a2b6b2a6a284a184a893ba53b253a253a352a15282714271732121303210a398a2b6a893ba53b253a253a35221303210a398a2b6a893ba53b253a253a35221303210a398a893a253a35221303210a398a893a253a35221303210425121303271 box27958_0_gram4_run0_eq (run_from_eq row27958Orientation.signs 32 32 0xb1a2ba82ba62b152a281b27182715271b751b721213021a83287a2b6b2a682a5b1758175a284a18452b3a893ba53b25385b253b2ba62b352a352a152b132a281b721a398a2b6b2a6a284a184a893ba53b253a352b152a152b132a2813210a398a2b6b2a6a284a184a893ba53b253a253a352a15282714271732121303210a398 box27958_0_gram4_run32_eq (box27958_0_gram4_run64_eq))

def box27958_0_gram4 : Tree 12 := .close 96 0xb1a2ba82ba62b152a281b27182715271b751b721213021a83287a2b6b2a682a5b1758175a284a18452b3a893ba53b25385b253b2ba62b352a352a152b132a281b721a398a2b6b2a6a284a184a893ba53b253a352b152a152b132a2813210a398a2b6b2a6a284a184a893ba53b253a253a352a15282714271732121303210a398a2b6a893ba53b253a253a35221303210a398a2b6a893ba53b253a253a35221303210a398a893a253a35221303210a398a893a253a35221303210425121303271
private theorem box27958_0_gram4_checked : box27958_0_gram4.checkToFrom row27958Orientation.signs (fun _ => false) box27958_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box27958_0_gram4_run (by decide +kernel)

def box27958_0_gram0 : Tree 12 := .split 8 0x32102150502121505021a26585718541 3 7 (106689481765986) box27958_0_gram1 box27958_0_gram4
private theorem box27958_0_gram0_checked : box27958_0_gram0.checkToFrom row27958Orientation.signs (fun _ => false) box27958_0_start = true :=
  Tree.checkToFrom_split_eq box27958_0_gram0_run box27958_0_gram0_left_eq box27958_0_gram0_right_eq box27958_0_gram1_checked box27958_0_gram4_checked

def box27958_0 : CoherenceTree 12 := .box box27958_0_gram0

theorem box27958_0_checked : box27958_0.withAngles row27958Pattern row27958Orientation.signs row27958Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27958Pattern) (s := row27958Orientation.signs) (cuts := row27958Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box27958_0_gram0)
    box27958_0_start_eq box27958_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11384 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11384_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11384Pattern row11384Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11384_5_start : Option (Grid 12) := box11384_5_startRows.map Grid.ofRows
private theorem box11384_5_start_eq : (some (angleStart row11384Pattern row11384Cuts (205635062673177, 206004498580110))) = box11384_5_start := by decide +kernel

private def box11384_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_5_start.bind (run row11384Orientation.signs 32 0x6072507270814031213064b853b8b3984398a376a2763276984391438143763243983276b384b184b4936183b083984381437632b39843983276763232769843763243813270))).map Grid.toRows)
private def box11384_5_gram0_run0 : Option (Grid 12) := box11384_5_gram0_run0Rows.map Grid.ofRows
private theorem box11384_5_gram0_run0_eq : (box11384_5_start.bind (run row11384Orientation.signs 32 0x6072507270814031213064b853b8b3984398a376a2763276984391438143763243983276b384b184b4936183b083984381437632b39843983276763232769843763243813270)) = box11384_5_gram0_run0 := by decide +kernel

private def box11384_5_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_5_gram0_run0.bind (run row11384Orientation.signs 3 0x607250727081))).map Grid.toRows)
private def box11384_5_gram0_run32 : Option (Grid 12) := box11384_5_gram0_run32Rows.map Grid.ofRows
private theorem box11384_5_gram0_run32_eq : (box11384_5_gram0_run0.bind (run row11384Orientation.signs 3 0x607250727081)) = box11384_5_gram0_run32 := by decide +kernel

private theorem box11384_5_gram0_run : box11384_5_start.bind (run row11384Orientation.signs 35 0x6072507270814031213064b853b8b3984398a376a2763276984391438143763243983276b384b184b4936183b083984381437632b39843983276763232769843763243813270) = box11384_5_gram0_run32 :=
  run_from_eq row11384Orientation.signs 32 3 0x6072507270814031213064b853b8b3984398a376a2763276984391438143763243983276b384b184b4936183b083984381437632b39843983276763232769843763243813270 box11384_5_gram0_run0_eq (box11384_5_gram0_run32_eq)

private def box11384_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_5_gram0_run32 0 0 0 5 (109682542618580) false).map Grid.toRows)
private def box11384_5_gram0_left : Option (Grid 12) := box11384_5_gram0_leftRows.map Grid.ofRows
private theorem box11384_5_gram0_left_eq : splitChild? row11384Orientation.signs box11384_5_gram0_run32 0 0 0 5 (109682542618580) false = box11384_5_gram0_left := by decide +kernel

private def box11384_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_5_gram0_run32 0 0 0 5 (109682542618580) true).map Grid.toRows)
private def box11384_5_gram0_right : Option (Grid 12) := box11384_5_gram0_rightRows.map Grid.ofRows
private theorem box11384_5_gram0_right_eq : splitChild? row11384Orientation.signs box11384_5_gram0_run32 0 0 0 5 (109682542618580) true = box11384_5_gram0_right := by decide +kernel

private theorem box11384_5_gram1_run : box11384_5_gram0_left.bind (run row11384Orientation.signs 0 0x0) = box11384_5_gram0_left :=
  run_from_zero row11384Orientation.signs 0 box11384_5_gram0_left

private def box11384_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_5_gram0_left 0 0 3 5 (-122818899702270) false).map Grid.toRows)
private def box11384_5_gram1_left : Option (Grid 12) := box11384_5_gram1_leftRows.map Grid.ofRows
private theorem box11384_5_gram1_left_eq : splitChild? row11384Orientation.signs box11384_5_gram0_left 0 0 3 5 (-122818899702270) false = box11384_5_gram1_left := by decide +kernel

private def box11384_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_5_gram0_left 0 0 3 5 (-122818899702270) true).map Grid.toRows)
private def box11384_5_gram1_right : Option (Grid 12) := box11384_5_gram1_rightRows.map Grid.ofRows
private theorem box11384_5_gram1_right_eq : splitChild? row11384Orientation.signs box11384_5_gram0_left 0 0 3 5 (-122818899702270) true = box11384_5_gram1_right := by decide +kernel

private def box11384_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_5_gram1_left.bind (run row11384Orientation.signs 32 0x9264649342939263964396326432324121304320421096ba92a3b6439243a932643232414031213043204210b4989243645265323241403121304320321092a79254425321539543))).map Grid.toRows)
private def box11384_5_gram2_run0 : Option (Grid 12) := box11384_5_gram2_run0Rows.map Grid.ofRows
private theorem box11384_5_gram2_run0_eq : (box11384_5_gram1_left.bind (run row11384Orientation.signs 32 0x9264649342939263964396326432324121304320421096ba92a3b6439243a932643232414031213043204210b4989243645265323241403121304320321092a79254425321539543)) = box11384_5_gram2_run0 := by decide +kernel

private def box11384_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_5_gram2_run0.bind (run row11384Orientation.signs 4 0x9264649342939263))).map Grid.toRows)
private def box11384_5_gram2_run32 : Option (Grid 12) := box11384_5_gram2_run32Rows.map Grid.ofRows
private theorem box11384_5_gram2_run32_eq : (box11384_5_gram2_run0.bind (run row11384Orientation.signs 4 0x9264649342939263)) = box11384_5_gram2_run32 := by decide +kernel

private theorem box11384_5_gram2_run : box11384_5_gram1_left.bind (run row11384Orientation.signs 36 0x9264649342939263964396326432324121304320421096ba92a3b6439243a932643232414031213043204210b4989243645265323241403121304320321092a79254425321539543) = box11384_5_gram2_run32 :=
  run_from_eq row11384Orientation.signs 32 4 0x9264649342939263964396326432324121304320421096ba92a3b6439243a932643232414031213043204210b4989243645265323241403121304320321092a79254425321539543 box11384_5_gram2_run0_eq (box11384_5_gram2_run32_eq)

def box11384_5_gram2 : Tree 12 := .close 36 0x9264649342939263964396326432324121304320421096ba92a3b6439243a932643232414031213043204210b4989243645265323241403121304320321092a79254425321539543
private theorem box11384_5_gram2_checked : box11384_5_gram2.checkToFrom row11384Orientation.signs (fun _ => false) box11384_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box11384_5_gram2_run (by decide +kernel)

private def box11384_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_5_gram1_right.bind (run row11384Orientation.signs 32 0xb17270814031749843989687b2a69876b2a5925465b364939563875342539143814353b8b39843988796987696ba92a7a263a9539687b385a37565b3b783958365738753b653))).map Grid.toRows)
private def box11384_5_gram3_run0 : Option (Grid 12) := box11384_5_gram3_run0Rows.map Grid.ofRows
private theorem box11384_5_gram3_run0_eq : (box11384_5_gram1_right.bind (run row11384Orientation.signs 32 0xb17270814031749843989687b2a69876b2a5925465b364939563875342539143814353b8b39843988796987696ba92a7a263a9539687b385a37565b3b783958365738753b653)) = box11384_5_gram3_run0 := by decide +kernel

private def box11384_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_5_gram3_run0.bind (run row11384Orientation.signs 3 0xb17270814031))).map Grid.toRows)
private def box11384_5_gram3_run32 : Option (Grid 12) := box11384_5_gram3_run32Rows.map Grid.ofRows
private theorem box11384_5_gram3_run32_eq : (box11384_5_gram3_run0.bind (run row11384Orientation.signs 3 0xb17270814031)) = box11384_5_gram3_run32 := by decide +kernel

private theorem box11384_5_gram3_run : box11384_5_gram1_right.bind (run row11384Orientation.signs 35 0xb17270814031749843989687b2a69876b2a5925465b364939563875342539143814353b8b39843988796987696ba92a7a263a9539687b385a37565b3b783958365738753b653) = box11384_5_gram3_run32 :=
  run_from_eq row11384Orientation.signs 32 3 0xb17270814031749843989687b2a69876b2a5925465b364939563875342539143814353b8b39843988796987696ba92a7a263a9539687b385a37565b3b783958365738753b653 box11384_5_gram3_run0_eq (box11384_5_gram3_run32_eq)

private def box11384_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_5_gram3_run32 0 0 0 5 (64333048428133) false).map Grid.toRows)
private def box11384_5_gram3_left : Option (Grid 12) := box11384_5_gram3_leftRows.map Grid.ofRows
private theorem box11384_5_gram3_left_eq : splitChild? row11384Orientation.signs box11384_5_gram3_run32 0 0 0 5 (64333048428133) false = box11384_5_gram3_left := by decide +kernel

private def box11384_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_5_gram3_run32 0 0 0 5 (64333048428133) true).map Grid.toRows)
private def box11384_5_gram3_right : Option (Grid 12) := box11384_5_gram3_rightRows.map Grid.ofRows
private theorem box11384_5_gram3_right_eq : splitChild? row11384Orientation.signs box11384_5_gram3_run32 0 0 0 5 (64333048428133) true = box11384_5_gram3_right := by decide +kernel

private def box11384_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_5_gram3_left.bind (run row11384Orientation.signs 32 0x91639143439261529341213043204210321061b8429781969286918698767285519492548293429395639263426381636452615276326532b13282712130321061b891868163615221505120))).map Grid.toRows)
private def box11384_5_gram4_run0 : Option (Grid 12) := box11384_5_gram4_run0Rows.map Grid.ofRows
private theorem box11384_5_gram4_run0_eq : (box11384_5_gram3_left.bind (run row11384Orientation.signs 32 0x91639143439261529341213043204210321061b8429781969286918698767285519492548293429395639263426381636452615276326532b13282712130321061b891868163615221505120)) = box11384_5_gram4_run0 := by decide +kernel

private def box11384_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_5_gram4_run0.bind (run row11384Orientation.signs 6 0x916391434392615293412130))).map Grid.toRows)
private def box11384_5_gram4_run32 : Option (Grid 12) := box11384_5_gram4_run32Rows.map Grid.ofRows
private theorem box11384_5_gram4_run32_eq : (box11384_5_gram4_run0.bind (run row11384Orientation.signs 6 0x916391434392615293412130)) = box11384_5_gram4_run32 := by decide +kernel

private theorem box11384_5_gram4_run : box11384_5_gram3_left.bind (run row11384Orientation.signs 38 0x91639143439261529341213043204210321061b8429781969286918698767285519492548293429395639263426381636452615276326532b13282712130321061b891868163615221505120) = box11384_5_gram4_run32 :=
  run_from_eq row11384Orientation.signs 32 6 0x91639143439261529341213043204210321061b8429781969286918698767285519492548293429395639263426381636452615276326532b13282712130321061b891868163615221505120 box11384_5_gram4_run0_eq (box11384_5_gram4_run32_eq)

def box11384_5_gram4 : Tree 12 := .close 38 0x91639143439261529341213043204210321061b8429781969286918698767285519492548293429395639263426381636452615276326532b13282712130321061b891868163615221505120
private theorem box11384_5_gram4_checked : box11384_5_gram4.checkToFrom row11384Orientation.signs (fun _ => false) box11384_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box11384_5_gram4_run (by decide +kernel)

private def box11384_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_5_gram3_right.bind (run row11384Orientation.signs 7 0x6097709690869054907370626052))).map Grid.toRows)
private def box11384_5_gram5_run0 : Option (Grid 12) := box11384_5_gram5_run0Rows.map Grid.ofRows
private theorem box11384_5_gram5_run0_eq : (box11384_5_gram3_right.bind (run row11384Orientation.signs 7 0x6097709690869054907370626052)) = box11384_5_gram5_run0 := by decide +kernel

private theorem box11384_5_gram5_run : box11384_5_gram3_right.bind (run row11384Orientation.signs 7 0x6097709690869054907370626052) = box11384_5_gram5_run0 :=
  box11384_5_gram5_run0_eq

def box11384_5_gram5 : Tree 12 := .close 7 0x6097709690869054907370626052
private theorem box11384_5_gram5_checked : box11384_5_gram5.checkToFrom row11384Orientation.signs (fun _ => false) box11384_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box11384_5_gram5_run (by decide +kernel)

def box11384_5_gram3 : Tree 12 := .split 35 0xb17270814031749843989687b2a69876b2a5925465b364939563875342539143814353b8b39843988796987696ba92a7a263a9539687b385a37565b3b783958365738753b653 0 5 (64333048428133) box11384_5_gram4 box11384_5_gram5
private theorem box11384_5_gram3_checked : box11384_5_gram3.checkToFrom row11384Orientation.signs (fun _ => false) box11384_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box11384_5_gram3_run box11384_5_gram3_left_eq box11384_5_gram3_right_eq box11384_5_gram4_checked box11384_5_gram5_checked

def box11384_5_gram1 : Tree 12 := .split 0 0x0 3 5 (-122818899702270) box11384_5_gram2 box11384_5_gram3
private theorem box11384_5_gram1_checked : box11384_5_gram1.checkToFrom row11384Orientation.signs (fun _ => false) box11384_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11384_5_gram1_run box11384_5_gram1_left_eq box11384_5_gram1_right_eq box11384_5_gram2_checked box11384_5_gram3_checked

private def box11384_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_5_gram0_right.bind (run row11384Orientation.signs 32 0x905440939583956390635062605265719041603140319180817061305310431096ba60b890a7a987b687968770b5b785b085a07590845084905465b395834053a0626052658087505310))).map Grid.toRows)
private def box11384_5_gram6_run0 : Option (Grid 12) := box11384_5_gram6_run0Rows.map Grid.ofRows
private theorem box11384_5_gram6_run0_eq : (box11384_5_gram0_right.bind (run row11384Orientation.signs 32 0x905440939583956390635062605265719041603140319180817061305310431096ba60b890a7a987b687968770b5b785b085a07590845084905465b395834053a0626052658087505310)) = box11384_5_gram6_run0 := by decide +kernel

private def box11384_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_5_gram6_run0.bind (run row11384Orientation.signs 5 0x90544093958395639063))).map Grid.toRows)
private def box11384_5_gram6_run32 : Option (Grid 12) := box11384_5_gram6_run32Rows.map Grid.ofRows
private theorem box11384_5_gram6_run32_eq : (box11384_5_gram6_run0.bind (run row11384Orientation.signs 5 0x90544093958395639063)) = box11384_5_gram6_run32 := by decide +kernel

private theorem box11384_5_gram6_run : box11384_5_gram0_right.bind (run row11384Orientation.signs 37 0x905440939583956390635062605265719041603140319180817061305310431096ba60b890a7a987b687968770b5b785b085a07590845084905465b395834053a0626052658087505310) = box11384_5_gram6_run32 :=
  run_from_eq row11384Orientation.signs 32 5 0x905440939583956390635062605265719041603140319180817061305310431096ba60b890a7a987b687968770b5b785b085a07590845084905465b395834053a0626052658087505310 box11384_5_gram6_run0_eq (box11384_5_gram6_run32_eq)

def box11384_5_gram6 : Tree 12 := .close 37 0x905440939583956390635062605265719041603140319180817061305310431096ba60b890a7a987b687968770b5b785b085a07590845084905465b395834053a0626052658087505310
private theorem box11384_5_gram6_checked : box11384_5_gram6.checkToFrom row11384Orientation.signs (fun _ => false) box11384_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box11384_5_gram6_run (by decide +kernel)

def box11384_5_gram0 : Tree 12 := .split 35 0x6072507270814031213064b853b8b3984398a376a2763276984391438143763243983276b384b184b4936183b083984381437632b39843983276763232769843763243813270 0 5 (109682542618580) box11384_5_gram1 box11384_5_gram6
private theorem box11384_5_gram0_checked : box11384_5_gram0.checkToFrom row11384Orientation.signs (fun _ => false) box11384_5_start = true :=
  Tree.checkToFrom_split_eq box11384_5_gram0_run box11384_5_gram0_left_eq box11384_5_gram0_right_eq box11384_5_gram1_checked box11384_5_gram6_checked

def box11384_5 : CoherenceTree 12 := .box box11384_5_gram0

theorem box11384_5_checked : box11384_5.withAngles row11384Pattern row11384Orientation.signs row11384Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11384Pattern) (s := row11384Orientation.signs) (cuts := row11384Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11384_5_gram0)
    box11384_5_start_eq box11384_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

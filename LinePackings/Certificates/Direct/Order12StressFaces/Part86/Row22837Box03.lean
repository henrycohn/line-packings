module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22837Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22837 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22837_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22837Pattern row22837Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box22837_3_start : Option (Grid 12) := box22837_3_startRows.map Grid.ofRows
private theorem box22837_3_start_eq : (some (angleStart row22837Pattern row22837Cuts (206743370393976, 207482242207841))) = box22837_3_start := by decide +kernel

private def box22837_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_3_start.bind (run row22837Orientation.signs 21 0xb4a15031502121303210b17571a4a18421535371213032105487a1878694718421534381853164902130))).map Grid.toRows)
private def box22837_3_gram0_run0 : Option (Grid 12) := box22837_3_gram0_run0Rows.map Grid.ofRows
private theorem box22837_3_gram0_run0_eq : (box22837_3_start.bind (run row22837Orientation.signs 21 0xb4a15031502121303210b17571a4a18421535371213032105487a1878694718421534381853164902130)) = box22837_3_gram0_run0 := by decide +kernel

private theorem box22837_3_gram0_run : box22837_3_start.bind (run row22837Orientation.signs 21 0xb4a15031502121303210b17571a4a18421535371213032105487a1878694718421534381853164902130) = box22837_3_gram0_run0 :=
  box22837_3_gram0_run0_eq

private def box22837_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_3_gram0_run0 0 0 3 4 (114611656131078) false).map Grid.toRows)
private def box22837_3_gram0_left : Option (Grid 12) := box22837_3_gram0_leftRows.map Grid.ofRows
private theorem box22837_3_gram0_left_eq : splitChild? row22837Orientation.signs box22837_3_gram0_run0 0 0 3 4 (114611656131078) false = box22837_3_gram0_left := by decide +kernel

private def box22837_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_3_gram0_run0 0 0 3 4 (114611656131078) true).map Grid.toRows)
private def box22837_3_gram0_right : Option (Grid 12) := box22837_3_gram0_rightRows.map Grid.ofRows
private theorem box22837_3_gram0_right_eq : splitChild? row22837Orientation.signs box22837_3_gram0_run0 0 0 3 4 (114611656131078) true = box22837_3_gram0_right := by decide +kernel

private def box22837_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_3_gram0_left.bind (run row22837Orientation.signs 21 0x54b6b47676b564b5b4757684758465848674857486545483854343515341864065405487857485415431))).map Grid.toRows)
private def box22837_3_gram1_run0 : Option (Grid 12) := box22837_3_gram1_run0Rows.map Grid.ofRows
private theorem box22837_3_gram1_run0_eq : (box22837_3_gram0_left.bind (run row22837Orientation.signs 21 0x54b6b47676b564b5b4757684758465848674857486545483854343515341864065405487857485415431)) = box22837_3_gram1_run0 := by decide +kernel

private theorem box22837_3_gram1_run : box22837_3_gram0_left.bind (run row22837Orientation.signs 21 0x54b6b47676b564b5b4757684758465848674857486545483854343515341864065405487857485415431) = box22837_3_gram1_run0 :=
  box22837_3_gram1_run0_eq

def box22837_3_gram1 : Tree 12 := .close 21 0x54b6b47676b564b5b4757684758465848674857486545483854343515341864065405487857485415431
private theorem box22837_3_gram1_checked : box22837_3_gram1.checkToFrom row22837Orientation.signs (fun _ => false) box22837_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box22837_3_gram1_run (by decide +kernel)

private def box22837_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_3_gram0_right.bind (run row22837Orientation.signs 16 0xb8713210b1752153753221303210215364902130321073842153403121303210))).map Grid.toRows)
private def box22837_3_gram2_run0 : Option (Grid 12) := box22837_3_gram2_run0Rows.map Grid.ofRows
private theorem box22837_3_gram2_run0_eq : (box22837_3_gram0_right.bind (run row22837Orientation.signs 16 0xb8713210b1752153753221303210215364902130321073842153403121303210)) = box22837_3_gram2_run0 := by decide +kernel

private theorem box22837_3_gram2_run : box22837_3_gram0_right.bind (run row22837Orientation.signs 16 0xb8713210b1752153753221303210215364902130321073842153403121303210) = box22837_3_gram2_run0 :=
  box22837_3_gram2_run0_eq

private def box22837_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_3_gram2_run0 0 0 3 4 (144732384091963) false).map Grid.toRows)
private def box22837_3_gram2_left : Option (Grid 12) := box22837_3_gram2_leftRows.map Grid.ofRows
private theorem box22837_3_gram2_left_eq : splitChild? row22837Orientation.signs box22837_3_gram2_run0 0 0 3 4 (144732384091963) false = box22837_3_gram2_left := by decide +kernel

private def box22837_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22837Orientation.signs box22837_3_gram2_run0 0 0 3 4 (144732384091963) true).map Grid.toRows)
private def box22837_3_gram2_right : Option (Grid 12) := box22837_3_gram2_rightRows.map Grid.ofRows
private theorem box22837_3_gram2_right_eq : splitChild? row22837Orientation.signs box22837_3_gram2_run0 0 0 3 4 (144732384091963) true = box22837_3_gram2_right := by decide +kernel

private def box22837_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_3_gram2_left.bind (run row22837Orientation.signs 32 0xb0a4b064a06260526571b051b4a06490b460b1a47684b0846052b8716571b05186417621b46065b761b7b1767684b0846193b061b0518641634165bab4a861b7b17676846193a640634086ba63ba61bab3a9b9a6b375b175a67475326490a940a6407384a08491438043a532b341a341a0414031))).map Grid.toRows)
private def box22837_3_gram3_run0 : Option (Grid 12) := box22837_3_gram3_run0Rows.map Grid.ofRows
private theorem box22837_3_gram3_run0_eq : (box22837_3_gram2_left.bind (run row22837Orientation.signs 32 0xb0a4b064a06260526571b051b4a06490b460b1a47684b0846052b8716571b05186417621b46065b761b7b1767684b0846193b061b0518641634165bab4a861b7b17676846193a640634086ba63ba61bab3a9b9a6b375b175a67475326490a940a6407384a08491438043a532b341a341a0414031)) = box22837_3_gram3_run0 := by decide +kernel

private def box22837_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_3_gram3_run0.bind (run row22837Orientation.signs 26 0xb0a4b064a06260526571b051b4a06490b460b1a47684b0846052b8716571b05186417621b46065b761b7b1767684b0846193b061))).map Grid.toRows)
private def box22837_3_gram3_run32 : Option (Grid 12) := box22837_3_gram3_run32Rows.map Grid.ofRows
private theorem box22837_3_gram3_run32_eq : (box22837_3_gram3_run0.bind (run row22837Orientation.signs 26 0xb0a4b064a06260526571b051b4a06490b460b1a47684b0846052b8716571b05186417621b46065b761b7b1767684b0846193b061)) = box22837_3_gram3_run32 := by decide +kernel

private theorem box22837_3_gram3_run : box22837_3_gram2_left.bind (run row22837Orientation.signs 58 0xb0a4b064a06260526571b051b4a06490b460b1a47684b0846052b8716571b05186417621b46065b761b7b1767684b0846193b061b0518641634165bab4a861b7b17676846193a640634086ba63ba61bab3a9b9a6b375b175a67475326490a940a6407384a08491438043a532b341a341a0414031) = box22837_3_gram3_run32 :=
  run_from_eq row22837Orientation.signs 32 26 0xb0a4b064a06260526571b051b4a06490b460b1a47684b0846052b8716571b05186417621b46065b761b7b1767684b0846193b061b0518641634165bab4a861b7b17676846193a640634086ba63ba61bab3a9b9a6b375b175a67475326490a940a6407384a08491438043a532b341a341a0414031 box22837_3_gram3_run0_eq (box22837_3_gram3_run32_eq)

def box22837_3_gram3 : Tree 12 := .close 58 0xb0a4b064a06260526571b051b4a06490b460b1a47684b0846052b8716571b05186417621b46065b761b7b1767684b0846193b061b0518641634165bab4a861b7b17676846193a640634086ba63ba61bab3a9b9a6b375b175a67475326490a940a6407384a08491438043a532b341a341a0414031
private theorem box22837_3_gram3_checked : box22837_3_gram3.checkToFrom row22837Orientation.signs (fun _ => false) box22837_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box22837_3_gram3_run (by decide +kernel)

private def box22837_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22837_3_gram2_right.bind (run row22837Orientation.signs 1 0x8043))).map Grid.toRows)
private def box22837_3_gram4_run0 : Option (Grid 12) := box22837_3_gram4_run0Rows.map Grid.ofRows
private theorem box22837_3_gram4_run0_eq : (box22837_3_gram2_right.bind (run row22837Orientation.signs 1 0x8043)) = box22837_3_gram4_run0 := by decide +kernel

private theorem box22837_3_gram4_run : box22837_3_gram2_right.bind (run row22837Orientation.signs 1 0x8043) = box22837_3_gram4_run0 :=
  box22837_3_gram4_run0_eq

def box22837_3_gram4 : Tree 12 := .close 1 0x8043
private theorem box22837_3_gram4_checked : box22837_3_gram4.checkToFrom row22837Orientation.signs (fun _ => false) box22837_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box22837_3_gram4_run (by decide +kernel)

def box22837_3_gram2 : Tree 12 := .split 16 0xb8713210b1752153753221303210215364902130321073842153403121303210 3 4 (144732384091963) box22837_3_gram3 box22837_3_gram4
private theorem box22837_3_gram2_checked : box22837_3_gram2.checkToFrom row22837Orientation.signs (fun _ => false) box22837_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box22837_3_gram2_run box22837_3_gram2_left_eq box22837_3_gram2_right_eq box22837_3_gram3_checked box22837_3_gram4_checked

def box22837_3_gram0 : Tree 12 := .split 21 0xb4a15031502121303210b17571a4a18421535371213032105487a1878694718421534381853164902130 3 4 (114611656131078) box22837_3_gram1 box22837_3_gram2
private theorem box22837_3_gram0_checked : box22837_3_gram0.checkToFrom row22837Orientation.signs (fun _ => false) box22837_3_start = true :=
  Tree.checkToFrom_split_eq box22837_3_gram0_run box22837_3_gram0_left_eq box22837_3_gram0_right_eq box22837_3_gram1_checked box22837_3_gram2_checked

def box22837_3 : CoherenceTree 12 := .box box22837_3_gram0

theorem box22837_3_checked : box22837_3.withAngles row22837Pattern row22837Orientation.signs row22837Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22837Pattern) (s := row22837Orientation.signs) (cuts := row22837Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box22837_3_gram0)
    box22837_3_start_eq box22837_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

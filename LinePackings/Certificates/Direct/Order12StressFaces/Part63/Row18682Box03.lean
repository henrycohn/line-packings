module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18682 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18682_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18682Pattern row18682Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box18682_3_start : Option (Grid 12) := box18682_3_startRows.map Grid.ofRows
private theorem box18682_3_start_eq : (some (angleStart row18682Pattern row18682Cuts (206004498580110, 206743370393976))) = box18682_3_start := by decide +kernel

private def box18682_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_3_start.bind (run row18682Orientation.signs 27 0xb1638240823182302130321087b9b9877083817321532130321087b9b98721532130321087b9b9878793215363513251753143802130))).map Grid.toRows)
private def box18682_3_gram0_run0 : Option (Grid 12) := box18682_3_gram0_run0Rows.map Grid.ofRows
private theorem box18682_3_gram0_run0_eq : (box18682_3_start.bind (run row18682Orientation.signs 27 0xb1638240823182302130321087b9b9877083817321532130321087b9b98721532130321087b9b9878793215363513251753143802130)) = box18682_3_gram0_run0 := by decide +kernel

private theorem box18682_3_gram0_run : box18682_3_start.bind (run row18682Orientation.signs 27 0xb1638240823182302130321087b9b9877083817321532130321087b9b98721532130321087b9b9878793215363513251753143802130) = box18682_3_gram0_run0 :=
  box18682_3_gram0_run0_eq

private def box18682_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_3_gram0_run0 0 0 4 7 (-108296789522187) false).map Grid.toRows)
private def box18682_3_gram0_left : Option (Grid 12) := box18682_3_gram0_leftRows.map Grid.ofRows
private theorem box18682_3_gram0_left_eq : splitChild? row18682Orientation.signs box18682_3_gram0_run0 0 0 4 7 (-108296789522187) false = box18682_3_gram0_left := by decide +kernel

private def box18682_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_3_gram0_run0 0 0 4 7 (-108296789522187) true).map Grid.toRows)
private def box18682_3_gram0_right : Option (Grid 12) := box18682_3_gram0_rightRows.map Grid.ofRows
private theorem box18682_3_gram0_right_eq : splitChild? row18682Orientation.signs box18682_3_gram0_run0 0 0 4 7 (-108296789522187) true = box18682_3_gram0_right := by decide +kernel

private def box18682_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_3_gram0_left.bind (run row18682Orientation.signs 10 0x82b68642b271726121303210b1842153b4874371))).map Grid.toRows)
private def box18682_3_gram1_run0 : Option (Grid 12) := box18682_3_gram1_run0Rows.map Grid.ofRows
private theorem box18682_3_gram1_run0_eq : (box18682_3_gram0_left.bind (run row18682Orientation.signs 10 0x82b68642b271726121303210b1842153b4874371)) = box18682_3_gram1_run0 := by decide +kernel

private theorem box18682_3_gram1_run : box18682_3_gram0_left.bind (run row18682Orientation.signs 10 0x82b68642b271726121303210b1842153b4874371) = box18682_3_gram1_run0 :=
  box18682_3_gram1_run0_eq

private def box18682_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_3_gram1_run0 0 0 3 4 (92759911610557) false).map Grid.toRows)
private def box18682_3_gram1_left : Option (Grid 12) := box18682_3_gram1_leftRows.map Grid.ofRows
private theorem box18682_3_gram1_left_eq : splitChild? row18682Orientation.signs box18682_3_gram1_run0 0 0 3 4 (92759911610557) false = box18682_3_gram1_left := by decide +kernel

private def box18682_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18682Orientation.signs box18682_3_gram1_run0 0 0 3 4 (92759911610557) true).map Grid.toRows)
private def box18682_3_gram1_right : Option (Grid 12) := box18682_3_gram1_rightRows.map Grid.ofRows
private theorem box18682_3_gram1_right_eq : splitChild? row18682Orientation.signs box18682_3_gram1_run0 0 0 3 4 (92759911610557) true = box18682_3_gram1_right := by decide +kernel

private def box18682_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_3_gram1_left.bind (run row18682Orientation.signs 32 0x431040b8b487b06287b070b8b087b2846084b06260528642502187b0213070b882b6b284b08460842153b06260528642324082b6b28460848642403150214380824082b68642b271726140312130b18782b67253215381438642438082403240403143804031))).map Grid.toRows)
private def box18682_3_gram2_run0 : Option (Grid 12) := box18682_3_gram2_run0Rows.map Grid.ofRows
private theorem box18682_3_gram2_run0_eq : (box18682_3_gram1_left.bind (run row18682Orientation.signs 32 0x431040b8b487b06287b070b8b087b2846084b06260528642502187b0213070b882b6b284b08460842153b06260528642324082b6b28460848642403150214380824082b68642b271726140312130b18782b67253215381438642438082403240403143804031)) = box18682_3_gram2_run0 := by decide +kernel

private def box18682_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_3_gram2_run0.bind (run row18682Orientation.signs 19 0x431040b8b487b06287b070b8b087b2846084b06260528642502187b0213070b882b6b284b084))).map Grid.toRows)
private def box18682_3_gram2_run32 : Option (Grid 12) := box18682_3_gram2_run32Rows.map Grid.ofRows
private theorem box18682_3_gram2_run32_eq : (box18682_3_gram2_run0.bind (run row18682Orientation.signs 19 0x431040b8b487b06287b070b8b087b2846084b06260528642502187b0213070b882b6b284b084)) = box18682_3_gram2_run32 := by decide +kernel

private theorem box18682_3_gram2_run : box18682_3_gram1_left.bind (run row18682Orientation.signs 51 0x431040b8b487b06287b070b8b087b2846084b06260528642502187b0213070b882b6b284b08460842153b06260528642324082b6b28460848642403150214380824082b68642b271726140312130b18782b67253215381438642438082403240403143804031) = box18682_3_gram2_run32 :=
  run_from_eq row18682Orientation.signs 32 19 0x431040b8b487b06287b070b8b087b2846084b06260528642502187b0213070b882b6b284b08460842153b06260528642324082b6b28460848642403150214380824082b68642b271726140312130b18782b67253215381438642438082403240403143804031 box18682_3_gram2_run0_eq (box18682_3_gram2_run32_eq)

def box18682_3_gram2 : Tree 12 := .close 51 0x431040b8b487b06287b070b8b087b2846084b06260528642502187b0213070b882b6b284b08460842153b06260528642324082b6b28460848642403150214380824082b68642b271726140312130b18782b67253215381438642438082403240403143804031
private theorem box18682_3_gram2_checked : box18682_3_gram2.checkToFrom row18682Orientation.signs (fun _ => false) box18682_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box18682_3_gram2_run (by decide +kernel)

private def box18682_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_3_gram1_right.bind (run row18682Orientation.signs 32 0xb042b4804280b42082b6b284b084b0628642b271b061824082b6b1846084814360528642b271423140314321502121308697b49782b6967486748174725321538642b271824032407430b184814370434031))).map Grid.toRows)
private def box18682_3_gram3_run0 : Option (Grid 12) := box18682_3_gram3_run0Rows.map Grid.ofRows
private theorem box18682_3_gram3_run0_eq : (box18682_3_gram1_right.bind (run row18682Orientation.signs 32 0xb042b4804280b42082b6b284b084b0628642b271b061824082b6b1846084814360528642b271423140314321502121308697b49782b6967486748174725321538642b271824032407430b184814370434031)) = box18682_3_gram3_run0 := by decide +kernel

private def box18682_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_3_gram3_run0.bind (run row18682Orientation.signs 9 0xb042b4804280b42082b6b284b084b0628642))).map Grid.toRows)
private def box18682_3_gram3_run32 : Option (Grid 12) := box18682_3_gram3_run32Rows.map Grid.ofRows
private theorem box18682_3_gram3_run32_eq : (box18682_3_gram3_run0.bind (run row18682Orientation.signs 9 0xb042b4804280b42082b6b284b084b0628642)) = box18682_3_gram3_run32 := by decide +kernel

private theorem box18682_3_gram3_run : box18682_3_gram1_right.bind (run row18682Orientation.signs 41 0xb042b4804280b42082b6b284b084b0628642b271b061824082b6b1846084814360528642b271423140314321502121308697b49782b6967486748174725321538642b271824032407430b184814370434031) = box18682_3_gram3_run32 :=
  run_from_eq row18682Orientation.signs 32 9 0xb042b4804280b42082b6b284b084b0628642b271b061824082b6b1846084814360528642b271423140314321502121308697b49782b6967486748174725321538642b271824032407430b184814370434031 box18682_3_gram3_run0_eq (box18682_3_gram3_run32_eq)

def box18682_3_gram3 : Tree 12 := .close 41 0xb042b4804280b42082b6b284b084b0628642b271b061824082b6b1846084814360528642b271423140314321502121308697b49782b6967486748174725321538642b271824032407430b184814370434031
private theorem box18682_3_gram3_checked : box18682_3_gram3.checkToFrom row18682Orientation.signs (fun _ => false) box18682_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box18682_3_gram3_run (by decide +kernel)

def box18682_3_gram1 : Tree 12 := .split 10 0x82b68642b271726121303210b1842153b4874371 3 4 (92759911610557) box18682_3_gram2 box18682_3_gram3
private theorem box18682_3_gram1_checked : box18682_3_gram1.checkToFrom row18682Orientation.signs (fun _ => false) box18682_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box18682_3_gram1_run box18682_3_gram1_left_eq box18682_3_gram1_right_eq box18682_3_gram2_checked box18682_3_gram3_checked

private def box18682_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18682_3_gram0_right.bind (run row18682Orientation.signs 17 0x40b8b0626052502121303210b2842184608482b6b274726486b974b9b497b4769674))).map Grid.toRows)
private def box18682_3_gram4_run0 : Option (Grid 12) := box18682_3_gram4_run0Rows.map Grid.ofRows
private theorem box18682_3_gram4_run0_eq : (box18682_3_gram0_right.bind (run row18682Orientation.signs 17 0x40b8b0626052502121303210b2842184608482b6b274726486b974b9b497b4769674)) = box18682_3_gram4_run0 := by decide +kernel

private theorem box18682_3_gram4_run : box18682_3_gram0_right.bind (run row18682Orientation.signs 17 0x40b8b0626052502121303210b2842184608482b6b274726486b974b9b497b4769674) = box18682_3_gram4_run0 :=
  box18682_3_gram4_run0_eq

def box18682_3_gram4 : Tree 12 := .close 17 0x40b8b0626052502121303210b2842184608482b6b274726486b974b9b497b4769674
private theorem box18682_3_gram4_checked : box18682_3_gram4.checkToFrom row18682Orientation.signs (fun _ => false) box18682_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box18682_3_gram4_run (by decide +kernel)

def box18682_3_gram0 : Tree 12 := .split 27 0xb1638240823182302130321087b9b9877083817321532130321087b9b98721532130321087b9b9878793215363513251753143802130 4 7 (-108296789522187) box18682_3_gram1 box18682_3_gram4
private theorem box18682_3_gram0_checked : box18682_3_gram0.checkToFrom row18682Orientation.signs (fun _ => false) box18682_3_start = true :=
  Tree.checkToFrom_split_eq box18682_3_gram0_run box18682_3_gram0_left_eq box18682_3_gram0_right_eq box18682_3_gram1_checked box18682_3_gram4_checked

def box18682_3 : CoherenceTree 12 := .box box18682_3_gram0

theorem box18682_3_checked : box18682_3.withAngles row18682Pattern row18682Orientation.signs row18682Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18682Pattern) (s := row18682Orientation.signs) (cuts := row18682Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box18682_3_gram0)
    box18682_3_start_eq box18682_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

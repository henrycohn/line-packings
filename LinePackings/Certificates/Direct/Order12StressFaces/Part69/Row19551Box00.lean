module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19551Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19551Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19551 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19551_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19551Pattern row19551Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box19551_0_start : Option (Grid 12) := box19551_0_startRows.map Grid.ofRows
private theorem box19551_0_start_eq : (some (angleStart row19551Pattern row19551Cuts (203787883138514, 204526754952379))) = box19551_0_start := by decide +kernel

private def box19551_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19551_0_start.bind (run row19551Orientation.signs 26 0x215343a2846282402130321021538462824021303210827321537261213032107253215321303210215384b18561635121303210))).map Grid.toRows)
private def box19551_0_gram0_run0 : Option (Grid 12) := box19551_0_gram0_run0Rows.map Grid.ofRows
private theorem box19551_0_gram0_run0_eq : (box19551_0_start.bind (run row19551Orientation.signs 26 0x215343a2846282402130321021538462824021303210827321537261213032107253215321303210215384b18561635121303210)) = box19551_0_gram0_run0 := by decide +kernel

private theorem box19551_0_gram0_run : box19551_0_start.bind (run row19551Orientation.signs 26 0x215343a2846282402130321021538462824021303210827321537261213032107253215321303210215384b18561635121303210) = box19551_0_gram0_run0 :=
  box19551_0_gram0_run0_eq

private def box19551_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19551Orientation.signs box19551_0_gram0_run0 0 0 3 4 (155932599858229) false).map Grid.toRows)
private def box19551_0_gram0_left : Option (Grid 12) := box19551_0_gram0_leftRows.map Grid.ofRows
private theorem box19551_0_gram0_left_eq : splitChild? row19551Orientation.signs box19551_0_gram0_run0 0 0 3 4 (155932599858229) false = box19551_0_gram0_left := by decide +kernel

private def box19551_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19551Orientation.signs box19551_0_gram0_run0 0 0 3 4 (155932599858229) true).map Grid.toRows)
private def box19551_0_gram0_right : Option (Grid 12) := box19551_0_gram0_rightRows.map Grid.ofRows
private theorem box19551_0_gram0_right_eq : splitChild? row19551Orientation.signs box19551_0_gram0_run0 0 0 3 4 (155932599858229) true = box19551_0_gram0_right := by decide +kernel

private def box19551_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19551_0_gram0_left.bind (run row19551Orientation.signs 32 0x812021b8b2a882b5b1a5b24343a2b482b352a8428532a1328132b2a1b481b341ba2143218240324021308420321084b998a782b521a4b2548563a253814384a243a2a8426342a14265325432a13240314321824032402130842082b521a4b2548563a25343a28462634265325432a13240318240324082b5b254856343a2846265325432843140314321824021303210))).map Grid.toRows)
private def box19551_0_gram1_run0 : Option (Grid 12) := box19551_0_gram1_run0Rows.map Grid.ofRows
private theorem box19551_0_gram1_run0_eq : (box19551_0_gram0_left.bind (run row19551Orientation.signs 32 0x812021b8b2a882b5b1a5b24343a2b482b352a8428532a1328132b2a1b481b341ba2143218240324021308420321084b998a782b521a4b2548563a253814384a243a2a8426342a14265325432a13240314321824032402130842082b521a4b2548563a25343a28462634265325432a13240318240324082b5b254856343a2846265325432843140314321824021303210)) = box19551_0_gram1_run0 := by decide +kernel

private def box19551_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19551_0_gram1_run0.bind (run row19551Orientation.signs 32 0x812021b8b2a882b5b1a5b24343a2b482b352a8428532a1328132b2a1b481b341ba2143218240324021308420321084b998a782b521a4b2548563a253814384a243a2a8426342a14265325432a1324031))).map Grid.toRows)
private def box19551_0_gram1_run32 : Option (Grid 12) := box19551_0_gram1_run32Rows.map Grid.ofRows
private theorem box19551_0_gram1_run32_eq : (box19551_0_gram1_run0.bind (run row19551Orientation.signs 32 0x812021b8b2a882b5b1a5b24343a2b482b352a8428532a1328132b2a1b481b341ba2143218240324021308420321084b998a782b521a4b2548563a253814384a243a2a8426342a14265325432a1324031)) = box19551_0_gram1_run32 := by decide +kernel

private def box19551_0_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19551_0_gram1_run32.bind (run row19551Orientation.signs 8 0x812021b8b2a882b5b1a5b24343a2b482))).map Grid.toRows)
private def box19551_0_gram1_run64 : Option (Grid 12) := box19551_0_gram1_run64Rows.map Grid.ofRows
private theorem box19551_0_gram1_run64_eq : (box19551_0_gram1_run32.bind (run row19551Orientation.signs 8 0x812021b8b2a882b5b1a5b24343a2b482)) = box19551_0_gram1_run64 := by decide +kernel

private theorem box19551_0_gram1_run : box19551_0_gram0_left.bind (run row19551Orientation.signs 72 0x812021b8b2a882b5b1a5b24343a2b482b352a8428532a1328132b2a1b481b341ba2143218240324021308420321084b998a782b521a4b2548563a253814384a243a2a8426342a14265325432a13240314321824032402130842082b521a4b2548563a25343a28462634265325432a13240318240324082b5b254856343a2846265325432843140314321824021303210) = box19551_0_gram1_run64 :=
  run_from_eq row19551Orientation.signs 32 40 0x812021b8b2a882b5b1a5b24343a2b482b352a8428532a1328132b2a1b481b341ba2143218240324021308420321084b998a782b521a4b2548563a253814384a243a2a8426342a14265325432a13240314321824032402130842082b521a4b2548563a25343a28462634265325432a13240318240324082b5b254856343a2846265325432843140314321824021303210 box19551_0_gram1_run0_eq (run_from_eq row19551Orientation.signs 32 8 0x812021b8b2a882b5b1a5b24343a2b482b352a8428532a1328132b2a1b481b341ba2143218240324021308420321084b998a782b521a4b2548563a253814384a243a2a8426342a14265325432a1324031 box19551_0_gram1_run32_eq (box19551_0_gram1_run64_eq))

def box19551_0_gram1 : Tree 12 := .close 72 0x812021b8b2a882b5b1a5b24343a2b482b352a8428532a1328132b2a1b481b341ba2143218240324021308420321084b998a782b521a4b2548563a253814384a243a2a8426342a14265325432a13240314321824032402130842082b521a4b2548563a25343a28462634265325432a13240318240324082b5b254856343a2846265325432843140314321824021303210
private theorem box19551_0_gram1_checked : box19551_0_gram1.checkToFrom row19551Orientation.signs (fun _ => false) box19551_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box19551_0_gram1_run (by decide +kernel)

private def box19551_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19551_0_gram0_right.bind (run row19551Orientation.signs 2 0x32413210))).map Grid.toRows)
private def box19551_0_gram2_run0 : Option (Grid 12) := box19551_0_gram2_run0Rows.map Grid.ofRows
private theorem box19551_0_gram2_run0_eq : (box19551_0_gram0_right.bind (run row19551Orientation.signs 2 0x32413210)) = box19551_0_gram2_run0 := by decide +kernel

private theorem box19551_0_gram2_run : box19551_0_gram0_right.bind (run row19551Orientation.signs 2 0x32413210) = box19551_0_gram2_run0 :=
  box19551_0_gram2_run0_eq

def box19551_0_gram2 : Tree 12 := .close 2 0x32413210
private theorem box19551_0_gram2_checked : box19551_0_gram2.checkToFrom row19551Orientation.signs (fun _ => false) box19551_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box19551_0_gram2_run (by decide +kernel)

def box19551_0_gram0 : Tree 12 := .split 26 0x215343a2846282402130321021538462824021303210827321537261213032107253215321303210215384b18561635121303210 3 4 (155932599858229) box19551_0_gram1 box19551_0_gram2
private theorem box19551_0_gram0_checked : box19551_0_gram0.checkToFrom row19551Orientation.signs (fun _ => false) box19551_0_start = true :=
  Tree.checkToFrom_split_eq box19551_0_gram0_run box19551_0_gram0_left_eq box19551_0_gram0_right_eq box19551_0_gram1_checked box19551_0_gram2_checked

def box19551_0 : CoherenceTree 12 := .box box19551_0_gram0

theorem box19551_0_checked : box19551_0.withAngles row19551Pattern row19551Orientation.signs row19551Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19551Pattern) (s := row19551Orientation.signs) (cuts := row19551Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box19551_0_gram0)
    box19551_0_start_eq box19551_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

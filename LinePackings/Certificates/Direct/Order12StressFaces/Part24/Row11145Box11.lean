module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11145 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11145_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11145Pattern row11145Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box11145_11_start : Option (Grid 12) := box11145_11_startRows.map Grid.ofRows
private theorem box11145_11_start_eq : (some (angleStart row11145Pattern row11145Cuts (207851678114774, 208221114021707))) = box11145_11_start := by decide +kernel

private def box11145_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_11_start.bind (run row11145Orientation.signs 28 0x95b7ba979387746597ba95ba75a9b3a863a8a8b795b7ba97b897a89797bab8a975a995b7ba9775a9b3a997a8a6b795b7a897b387b1767261))).map Grid.toRows)
private def box11145_11_gram0_run0 : Option (Grid 12) := box11145_11_gram0_run0Rows.map Grid.ofRows
private theorem box11145_11_gram0_run0_eq : (box11145_11_start.bind (run row11145Orientation.signs 28 0x95b7ba979387746597ba95ba75a9b3a863a8a8b795b7ba97b897a89797bab8a975a995b7ba9775a9b3a997a8a6b795b7a897b387b1767261)) = box11145_11_gram0_run0 := by decide +kernel

private theorem box11145_11_gram0_run : box11145_11_start.bind (run row11145Orientation.signs 28 0x95b7ba979387746597ba95ba75a9b3a863a8a8b795b7ba97b897a89797bab8a975a995b7ba9775a9b3a997a8a6b795b7a897b387b1767261) = box11145_11_gram0_run0 :=
  box11145_11_gram0_run0_eq

private def box11145_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_11_gram0_run0 0 0 3 4 (100391622035423) false).map Grid.toRows)
private def box11145_11_gram0_left : Option (Grid 12) := box11145_11_gram0_leftRows.map Grid.ofRows
private theorem box11145_11_gram0_left_eq : splitChild? row11145Orientation.signs box11145_11_gram0_run0 0 0 3 4 (100391622035423) false = box11145_11_gram0_left := by decide +kernel

private def box11145_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_11_gram0_run0 0 0 3 4 (100391622035423) true).map Grid.toRows)
private def box11145_11_gram0_right : Option (Grid 12) := box11145_11_gram0_rightRows.map Grid.ofRows
private theorem box11145_11_gram0_right_eq : splitChild? row11145Orientation.signs box11145_11_gram0_run0 0 0 3 4 (100391622035423) true = box11145_11_gram0_right := by decide +kernel

private def box11145_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_11_gram0_left.bind (run row11145Orientation.signs 6 0x3210214072a4b4a374834031))).map Grid.toRows)
private def box11145_11_gram1_run0 : Option (Grid 12) := box11145_11_gram1_run0Rows.map Grid.ofRows
private theorem box11145_11_gram1_run0_eq : (box11145_11_gram0_left.bind (run row11145Orientation.signs 6 0x3210214072a4b4a374834031)) = box11145_11_gram1_run0 := by decide +kernel

private theorem box11145_11_gram1_run : box11145_11_gram0_left.bind (run row11145Orientation.signs 6 0x3210214072a4b4a374834031) = box11145_11_gram1_run0 :=
  box11145_11_gram1_run0_eq

private def box11145_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_11_gram1_run0 0 0 4 7 (-110932050580835) false).map Grid.toRows)
private def box11145_11_gram1_left : Option (Grid 12) := box11145_11_gram1_leftRows.map Grid.ofRows
private theorem box11145_11_gram1_left_eq : splitChild? row11145Orientation.signs box11145_11_gram1_run0 0 0 4 7 (-110932050580835) false = box11145_11_gram1_left := by decide +kernel

private def box11145_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_11_gram1_run0 0 0 4 7 (-110932050580835) true).map Grid.toRows)
private def box11145_11_gram1_right : Option (Grid 12) := box11145_11_gram1_rightRows.map Grid.ofRows
private theorem box11145_11_gram1_right_eq : splitChild? row11145Orientation.signs box11145_11_gram1_run0 0 0 4 7 (-110932050580835) true = box11145_11_gram1_right := by decide +kernel

private def box11145_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_11_gram1_left.bind (run row11145Orientation.signs 8 0x92b5b271b197b194925454bab4979174))).map Grid.toRows)
private def box11145_11_gram2_run0 : Option (Grid 12) := box11145_11_gram2_run0Rows.map Grid.ofRows
private theorem box11145_11_gram2_run0_eq : (box11145_11_gram1_left.bind (run row11145Orientation.signs 8 0x92b5b271b197b194925454bab4979174)) = box11145_11_gram2_run0 := by decide +kernel

private theorem box11145_11_gram2_run : box11145_11_gram1_left.bind (run row11145Orientation.signs 8 0x92b5b271b197b194925454bab4979174) = box11145_11_gram2_run0 :=
  box11145_11_gram2_run0_eq

private def box11145_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_11_gram2_run0 0 0 3 4 (62943796220260) false).map Grid.toRows)
private def box11145_11_gram2_left : Option (Grid 12) := box11145_11_gram2_leftRows.map Grid.ofRows
private theorem box11145_11_gram2_left_eq : splitChild? row11145Orientation.signs box11145_11_gram2_run0 0 0 3 4 (62943796220260) false = box11145_11_gram2_left := by decide +kernel

private def box11145_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_11_gram2_run0 0 0 3 4 (62943796220260) true).map Grid.toRows)
private def box11145_11_gram2_right : Option (Grid 12) := box11145_11_gram2_rightRows.map Grid.ofRows
private theorem box11145_11_gram2_right_eq : splitChild? row11145Orientation.signs box11145_11_gram2_run0 0 0 3 4 (62943796220260) true = box11145_11_gram2_right := by decide +kernel

private def box11145_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_11_gram2_left.bind (run row11145Orientation.signs 15 0x92412130321042b692b5b294329421949243924121303294b4a392a3a243))).map Grid.toRows)
private def box11145_11_gram3_run0 : Option (Grid 12) := box11145_11_gram3_run0Rows.map Grid.ofRows
private theorem box11145_11_gram3_run0_eq : (box11145_11_gram2_left.bind (run row11145Orientation.signs 15 0x92412130321042b692b5b294329421949243924121303294b4a392a3a243)) = box11145_11_gram3_run0 := by decide +kernel

private theorem box11145_11_gram3_run : box11145_11_gram2_left.bind (run row11145Orientation.signs 15 0x92412130321042b692b5b294329421949243924121303294b4a392a3a243) = box11145_11_gram3_run0 :=
  box11145_11_gram3_run0_eq

def box11145_11_gram3 : Tree 12 := .close 15 0x92412130321042b692b5b294329421949243924121303294b4a392a3a243
private theorem box11145_11_gram3_checked : box11145_11_gram3.checkToFrom row11145Orientation.signs (fun _ => false) box11145_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box11145_11_gram3_run (by decide +kernel)

private def box11145_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_11_gram2_right.bind (run row11145Orientation.signs 9 0x3210329421949374917492a37483a2439143))).map Grid.toRows)
private def box11145_11_gram4_run0 : Option (Grid 12) := box11145_11_gram4_run0Rows.map Grid.ofRows
private theorem box11145_11_gram4_run0_eq : (box11145_11_gram2_right.bind (run row11145Orientation.signs 9 0x3210329421949374917492a37483a2439143)) = box11145_11_gram4_run0 := by decide +kernel

private theorem box11145_11_gram4_run : box11145_11_gram2_right.bind (run row11145Orientation.signs 9 0x3210329421949374917492a37483a2439143) = box11145_11_gram4_run0 :=
  box11145_11_gram4_run0_eq

def box11145_11_gram4 : Tree 12 := .close 9 0x3210329421949374917492a37483a2439143
private theorem box11145_11_gram4_checked : box11145_11_gram4.checkToFrom row11145Orientation.signs (fun _ => false) box11145_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box11145_11_gram4_run (by decide +kernel)

def box11145_11_gram2 : Tree 12 := .split 8 0x92b5b271b197b194925454bab4979174 3 4 (62943796220260) box11145_11_gram3 box11145_11_gram4
private theorem box11145_11_gram2_checked : box11145_11_gram2.checkToFrom row11145Orientation.signs (fun _ => false) box11145_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box11145_11_gram2_run box11145_11_gram2_left_eq box11145_11_gram2_right_eq box11145_11_gram3_checked box11145_11_gram4_checked

private def box11145_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_11_gram1_right.bind (run row11145Orientation.signs 19 0x91729142927142717261213074ba92ba32ba32a9a2b642b6b2a6b47692b5b26565a4a6747264))).map Grid.toRows)
private def box11145_11_gram5_run0 : Option (Grid 12) := box11145_11_gram5_run0Rows.map Grid.ofRows
private theorem box11145_11_gram5_run0_eq : (box11145_11_gram1_right.bind (run row11145Orientation.signs 19 0x91729142927142717261213074ba92ba32ba32a9a2b642b6b2a6b47692b5b26565a4a6747264)) = box11145_11_gram5_run0 := by decide +kernel

private theorem box11145_11_gram5_run : box11145_11_gram1_right.bind (run row11145Orientation.signs 19 0x91729142927142717261213074ba92ba32ba32a9a2b642b6b2a6b47692b5b26565a4a6747264) = box11145_11_gram5_run0 :=
  box11145_11_gram5_run0_eq

def box11145_11_gram5 : Tree 12 := .close 19 0x91729142927142717261213074ba92ba32ba32a9a2b642b6b2a6b47692b5b26565a4a6747264
private theorem box11145_11_gram5_checked : box11145_11_gram5.checkToFrom row11145Orientation.signs (fun _ => false) box11145_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box11145_11_gram5_run (by decide +kernel)

def box11145_11_gram1 : Tree 12 := .split 6 0x3210214072a4b4a374834031 4 7 (-110932050580835) box11145_11_gram2 box11145_11_gram5
private theorem box11145_11_gram1_checked : box11145_11_gram1.checkToFrom row11145Orientation.signs (fun _ => false) box11145_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11145_11_gram1_run box11145_11_gram1_left_eq box11145_11_gram1_right_eq box11145_11_gram2_checked box11145_11_gram5_checked

private def box11145_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_11_gram0_right.bind (run row11145Orientation.signs 13 0x432032ba32a992b6b2a6a27696b472b4b3a4b4a37483a6434031))).map Grid.toRows)
private def box11145_11_gram6_run0 : Option (Grid 12) := box11145_11_gram6_run0Rows.map Grid.ofRows
private theorem box11145_11_gram6_run0_eq : (box11145_11_gram0_right.bind (run row11145Orientation.signs 13 0x432032ba32a992b6b2a6a27696b472b4b3a4b4a37483a6434031)) = box11145_11_gram6_run0 := by decide +kernel

private theorem box11145_11_gram6_run : box11145_11_gram0_right.bind (run row11145Orientation.signs 13 0x432032ba32a992b6b2a6a27696b472b4b3a4b4a37483a6434031) = box11145_11_gram6_run0 :=
  box11145_11_gram6_run0_eq

def box11145_11_gram6 : Tree 12 := .close 13 0x432032ba32a992b6b2a6a27696b472b4b3a4b4a37483a6434031
private theorem box11145_11_gram6_checked : box11145_11_gram6.checkToFrom row11145Orientation.signs (fun _ => false) box11145_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box11145_11_gram6_run (by decide +kernel)

def box11145_11_gram0 : Tree 12 := .split 28 0x95b7ba979387746597ba95ba75a9b3a863a8a8b795b7ba97b897a89797bab8a975a995b7ba9775a9b3a997a8a6b795b7a897b387b1767261 3 4 (100391622035423) box11145_11_gram1 box11145_11_gram6
private theorem box11145_11_gram0_checked : box11145_11_gram0.checkToFrom row11145Orientation.signs (fun _ => false) box11145_11_start = true :=
  Tree.checkToFrom_split_eq box11145_11_gram0_run box11145_11_gram0_left_eq box11145_11_gram0_right_eq box11145_11_gram1_checked box11145_11_gram6_checked

def box11145_11 : CoherenceTree 12 := .box box11145_11_gram0

theorem box11145_11_checked : box11145_11.withAngles row11145Pattern row11145Orientation.signs row11145Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11145Pattern) (s := row11145Orientation.signs) (cuts := row11145Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11145_11_gram0)
    box11145_11_start_eq box11145_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21903Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21903Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21903 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21903_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21903Pattern row21903Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box21903_4_start : Option (Grid 12) := box21903_4_startRows.map Grid.ofRows
private theorem box21903_4_start_eq : (some (angleStart row21903Pattern row21903Cuts (207482242207841, 208221114021707))) = box21903_4_start := by decide +kernel

private def box21903_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_4_start.bind (run row21903Orientation.signs 17 0xa15450212130321054baa3b5b4a521532130321054ba92a6a096b4a5a06254b17351))).map Grid.toRows)
private def box21903_4_gram0_run0 : Option (Grid 12) := box21903_4_gram0_run0Rows.map Grid.ofRows
private theorem box21903_4_gram0_run0_eq : (box21903_4_start.bind (run row21903Orientation.signs 17 0xa15450212130321054baa3b5b4a521532130321054ba92a6a096b4a5a06254b17351)) = box21903_4_gram0_run0 := by decide +kernel

private theorem box21903_4_gram0_run : box21903_4_start.bind (run row21903Orientation.signs 17 0xa15450212130321054baa3b5b4a521532130321054ba92a6a096b4a5a06254b17351) = box21903_4_gram0_run0 :=
  box21903_4_gram0_run0_eq

private def box21903_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21903Orientation.signs box21903_4_gram0_run0 0 0 2 4 (-87335695818093) false).map Grid.toRows)
private def box21903_4_gram0_left : Option (Grid 12) := box21903_4_gram0_leftRows.map Grid.ofRows
private theorem box21903_4_gram0_left_eq : splitChild? row21903Orientation.signs box21903_4_gram0_run0 0 0 2 4 (-87335695818093) false = box21903_4_gram0_left := by decide +kernel

private def box21903_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21903Orientation.signs box21903_4_gram0_run0 0 0 2 4 (-87335695818093) true).map Grid.toRows)
private def box21903_4_gram0_right : Option (Grid 12) := box21903_4_gram0_rightRows.map Grid.ofRows
private theorem box21903_4_gram0_right_eq : splitChild? row21903Orientation.signs box21903_4_gram0_run0 0 0 2 4 (-87335695818093) true = box21903_4_gram0_right := by decide +kernel

private def box21903_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_4_gram0_left.bind (run row21903Orientation.signs 20 0x94a02130a1b5b1752153b78143818271a0513210a1b5b1752153b781213032108475b1752153b781))).map Grid.toRows)
private def box21903_4_gram1_run0 : Option (Grid 12) := box21903_4_gram1_run0Rows.map Grid.ofRows
private theorem box21903_4_gram1_run0_eq : (box21903_4_gram0_left.bind (run row21903Orientation.signs 20 0x94a02130a1b5b1752153b78143818271a0513210a1b5b1752153b781213032108475b1752153b781)) = box21903_4_gram1_run0 := by decide +kernel

private theorem box21903_4_gram1_run : box21903_4_gram0_left.bind (run row21903Orientation.signs 20 0x94a02130a1b5b1752153b78143818271a0513210a1b5b1752153b781213032108475b1752153b781) = box21903_4_gram1_run0 :=
  box21903_4_gram1_run0_eq

private def box21903_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21903Orientation.signs box21903_4_gram1_run0 0 0 1 2 (85403729030608) false).map Grid.toRows)
private def box21903_4_gram1_left : Option (Grid 12) := box21903_4_gram1_leftRows.map Grid.ofRows
private theorem box21903_4_gram1_left_eq : splitChild? row21903Orientation.signs box21903_4_gram1_run0 0 0 1 2 (85403729030608) false = box21903_4_gram1_left := by decide +kernel

private def box21903_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21903Orientation.signs box21903_4_gram1_run0 0 0 1 2 (85403729030608) true).map Grid.toRows)
private def box21903_4_gram1_right : Option (Grid 12) := box21903_4_gram1_rightRows.map Grid.ofRows
private theorem box21903_4_gram1_right_eq : splitChild? row21903Orientation.signs box21903_4_gram1_run0 0 0 1 2 (85403729030608) true = box21903_4_gram1_right := by decide +kernel

private def box21903_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_4_gram1_left.bind (run row21903Orientation.signs 32 0x5021213032a992a6a296a67492a3a253a392a732a321a94092a6a396a2b5a674b283637294627642a042a732827192a64296b3a592a394a0a396a2b5b283215363a26372b35276428271b251a051a321532150214296a2b5a1b5b17592a3b2832153b3527532b271b2513251a32153213210))).map Grid.toRows)
private def box21903_4_gram2_run0 : Option (Grid 12) := box21903_4_gram2_run0Rows.map Grid.ofRows
private theorem box21903_4_gram2_run0_eq : (box21903_4_gram1_left.bind (run row21903Orientation.signs 32 0x5021213032a992a6a296a67492a3a253a392a732a321a94092a6a396a2b5a674b283637294627642a042a732827192a64296b3a592a394a0a396a2b5b283215363a26372b35276428271b251a051a321532150214296a2b5a1b5b17592a3b2832153b3527532b271b2513251a32153213210)) = box21903_4_gram2_run0 := by decide +kernel

private def box21903_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_4_gram2_run0.bind (run row21903Orientation.signs 25 0x5021213032a992a6a296a67492a3a253a392a732a321a94092a6a396a2b5a674b283637294627642a042a732827192a64296))).map Grid.toRows)
private def box21903_4_gram2_run32 : Option (Grid 12) := box21903_4_gram2_run32Rows.map Grid.ofRows
private theorem box21903_4_gram2_run32_eq : (box21903_4_gram2_run0.bind (run row21903Orientation.signs 25 0x5021213032a992a6a296a67492a3a253a392a732a321a94092a6a396a2b5a674b283637294627642a042a732827192a64296)) = box21903_4_gram2_run32 := by decide +kernel

private theorem box21903_4_gram2_run : box21903_4_gram1_left.bind (run row21903Orientation.signs 57 0x5021213032a992a6a296a67492a3a253a392a732a321a94092a6a396a2b5a674b283637294627642a042a732827192a64296b3a592a394a0a396a2b5b283215363a26372b35276428271b251a051a321532150214296a2b5a1b5b17592a3b2832153b3527532b271b2513251a32153213210) = box21903_4_gram2_run32 :=
  run_from_eq row21903Orientation.signs 32 25 0x5021213032a992a6a296a67492a3a253a392a732a321a94092a6a396a2b5a674b283637294627642a042a732827192a64296b3a592a394a0a396a2b5b283215363a26372b35276428271b251a051a321532150214296a2b5a1b5b17592a3b2832153b3527532b271b2513251a32153213210 box21903_4_gram2_run0_eq (box21903_4_gram2_run32_eq)

def box21903_4_gram2 : Tree 12 := .close 57 0x5021213032a992a6a296a67492a3a253a392a732a321a94092a6a396a2b5a674b283637294627642a042a732827192a64296b3a592a394a0a396a2b5b283215363a26372b35276428271b251a051a321532150214296a2b5a1b5b17592a3b2832153b3527532b271b2513251a32153213210
private theorem box21903_4_gram2_checked : box21903_4_gram2.checkToFrom row21903Orientation.signs (fun _ => false) box21903_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box21903_4_gram2_run (by decide +kernel)

private def box21903_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_4_gram1_right.bind (run row21903Orientation.signs 27 0x32a992a6a396a296a67492a3a753a253a3926372a73276327532a32173212130321063a9a39692a3637276424231a321732121303210))).map Grid.toRows)
private def box21903_4_gram3_run0 : Option (Grid 12) := box21903_4_gram3_run0Rows.map Grid.ofRows
private theorem box21903_4_gram3_run0_eq : (box21903_4_gram1_right.bind (run row21903Orientation.signs 27 0x32a992a6a396a296a67492a3a753a253a3926372a73276327532a32173212130321063a9a39692a3637276424231a321732121303210)) = box21903_4_gram3_run0 := by decide +kernel

private theorem box21903_4_gram3_run : box21903_4_gram1_right.bind (run row21903Orientation.signs 27 0x32a992a6a396a296a67492a3a753a253a3926372a73276327532a32173212130321063a9a39692a3637276424231a321732121303210) = box21903_4_gram3_run0 :=
  box21903_4_gram3_run0_eq

def box21903_4_gram3 : Tree 12 := .close 27 0x32a992a6a396a296a67492a3a753a253a3926372a73276327532a32173212130321063a9a39692a3637276424231a321732121303210
private theorem box21903_4_gram3_checked : box21903_4_gram3.checkToFrom row21903Orientation.signs (fun _ => false) box21903_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box21903_4_gram3_run (by decide +kernel)

def box21903_4_gram1 : Tree 12 := .split 20 0x94a02130a1b5b1752153b78143818271a0513210a1b5b1752153b781213032108475b1752153b781 1 2 (85403729030608) box21903_4_gram2 box21903_4_gram3
private theorem box21903_4_gram1_checked : box21903_4_gram1.checkToFrom row21903Orientation.signs (fun _ => false) box21903_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box21903_4_gram1_run box21903_4_gram1_left_eq box21903_4_gram1_right_eq box21903_4_gram2_checked box21903_4_gram3_checked

private def box21903_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_4_gram0_right.bind (run row21903Orientation.signs 25 0x435154bab4a521532130321054baa1b5b4a5b175215354b1b7812130321054bab4a52130321054bab4a5b17521537642b781))).map Grid.toRows)
private def box21903_4_gram4_run0 : Option (Grid 12) := box21903_4_gram4_run0Rows.map Grid.ofRows
private theorem box21903_4_gram4_run0_eq : (box21903_4_gram0_right.bind (run row21903Orientation.signs 25 0x435154bab4a521532130321054baa1b5b4a5b175215354b1b7812130321054bab4a52130321054bab4a5b17521537642b781)) = box21903_4_gram4_run0 := by decide +kernel

private theorem box21903_4_gram4_run : box21903_4_gram0_right.bind (run row21903Orientation.signs 25 0x435154bab4a521532130321054baa1b5b4a5b175215354b1b7812130321054bab4a52130321054bab4a5b17521537642b781) = box21903_4_gram4_run0 :=
  box21903_4_gram4_run0_eq

private def box21903_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21903Orientation.signs box21903_4_gram4_run0 0 0 1 2 (85403729030608) false).map Grid.toRows)
private def box21903_4_gram4_left : Option (Grid 12) := box21903_4_gram4_leftRows.map Grid.ofRows
private theorem box21903_4_gram4_left_eq : splitChild? row21903Orientation.signs box21903_4_gram4_run0 0 0 1 2 (85403729030608) false = box21903_4_gram4_left := by decide +kernel

private def box21903_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21903Orientation.signs box21903_4_gram4_run0 0 0 1 2 (85403729030608) true).map Grid.toRows)
private def box21903_4_gram4_right : Option (Grid 12) := box21903_4_gram4_rightRows.map Grid.ofRows
private theorem box21903_4_gram4_right_eq : splitChild? row21903Orientation.signs box21903_4_gram4_run0 0 0 1 2 (85403729030608) true = box21903_4_gram4_right := by decide +kernel

private def box21903_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_4_gram4_left.bind (run row21903Orientation.signs 23 0x312032a992a6a396a2b5a674a732a7b1b271b751b251a321a39671b5b1a521536372a14232514231a32153213210))).map Grid.toRows)
private def box21903_4_gram5_run0 : Option (Grid 12) := box21903_4_gram5_run0Rows.map Grid.ofRows
private theorem box21903_4_gram5_run0_eq : (box21903_4_gram4_left.bind (run row21903Orientation.signs 23 0x312032a992a6a396a2b5a674a732a7b1b271b751b251a321a39671b5b1a521536372a14232514231a32153213210)) = box21903_4_gram5_run0 := by decide +kernel

private theorem box21903_4_gram5_run : box21903_4_gram4_left.bind (run row21903Orientation.signs 23 0x312032a992a6a396a2b5a674a732a7b1b271b751b251a321a39671b5b1a521536372a14232514231a32153213210) = box21903_4_gram5_run0 :=
  box21903_4_gram5_run0_eq

def box21903_4_gram5 : Tree 12 := .close 23 0x312032a992a6a396a2b5a674a732a7b1b271b751b251a321a39671b5b1a521536372a14232514231a32153213210
private theorem box21903_4_gram5_checked : box21903_4_gram5.checkToFrom row21903Orientation.signs (fun _ => false) box21903_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box21903_4_gram5_run (by decide +kernel)

private def box21903_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21903_4_gram4_right.bind (run row21903Orientation.signs 23 0x32a992a6a396a296a67492a3a753a253a3926372a7327532a321732121303210a39692a36372a321732121303210))).map Grid.toRows)
private def box21903_4_gram6_run0 : Option (Grid 12) := box21903_4_gram6_run0Rows.map Grid.ofRows
private theorem box21903_4_gram6_run0_eq : (box21903_4_gram4_right.bind (run row21903Orientation.signs 23 0x32a992a6a396a296a67492a3a753a253a3926372a7327532a321732121303210a39692a36372a321732121303210)) = box21903_4_gram6_run0 := by decide +kernel

private theorem box21903_4_gram6_run : box21903_4_gram4_right.bind (run row21903Orientation.signs 23 0x32a992a6a396a296a67492a3a753a253a3926372a7327532a321732121303210a39692a36372a321732121303210) = box21903_4_gram6_run0 :=
  box21903_4_gram6_run0_eq

def box21903_4_gram6 : Tree 12 := .close 23 0x32a992a6a396a296a67492a3a753a253a3926372a7327532a321732121303210a39692a36372a321732121303210
private theorem box21903_4_gram6_checked : box21903_4_gram6.checkToFrom row21903Orientation.signs (fun _ => false) box21903_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box21903_4_gram6_run (by decide +kernel)

def box21903_4_gram4 : Tree 12 := .split 25 0x435154bab4a521532130321054baa1b5b4a5b175215354b1b7812130321054bab4a52130321054bab4a5b17521537642b781 1 2 (85403729030608) box21903_4_gram5 box21903_4_gram6
private theorem box21903_4_gram4_checked : box21903_4_gram4.checkToFrom row21903Orientation.signs (fun _ => false) box21903_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box21903_4_gram4_run box21903_4_gram4_left_eq box21903_4_gram4_right_eq box21903_4_gram5_checked box21903_4_gram6_checked

def box21903_4_gram0 : Tree 12 := .split 17 0xa15450212130321054baa3b5b4a521532130321054ba92a6a096b4a5a06254b17351 2 4 (-87335695818093) box21903_4_gram1 box21903_4_gram4
private theorem box21903_4_gram0_checked : box21903_4_gram0.checkToFrom row21903Orientation.signs (fun _ => false) box21903_4_start = true :=
  Tree.checkToFrom_split_eq box21903_4_gram0_run box21903_4_gram0_left_eq box21903_4_gram0_right_eq box21903_4_gram1_checked box21903_4_gram4_checked

def box21903_4 : CoherenceTree 12 := .box box21903_4_gram0

theorem box21903_4_checked : box21903_4.withAngles row21903Pattern row21903Orientation.signs row21903Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21903Pattern) (s := row21903Orientation.signs) (cuts := row21903Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box21903_4_gram0)
    box21903_4_start_eq box21903_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

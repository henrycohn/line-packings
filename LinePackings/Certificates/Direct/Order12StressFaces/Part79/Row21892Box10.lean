module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21892 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21892_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21892Pattern row21892Cuts (208221114021707, 208959985835573)))).map Grid.toRows)
private def box21892_10_start : Option (Grid 12) := box21892_10_startRows.map Grid.ofRows
private theorem box21892_10_start_eq : (some (angleStart row21892Pattern row21892Cuts (208221114021707, 208959985835573))) = box21892_10_start := by decide +kernel

private def box21892_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_10_start.bind (run row21892Orientation.signs 27 0x21303210a265a154215343512130321054975021213032102197b2a692a6b093b7839573215395725371437173513251946021303210))).map Grid.toRows)
private def box21892_10_gram0_run0 : Option (Grid 12) := box21892_10_gram0_run0Rows.map Grid.ofRows
private theorem box21892_10_gram0_run0_eq : (box21892_10_start.bind (run row21892Orientation.signs 27 0x21303210a265a154215343512130321054975021213032102197b2a692a6b093b7839573215395725371437173513251946021303210)) = box21892_10_gram0_run0 := by decide +kernel

private theorem box21892_10_gram0_run : box21892_10_start.bind (run row21892Orientation.signs 27 0x21303210a265a154215343512130321054975021213032102197b2a692a6b093b7839573215395725371437173513251946021303210) = box21892_10_gram0_run0 :=
  box21892_10_gram0_run0_eq

private def box21892_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_10_gram0_run0 0 0 3 10 (-15883427885809) false).map Grid.toRows)
private def box21892_10_gram0_left : Option (Grid 12) := box21892_10_gram0_leftRows.map Grid.ofRows
private theorem box21892_10_gram0_left_eq : splitChild? row21892Orientation.signs box21892_10_gram0_run0 0 0 3 10 (-15883427885809) false = box21892_10_gram0_left := by decide +kernel

private def box21892_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_10_gram0_run0 0 0 3 10 (-15883427885809) true).map Grid.toRows)
private def box21892_10_gram0_right : Option (Grid 12) := box21892_10_gram0_rightRows.map Grid.ofRows
private theorem box21892_10_gram0_right_eq : splitChild? row21892Orientation.signs box21892_10_gram0_run0 0 0 3 10 (-15883427885809) true = box21892_10_gram0_right := by decide +kernel

private def box21892_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_10_gram0_left.bind (run row21892Orientation.signs 32 0x32baa398a387a28782a6a9b3a8b3a7b3a7933210a8b9a3b9a9b8a9b3a8b3a8b9a3b9a9b8a9b3a8b3a8b9a3b9a9b8a9b3a8b3a341a8b9a9b8a154a9b3a8b354a382714351a3412130a8b9a9b85497a154a9b3a8b354a3957375324351a3413210a8b9a9b85497a154a9b3a8b354a39573b27321537532a34121303210))).map Grid.toRows)
private def box21892_10_gram1_run0 : Option (Grid 12) := box21892_10_gram1_run0Rows.map Grid.ofRows
private theorem box21892_10_gram1_run0_eq : (box21892_10_gram0_left.bind (run row21892Orientation.signs 32 0x32baa398a387a28782a6a9b3a8b3a7b3a7933210a8b9a3b9a9b8a9b3a8b3a8b9a3b9a9b8a9b3a8b3a8b9a3b9a9b8a9b3a8b3a341a8b9a9b8a154a9b3a8b354a382714351a3412130a8b9a9b85497a154a9b3a8b354a3957375324351a3413210a8b9a9b85497a154a9b3a8b354a39573b27321537532a34121303210)) = box21892_10_gram1_run0 := by decide +kernel

private def box21892_10_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_10_gram1_run0.bind (run row21892Orientation.signs 30 0x32baa398a387a28782a6a9b3a8b3a7b3a7933210a8b9a3b9a9b8a9b3a8b3a8b9a3b9a9b8a9b3a8b3a8b9a3b9a9b8a9b3a8b3a341a8b9a9b8a154a9b3))).map Grid.toRows)
private def box21892_10_gram1_run32 : Option (Grid 12) := box21892_10_gram1_run32Rows.map Grid.ofRows
private theorem box21892_10_gram1_run32_eq : (box21892_10_gram1_run0.bind (run row21892Orientation.signs 30 0x32baa398a387a28782a6a9b3a8b3a7b3a7933210a8b9a3b9a9b8a9b3a8b3a8b9a3b9a9b8a9b3a8b3a8b9a3b9a9b8a9b3a8b3a341a8b9a9b8a154a9b3)) = box21892_10_gram1_run32 := by decide +kernel

private theorem box21892_10_gram1_run : box21892_10_gram0_left.bind (run row21892Orientation.signs 62 0x32baa398a387a28782a6a9b3a8b3a7b3a7933210a8b9a3b9a9b8a9b3a8b3a8b9a3b9a9b8a9b3a8b3a8b9a3b9a9b8a9b3a8b3a341a8b9a9b8a154a9b3a8b354a382714351a3412130a8b9a9b85497a154a9b3a8b354a3957375324351a3413210a8b9a9b85497a154a9b3a8b354a39573b27321537532a34121303210) = box21892_10_gram1_run32 :=
  run_from_eq row21892Orientation.signs 32 30 0x32baa398a387a28782a6a9b3a8b3a7b3a7933210a8b9a3b9a9b8a9b3a8b3a8b9a3b9a9b8a9b3a8b3a8b9a3b9a9b8a9b3a8b3a341a8b9a9b8a154a9b3a8b354a382714351a3412130a8b9a9b85497a154a9b3a8b354a3957375324351a3413210a8b9a9b85497a154a9b3a8b354a39573b27321537532a34121303210 box21892_10_gram1_run0_eq (box21892_10_gram1_run32_eq)

def box21892_10_gram1 : Tree 12 := .close 62 0x32baa398a387a28782a6a9b3a8b3a7b3a7933210a8b9a3b9a9b8a9b3a8b3a8b9a3b9a9b8a9b3a8b3a8b9a3b9a9b8a9b3a8b3a341a8b9a9b8a154a9b3a8b354a382714351a3412130a8b9a9b85497a154a9b3a8b354a3957375324351a3413210a8b9a9b85497a154a9b3a8b354a39573b27321537532a34121303210
private theorem box21892_10_gram1_checked : box21892_10_gram1.checkToFrom row21892Orientation.signs (fun _ => false) box21892_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box21892_10_gram1_run (by decide +kernel)

private def box21892_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_10_gram0_right.bind (run row21892Orientation.signs 27 0xa253213032102153a34121303210b198b1a59175a154b573b27321534351213032105497957321537532213032102153213032102153))).map Grid.toRows)
private def box21892_10_gram2_run0 : Option (Grid 12) := box21892_10_gram2_run0Rows.map Grid.ofRows
private theorem box21892_10_gram2_run0_eq : (box21892_10_gram0_right.bind (run row21892Orientation.signs 27 0xa253213032102153a34121303210b198b1a59175a154b573b27321534351213032105497957321537532213032102153213032102153)) = box21892_10_gram2_run0 := by decide +kernel

private theorem box21892_10_gram2_run : box21892_10_gram0_right.bind (run row21892Orientation.signs 27 0xa253213032102153a34121303210b198b1a59175a154b573b27321534351213032105497957321537532213032102153213032102153) = box21892_10_gram2_run0 :=
  box21892_10_gram2_run0_eq

private def box21892_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_10_gram2_run0 0 0 2 11 (-41633356633313) false).map Grid.toRows)
private def box21892_10_gram2_left : Option (Grid 12) := box21892_10_gram2_leftRows.map Grid.ofRows
private theorem box21892_10_gram2_left_eq : splitChild? row21892Orientation.signs box21892_10_gram2_run0 0 0 2 11 (-41633356633313) false = box21892_10_gram2_left := by decide +kernel

private def box21892_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_10_gram2_run0 0 0 2 11 (-41633356633313) true).map Grid.toRows)
private def box21892_10_gram2_right : Option (Grid 12) := box21892_10_gram2_rightRows.map Grid.ofRows
private theorem box21892_10_gram2_right_eq : splitChild? row21892Orientation.signs box21892_10_gram2_run0 0 0 2 11 (-41633356633313) true = box21892_10_gram2_right := by decide +kernel

private def box21892_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_10_gram2_left.bind (run row21892Orientation.signs 26 0xb32121b0b120321021bab198b1a581b3b253a253b052b532a132a341b231b031b198b1a581b3b532a132b231b1a5a253a3b2b532))).map Grid.toRows)
private def box21892_10_gram3_run0 : Option (Grid 12) := box21892_10_gram3_run0Rows.map Grid.ofRows
private theorem box21892_10_gram3_run0_eq : (box21892_10_gram2_left.bind (run row21892Orientation.signs 26 0xb32121b0b120321021bab198b1a581b3b253a253b052b532a132a341b231b031b198b1a581b3b532a132b231b1a5a253a3b2b532)) = box21892_10_gram3_run0 := by decide +kernel

private theorem box21892_10_gram3_run : box21892_10_gram2_left.bind (run row21892Orientation.signs 26 0xb32121b0b120321021bab198b1a581b3b253a253b052b532a132a341b231b031b198b1a581b3b532a132b231b1a5a253a3b2b532) = box21892_10_gram3_run0 :=
  box21892_10_gram3_run0_eq

def box21892_10_gram3 : Tree 12 := .close 26 0xb32121b0b120321021bab198b1a581b3b253a253b052b532a132a341b231b031b198b1a581b3b532a132b231b1a5a253a3b2b532
private theorem box21892_10_gram3_checked : box21892_10_gram3.checkToFrom row21892Orientation.signs (fun _ => false) box21892_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box21892_10_gram3_run (by decide +kernel)

private def box21892_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_10_gram2_right.bind (run row21892Orientation.signs 17 0xb2a5a2b3b2a3a321a253a3b2a132a341a253a3b2a132a341a253a3b2a132a253a3b2))).map Grid.toRows)
private def box21892_10_gram4_run0 : Option (Grid 12) := box21892_10_gram4_run0Rows.map Grid.ofRows
private theorem box21892_10_gram4_run0_eq : (box21892_10_gram2_right.bind (run row21892Orientation.signs 17 0xb2a5a2b3b2a3a321a253a3b2a132a341a253a3b2a132a341a253a3b2a132a253a3b2)) = box21892_10_gram4_run0 := by decide +kernel

private theorem box21892_10_gram4_run : box21892_10_gram2_right.bind (run row21892Orientation.signs 17 0xb2a5a2b3b2a3a321a253a3b2a132a341a253a3b2a132a341a253a3b2a132a253a3b2) = box21892_10_gram4_run0 :=
  box21892_10_gram4_run0_eq

def box21892_10_gram4 : Tree 12 := .close 17 0xb2a5a2b3b2a3a321a253a3b2a132a341a253a3b2a132a341a253a3b2a132a253a3b2
private theorem box21892_10_gram4_checked : box21892_10_gram4.checkToFrom row21892Orientation.signs (fun _ => false) box21892_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box21892_10_gram4_run (by decide +kernel)

def box21892_10_gram2 : Tree 12 := .split 27 0xa253213032102153a34121303210b198b1a59175a154b573b27321534351213032105497957321537532213032102153213032102153 2 11 (-41633356633313) box21892_10_gram3 box21892_10_gram4
private theorem box21892_10_gram2_checked : box21892_10_gram2.checkToFrom row21892Orientation.signs (fun _ => false) box21892_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box21892_10_gram2_run box21892_10_gram2_left_eq box21892_10_gram2_right_eq box21892_10_gram3_checked box21892_10_gram4_checked

def box21892_10_gram0 : Tree 12 := .split 27 0x21303210a265a154215343512130321054975021213032102197b2a692a6b093b7839573215395725371437173513251946021303210 3 10 (-15883427885809) box21892_10_gram1 box21892_10_gram2
private theorem box21892_10_gram0_checked : box21892_10_gram0.checkToFrom row21892Orientation.signs (fun _ => false) box21892_10_start = true :=
  Tree.checkToFrom_split_eq box21892_10_gram0_run box21892_10_gram0_left_eq box21892_10_gram0_right_eq box21892_10_gram1_checked box21892_10_gram2_checked

def box21892_10 : CoherenceTree 12 := .box box21892_10_gram0

theorem box21892_10_checked : box21892_10.withAngles row21892Pattern row21892Orientation.signs row21892Cuts
    (fun _ _ => false) (208221114021707, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21892Pattern) (s := row21892Orientation.signs) (cuts := row21892Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208959985835573)) (t := box21892_10_gram0)
    box21892_10_start_eq box21892_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17160 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17160_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17160Pattern row17160Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box17160_6_start : Option (Grid 12) := box17160_6_startRows.map Grid.ofRows
private theorem box17160_6_start_eq : (some (angleStart row17160Pattern row17160Cuts (207482242207841, 207851678114774))) = box17160_6_start := by decide +kernel

private def box17160_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_6_start.bind (run row17160Orientation.signs 2 0x61848264))).map Grid.toRows)
private def box17160_6_gram0_run0 : Option (Grid 12) := box17160_6_gram0_run0Rows.map Grid.ofRows
private theorem box17160_6_gram0_run0_eq : (box17160_6_start.bind (run row17160Orientation.signs 2 0x61848264)) = box17160_6_gram0_run0 := by decide +kernel

private theorem box17160_6_gram0_run : box17160_6_start.bind (run row17160Orientation.signs 2 0x61848264) = box17160_6_gram0_run0 :=
  box17160_6_gram0_run0_eq

private def box17160_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_6_gram0_run0 0 0 4 7 (-130641247215583) false).map Grid.toRows)
private def box17160_6_gram0_left : Option (Grid 12) := box17160_6_gram0_leftRows.map Grid.ofRows
private theorem box17160_6_gram0_left_eq : splitChild? row17160Orientation.signs box17160_6_gram0_run0 0 0 4 7 (-130641247215583) false = box17160_6_gram0_left := by decide +kernel

private def box17160_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_6_gram0_run0 0 0 4 7 (-130641247215583) true).map Grid.toRows)
private def box17160_6_gram0_right : Option (Grid 12) := box17160_6_gram0_rightRows.map Grid.ofRows
private theorem box17160_6_gram0_right_eq : splitChild? row17160Orientation.signs box17160_6_gram0_run0 0 0 4 7 (-130641247215583) true = box17160_6_gram0_right := by decide +kernel

private def box17160_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_6_gram0_left.bind (run row17160Orientation.signs 2 0x21404021))).map Grid.toRows)
private def box17160_6_gram1_run0 : Option (Grid 12) := box17160_6_gram1_run0Rows.map Grid.ofRows
private theorem box17160_6_gram1_run0_eq : (box17160_6_gram0_left.bind (run row17160Orientation.signs 2 0x21404021)) = box17160_6_gram1_run0 := by decide +kernel

private theorem box17160_6_gram1_run : box17160_6_gram0_left.bind (run row17160Orientation.signs 2 0x21404021) = box17160_6_gram1_run0 :=
  box17160_6_gram1_run0_eq

private def box17160_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_6_gram1_run0 0 0 4 7 (-169246462665179) false).map Grid.toRows)
private def box17160_6_gram1_left : Option (Grid 12) := box17160_6_gram1_leftRows.map Grid.ofRows
private theorem box17160_6_gram1_left_eq : splitChild? row17160Orientation.signs box17160_6_gram1_run0 0 0 4 7 (-169246462665179) false = box17160_6_gram1_left := by decide +kernel

private def box17160_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_6_gram1_run0 0 0 4 7 (-169246462665179) true).map Grid.toRows)
private def box17160_6_gram1_right : Option (Grid 12) := box17160_6_gram1_rightRows.map Grid.ofRows
private theorem box17160_6_gram1_right_eq : splitChild? row17160Orientation.signs box17160_6_gram1_run0 0 0 4 7 (-169246462665179) true = box17160_6_gram1_right := by decide +kernel

private def box17160_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_6_gram1_left.bind (run row17160Orientation.signs 2 0xa276a681))).map Grid.toRows)
private def box17160_6_gram2_run0 : Option (Grid 12) := box17160_6_gram2_run0Rows.map Grid.ofRows
private theorem box17160_6_gram2_run0_eq : (box17160_6_gram1_left.bind (run row17160Orientation.signs 2 0xa276a681)) = box17160_6_gram2_run0 := by decide +kernel

private theorem box17160_6_gram2_run : box17160_6_gram1_left.bind (run row17160Orientation.signs 2 0xa276a681) = box17160_6_gram2_run0 :=
  box17160_6_gram2_run0_eq

private def box17160_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_6_gram2_run0 0 0 4 7 (-188549070389977) false).map Grid.toRows)
private def box17160_6_gram2_left : Option (Grid 12) := box17160_6_gram2_leftRows.map Grid.ofRows
private theorem box17160_6_gram2_left_eq : splitChild? row17160Orientation.signs box17160_6_gram2_run0 0 0 4 7 (-188549070389977) false = box17160_6_gram2_left := by decide +kernel

private def box17160_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_6_gram2_run0 0 0 4 7 (-188549070389977) true).map Grid.toRows)
private def box17160_6_gram2_right : Option (Grid 12) := box17160_6_gram2_rightRows.map Grid.ofRows
private theorem box17160_6_gram2_right_eq : splitChild? row17160Orientation.signs box17160_6_gram2_run0 0 0 4 7 (-188549070389977) true = box17160_6_gram2_right := by decide +kernel

private def box17160_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_6_gram2_left.bind (run row17160Orientation.signs 10 0x7486876487a171b6b1a6a18671a461a4a6747164))).map Grid.toRows)
private def box17160_6_gram3_run0 : Option (Grid 12) := box17160_6_gram3_run0Rows.map Grid.ofRows
private theorem box17160_6_gram3_run0_eq : (box17160_6_gram2_left.bind (run row17160Orientation.signs 10 0x7486876487a171b6b1a6a18671a461a4a6747164)) = box17160_6_gram3_run0 := by decide +kernel

private theorem box17160_6_gram3_run : box17160_6_gram2_left.bind (run row17160Orientation.signs 10 0x7486876487a171b6b1a6a18671a461a4a6747164) = box17160_6_gram3_run0 :=
  box17160_6_gram3_run0_eq

def box17160_6_gram3 : Tree 12 := .close 10 0x7486876487a171b6b1a6a18671a461a4a6747164
private theorem box17160_6_gram3_checked : box17160_6_gram3.checkToFrom row17160Orientation.signs (fun _ => false) box17160_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box17160_6_gram3_run (by decide +kernel)

private def box17160_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_6_gram2_right.bind (run row17160Orientation.signs 6 0x42b5b2a442b5b2a4a2744276))).map Grid.toRows)
private def box17160_6_gram4_run0 : Option (Grid 12) := box17160_6_gram4_run0Rows.map Grid.ofRows
private theorem box17160_6_gram4_run0_eq : (box17160_6_gram2_right.bind (run row17160Orientation.signs 6 0x42b5b2a442b5b2a4a2744276)) = box17160_6_gram4_run0 := by decide +kernel

private theorem box17160_6_gram4_run : box17160_6_gram2_right.bind (run row17160Orientation.signs 6 0x42b5b2a442b5b2a4a2744276) = box17160_6_gram4_run0 :=
  box17160_6_gram4_run0_eq

def box17160_6_gram4 : Tree 12 := .close 6 0x42b5b2a442b5b2a4a2744276
private theorem box17160_6_gram4_checked : box17160_6_gram4.checkToFrom row17160Orientation.signs (fun _ => false) box17160_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box17160_6_gram4_run (by decide +kernel)

def box17160_6_gram2 : Tree 12 := .split 2 0xa276a681 4 7 (-188549070389977) box17160_6_gram3 box17160_6_gram4
private theorem box17160_6_gram2_checked : box17160_6_gram2.checkToFrom row17160Orientation.signs (fun _ => false) box17160_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box17160_6_gram2_run box17160_6_gram2_left_eq box17160_6_gram2_right_eq box17160_6_gram3_checked box17160_6_gram4_checked

private def box17160_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_6_gram1_right.bind (run row17160Orientation.signs 32 0x534232a143212130321054baa398a9b6a27642b5b975a5b4b6a4b2a42184a264a1648254a983a6727562a642a5428542654282a1a3212130321054baa39865b7a9b697b6a27642b5b975a5b4b6a421848254a6727562a642a542854282a165b754b782a797b6b276a2768795b6a4a6727562a642854282a165b754b75476a2768295b975b6a4a6727562a64285b965b797b692b6b276a276b6a4a672a6426542b861a2764276b975b7a4a674))).map Grid.toRows)
private def box17160_6_gram5_run0 : Option (Grid 12) := box17160_6_gram5_run0Rows.map Grid.ofRows
private theorem box17160_6_gram5_run0_eq : (box17160_6_gram1_right.bind (run row17160Orientation.signs 32 0x534232a143212130321054baa398a9b6a27642b5b975a5b4b6a4b2a42184a264a1648254a983a6727562a642a5428542654282a1a3212130321054baa39865b7a9b697b6a27642b5b975a5b4b6a421848254a6727562a642a542854282a165b754b782a797b6b276a2768795b6a4a6727562a642854282a165b754b75476a2768295b975b6a4a6727562a64285b965b797b692b6b276a276b6a4a672a6426542b861a2764276b975b7a4a674)) = box17160_6_gram5_run0 := by decide +kernel

private def box17160_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_6_gram5_run0.bind (run row17160Orientation.signs 32 0x534232a143212130321054baa398a9b6a27642b5b975a5b4b6a4b2a42184a264a1648254a983a6727562a642a5428542654282a1a3212130321054baa39865b7a9b697b6a27642b5b975a5b4b6a421848254a6727562a642a542854282a165b754b782a797b6b276a2768795))).map Grid.toRows)
private def box17160_6_gram5_run32 : Option (Grid 12) := box17160_6_gram5_run32Rows.map Grid.ofRows
private theorem box17160_6_gram5_run32_eq : (box17160_6_gram5_run0.bind (run row17160Orientation.signs 32 0x534232a143212130321054baa398a9b6a27642b5b975a5b4b6a4b2a42184a264a1648254a983a6727562a642a5428542654282a1a3212130321054baa39865b7a9b697b6a27642b5b975a5b4b6a421848254a6727562a642a542854282a165b754b782a797b6b276a2768795)) = box17160_6_gram5_run32 := by decide +kernel

private def box17160_6_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_6_gram5_run32.bind (run row17160Orientation.signs 22 0x534232a143212130321054baa398a9b6a27642b5b975a5b4b6a4b2a42184a264a1648254a983a6727562a642))).map Grid.toRows)
private def box17160_6_gram5_run64 : Option (Grid 12) := box17160_6_gram5_run64Rows.map Grid.ofRows
private theorem box17160_6_gram5_run64_eq : (box17160_6_gram5_run32.bind (run row17160Orientation.signs 22 0x534232a143212130321054baa398a9b6a27642b5b975a5b4b6a4b2a42184a264a1648254a983a6727562a642)) = box17160_6_gram5_run64 := by decide +kernel

private theorem box17160_6_gram5_run : box17160_6_gram1_right.bind (run row17160Orientation.signs 86 0x534232a143212130321054baa398a9b6a27642b5b975a5b4b6a4b2a42184a264a1648254a983a6727562a642a5428542654282a1a3212130321054baa39865b7a9b697b6a27642b5b975a5b4b6a421848254a6727562a642a542854282a165b754b782a797b6b276a2768795b6a4a6727562a642854282a165b754b75476a2768295b975b6a4a6727562a64285b965b797b692b6b276a276b6a4a672a6426542b861a2764276b975b7a4a674) = box17160_6_gram5_run64 :=
  run_from_eq row17160Orientation.signs 32 54 0x534232a143212130321054baa398a9b6a27642b5b975a5b4b6a4b2a42184a264a1648254a983a6727562a642a5428542654282a1a3212130321054baa39865b7a9b697b6a27642b5b975a5b4b6a421848254a6727562a642a542854282a165b754b782a797b6b276a2768795b6a4a6727562a642854282a165b754b75476a2768295b975b6a4a6727562a64285b965b797b692b6b276a276b6a4a672a6426542b861a2764276b975b7a4a674 box17160_6_gram5_run0_eq (run_from_eq row17160Orientation.signs 32 22 0x534232a143212130321054baa398a9b6a27642b5b975a5b4b6a4b2a42184a264a1648254a983a6727562a642a5428542654282a1a3212130321054baa39865b7a9b697b6a27642b5b975a5b4b6a421848254a6727562a642a542854282a165b754b782a797b6b276a2768795 box17160_6_gram5_run32_eq (box17160_6_gram5_run64_eq))

def box17160_6_gram5 : Tree 12 := .close 86 0x534232a143212130321054baa398a9b6a27642b5b975a5b4b6a4b2a42184a264a1648254a983a6727562a642a5428542654282a1a3212130321054baa39865b7a9b697b6a27642b5b975a5b4b6a421848254a6727562a642a542854282a165b754b782a797b6b276a2768795b6a4a6727562a642854282a165b754b75476a2768295b975b6a4a6727562a64285b965b797b692b6b276a276b6a4a672a6426542b861a2764276b975b7a4a674
private theorem box17160_6_gram5_checked : box17160_6_gram5.checkToFrom row17160Orientation.signs (fun _ => false) box17160_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box17160_6_gram5_run (by decide +kernel)

def box17160_6_gram1 : Tree 12 := .split 2 0x21404021 4 7 (-169246462665179) box17160_6_gram2 box17160_6_gram5
private theorem box17160_6_gram1_checked : box17160_6_gram1.checkToFrom row17160Orientation.signs (fun _ => false) box17160_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box17160_6_gram1_run box17160_6_gram1_left_eq box17160_6_gram1_right_eq box17160_6_gram2_checked box17160_6_gram5_checked

private def box17160_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_6_gram0_right.bind (run row17160Orientation.signs 2 0x62a7a674))).map Grid.toRows)
private def box17160_6_gram6_run0 : Option (Grid 12) := box17160_6_gram6_run0Rows.map Grid.ofRows
private theorem box17160_6_gram6_run0_eq : (box17160_6_gram0_right.bind (run row17160Orientation.signs 2 0x62a7a674)) = box17160_6_gram6_run0 := by decide +kernel

private theorem box17160_6_gram6_run : box17160_6_gram0_right.bind (run row17160Orientation.signs 2 0x62a7a674) = box17160_6_gram6_run0 :=
  box17160_6_gram6_run0_eq

def box17160_6_gram6 : Tree 12 := .close 2 0x62a7a674
private theorem box17160_6_gram6_checked : box17160_6_gram6.checkToFrom row17160Orientation.signs (fun _ => false) box17160_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box17160_6_gram6_run (by decide +kernel)

def box17160_6_gram0 : Tree 12 := .split 2 0x61848264 4 7 (-130641247215583) box17160_6_gram1 box17160_6_gram6
private theorem box17160_6_gram0_checked : box17160_6_gram0.checkToFrom row17160Orientation.signs (fun _ => false) box17160_6_start = true :=
  Tree.checkToFrom_split_eq box17160_6_gram0_run box17160_6_gram0_left_eq box17160_6_gram0_right_eq box17160_6_gram1_checked box17160_6_gram6_checked

def box17160_6 : CoherenceTree 12 := .box box17160_6_gram0

theorem box17160_6_checked : box17160_6.withAngles row17160Pattern row17160Orientation.signs row17160Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17160Pattern) (s := row17160Orientation.signs) (cuts := row17160Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box17160_6_gram0)
    box17160_6_start_eq box17160_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

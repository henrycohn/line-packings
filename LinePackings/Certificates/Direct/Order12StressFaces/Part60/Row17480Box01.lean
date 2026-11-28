module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17480 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17480_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17480Pattern row17480Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box17480_1_start : Option (Grid 12) := box17480_1_startRows.map Grid.ofRows
private theorem box17480_1_start_eq : (some (angleStart row17480Pattern row17480Cuts (205265626766245, 206743370393976))) = box17480_1_start := by decide +kernel

private def box17480_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_1_start.bind (run row17480Orientation.signs 11 0x51b8a2b784b587a573a5a5b4b5742130b5a742753280))).map Grid.toRows)
private def box17480_1_gram0_run0 : Option (Grid 12) := box17480_1_gram0_run0Rows.map Grid.ofRows
private theorem box17480_1_gram0_run0_eq : (box17480_1_start.bind (run row17480Orientation.signs 11 0x51b8a2b784b587a573a5a5b4b5742130b5a742753280)) = box17480_1_gram0_run0 := by decide +kernel

private theorem box17480_1_gram0_run : box17480_1_start.bind (run row17480Orientation.signs 11 0x51b8a2b784b587a573a5a5b4b5742130b5a742753280) = box17480_1_gram0_run0 :=
  box17480_1_gram0_run0_eq

private def box17480_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_1_gram0_run0 0 0 2 4 (103366530443344) false).map Grid.toRows)
private def box17480_1_gram0_left : Option (Grid 12) := box17480_1_gram0_leftRows.map Grid.ofRows
private theorem box17480_1_gram0_left_eq : splitChild? row17480Orientation.signs box17480_1_gram0_run0 0 0 2 4 (103366530443344) false = box17480_1_gram0_left := by decide +kernel

private def box17480_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_1_gram0_run0 0 0 2 4 (103366530443344) true).map Grid.toRows)
private def box17480_1_gram0_right : Option (Grid 12) := box17480_1_gram0_rightRows.map Grid.ofRows
private theorem box17480_1_gram0_right_eq : splitChild? row17480Orientation.signs box17480_1_gram0_run0 0 0 2 4 (103366530443344) true = box17480_1_gram0_right := by decide +kernel

private theorem box17480_1_gram1_run : box17480_1_gram0_left.bind (run row17480Orientation.signs 0 0x0) = box17480_1_gram0_left :=
  run_from_zero row17480Orientation.signs 0 box17480_1_gram0_left

private def box17480_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_1_gram0_left 0 0 2 4 (64055390999519) false).map Grid.toRows)
private def box17480_1_gram1_left : Option (Grid 12) := box17480_1_gram1_leftRows.map Grid.ofRows
private theorem box17480_1_gram1_left_eq : splitChild? row17480Orientation.signs box17480_1_gram0_left 0 0 2 4 (64055390999519) false = box17480_1_gram1_left := by decide +kernel

private def box17480_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_1_gram0_left 0 0 2 4 (64055390999519) true).map Grid.toRows)
private def box17480_1_gram1_right : Option (Grid 12) := box17480_1_gram1_rightRows.map Grid.ofRows
private theorem box17480_1_gram1_right_eq : splitChild? row17480Orientation.signs box17480_1_gram0_left 0 0 2 4 (64055390999519) true = box17480_1_gram1_right := by decide +kernel

private def box17480_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_1_gram1_left.bind (run row17480Orientation.signs 9 0x42b8b2a7a28787b4a2b4b274b25484528742))).map Grid.toRows)
private def box17480_1_gram2_run0 : Option (Grid 12) := box17480_1_gram2_run0Rows.map Grid.ofRows
private theorem box17480_1_gram2_run0_eq : (box17480_1_gram1_left.bind (run row17480Orientation.signs 9 0x42b8b2a7a28787b4a2b4b274b25484528742)) = box17480_1_gram2_run0 := by decide +kernel

private theorem box17480_1_gram2_run : box17480_1_gram1_left.bind (run row17480Orientation.signs 9 0x42b8b2a7a28787b4a2b4b274b25484528742) = box17480_1_gram2_run0 :=
  box17480_1_gram2_run0_eq

def box17480_1_gram2 : Tree 12 := .close 9 0x42b8b2a7a28787b4a2b4b274b25484528742
private theorem box17480_1_gram2_checked : box17480_1_gram2.checkToFrom row17480Orientation.signs (fun _ => false) box17480_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box17480_1_gram2_run (by decide +kernel)

private def box17480_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_1_gram1_right.bind (run row17480Orientation.signs 32 0x62a5a5b4b543b382a6903240431053b8a2b7a0b7b2a7a265b374b06473424031a6904310a0b7b3a4a374b0647342704260424031324073204310b0544072704240314310a2b7407676b4b674a6747064b672764240314320b685a685b254645286424031))).map Grid.toRows)
private def box17480_1_gram3_run0 : Option (Grid 12) := box17480_1_gram3_run0Rows.map Grid.ofRows
private theorem box17480_1_gram3_run0_eq : (box17480_1_gram1_right.bind (run row17480Orientation.signs 32 0x62a5a5b4b543b382a6903240431053b8a2b7a0b7b2a7a265b374b06473424031a6904310a0b7b3a4a374b0647342704260424031324073204310b0544072704240314310a2b7407676b4b674a6747064b672764240314320b685a685b254645286424031)) = box17480_1_gram3_run0 := by decide +kernel

private def box17480_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_1_gram3_run0.bind (run row17480Orientation.signs 18 0x62a5a5b4b543b382a6903240431053b8a2b7a0b7b2a7a265b374b06473424031a6904310))).map Grid.toRows)
private def box17480_1_gram3_run32 : Option (Grid 12) := box17480_1_gram3_run32Rows.map Grid.ofRows
private theorem box17480_1_gram3_run32_eq : (box17480_1_gram3_run0.bind (run row17480Orientation.signs 18 0x62a5a5b4b543b382a6903240431053b8a2b7a0b7b2a7a265b374b06473424031a6904310)) = box17480_1_gram3_run32 := by decide +kernel

private theorem box17480_1_gram3_run : box17480_1_gram1_right.bind (run row17480Orientation.signs 50 0x62a5a5b4b543b382a6903240431053b8a2b7a0b7b2a7a265b374b06473424031a6904310a0b7b3a4a374b0647342704260424031324073204310b0544072704240314310a2b7407676b4b674a6747064b672764240314320b685a685b254645286424031) = box17480_1_gram3_run32 :=
  run_from_eq row17480Orientation.signs 32 18 0x62a5a5b4b543b382a6903240431053b8a2b7a0b7b2a7a265b374b06473424031a6904310a0b7b3a4a374b0647342704260424031324073204310b0544072704240314310a2b7407676b4b674a6747064b672764240314320b685a685b254645286424031 box17480_1_gram3_run0_eq (box17480_1_gram3_run32_eq)

def box17480_1_gram3 : Tree 12 := .close 50 0x62a5a5b4b543b382a6903240431053b8a2b7a0b7b2a7a265b374b06473424031a6904310a0b7b3a4a374b0647342704260424031324073204310b0544072704240314310a2b7407676b4b674a6747064b672764240314320b685a685b254645286424031
private theorem box17480_1_gram3_checked : box17480_1_gram3.checkToFrom row17480Orientation.signs (fun _ => false) box17480_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box17480_1_gram3_run (by decide +kernel)

def box17480_1_gram1 : Tree 12 := .split 0 0x0 2 4 (64055390999519) box17480_1_gram2 box17480_1_gram3
private theorem box17480_1_gram1_checked : box17480_1_gram1.checkToFrom row17480Orientation.signs (fun _ => false) box17480_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box17480_1_gram1_run box17480_1_gram1_left_eq box17480_1_gram1_right_eq box17480_1_gram2_checked box17480_1_gram3_checked

private def box17480_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_1_gram0_right.bind (run row17480Orientation.signs 23 0x312032b8b274b354b254425343212130321053b84253b321432121304320321053b8b321402121303210b2542154))).map Grid.toRows)
private def box17480_1_gram4_run0 : Option (Grid 12) := box17480_1_gram4_run0Rows.map Grid.ofRows
private theorem box17480_1_gram4_run0_eq : (box17480_1_gram0_right.bind (run row17480Orientation.signs 23 0x312032b8b274b354b254425343212130321053b84253b321432121304320321053b8b321402121303210b2542154)) = box17480_1_gram4_run0 := by decide +kernel

private theorem box17480_1_gram4_run : box17480_1_gram0_right.bind (run row17480Orientation.signs 23 0x312032b8b274b354b254425343212130321053b84253b321432121304320321053b8b321402121303210b2542154) = box17480_1_gram4_run0 :=
  box17480_1_gram4_run0_eq

def box17480_1_gram4 : Tree 12 := .close 23 0x312032b8b274b354b254425343212130321053b84253b321432121304320321053b8b321402121303210b2542154
private theorem box17480_1_gram4_checked : box17480_1_gram4.checkToFrom row17480Orientation.signs (fun _ => false) box17480_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box17480_1_gram4_run (by decide +kernel)

def box17480_1_gram0 : Tree 12 := .split 11 0x51b8a2b784b587a573a5a5b4b5742130b5a742753280 2 4 (103366530443344) box17480_1_gram1 box17480_1_gram4
private theorem box17480_1_gram0_checked : box17480_1_gram0.checkToFrom row17480Orientation.signs (fun _ => false) box17480_1_start = true :=
  Tree.checkToFrom_split_eq box17480_1_gram0_run box17480_1_gram0_left_eq box17480_1_gram0_right_eq box17480_1_gram1_checked box17480_1_gram4_checked

def box17480_1 : CoherenceTree 12 := .box box17480_1_gram0

theorem box17480_1_checked : box17480_1.withAngles row17480Pattern row17480Orientation.signs row17480Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17480Pattern) (s := row17480Orientation.signs) (cuts := row17480Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box17480_1_gram0)
    box17480_1_start_eq box17480_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

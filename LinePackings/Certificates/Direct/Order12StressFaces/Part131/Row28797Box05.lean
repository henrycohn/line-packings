module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28797Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28797Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28797 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28797_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28797Pattern row28797Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box28797_5_start : Option (Grid 12) := box28797_5_startRows.map Grid.ofRows
private theorem box28797_5_start_eq : (some (angleStart row28797Pattern row28797Cuts (208959985835573, 209329421742506))) = box28797_5_start := by decide +kernel

private def box28797_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_5_start.bind (run row28797Orientation.signs 27 0x4231321021909273528132812190a6848493927391439073b85354819281428132815461526121909470927021707340924071407130))).map Grid.toRows)
private def box28797_5_gram0_run0 : Option (Grid 12) := box28797_5_gram0_run0Rows.map Grid.ofRows
private theorem box28797_5_gram0_run0_eq : (box28797_5_start.bind (run row28797Orientation.signs 27 0x4231321021909273528132812190a6848493927391439073b85354819281428132815461526121909470927021707340924071407130)) = box28797_5_gram0_run0 := by decide +kernel

private theorem box28797_5_gram0_run : box28797_5_start.bind (run row28797Orientation.signs 27 0x4231321021909273528132812190a6848493927391439073b85354819281428132815461526121909470927021707340924071407130) = box28797_5_gram0_run0 :=
  box28797_5_gram0_run0_eq

private def box28797_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_5_gram0_run0 0 0 2 4 (-94560579161479) false).map Grid.toRows)
private def box28797_5_gram0_left : Option (Grid 12) := box28797_5_gram0_leftRows.map Grid.ofRows
private theorem box28797_5_gram0_left_eq : splitChild? row28797Orientation.signs box28797_5_gram0_run0 0 0 2 4 (-94560579161479) false = box28797_5_gram0_left := by decide +kernel

private def box28797_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_5_gram0_run0 0 0 2 4 (-94560579161479) true).map Grid.toRows)
private def box28797_5_gram0_right : Option (Grid 12) := box28797_5_gram0_rightRows.map Grid.ofRows
private theorem box28797_5_gram0_right_eq : splitChild? row28797Orientation.signs box28797_5_gram0_run0 0 0 2 4 (-94560579161479) true = box28797_5_gram0_right := by decide +kernel

private def box28797_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_5_gram0_left.bind (run row28797Orientation.signs 12 0xb8a9ba91a186a672879186219840a2846084617476428042))).map Grid.toRows)
private def box28797_5_gram1_run0 : Option (Grid 12) := box28797_5_gram1_run0Rows.map Grid.ofRows
private theorem box28797_5_gram1_run0_eq : (box28797_5_gram0_left.bind (run row28797Orientation.signs 12 0xb8a9ba91a186a672879186219840a2846084617476428042)) = box28797_5_gram1_run0 := by decide +kernel

private theorem box28797_5_gram1_run : box28797_5_gram0_left.bind (run row28797Orientation.signs 12 0xb8a9ba91a186a672879186219840a2846084617476428042) = box28797_5_gram1_run0 :=
  box28797_5_gram1_run0_eq

private def box28797_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_5_gram1_run0 0 0 2 4 (-113052744374832) false).map Grid.toRows)
private def box28797_5_gram1_left : Option (Grid 12) := box28797_5_gram1_leftRows.map Grid.ofRows
private theorem box28797_5_gram1_left_eq : splitChild? row28797Orientation.signs box28797_5_gram1_run0 0 0 2 4 (-113052744374832) false = box28797_5_gram1_left := by decide +kernel

private def box28797_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_5_gram1_run0 0 0 2 4 (-113052744374832) true).map Grid.toRows)
private def box28797_5_gram1_right : Option (Grid 12) := box28797_5_gram1_rightRows.map Grid.ofRows
private theorem box28797_5_gram1_right_eq : splitChild? row28797Orientation.signs box28797_5_gram1_run0 0 0 2 4 (-113052744374832) true = box28797_5_gram1_right := by decide +kernel

private def box28797_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_5_gram1_left.bind (run row28797Orientation.signs 31 0x865165b995b696b5658461749543867276429681658154814281874186219521532194709840714084305284218461747082874276428142804284213240))).map Grid.toRows)
private def box28797_5_gram2_run0 : Option (Grid 12) := box28797_5_gram2_run0Rows.map Grid.ofRows
private theorem box28797_5_gram2_run0_eq : (box28797_5_gram1_left.bind (run row28797Orientation.signs 31 0x865165b995b696b5658461749543867276429681658154814281874186219521532194709840714084305284218461747082874276428142804284213240)) = box28797_5_gram2_run0 := by decide +kernel

private theorem box28797_5_gram2_run : box28797_5_gram1_left.bind (run row28797Orientation.signs 31 0x865165b995b696b5658461749543867276429681658154814281874186219521532194709840714084305284218461747082874276428142804284213240) = box28797_5_gram2_run0 :=
  box28797_5_gram2_run0_eq

def box28797_5_gram2 : Tree 12 := .close 31 0x865165b995b696b5658461749543867276429681658154814281874186219521532194709840714084305284218461747082874276428142804284213240
private theorem box28797_5_gram2_checked : box28797_5_gram2.checkToFrom row28797Orientation.signs (fun _ => false) box28797_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box28797_5_gram2_run (by decide +kernel)

private def box28797_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_5_gram1_right.bind (run row28797Orientation.signs 32 0x61b5b19292b1b29165819281b2618621b18591438143b86186219470b8a9b1856174849398439043ba91b8619821862194707140a186b16565846174927371927182a67286727062874276426042928132402140))).map Grid.toRows)
private def box28797_5_gram3_run0 : Option (Grid 12) := box28797_5_gram3_run0Rows.map Grid.ofRows
private theorem box28797_5_gram3_run0_eq : (box28797_5_gram1_right.bind (run row28797Orientation.signs 32 0x61b5b19292b1b29165819281b2618621b18591438143b86186219470b8a9b1856174849398439043ba91b8619821862194707140a186b16565846174927371927182a67286727062874276426042928132402140)) = box28797_5_gram3_run0 := by decide +kernel

private def box28797_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_5_gram3_run0.bind (run row28797Orientation.signs 10 0x61b5b19292b1b29165819281b2618621b1859143))).map Grid.toRows)
private def box28797_5_gram3_run32 : Option (Grid 12) := box28797_5_gram3_run32Rows.map Grid.ofRows
private theorem box28797_5_gram3_run32_eq : (box28797_5_gram3_run0.bind (run row28797Orientation.signs 10 0x61b5b19292b1b29165819281b2618621b1859143)) = box28797_5_gram3_run32 := by decide +kernel

private theorem box28797_5_gram3_run : box28797_5_gram1_right.bind (run row28797Orientation.signs 42 0x61b5b19292b1b29165819281b2618621b18591438143b86186219470b8a9b1856174849398439043ba91b8619821862194707140a186b16565846174927371927182a67286727062874276426042928132402140) = box28797_5_gram3_run32 :=
  run_from_eq row28797Orientation.signs 32 10 0x61b5b19292b1b29165819281b2618621b18591438143b86186219470b8a9b1856174849398439043ba91b8619821862194707140a186b16565846174927371927182a67286727062874276426042928132402140 box28797_5_gram3_run0_eq (box28797_5_gram3_run32_eq)

def box28797_5_gram3 : Tree 12 := .close 42 0x61b5b19292b1b29165819281b2618621b18591438143b86186219470b8a9b1856174849398439043ba91b8619821862194707140a186b16565846174927371927182a67286727062874276426042928132402140
private theorem box28797_5_gram3_checked : box28797_5_gram3.checkToFrom row28797Orientation.signs (fun _ => false) box28797_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box28797_5_gram3_run (by decide +kernel)

def box28797_5_gram1 : Tree 12 := .split 12 0xb8a9ba91a186a672879186219840a2846084617476428042 2 4 (-113052744374832) box28797_5_gram2 box28797_5_gram3
private theorem box28797_5_gram1_checked : box28797_5_gram1.checkToFrom row28797Orientation.signs (fun _ => false) box28797_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box28797_5_gram1_run box28797_5_gram1_left_eq box28797_5_gram1_right_eq box28797_5_gram2_checked box28797_5_gram3_checked

private def box28797_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_5_gram0_right.bind (run row28797Orientation.signs 2 0x31203240))).map Grid.toRows)
private def box28797_5_gram4_run0 : Option (Grid 12) := box28797_5_gram4_run0Rows.map Grid.ofRows
private theorem box28797_5_gram4_run0_eq : (box28797_5_gram0_right.bind (run row28797Orientation.signs 2 0x31203240)) = box28797_5_gram4_run0 := by decide +kernel

private theorem box28797_5_gram4_run : box28797_5_gram0_right.bind (run row28797Orientation.signs 2 0x31203240) = box28797_5_gram4_run0 :=
  box28797_5_gram4_run0_eq

def box28797_5_gram4 : Tree 12 := .close 2 0x31203240
private theorem box28797_5_gram4_checked : box28797_5_gram4.checkToFrom row28797Orientation.signs (fun _ => false) box28797_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box28797_5_gram4_run (by decide +kernel)

def box28797_5_gram0 : Tree 12 := .split 27 0x4231321021909273528132812190a6848493927391439073b85354819281428132815461526121909470927021707340924071407130 2 4 (-94560579161479) box28797_5_gram1 box28797_5_gram4
private theorem box28797_5_gram0_checked : box28797_5_gram0.checkToFrom row28797Orientation.signs (fun _ => false) box28797_5_start = true :=
  Tree.checkToFrom_split_eq box28797_5_gram0_run box28797_5_gram0_left_eq box28797_5_gram0_right_eq box28797_5_gram1_checked box28797_5_gram4_checked

def box28797_5 : CoherenceTree 12 := .box box28797_5_gram0

theorem box28797_5_checked : box28797_5.withAngles row28797Pattern row28797Orientation.signs row28797Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28797Pattern) (s := row28797Orientation.signs) (cuts := row28797Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box28797_5_gram0)
    box28797_5_start_eq box28797_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27762 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27762_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27762Pattern row27762Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27762_7_start : Option (Grid 12) := box27762_7_startRows.map Grid.ofRows
private theorem box27762_7_start_eq : (some (angleStart row27762Pattern row27762Cuts (207851678114774, 208221114021707))) = box27762_7_start := by decide +kernel

private def box27762_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_7_start.bind (run row27762Orientation.signs 12 0x213087a13280964087ba7564526373826042803243903280))).map Grid.toRows)
private def box27762_7_gram0_run0 : Option (Grid 12) := box27762_7_gram0_run0Rows.map Grid.ofRows
private theorem box27762_7_gram0_run0_eq : (box27762_7_start.bind (run row27762Orientation.signs 12 0x213087a13280964087ba7564526373826042803243903280)) = box27762_7_gram0_run0 := by decide +kernel

private theorem box27762_7_gram0_run : box27762_7_start.bind (run row27762Orientation.signs 12 0x213087a13280964087ba7564526373826042803243903280) = box27762_7_gram0_run0 :=
  box27762_7_gram0_run0_eq

private def box27762_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_7_gram0_run0 0 0 5 7 (-126840235362682) false).map Grid.toRows)
private def box27762_7_gram0_left : Option (Grid 12) := box27762_7_gram0_leftRows.map Grid.ofRows
private theorem box27762_7_gram0_left_eq : splitChild? row27762Orientation.signs box27762_7_gram0_run0 0 0 5 7 (-126840235362682) false = box27762_7_gram0_left := by decide +kernel

private def box27762_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_7_gram0_run0 0 0 5 7 (-126840235362682) true).map Grid.toRows)
private def box27762_7_gram0_right : Option (Grid 12) := box27762_7_gram0_rightRows.map Grid.ofRows
private theorem box27762_7_gram0_right_eq : splitChild? row27762Orientation.signs box27762_7_gram0_run0 0 0 5 7 (-126840235362682) true = box27762_7_gram0_right := by decide +kernel

private def box27762_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_7_gram0_left.bind (run row27762Orientation.signs 17 0x409290424251213032103295219491829832924092b59574925392b797b5b2755274))).map Grid.toRows)
private def box27762_7_gram1_run0 : Option (Grid 12) := box27762_7_gram1_run0Rows.map Grid.ofRows
private theorem box27762_7_gram1_run0_eq : (box27762_7_gram0_left.bind (run row27762Orientation.signs 17 0x409290424251213032103295219491829832924092b59574925392b797b5b2755274)) = box27762_7_gram1_run0 := by decide +kernel

private theorem box27762_7_gram1_run : box27762_7_gram0_left.bind (run row27762Orientation.signs 17 0x409290424251213032103295219491829832924092b59574925392b797b5b2755274) = box27762_7_gram1_run0 :=
  box27762_7_gram1_run0_eq

def box27762_7_gram1 : Tree 12 := .close 17 0x409290424251213032103295219491829832924092b59574925392b797b5b2755274
private theorem box27762_7_gram1_checked : box27762_7_gram1.checkToFrom row27762Orientation.signs (fun _ => false) box27762_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box27762_7_gram1_run (by decide +kernel)

private def box27762_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_7_gram0_right.bind (run row27762Orientation.signs 2 0x70949754))).map Grid.toRows)
private def box27762_7_gram2_run0 : Option (Grid 12) := box27762_7_gram2_run0Rows.map Grid.ofRows
private theorem box27762_7_gram2_run0_eq : (box27762_7_gram0_right.bind (run row27762Orientation.signs 2 0x70949754)) = box27762_7_gram2_run0 := by decide +kernel

private theorem box27762_7_gram2_run : box27762_7_gram0_right.bind (run row27762Orientation.signs 2 0x70949754) = box27762_7_gram2_run0 :=
  box27762_7_gram2_run0_eq

private def box27762_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_7_gram2_run0 0 0 6 7 (96858126936284) false).map Grid.toRows)
private def box27762_7_gram2_left : Option (Grid 12) := box27762_7_gram2_leftRows.map Grid.ofRows
private theorem box27762_7_gram2_left_eq : splitChild? row27762Orientation.signs box27762_7_gram2_run0 0 0 6 7 (96858126936284) false = box27762_7_gram2_left := by decide +kernel

private def box27762_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_7_gram2_run0 0 0 6 7 (96858126936284) true).map Grid.toRows)
private def box27762_7_gram2_right : Option (Grid 12) := box27762_7_gram2_rightRows.map Grid.ofRows
private theorem box27762_7_gram2_right_eq : splitChild? row27762Orientation.signs box27762_7_gram2_run0 0 0 6 7 (96858126936284) true = box27762_7_gram2_right := by decide +kernel

private def box27762_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_7_gram2_left.bind (run row27762Orientation.signs 1 0xb276))).map Grid.toRows)
private def box27762_7_gram3_run0 : Option (Grid 12) := box27762_7_gram3_run0Rows.map Grid.ofRows
private theorem box27762_7_gram3_run0_eq : (box27762_7_gram2_left.bind (run row27762Orientation.signs 1 0xb276)) = box27762_7_gram3_run0 := by decide +kernel

private theorem box27762_7_gram3_run : box27762_7_gram2_left.bind (run row27762Orientation.signs 1 0xb276) = box27762_7_gram3_run0 :=
  box27762_7_gram3_run0_eq

private def box27762_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_7_gram3_run0 0 0 5 7 (-87955814712928) false).map Grid.toRows)
private def box27762_7_gram3_left : Option (Grid 12) := box27762_7_gram3_leftRows.map Grid.ofRows
private theorem box27762_7_gram3_left_eq : splitChild? row27762Orientation.signs box27762_7_gram3_run0 0 0 5 7 (-87955814712928) false = box27762_7_gram3_left := by decide +kernel

private def box27762_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_7_gram3_run0 0 0 5 7 (-87955814712928) true).map Grid.toRows)
private def box27762_7_gram3_right : Option (Grid 12) := box27762_7_gram3_rightRows.map Grid.ofRows
private theorem box27762_7_gram3_right_eq : splitChild? row27762Orientation.signs box27762_7_gram3_run0 0 0 5 7 (-87955814712928) true = box27762_7_gram3_right := by decide +kernel

private def box27762_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_7_gram3_left.bind (run row27762Orientation.signs 32 0xb094b493b4a2b372b0727032ba71b271a27173214321702140212130321021b7b1a2a2712130321021b7b1622130321021b7b16221303210a2876187218787a1213032102187a475b17561757154))).map Grid.toRows)
private def box27762_7_gram4_run0 : Option (Grid 12) := box27762_7_gram4_run0Rows.map Grid.ofRows
private theorem box27762_7_gram4_run0_eq : (box27762_7_gram3_left.bind (run row27762Orientation.signs 32 0xb094b493b4a2b372b0727032ba71b271a27173214321702140212130321021b7b1a2a2712130321021b7b1622130321021b7b16221303210a2876187218787a1213032102187a475b17561757154)) = box27762_7_gram4_run0 := by decide +kernel

private def box27762_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_7_gram4_run0.bind (run row27762Orientation.signs 7 0xb094b493b4a2b372b0727032ba71))).map Grid.toRows)
private def box27762_7_gram4_run32 : Option (Grid 12) := box27762_7_gram4_run32Rows.map Grid.ofRows
private theorem box27762_7_gram4_run32_eq : (box27762_7_gram4_run0.bind (run row27762Orientation.signs 7 0xb094b493b4a2b372b0727032ba71)) = box27762_7_gram4_run32 := by decide +kernel

private theorem box27762_7_gram4_run : box27762_7_gram3_left.bind (run row27762Orientation.signs 39 0xb094b493b4a2b372b0727032ba71b271a27173214321702140212130321021b7b1a2a2712130321021b7b1622130321021b7b16221303210a2876187218787a1213032102187a475b17561757154) = box27762_7_gram4_run32 :=
  run_from_eq row27762Orientation.signs 32 7 0xb094b493b4a2b372b0727032ba71b271a27173214321702140212130321021b7b1a2a2712130321021b7b1622130321021b7b16221303210a2876187218787a1213032102187a475b17561757154 box27762_7_gram4_run0_eq (box27762_7_gram4_run32_eq)

def box27762_7_gram4 : Tree 12 := .close 39 0xb094b493b4a2b372b0727032ba71b271a27173214321702140212130321021b7b1a2a2712130321021b7b1622130321021b7b16221303210a2876187218787a1213032102187a475b17561757154
private theorem box27762_7_gram4_checked : box27762_7_gram4.checkToFrom row27762Orientation.signs (fun _ => false) box27762_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box27762_7_gram4_run (by decide +kernel)

private def box27762_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_7_gram3_right.bind (run row27762Orientation.signs 15 0x409290429231213032103295917552942194957475a192b797b591759754))).map Grid.toRows)
private def box27762_7_gram5_run0 : Option (Grid 12) := box27762_7_gram5_run0Rows.map Grid.ofRows
private theorem box27762_7_gram5_run0_eq : (box27762_7_gram3_right.bind (run row27762Orientation.signs 15 0x409290429231213032103295917552942194957475a192b797b591759754)) = box27762_7_gram5_run0 := by decide +kernel

private theorem box27762_7_gram5_run : box27762_7_gram3_right.bind (run row27762Orientation.signs 15 0x409290429231213032103295917552942194957475a192b797b591759754) = box27762_7_gram5_run0 :=
  box27762_7_gram5_run0_eq

def box27762_7_gram5 : Tree 12 := .close 15 0x409290429231213032103295917552942194957475a192b797b591759754
private theorem box27762_7_gram5_checked : box27762_7_gram5.checkToFrom row27762Orientation.signs (fun _ => false) box27762_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box27762_7_gram5_run (by decide +kernel)

def box27762_7_gram3 : Tree 12 := .split 1 0xb276 5 7 (-87955814712928) box27762_7_gram4 box27762_7_gram5
private theorem box27762_7_gram3_checked : box27762_7_gram3.checkToFrom row27762Orientation.signs (fun _ => false) box27762_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box27762_7_gram3_run box27762_7_gram3_left_eq box27762_7_gram3_right_eq box27762_7_gram4_checked box27762_7_gram5_checked

private def box27762_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_7_gram2_right.bind (run row27762Orientation.signs 32 0x431040b9b49797b6b07597644382b072964096b797b68476b2767094976460727681964096b761a57094976460727681a6719640618761a57094a674976460727062))).map Grid.toRows)
private def box27762_7_gram6_run0 : Option (Grid 12) := box27762_7_gram6_run0Rows.map Grid.ofRows
private theorem box27762_7_gram6_run0_eq : (box27762_7_gram2_right.bind (run row27762Orientation.signs 32 0x431040b9b49797b6b07597644382b072964096b797b68476b2767094976460727681964096b761a57094976460727681a6719640618761a57094a674976460727062)) = box27762_7_gram6_run0 := by decide +kernel

private def box27762_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_7_gram6_run0.bind (run row27762Orientation.signs 1 0x4310))).map Grid.toRows)
private def box27762_7_gram6_run32 : Option (Grid 12) := box27762_7_gram6_run32Rows.map Grid.ofRows
private theorem box27762_7_gram6_run32_eq : (box27762_7_gram6_run0.bind (run row27762Orientation.signs 1 0x4310)) = box27762_7_gram6_run32 := by decide +kernel

private theorem box27762_7_gram6_run : box27762_7_gram2_right.bind (run row27762Orientation.signs 33 0x431040b9b49797b6b07597644382b072964096b797b68476b2767094976460727681964096b761a57094976460727681a6719640618761a57094a674976460727062) = box27762_7_gram6_run32 :=
  run_from_eq row27762Orientation.signs 32 1 0x431040b9b49797b6b07597644382b072964096b797b68476b2767094976460727681964096b761a57094976460727681a6719640618761a57094a674976460727062 box27762_7_gram6_run0_eq (box27762_7_gram6_run32_eq)

def box27762_7_gram6 : Tree 12 := .close 33 0x431040b9b49797b6b07597644382b072964096b797b68476b2767094976460727681964096b761a57094976460727681a6719640618761a57094a674976460727062
private theorem box27762_7_gram6_checked : box27762_7_gram6.checkToFrom row27762Orientation.signs (fun _ => false) box27762_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box27762_7_gram6_run (by decide +kernel)

def box27762_7_gram2 : Tree 12 := .split 2 0x70949754 6 7 (96858126936284) box27762_7_gram3 box27762_7_gram6
private theorem box27762_7_gram2_checked : box27762_7_gram2.checkToFrom row27762Orientation.signs (fun _ => false) box27762_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27762_7_gram2_run box27762_7_gram2_left_eq box27762_7_gram2_right_eq box27762_7_gram3_checked box27762_7_gram6_checked

def box27762_7_gram0 : Tree 12 := .split 12 0x213087a13280964087ba7564526373826042803243903280 5 7 (-126840235362682) box27762_7_gram1 box27762_7_gram2
private theorem box27762_7_gram0_checked : box27762_7_gram0.checkToFrom row27762Orientation.signs (fun _ => false) box27762_7_start = true :=
  Tree.checkToFrom_split_eq box27762_7_gram0_run box27762_7_gram0_left_eq box27762_7_gram0_right_eq box27762_7_gram1_checked box27762_7_gram2_checked

def box27762_7 : CoherenceTree 12 := .box box27762_7_gram0

theorem box27762_7_checked : box27762_7.withAngles row27762Pattern row27762Orientation.signs row27762Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27762Pattern) (s := row27762Orientation.signs) (cuts := row27762Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27762_7_gram0)
    box27762_7_start_eq box27762_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

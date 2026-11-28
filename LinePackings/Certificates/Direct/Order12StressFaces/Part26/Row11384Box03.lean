module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11384 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11384_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11384Pattern row11384Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11384_3_start : Option (Grid 12) := box11384_3_startRows.map Grid.ofRows
private theorem box11384_3_start_eq : (some (angleStart row11384Pattern row11384Cuts (204896190859312, 205265626766245))) = box11384_3_start := by decide +kernel

private def box11384_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_3_start.bind (run row11384Orientation.signs 15 0x6183425381434031213064b853b8b3984398b18498434398984343813270))).map Grid.toRows)
private def box11384_3_gram0_run0 : Option (Grid 12) := box11384_3_gram0_run0Rows.map Grid.ofRows
private theorem box11384_3_gram0_run0_eq : (box11384_3_start.bind (run row11384Orientation.signs 15 0x6183425381434031213064b853b8b3984398b18498434398984343813270)) = box11384_3_gram0_run0 := by decide +kernel

private theorem box11384_3_gram0_run : box11384_3_start.bind (run row11384Orientation.signs 15 0x6183425381434031213064b853b8b3984398b18498434398984343813270) = box11384_3_gram0_run0 :=
  box11384_3_gram0_run0_eq

private def box11384_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_3_gram0_run0 0 0 0 5 (110614330860691) false).map Grid.toRows)
private def box11384_3_gram0_left : Option (Grid 12) := box11384_3_gram0_leftRows.map Grid.ofRows
private theorem box11384_3_gram0_left_eq : splitChild? row11384Orientation.signs box11384_3_gram0_run0 0 0 0 5 (110614330860691) false = box11384_3_gram0_left := by decide +kernel

private def box11384_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_3_gram0_run0 0 0 0 5 (110614330860691) true).map Grid.toRows)
private def box11384_3_gram0_right : Option (Grid 12) := box11384_3_gram0_rightRows.map Grid.ofRows
private theorem box11384_3_gram0_right_eq : splitChild? row11384Orientation.signs box11384_3_gram0_run0 0 0 0 5 (110614330860691) true = box11384_3_gram0_right := by decide +kernel

private theorem box11384_3_gram1_run : box11384_3_gram0_left.bind (run row11384Orientation.signs 0 0x0) = box11384_3_gram0_left :=
  run_from_zero row11384Orientation.signs 0 box11384_3_gram0_left

private def box11384_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_3_gram0_left 0 0 3 5 (-122725131421764) false).map Grid.toRows)
private def box11384_3_gram1_left : Option (Grid 12) := box11384_3_gram1_leftRows.map Grid.ofRows
private theorem box11384_3_gram1_left_eq : splitChild? row11384Orientation.signs box11384_3_gram0_left 0 0 3 5 (-122725131421764) false = box11384_3_gram1_left := by decide +kernel

private def box11384_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_3_gram0_left 0 0 3 5 (-122725131421764) true).map Grid.toRows)
private def box11384_3_gram1_right : Option (Grid 12) := box11384_3_gram1_rightRows.map Grid.ofRows
private theorem box11384_3_gram1_right_eq : splitChild? row11384Orientation.signs box11384_3_gram0_left 0 0 3 5 (-122725131421764) true = box11384_3_gram1_right := by decide +kernel

private def box11384_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_3_gram1_left.bind (run row11384Orientation.signs 32 0x986464939843964396326432324121304320421096bab6439243a932643232414031213043204210b498b39892a7a376a276b384b46398439243763264323241403121304320645232414031213043203210a9b592544253215395436532))).map Grid.toRows)
private def box11384_3_gram2_run0 : Option (Grid 12) := box11384_3_gram2_run0Rows.map Grid.ofRows
private theorem box11384_3_gram2_run0_eq : (box11384_3_gram1_left.bind (run row11384Orientation.signs 32 0x986464939843964396326432324121304320421096bab6439243a932643232414031213043204210b498b39892a7a376a276b384b46398439243763264323241403121304320645232414031213043203210a9b592544253215395436532)) = box11384_3_gram2_run0 := by decide +kernel

private def box11384_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_3_gram2_run0.bind (run row11384Orientation.signs 15 0x986464939843964396326432324121304320421096bab6439243a9326432))).map Grid.toRows)
private def box11384_3_gram2_run32 : Option (Grid 12) := box11384_3_gram2_run32Rows.map Grid.ofRows
private theorem box11384_3_gram2_run32_eq : (box11384_3_gram2_run0.bind (run row11384Orientation.signs 15 0x986464939843964396326432324121304320421096bab6439243a9326432)) = box11384_3_gram2_run32 := by decide +kernel

private theorem box11384_3_gram2_run : box11384_3_gram1_left.bind (run row11384Orientation.signs 47 0x986464939843964396326432324121304320421096bab6439243a932643232414031213043204210b498b39892a7a376a276b384b46398439243763264323241403121304320645232414031213043203210a9b592544253215395436532) = box11384_3_gram2_run32 :=
  run_from_eq row11384Orientation.signs 32 15 0x986464939843964396326432324121304320421096bab6439243a932643232414031213043204210b498b39892a7a376a276b384b46398439243763264323241403121304320645232414031213043203210a9b592544253215395436532 box11384_3_gram2_run0_eq (box11384_3_gram2_run32_eq)

def box11384_3_gram2 : Tree 12 := .close 47 0x986464939843964396326432324121304320421096bab6439243a932643232414031213043204210b498b39892a7a376a276b384b46398439243763264323241403121304320645232414031213043203210a9b592544253215395436532
private theorem box11384_3_gram2_checked : box11384_3_gram2.checkToFrom row11384Orientation.signs (fun _ => false) box11384_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box11384_3_gram2_run (by decide +kernel)

private def box11384_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_3_gram1_right.bind (run row11384Orientation.signs 22 0x956396ba92a79687a953b1722130b2a6a376a2763276b2a5768565b3a263b653b785b385a375958365738753))).map Grid.toRows)
private def box11384_3_gram3_run0 : Option (Grid 12) := box11384_3_gram3_run0Rows.map Grid.ofRows
private theorem box11384_3_gram3_run0_eq : (box11384_3_gram1_right.bind (run row11384Orientation.signs 22 0x956396ba92a79687a953b1722130b2a6a376a2763276b2a5768565b3a263b653b785b385a375958365738753)) = box11384_3_gram3_run0 := by decide +kernel

private theorem box11384_3_gram3_run : box11384_3_gram1_right.bind (run row11384Orientation.signs 22 0x956396ba92a79687a953b1722130b2a6a376a2763276b2a5768565b3a263b653b785b385a375958365738753) = box11384_3_gram3_run0 :=
  box11384_3_gram3_run0_eq

private def box11384_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_3_gram3_run0 0 0 0 5 (63721298008666) false).map Grid.toRows)
private def box11384_3_gram3_left : Option (Grid 12) := box11384_3_gram3_leftRows.map Grid.ofRows
private theorem box11384_3_gram3_left_eq : splitChild? row11384Orientation.signs box11384_3_gram3_run0 0 0 0 5 (63721298008666) false = box11384_3_gram3_left := by decide +kernel

private def box11384_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_3_gram3_run0 0 0 0 5 (63721298008666) true).map Grid.toRows)
private def box11384_3_gram3_right : Option (Grid 12) := box11384_3_gram3_rightRows.map Grid.ofRows
private theorem box11384_3_gram3_right_eq : splitChild? row11384Orientation.signs box11384_3_gram3_run0 0 0 0 5 (63721298008666) true = box11384_3_gram3_right := by decide +kernel

private def box11384_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_3_gram3_left.bind (run row11384Orientation.signs 32 0x219882969186987521949254829342939583827395639263875391438143615296326532934153104210321096ba4398918698755194925495634263a953875396536452615265324031213053205120321064b861b8b498439891869876a376916381637632613221303210615221505120))).map Grid.toRows)
private def box11384_3_gram4_run0 : Option (Grid 12) := box11384_3_gram4_run0Rows.map Grid.ofRows
private theorem box11384_3_gram4_run0_eq : (box11384_3_gram3_left.bind (run row11384Orientation.signs 32 0x219882969186987521949254829342939583827395639263875391438143615296326532934153104210321096ba4398918698755194925495634263a953875396536452615265324031213053205120321064b861b8b498439891869876a376916381637632613221303210615221505120)) = box11384_3_gram4_run0 := by decide +kernel

private def box11384_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_3_gram4_run0.bind (run row11384Orientation.signs 25 0x219882969186987521949254829342939583827395639263875391438143615296326532934153104210321096ba43989186))).map Grid.toRows)
private def box11384_3_gram4_run32 : Option (Grid 12) := box11384_3_gram4_run32Rows.map Grid.ofRows
private theorem box11384_3_gram4_run32_eq : (box11384_3_gram4_run0.bind (run row11384Orientation.signs 25 0x219882969186987521949254829342939583827395639263875391438143615296326532934153104210321096ba43989186)) = box11384_3_gram4_run32 := by decide +kernel

private theorem box11384_3_gram4_run : box11384_3_gram3_left.bind (run row11384Orientation.signs 57 0x219882969186987521949254829342939583827395639263875391438143615296326532934153104210321096ba4398918698755194925495634263a953875396536452615265324031213053205120321064b861b8b498439891869876a376916381637632613221303210615221505120) = box11384_3_gram4_run32 :=
  run_from_eq row11384Orientation.signs 32 25 0x219882969186987521949254829342939583827395639263875391438143615296326532934153104210321096ba4398918698755194925495634263a953875396536452615265324031213053205120321064b861b8b498439891869876a376916381637632613221303210615221505120 box11384_3_gram4_run0_eq (box11384_3_gram4_run32_eq)

def box11384_3_gram4 : Tree 12 := .close 57 0x219882969186987521949254829342939583827395639263875391438143615296326532934153104210321096ba4398918698755194925495634263a953875396536452615265324031213053205120321064b861b8b498439891869876a376916381637632613221303210615221505120
private theorem box11384_3_gram4_checked : box11384_3_gram4.checkToFrom row11384Orientation.signs (fun _ => false) box11384_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box11384_3_gram4_run (by decide +kernel)

private def box11384_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_3_gram3_right.bind (run row11384Orientation.signs 19 0x9186986491646493964343616480645096ba61b88163a9536571958061309054645260524250))).map Grid.toRows)
private def box11384_3_gram5_run0 : Option (Grid 12) := box11384_3_gram5_run0Rows.map Grid.ofRows
private theorem box11384_3_gram5_run0_eq : (box11384_3_gram3_right.bind (run row11384Orientation.signs 19 0x9186986491646493964343616480645096ba61b88163a9536571958061309054645260524250)) = box11384_3_gram5_run0 := by decide +kernel

private theorem box11384_3_gram5_run : box11384_3_gram3_right.bind (run row11384Orientation.signs 19 0x9186986491646493964343616480645096ba61b88163a9536571958061309054645260524250) = box11384_3_gram5_run0 :=
  box11384_3_gram5_run0_eq

def box11384_3_gram5 : Tree 12 := .close 19 0x9186986491646493964343616480645096ba61b88163a9536571958061309054645260524250
private theorem box11384_3_gram5_checked : box11384_3_gram5.checkToFrom row11384Orientation.signs (fun _ => false) box11384_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box11384_3_gram5_run (by decide +kernel)

def box11384_3_gram3 : Tree 12 := .split 22 0x956396ba92a79687a953b1722130b2a6a376a2763276b2a5768565b3a263b653b785b385a375958365738753 0 5 (63721298008666) box11384_3_gram4 box11384_3_gram5
private theorem box11384_3_gram3_checked : box11384_3_gram3.checkToFrom row11384Orientation.signs (fun _ => false) box11384_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box11384_3_gram3_run box11384_3_gram3_left_eq box11384_3_gram3_right_eq box11384_3_gram4_checked box11384_3_gram5_checked

def box11384_3_gram1 : Tree 12 := .split 0 0x0 3 5 (-122725131421764) box11384_3_gram2 box11384_3_gram3
private theorem box11384_3_gram1_checked : box11384_3_gram1.checkToFrom row11384Orientation.signs (fun _ => false) box11384_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11384_3_gram1_run box11384_3_gram1_left_eq box11384_3_gram1_right_eq box11384_3_gram2_checked box11384_3_gram3_checked

private def box11384_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_3_gram0_right.bind (run row11384Orientation.signs 14 0x631061b8b1848163b653814365716031613053104310405360526580))).map Grid.toRows)
private def box11384_3_gram6_run0 : Option (Grid 12) := box11384_3_gram6_run0Rows.map Grid.ofRows
private theorem box11384_3_gram6_run0_eq : (box11384_3_gram0_right.bind (run row11384Orientation.signs 14 0x631061b8b1848163b653814365716031613053104310405360526580)) = box11384_3_gram6_run0 := by decide +kernel

private theorem box11384_3_gram6_run : box11384_3_gram0_right.bind (run row11384Orientation.signs 14 0x631061b8b1848163b653814365716031613053104310405360526580) = box11384_3_gram6_run0 :=
  box11384_3_gram6_run0_eq

def box11384_3_gram6 : Tree 12 := .close 14 0x631061b8b1848163b653814365716031613053104310405360526580
private theorem box11384_3_gram6_checked : box11384_3_gram6.checkToFrom row11384Orientation.signs (fun _ => false) box11384_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box11384_3_gram6_run (by decide +kernel)

def box11384_3_gram0 : Tree 12 := .split 15 0x6183425381434031213064b853b8b3984398b18498434398984343813270 0 5 (110614330860691) box11384_3_gram1 box11384_3_gram6
private theorem box11384_3_gram0_checked : box11384_3_gram0.checkToFrom row11384Orientation.signs (fun _ => false) box11384_3_start = true :=
  Tree.checkToFrom_split_eq box11384_3_gram0_run box11384_3_gram0_left_eq box11384_3_gram0_right_eq box11384_3_gram1_checked box11384_3_gram6_checked

def box11384_3 : CoherenceTree 12 := .box box11384_3_gram0

theorem box11384_3_checked : box11384_3.withAngles row11384Pattern row11384Orientation.signs row11384Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11384Pattern) (s := row11384Orientation.signs) (cuts := row11384Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11384_3_gram0)
    box11384_3_start_eq box11384_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10678 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10678_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10678Pattern row10678Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box10678_8_start : Option (Grid 12) := box10678_8_startRows.map Grid.ofRows
private theorem box10678_8_start_eq : (some (angleStart row10678Pattern row10678Cuts (207112806300908, 207482242207841))) = box10678_8_start := by decide +kernel

private def box10678_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_8_start.bind (run row10678Orientation.signs 11 0x32102130321040312130321074ba9083439121303210))).map Grid.toRows)
private def box10678_8_gram0_run0 : Option (Grid 12) := box10678_8_gram0_run0Rows.map Grid.ofRows
private theorem box10678_8_gram0_run0_eq : (box10678_8_start.bind (run row10678Orientation.signs 11 0x32102130321040312130321074ba9083439121303210)) = box10678_8_gram0_run0 := by decide +kernel

private theorem box10678_8_gram0_run : box10678_8_start.bind (run row10678Orientation.signs 11 0x32102130321040312130321074ba9083439121303210) = box10678_8_gram0_run0 :=
  box10678_8_gram0_run0_eq

private def box10678_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_8_gram0_run0 0 0 4 7 (-99932984032999) false).map Grid.toRows)
private def box10678_8_gram0_left : Option (Grid 12) := box10678_8_gram0_leftRows.map Grid.ofRows
private theorem box10678_8_gram0_left_eq : splitChild? row10678Orientation.signs box10678_8_gram0_run0 0 0 4 7 (-99932984032999) false = box10678_8_gram0_left := by decide +kernel

private def box10678_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_8_gram0_run0 0 0 4 7 (-99932984032999) true).map Grid.toRows)
private def box10678_8_gram0_right : Option (Grid 12) := box10678_8_gram0_rightRows.map Grid.ofRows
private theorem box10678_8_gram0_right_eq : splitChild? row10678Orientation.signs box10678_8_gram0_run0 0 0 4 7 (-99932984032999) true = box10678_8_gram0_right := by decide +kernel

private def box10678_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_8_gram0_left.bind (run row10678Orientation.signs 32 0x20969276907660b497849084b67487547254b05492b142b1b2514251b04174ba64b9b4a75487518742b5b985b87575b451b4b9a4b1a45084a9749574b174a174b074875470838143403174ba43b7b4a775b48794a1949784a97474bab4a7978474bab4a7))).map Grid.toRows)
private def box10678_8_gram1_run0 : Option (Grid 12) := box10678_8_gram1_run0Rows.map Grid.ofRows
private theorem box10678_8_gram1_run0_eq : (box10678_8_gram0_left.bind (run row10678Orientation.signs 32 0x20969276907660b497849084b67487547254b05492b142b1b2514251b04174ba64b9b4a75487518742b5b985b87575b451b4b9a4b1a45084a9749574b174a174b074875470838143403174ba43b7b4a775b48794a1949784a97474bab4a7978474bab4a7)) = box10678_8_gram1_run0 := by decide +kernel

private def box10678_8_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_8_gram1_run0.bind (run row10678Orientation.signs 18 0x20969276907660b497849084b67487547254b05492b142b1b2514251b04174ba64b9b4a7))).map Grid.toRows)
private def box10678_8_gram1_run32 : Option (Grid 12) := box10678_8_gram1_run32Rows.map Grid.ofRows
private theorem box10678_8_gram1_run32_eq : (box10678_8_gram1_run0.bind (run row10678Orientation.signs 18 0x20969276907660b497849084b67487547254b05492b142b1b2514251b04174ba64b9b4a7)) = box10678_8_gram1_run32 := by decide +kernel

private theorem box10678_8_gram1_run : box10678_8_gram0_left.bind (run row10678Orientation.signs 50 0x20969276907660b497849084b67487547254b05492b142b1b2514251b04174ba64b9b4a75487518742b5b985b87575b451b4b9a4b1a45084a9749574b174a174b074875470838143403174ba43b7b4a775b48794a1949784a97474bab4a7978474bab4a7) = box10678_8_gram1_run32 :=
  run_from_eq row10678Orientation.signs 32 18 0x20969276907660b497849084b67487547254b05492b142b1b2514251b04174ba64b9b4a75487518742b5b985b87575b451b4b9a4b1a45084a9749574b174a174b074875470838143403174ba43b7b4a775b48794a1949784a97474bab4a7978474bab4a7 box10678_8_gram1_run0_eq (box10678_8_gram1_run32_eq)

def box10678_8_gram1 : Tree 12 := .close 50 0x20969276907660b497849084b67487547254b05492b142b1b2514251b04174ba64b9b4a75487518742b5b985b87575b451b4b9a4b1a45084a9749574b174a174b074875470838143403174ba43b7b4a775b48794a1949784a97474bab4a7978474bab4a7
private theorem box10678_8_gram1_checked : box10678_8_gram1.checkToFrom row10678Orientation.signs (fun _ => false) box10678_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box10678_8_gram1_run (by decide +kernel)

private def box10678_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_8_gram0_right.bind (run row10678Orientation.signs 9 0x431040314310403143104031431040314310))).map Grid.toRows)
private def box10678_8_gram2_run0 : Option (Grid 12) := box10678_8_gram2_run0Rows.map Grid.ofRows
private theorem box10678_8_gram2_run0_eq : (box10678_8_gram0_right.bind (run row10678Orientation.signs 9 0x431040314310403143104031431040314310)) = box10678_8_gram2_run0 := by decide +kernel

private theorem box10678_8_gram2_run : box10678_8_gram0_right.bind (run row10678Orientation.signs 9 0x431040314310403143104031431040314310) = box10678_8_gram2_run0 :=
  box10678_8_gram2_run0_eq

private def box10678_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_8_gram2_run0 0 0 3 4 (94276455055781) false).map Grid.toRows)
private def box10678_8_gram2_left : Option (Grid 12) := box10678_8_gram2_leftRows.map Grid.ofRows
private theorem box10678_8_gram2_left_eq : splitChild? row10678Orientation.signs box10678_8_gram2_run0 0 0 3 4 (94276455055781) false = box10678_8_gram2_left := by decide +kernel

private def box10678_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_8_gram2_run0 0 0 3 4 (94276455055781) true).map Grid.toRows)
private def box10678_8_gram2_right : Option (Grid 12) := box10678_8_gram2_rightRows.map Grid.ofRows
private theorem box10678_8_gram2_right_eq : splitChild? row10678Orientation.signs box10678_8_gram2_run0 0 0 3 4 (94276455055781) true = box10678_8_gram2_right := by decide +kernel

private def box10678_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_8_gram2_left.bind (run row10678Orientation.signs 12 0x75ba5183a5439084403150434391b1a453849184a1838143))).map Grid.toRows)
private def box10678_8_gram3_run0 : Option (Grid 12) := box10678_8_gram3_run0Rows.map Grid.ofRows
private theorem box10678_8_gram3_run0_eq : (box10678_8_gram2_left.bind (run row10678Orientation.signs 12 0x75ba5183a5439084403150434391b1a453849184a1838143)) = box10678_8_gram3_run0 := by decide +kernel

private theorem box10678_8_gram3_run : box10678_8_gram2_left.bind (run row10678Orientation.signs 12 0x75ba5183a5439084403150434391b1a453849184a1838143) = box10678_8_gram3_run0 :=
  box10678_8_gram3_run0_eq

private def box10678_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_8_gram3_run0 0 0 4 7 (-61625195447457) false).map Grid.toRows)
private def box10678_8_gram3_left : Option (Grid 12) := box10678_8_gram3_leftRows.map Grid.ofRows
private theorem box10678_8_gram3_left_eq : splitChild? row10678Orientation.signs box10678_8_gram3_run0 0 0 4 7 (-61625195447457) false = box10678_8_gram3_left := by decide +kernel

private def box10678_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_8_gram3_run0 0 0 4 7 (-61625195447457) true).map Grid.toRows)
private def box10678_8_gram3_right : Option (Grid 12) := box10678_8_gram3_rightRows.map Grid.ofRows
private theorem box10678_8_gram3_right_eq : splitChild? row10678Orientation.signs box10678_8_gram3_run0 0 0 4 7 (-61625195447457) true = box10678_8_gram3_right := by decide +kernel

private def box10678_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_8_gram3_left.bind (run row10678Orientation.signs 32 0x907670b460b49764b05450626052975164b0649865b460b450b486949084b074b05451838143403164b043b7b074b354b054b07353415174b0747054b37575b451b4b154b4a7))).map Grid.toRows)
private def box10678_8_gram4_run0 : Option (Grid 12) := box10678_8_gram4_run0Rows.map Grid.ofRows
private theorem box10678_8_gram4_run0_eq : (box10678_8_gram3_left.bind (run row10678Orientation.signs 32 0x907670b460b49764b05450626052975164b0649865b460b450b486949084b074b05451838143403164b043b7b074b354b054b07353415174b0747054b37575b451b4b154b4a7)) = box10678_8_gram4_run0 := by decide +kernel

private def box10678_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_8_gram4_run0.bind (run row10678Orientation.signs 3 0x907670b460b4))).map Grid.toRows)
private def box10678_8_gram4_run32 : Option (Grid 12) := box10678_8_gram4_run32Rows.map Grid.ofRows
private theorem box10678_8_gram4_run32_eq : (box10678_8_gram4_run0.bind (run row10678Orientation.signs 3 0x907670b460b4)) = box10678_8_gram4_run32 := by decide +kernel

private theorem box10678_8_gram4_run : box10678_8_gram3_left.bind (run row10678Orientation.signs 35 0x907670b460b49764b05450626052975164b0649865b460b450b486949084b074b05451838143403164b043b7b074b354b054b07353415174b0747054b37575b451b4b154b4a7) = box10678_8_gram4_run32 :=
  run_from_eq row10678Orientation.signs 32 3 0x907670b460b49764b05450626052975164b0649865b460b450b486949084b074b05451838143403164b043b7b074b354b054b07353415174b0747054b37575b451b4b154b4a7 box10678_8_gram4_run0_eq (box10678_8_gram4_run32_eq)

def box10678_8_gram4 : Tree 12 := .close 35 0x907670b460b49764b05450626052975164b0649865b460b450b486949084b074b05451838143403164b043b7b074b354b054b07353415174b0747054b37575b451b4b154b4a7
private theorem box10678_8_gram4_checked : box10678_8_gram4.checkToFrom row10678Orientation.signs (fun _ => false) box10678_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box10678_8_gram4_run (by decide +kernel)

private def box10678_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_8_gram3_right.bind (run row10678Orientation.signs 3 0x907397437043))).map Grid.toRows)
private def box10678_8_gram5_run0 : Option (Grid 12) := box10678_8_gram5_run0Rows.map Grid.ofRows
private theorem box10678_8_gram5_run0_eq : (box10678_8_gram3_right.bind (run row10678Orientation.signs 3 0x907397437043)) = box10678_8_gram5_run0 := by decide +kernel

private theorem box10678_8_gram5_run : box10678_8_gram3_right.bind (run row10678Orientation.signs 3 0x907397437043) = box10678_8_gram5_run0 :=
  box10678_8_gram5_run0_eq

def box10678_8_gram5 : Tree 12 := .close 3 0x907397437043
private theorem box10678_8_gram5_checked : box10678_8_gram5.checkToFrom row10678Orientation.signs (fun _ => false) box10678_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box10678_8_gram5_run (by decide +kernel)

def box10678_8_gram3 : Tree 12 := .split 12 0x75ba5183a5439084403150434391b1a453849184a1838143 4 7 (-61625195447457) box10678_8_gram4 box10678_8_gram5
private theorem box10678_8_gram3_checked : box10678_8_gram3.checkToFrom row10678Orientation.signs (fun _ => false) box10678_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box10678_8_gram3_run box10678_8_gram3_left_eq box10678_8_gram3_right_eq box10678_8_gram4_checked box10678_8_gram5_checked

private def box10678_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_8_gram2_right.bind (run row10678Orientation.signs 32 0x31909062923160b4b0a493849184b074705481437430431075baa5b7b4a75084705480434031a5407430431075baa5b750847093a04380434031a540431075ba938490845084a04380434031a54043105084a0438043a04140314310a1838143403143104031))).map Grid.toRows)
private def box10678_8_gram6_run0 : Option (Grid 12) := box10678_8_gram6_run0Rows.map Grid.ofRows
private theorem box10678_8_gram6_run0_eq : (box10678_8_gram2_right.bind (run row10678Orientation.signs 32 0x31909062923160b4b0a493849184b074705481437430431075baa5b7b4a75084705480434031a5407430431075baa5b750847093a04380434031a540431075ba938490845084a04380434031a54043105084a0438043a04140314310a1838143403143104031)) = box10678_8_gram6_run0 := by decide +kernel

private def box10678_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_8_gram6_run0.bind (run row10678Orientation.signs 19 0x31909062923160b4b0a493849184b074705481437430431075baa5b7b4a75084705480434031))).map Grid.toRows)
private def box10678_8_gram6_run32 : Option (Grid 12) := box10678_8_gram6_run32Rows.map Grid.ofRows
private theorem box10678_8_gram6_run32_eq : (box10678_8_gram6_run0.bind (run row10678Orientation.signs 19 0x31909062923160b4b0a493849184b074705481437430431075baa5b7b4a75084705480434031)) = box10678_8_gram6_run32 := by decide +kernel

private theorem box10678_8_gram6_run : box10678_8_gram2_right.bind (run row10678Orientation.signs 51 0x31909062923160b4b0a493849184b074705481437430431075baa5b7b4a75084705480434031a5407430431075baa5b750847093a04380434031a540431075ba938490845084a04380434031a54043105084a0438043a04140314310a1838143403143104031) = box10678_8_gram6_run32 :=
  run_from_eq row10678Orientation.signs 32 19 0x31909062923160b4b0a493849184b074705481437430431075baa5b7b4a75084705480434031a5407430431075baa5b750847093a04380434031a540431075ba938490845084a04380434031a54043105084a0438043a04140314310a1838143403143104031 box10678_8_gram6_run0_eq (box10678_8_gram6_run32_eq)

def box10678_8_gram6 : Tree 12 := .close 51 0x31909062923160b4b0a493849184b074705481437430431075baa5b7b4a75084705480434031a5407430431075baa5b750847093a04380434031a540431075ba938490845084a04380434031a54043105084a0438043a04140314310a1838143403143104031
private theorem box10678_8_gram6_checked : box10678_8_gram6.checkToFrom row10678Orientation.signs (fun _ => false) box10678_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box10678_8_gram6_run (by decide +kernel)

def box10678_8_gram2 : Tree 12 := .split 9 0x431040314310403143104031431040314310 3 4 (94276455055781) box10678_8_gram3 box10678_8_gram6
private theorem box10678_8_gram2_checked : box10678_8_gram2.checkToFrom row10678Orientation.signs (fun _ => false) box10678_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box10678_8_gram2_run box10678_8_gram2_left_eq box10678_8_gram2_right_eq box10678_8_gram3_checked box10678_8_gram6_checked

def box10678_8_gram0 : Tree 12 := .split 11 0x32102130321040312130321074ba9083439121303210 4 7 (-99932984032999) box10678_8_gram1 box10678_8_gram2
private theorem box10678_8_gram0_checked : box10678_8_gram0.checkToFrom row10678Orientation.signs (fun _ => false) box10678_8_start = true :=
  Tree.checkToFrom_split_eq box10678_8_gram0_run box10678_8_gram0_left_eq box10678_8_gram0_right_eq box10678_8_gram1_checked box10678_8_gram2_checked

def box10678_8 : CoherenceTree 12 := .box box10678_8_gram0

theorem box10678_8_checked : box10678_8.withAngles row10678Pattern row10678Orientation.signs row10678Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10678Pattern) (s := row10678Orientation.signs) (cuts := row10678Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box10678_8_gram0)
    box10678_8_start_eq box10678_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10732 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10732_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10732Pattern row10732Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box10732_3_start : Option (Grid 12) := box10732_3_startRows.map Grid.ofRows
private theorem box10732_3_start_eq : (some (angleStart row10732Pattern row10732Cuts (204896190859312, 205265626766245))) = box10732_3_start := by decide +kernel

private def box10732_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_3_start.bind (run row10732Orientation.signs 17 0x92712130321043989384213032104398a986b1949384439190414031438021303210))).map Grid.toRows)
private def box10732_3_gram0_run0 : Option (Grid 12) := box10732_3_gram0_run0Rows.map Grid.ofRows
private theorem box10732_3_gram0_run0_eq : (box10732_3_start.bind (run row10732Orientation.signs 17 0x92712130321043989384213032104398a986b1949384439190414031438021303210)) = box10732_3_gram0_run0 := by decide +kernel

private theorem box10732_3_gram0_run : box10732_3_start.bind (run row10732Orientation.signs 17 0x92712130321043989384213032104398a986b1949384439190414031438021303210) = box10732_3_gram0_run0 :=
  box10732_3_gram0_run0_eq

private def box10732_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_3_gram0_run0 0 0 5 10 (102180378544398) false).map Grid.toRows)
private def box10732_3_gram0_left : Option (Grid 12) := box10732_3_gram0_leftRows.map Grid.ofRows
private theorem box10732_3_gram0_left_eq : splitChild? row10732Orientation.signs box10732_3_gram0_run0 0 0 5 10 (102180378544398) false = box10732_3_gram0_left := by decide +kernel

private def box10732_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_3_gram0_run0 0 0 5 10 (102180378544398) true).map Grid.toRows)
private def box10732_3_gram0_right : Option (Grid 12) := box10732_3_gram0_rightRows.map Grid.ofRows
private theorem box10732_3_gram0_right_eq : splitChild? row10732Orientation.signs box10732_3_gram0_run0 0 0 5 10 (102180378544398) true = box10732_3_gram0_right := by decide +kernel

private def box10732_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_3_gram0_left.bind (run row10732Orientation.signs 18 0x8295a38493848793814364808540439893849084a0425042403143989384439842a59384))).map Grid.toRows)
private def box10732_3_gram1_run0 : Option (Grid 12) := box10732_3_gram1_run0Rows.map Grid.ofRows
private theorem box10732_3_gram1_run0_eq : (box10732_3_gram0_left.bind (run row10732Orientation.signs 18 0x8295a38493848793814364808540439893849084a0425042403143989384439842a59384)) = box10732_3_gram1_run0 := by decide +kernel

private theorem box10732_3_gram1_run : box10732_3_gram0_left.bind (run row10732Orientation.signs 18 0x8295a38493848793814364808540439893849084a0425042403143989384439842a59384) = box10732_3_gram1_run0 :=
  box10732_3_gram1_run0_eq

private def box10732_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_3_gram1_run0 0 0 9 10 (126192800193955) false).map Grid.toRows)
private def box10732_3_gram1_left : Option (Grid 12) := box10732_3_gram1_leftRows.map Grid.ofRows
private theorem box10732_3_gram1_left_eq : splitChild? row10732Orientation.signs box10732_3_gram1_run0 0 0 9 10 (126192800193955) false = box10732_3_gram1_left := by decide +kernel

private def box10732_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_3_gram1_run0 0 0 9 10 (126192800193955) true).map Grid.toRows)
private def box10732_3_gram1_right : Option (Grid 12) := box10732_3_gram1_rightRows.map Grid.ofRows
private theorem box10732_3_gram1_right_eq : splitChild? row10732Orientation.signs box10732_3_gram1_run0 0 0 9 10 (126192800193955) true = box10732_3_gram1_right := by decide +kernel

private def box10732_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_3_gram1_left.bind (run row10732Orientation.signs 17 0x80a2a082a042824142a04296a086a0429271a04142a064a982a972a960a8a197a094))).map Grid.toRows)
private def box10732_3_gram2_run0 : Option (Grid 12) := box10732_3_gram2_run0Rows.map Grid.ofRows
private theorem box10732_3_gram2_run0_eq : (box10732_3_gram1_left.bind (run row10732Orientation.signs 17 0x80a2a082a042824142a04296a086a0429271a04142a064a982a972a960a8a197a094)) = box10732_3_gram2_run0 := by decide +kernel

private theorem box10732_3_gram2_run : box10732_3_gram1_left.bind (run row10732Orientation.signs 17 0x80a2a082a042824142a04296a086a0429271a04142a064a982a972a960a8a197a094) = box10732_3_gram2_run0 :=
  box10732_3_gram2_run0_eq

def box10732_3_gram2 : Tree 12 := .close 17 0x80a2a082a042824142a04296a086a0429271a04142a064a982a972a960a8a197a094
private theorem box10732_3_gram2_checked : box10732_3_gram2.checkToFrom row10732Orientation.signs (fun _ => false) box10732_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box10732_3_gram2_run (by decide +kernel)

private def box10732_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_3_gram1_right.bind (run row10732Orientation.signs 11 0x718387a6a79474a6a794748387a674a6a093a7b9a394))).map Grid.toRows)
private def box10732_3_gram3_run0 : Option (Grid 12) := box10732_3_gram3_run0Rows.map Grid.ofRows
private theorem box10732_3_gram3_run0_eq : (box10732_3_gram1_right.bind (run row10732Orientation.signs 11 0x718387a6a79474a6a794748387a674a6a093a7b9a394)) = box10732_3_gram3_run0 := by decide +kernel

private theorem box10732_3_gram3_run : box10732_3_gram1_right.bind (run row10732Orientation.signs 11 0x718387a6a79474a6a794748387a674a6a093a7b9a394) = box10732_3_gram3_run0 :=
  box10732_3_gram3_run0_eq

private def box10732_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_3_gram3_run0 0 0 5 10 (59504321850520) false).map Grid.toRows)
private def box10732_3_gram3_left : Option (Grid 12) := box10732_3_gram3_leftRows.map Grid.ofRows
private theorem box10732_3_gram3_left_eq : splitChild? row10732Orientation.signs box10732_3_gram3_run0 0 0 5 10 (59504321850520) false = box10732_3_gram3_left := by decide +kernel

private def box10732_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_3_gram3_run0 0 0 5 10 (59504321850520) true).map Grid.toRows)
private def box10732_3_gram3_right : Option (Grid 12) := box10732_3_gram3_rightRows.map Grid.ofRows
private theorem box10732_3_gram3_right_eq : splitChild? row10732Orientation.signs box10732_3_gram3_run0 0 0 5 10 (59504321850520) true = box10732_3_gram3_right := by decide +kernel

private def box10732_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_3_gram3_left.bind (run row10732Orientation.signs 9 0x90a6a096a082906260a882a5a05450a2a052))).map Grid.toRows)
private def box10732_3_gram4_run0 : Option (Grid 12) := box10732_3_gram4_run0Rows.map Grid.ofRows
private theorem box10732_3_gram4_run0_eq : (box10732_3_gram3_left.bind (run row10732Orientation.signs 9 0x90a6a096a082906260a882a5a05450a2a052)) = box10732_3_gram4_run0 := by decide +kernel

private theorem box10732_3_gram4_run : box10732_3_gram3_left.bind (run row10732Orientation.signs 9 0x90a6a096a082906260a882a5a05450a2a052) = box10732_3_gram4_run0 :=
  box10732_3_gram4_run0_eq

def box10732_3_gram4 : Tree 12 := .close 9 0x90a6a096a082906260a882a5a05450a2a052
private theorem box10732_3_gram4_checked : box10732_3_gram4.checkToFrom row10732Orientation.signs (fun _ => false) box10732_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box10732_3_gram4_run (by decide +kernel)

private def box10732_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_3_gram3_right.bind (run row10732Orientation.signs 32 0xa09660a4a09490848073a0b2b0a260729062706272919271b0414031213072ba32ba64a964a860a84398a3b7b397b197938797a687a6a296b9a5b4a5b2a592a5a894a794a394a954a054))).map Grid.toRows)
private def box10732_3_gram5_run0 : Option (Grid 12) := box10732_3_gram5_run0Rows.map Grid.ofRows
private theorem box10732_3_gram5_run0_eq : (box10732_3_gram3_right.bind (run row10732Orientation.signs 32 0xa09660a4a09490848073a0b2b0a260729062706272919271b0414031213072ba32ba64a964a860a84398a3b7b397b197938797a687a6a296b9a5b4a5b2a592a5a894a794a394a954a054)) = box10732_3_gram5_run0 := by decide +kernel

private def box10732_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_3_gram5_run0.bind (run row10732Orientation.signs 5 0xa09660a4a09490848073))).map Grid.toRows)
private def box10732_3_gram5_run32 : Option (Grid 12) := box10732_3_gram5_run32Rows.map Grid.ofRows
private theorem box10732_3_gram5_run32_eq : (box10732_3_gram5_run0.bind (run row10732Orientation.signs 5 0xa09660a4a09490848073)) = box10732_3_gram5_run32 := by decide +kernel

private theorem box10732_3_gram5_run : box10732_3_gram3_right.bind (run row10732Orientation.signs 37 0xa09660a4a09490848073a0b2b0a260729062706272919271b0414031213072ba32ba64a964a860a84398a3b7b397b197938797a687a6a296b9a5b4a5b2a592a5a894a794a394a954a054) = box10732_3_gram5_run32 :=
  run_from_eq row10732Orientation.signs 32 5 0xa09660a4a09490848073a0b2b0a260729062706272919271b0414031213072ba32ba64a964a860a84398a3b7b397b197938797a687a6a296b9a5b4a5b2a592a5a894a794a394a954a054 box10732_3_gram5_run0_eq (box10732_3_gram5_run32_eq)

def box10732_3_gram5 : Tree 12 := .close 37 0xa09660a4a09490848073a0b2b0a260729062706272919271b0414031213072ba32ba64a964a860a84398a3b7b397b197938797a687a6a296b9a5b4a5b2a592a5a894a794a394a954a054
private theorem box10732_3_gram5_checked : box10732_3_gram5.checkToFrom row10732Orientation.signs (fun _ => false) box10732_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box10732_3_gram5_run (by decide +kernel)

def box10732_3_gram3 : Tree 12 := .split 11 0x718387a6a79474a6a794748387a674a6a093a7b9a394 5 10 (59504321850520) box10732_3_gram4 box10732_3_gram5
private theorem box10732_3_gram3_checked : box10732_3_gram3.checkToFrom row10732Orientation.signs (fun _ => false) box10732_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box10732_3_gram3_run box10732_3_gram3_left_eq box10732_3_gram3_right_eq box10732_3_gram4_checked box10732_3_gram5_checked

def box10732_3_gram1 : Tree 12 := .split 18 0x8295a38493848793814364808540439893849084a0425042403143989384439842a59384 9 10 (126192800193955) box10732_3_gram2 box10732_3_gram3
private theorem box10732_3_gram1_checked : box10732_3_gram1.checkToFrom row10732Orientation.signs (fun _ => false) box10732_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box10732_3_gram1_run box10732_3_gram1_left_eq box10732_3_gram1_right_eq box10732_3_gram2_checked box10732_3_gram3_checked

private def box10732_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_3_gram0_right.bind (run row10732Orientation.signs 17 0x40988094906260a892a5a042a0414031a5984398a197429664a592a542a59384a954))).map Grid.toRows)
private def box10732_3_gram6_run0 : Option (Grid 12) := box10732_3_gram6_run0Rows.map Grid.ofRows
private theorem box10732_3_gram6_run0_eq : (box10732_3_gram0_right.bind (run row10732Orientation.signs 17 0x40988094906260a892a5a042a0414031a5984398a197429664a592a542a59384a954)) = box10732_3_gram6_run0 := by decide +kernel

private theorem box10732_3_gram6_run : box10732_3_gram0_right.bind (run row10732Orientation.signs 17 0x40988094906260a892a5a042a0414031a5984398a197429664a592a542a59384a954) = box10732_3_gram6_run0 :=
  box10732_3_gram6_run0_eq

def box10732_3_gram6 : Tree 12 := .close 17 0x40988094906260a892a5a042a0414031a5984398a197429664a592a542a59384a954
private theorem box10732_3_gram6_checked : box10732_3_gram6.checkToFrom row10732Orientation.signs (fun _ => false) box10732_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box10732_3_gram6_run (by decide +kernel)

def box10732_3_gram0 : Tree 12 := .split 17 0x92712130321043989384213032104398a986b1949384439190414031438021303210 5 10 (102180378544398) box10732_3_gram1 box10732_3_gram6
private theorem box10732_3_gram0_checked : box10732_3_gram0.checkToFrom row10732Orientation.signs (fun _ => false) box10732_3_start = true :=
  Tree.checkToFrom_split_eq box10732_3_gram0_run box10732_3_gram0_left_eq box10732_3_gram0_right_eq box10732_3_gram1_checked box10732_3_gram6_checked

def box10732_3 : CoherenceTree 12 := .box box10732_3_gram0

theorem box10732_3_checked : box10732_3.withAngles row10732Pattern row10732Orientation.signs row10732Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10732Pattern) (s := row10732Orientation.signs) (cuts := row10732Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box10732_3_gram0)
    box10732_3_start_eq box10732_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

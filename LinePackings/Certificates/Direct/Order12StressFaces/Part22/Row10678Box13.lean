module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10678Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10678 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10678_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10678Pattern row10678Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box10678_13_start : Option (Grid 12) := box10678_13_startRows.map Grid.ofRows
private theorem box10678_13_start_eq : (some (angleStart row10678Pattern row10678Cuts (208959985835573, 209329421742506))) = box10678_13_start := by decide +kernel

private def box10678_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_13_start.bind (run row10678Orientation.signs 9 0x21303210213032102130321074ba90834391))).map Grid.toRows)
private def box10678_13_gram0_run0 : Option (Grid 12) := box10678_13_gram0_run0Rows.map Grid.ofRows
private theorem box10678_13_gram0_run0_eq : (box10678_13_start.bind (run row10678Orientation.signs 9 0x21303210213032102130321074ba90834391)) = box10678_13_gram0_run0 := by decide +kernel

private theorem box10678_13_gram0_run : box10678_13_start.bind (run row10678Orientation.signs 9 0x21303210213032102130321074ba90834391) = box10678_13_gram0_run0 :=
  box10678_13_gram0_run0_eq

private def box10678_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_13_gram0_run0 0 0 4 7 (-103904103528703) false).map Grid.toRows)
private def box10678_13_gram0_left : Option (Grid 12) := box10678_13_gram0_leftRows.map Grid.ofRows
private theorem box10678_13_gram0_left_eq : splitChild? row10678Orientation.signs box10678_13_gram0_run0 0 0 4 7 (-103904103528703) false = box10678_13_gram0_left := by decide +kernel

private def box10678_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_13_gram0_run0 0 0 4 7 (-103904103528703) true).map Grid.toRows)
private def box10678_13_gram0_right : Option (Grid 12) := box10678_13_gram0_rightRows.map Grid.ofRows
private theorem box10678_13_gram0_right_eq : splitChild? row10678Orientation.signs box10678_13_gram0_run0 0 0 4 7 (-103904103528703) true = box10678_13_gram0_right := by decide +kernel

private def box10678_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_13_gram0_left.bind (run row10678Orientation.signs 8 0x74bab4a774bab4a774bab4a774bab4a7))).map Grid.toRows)
private def box10678_13_gram1_run0 : Option (Grid 12) := box10678_13_gram1_run0Rows.map Grid.ofRows
private theorem box10678_13_gram1_run0_eq : (box10678_13_gram0_left.bind (run row10678Orientation.signs 8 0x74bab4a774bab4a774bab4a774bab4a7)) = box10678_13_gram1_run0 := by decide +kernel

private theorem box10678_13_gram1_run : box10678_13_gram0_left.bind (run row10678Orientation.signs 8 0x74bab4a774bab4a774bab4a774bab4a7) = box10678_13_gram1_run0 :=
  box10678_13_gram1_run0_eq

def box10678_13_gram1 : Tree 12 := .close 8 0x74bab4a774bab4a774bab4a774bab4a7
private theorem box10678_13_gram1_checked : box10678_13_gram1.checkToFrom row10678Orientation.signs (fun _ => false) box10678_13_gram0_left = true :=
  Tree.checkToFrom_close_eq box10678_13_gram1_run (by decide +kernel)

private def box10678_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_13_gram0_right.bind (run row10678Orientation.signs 2 0x43104031))).map Grid.toRows)
private def box10678_13_gram2_run0 : Option (Grid 12) := box10678_13_gram2_run0Rows.map Grid.ofRows
private theorem box10678_13_gram2_run0_eq : (box10678_13_gram0_right.bind (run row10678Orientation.signs 2 0x43104031)) = box10678_13_gram2_run0 := by decide +kernel

private theorem box10678_13_gram2_run : box10678_13_gram0_right.bind (run row10678Orientation.signs 2 0x43104031) = box10678_13_gram2_run0 :=
  box10678_13_gram2_run0_eq

private def box10678_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_13_gram2_run0 0 0 3 4 (98403020531550) false).map Grid.toRows)
private def box10678_13_gram2_left : Option (Grid 12) := box10678_13_gram2_leftRows.map Grid.ofRows
private theorem box10678_13_gram2_left_eq : splitChild? row10678Orientation.signs box10678_13_gram2_run0 0 0 3 4 (98403020531550) false = box10678_13_gram2_left := by decide +kernel

private def box10678_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_13_gram2_run0 0 0 3 4 (98403020531550) true).map Grid.toRows)
private def box10678_13_gram2_right : Option (Grid 12) := box10678_13_gram2_rightRows.map Grid.ofRows
private theorem box10678_13_gram2_right_eq : splitChild? row10678Orientation.signs box10678_13_gram2_run0 0 0 3 4 (98403020531550) true = box10678_13_gram2_right := by decide +kernel

private def box10678_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_13_gram2_left.bind (run row10678Orientation.signs 6 0x403193844391538491848143))).map Grid.toRows)
private def box10678_13_gram3_run0 : Option (Grid 12) := box10678_13_gram3_run0Rows.map Grid.ofRows
private theorem box10678_13_gram3_run0_eq : (box10678_13_gram2_left.bind (run row10678Orientation.signs 6 0x403193844391538491848143)) = box10678_13_gram3_run0 := by decide +kernel

private theorem box10678_13_gram3_run : box10678_13_gram2_left.bind (run row10678Orientation.signs 6 0x403193844391538491848143) = box10678_13_gram3_run0 :=
  box10678_13_gram3_run0_eq

private def box10678_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_13_gram3_run0 0 0 4 7 (-66341232893707) false).map Grid.toRows)
private def box10678_13_gram3_left : Option (Grid 12) := box10678_13_gram3_leftRows.map Grid.ofRows
private theorem box10678_13_gram3_left_eq : splitChild? row10678Orientation.signs box10678_13_gram3_run0 0 0 4 7 (-66341232893707) false = box10678_13_gram3_left := by decide +kernel

private def box10678_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_13_gram3_run0 0 0 4 7 (-66341232893707) true).map Grid.toRows)
private def box10678_13_gram3_right : Option (Grid 12) := box10678_13_gram3_rightRows.map Grid.ofRows
private theorem box10678_13_gram3_right_eq : splitChild? row10678Orientation.signs box10678_13_gram3_run0 0 0 4 7 (-66341232893707) true = box10678_13_gram3_right := by decide +kernel

private def box10678_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_13_gram3_left.bind (run row10678Orientation.signs 4 0x75b475baa5b4b4a7))).map Grid.toRows)
private def box10678_13_gram4_run0 : Option (Grid 12) := box10678_13_gram4_run0Rows.map Grid.ofRows
private theorem box10678_13_gram4_run0_eq : (box10678_13_gram3_left.bind (run row10678Orientation.signs 4 0x75b475baa5b4b4a7)) = box10678_13_gram4_run0 := by decide +kernel

private theorem box10678_13_gram4_run : box10678_13_gram3_left.bind (run row10678Orientation.signs 4 0x75b475baa5b4b4a7) = box10678_13_gram4_run0 :=
  box10678_13_gram4_run0_eq

private def box10678_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_13_gram4_run0 0 0 3 4 (79548414516504) false).map Grid.toRows)
private def box10678_13_gram4_left : Option (Grid 12) := box10678_13_gram4_leftRows.map Grid.ofRows
private theorem box10678_13_gram4_left_eq : splitChild? row10678Orientation.signs box10678_13_gram4_run0 0 0 3 4 (79548414516504) false = box10678_13_gram4_left := by decide +kernel

private def box10678_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_13_gram4_run0 0 0 3 4 (79548414516504) true).map Grid.toRows)
private def box10678_13_gram4_right : Option (Grid 12) := box10678_13_gram4_rightRows.map Grid.ofRows
private theorem box10678_13_gram4_right_eq : splitChild? row10678Orientation.signs box10678_13_gram4_run0 0 0 3 4 (79548414516504) true = box10678_13_gram4_right := by decide +kernel

private def box10678_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_13_gram4_left.bind (run row10678Orientation.signs 15 0x9374749397439751519851b497a4b1a4a194b1545183a943914381439341))).map Grid.toRows)
private def box10678_13_gram5_run0 : Option (Grid 12) := box10678_13_gram5_run0Rows.map Grid.ofRows
private theorem box10678_13_gram5_run0_eq : (box10678_13_gram4_left.bind (run row10678Orientation.signs 15 0x9374749397439751519851b497a4b1a4a194b1545183a943914381439341)) = box10678_13_gram5_run0 := by decide +kernel

private theorem box10678_13_gram5_run : box10678_13_gram4_left.bind (run row10678Orientation.signs 15 0x9374749397439751519851b497a4b1a4a194b1545183a943914381439341) = box10678_13_gram5_run0 :=
  box10678_13_gram5_run0_eq

def box10678_13_gram5 : Tree 12 := .close 15 0x9374749397439751519851b497a4b1a4a194b1545183a943914381439341
private theorem box10678_13_gram5_checked : box10678_13_gram5.checkToFrom row10678Orientation.signs (fun _ => false) box10678_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box10678_13_gram5_run (by decide +kernel)

private def box10678_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_13_gram4_right.bind (run row10678Orientation.signs 24 0x906292313240429660b46498869464b0b074b0547054b07392314210b3759384538490845084b0747054804350434031))).map Grid.toRows)
private def box10678_13_gram6_run0 : Option (Grid 12) := box10678_13_gram6_run0Rows.map Grid.ofRows
private theorem box10678_13_gram6_run0_eq : (box10678_13_gram4_right.bind (run row10678Orientation.signs 24 0x906292313240429660b46498869464b0b074b0547054b07392314210b3759384538490845084b0747054804350434031)) = box10678_13_gram6_run0 := by decide +kernel

private theorem box10678_13_gram6_run : box10678_13_gram4_right.bind (run row10678Orientation.signs 24 0x906292313240429660b46498869464b0b074b0547054b07392314210b3759384538490845084b0747054804350434031) = box10678_13_gram6_run0 :=
  box10678_13_gram6_run0_eq

def box10678_13_gram6 : Tree 12 := .close 24 0x906292313240429660b46498869464b0b074b0547054b07392314210b3759384538490845084b0747054804350434031
private theorem box10678_13_gram6_checked : box10678_13_gram6.checkToFrom row10678Orientation.signs (fun _ => false) box10678_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box10678_13_gram6_run (by decide +kernel)

def box10678_13_gram4 : Tree 12 := .split 4 0x75b475baa5b4b4a7 3 4 (79548414516504) box10678_13_gram5 box10678_13_gram6
private theorem box10678_13_gram4_checked : box10678_13_gram4.checkToFrom row10678Orientation.signs (fun _ => false) box10678_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box10678_13_gram4_run box10678_13_gram4_left_eq box10678_13_gram4_right_eq box10678_13_gram5_checked box10678_13_gram6_checked

private def box10678_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_13_gram3_right.bind (run row10678Orientation.signs 6 0x431040988094907397437043))).map Grid.toRows)
private def box10678_13_gram7_run0 : Option (Grid 12) := box10678_13_gram7_run0Rows.map Grid.ofRows
private theorem box10678_13_gram7_run0_eq : (box10678_13_gram3_right.bind (run row10678Orientation.signs 6 0x431040988094907397437043)) = box10678_13_gram7_run0 := by decide +kernel

private theorem box10678_13_gram7_run : box10678_13_gram3_right.bind (run row10678Orientation.signs 6 0x431040988094907397437043) = box10678_13_gram7_run0 :=
  box10678_13_gram7_run0_eq

def box10678_13_gram7 : Tree 12 := .close 6 0x431040988094907397437043
private theorem box10678_13_gram7_checked : box10678_13_gram7.checkToFrom row10678Orientation.signs (fun _ => false) box10678_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box10678_13_gram7_run (by decide +kernel)

def box10678_13_gram3 : Tree 12 := .split 6 0x403193844391538491848143 4 7 (-66341232893707) box10678_13_gram4 box10678_13_gram7
private theorem box10678_13_gram3_checked : box10678_13_gram3.checkToFrom row10678Orientation.signs (fun _ => false) box10678_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box10678_13_gram3_run box10678_13_gram3_left_eq box10678_13_gram3_right_eq box10678_13_gram4_checked box10678_13_gram7_checked

private def box10678_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_13_gram2_right.bind (run row10678Orientation.signs 22 0x4031431075bab4a7b0a4a540a04340314310a09490845084a943804340314310938440314310403143104031))).map Grid.toRows)
private def box10678_13_gram8_run0 : Option (Grid 12) := box10678_13_gram8_run0Rows.map Grid.ofRows
private theorem box10678_13_gram8_run0_eq : (box10678_13_gram2_right.bind (run row10678Orientation.signs 22 0x4031431075bab4a7b0a4a540a04340314310a09490845084a943804340314310938440314310403143104031)) = box10678_13_gram8_run0 := by decide +kernel

private theorem box10678_13_gram8_run : box10678_13_gram2_right.bind (run row10678Orientation.signs 22 0x4031431075bab4a7b0a4a540a04340314310a09490845084a943804340314310938440314310403143104031) = box10678_13_gram8_run0 :=
  box10678_13_gram8_run0_eq

private def box10678_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_13_gram8_run0 0 0 4 7 (-68265281404884) false).map Grid.toRows)
private def box10678_13_gram8_left : Option (Grid 12) := box10678_13_gram8_leftRows.map Grid.ofRows
private theorem box10678_13_gram8_left_eq : splitChild? row10678Orientation.signs box10678_13_gram8_run0 0 0 4 7 (-68265281404884) false = box10678_13_gram8_left := by decide +kernel

private def box10678_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10678Orientation.signs box10678_13_gram8_run0 0 0 4 7 (-68265281404884) true).map Grid.toRows)
private def box10678_13_gram8_right : Option (Grid 12) := box10678_13_gram8_rightRows.map Grid.ofRows
private theorem box10678_13_gram8_right_eq : splitChild? row10678Orientation.signs box10678_13_gram8_run0 0 0 4 7 (-68265281404884) true = box10678_13_gram8_right := by decide +kernel

private def box10678_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_13_gram8_left.bind (run row10678Orientation.signs 24 0xb960b94060b990b6b096b98560b49062923164b09580b84060b450b4b9a49184b074b054b4a75084b074814380437043))).map Grid.toRows)
private def box10678_13_gram9_run0 : Option (Grid 12) := box10678_13_gram9_run0Rows.map Grid.ofRows
private theorem box10678_13_gram9_run0_eq : (box10678_13_gram8_left.bind (run row10678Orientation.signs 24 0xb960b94060b990b6b096b98560b49062923164b09580b84060b450b4b9a49184b074b054b4a75084b074814380437043)) = box10678_13_gram9_run0 := by decide +kernel

private theorem box10678_13_gram9_run : box10678_13_gram8_left.bind (run row10678Orientation.signs 24 0xb960b94060b990b6b096b98560b49062923164b09580b84060b450b4b9a49184b074b054b4a75084b074814380437043) = box10678_13_gram9_run0 :=
  box10678_13_gram9_run0_eq

def box10678_13_gram9 : Tree 12 := .close 24 0xb960b94060b990b6b096b98560b49062923164b09580b84060b450b4b9a49184b074b054b4a75084b074814380437043
private theorem box10678_13_gram9_checked : box10678_13_gram9.checkToFrom row10678Orientation.signs (fun _ => false) box10678_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box10678_13_gram9_run (by decide +kernel)

private def box10678_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10678_13_gram8_right.bind (run row10678Orientation.signs 11 0x92707250754097309084508450747093804370434310))).map Grid.toRows)
private def box10678_13_gram10_run0 : Option (Grid 12) := box10678_13_gram10_run0Rows.map Grid.ofRows
private theorem box10678_13_gram10_run0_eq : (box10678_13_gram8_right.bind (run row10678Orientation.signs 11 0x92707250754097309084508450747093804370434310)) = box10678_13_gram10_run0 := by decide +kernel

private theorem box10678_13_gram10_run : box10678_13_gram8_right.bind (run row10678Orientation.signs 11 0x92707250754097309084508450747093804370434310) = box10678_13_gram10_run0 :=
  box10678_13_gram10_run0_eq

def box10678_13_gram10 : Tree 12 := .close 11 0x92707250754097309084508450747093804370434310
private theorem box10678_13_gram10_checked : box10678_13_gram10.checkToFrom row10678Orientation.signs (fun _ => false) box10678_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box10678_13_gram10_run (by decide +kernel)

def box10678_13_gram8 : Tree 12 := .split 22 0x4031431075bab4a7b0a4a540a04340314310a09490845084a943804340314310938440314310403143104031 4 7 (-68265281404884) box10678_13_gram9 box10678_13_gram10
private theorem box10678_13_gram8_checked : box10678_13_gram8.checkToFrom row10678Orientation.signs (fun _ => false) box10678_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box10678_13_gram8_run box10678_13_gram8_left_eq box10678_13_gram8_right_eq box10678_13_gram9_checked box10678_13_gram10_checked

def box10678_13_gram2 : Tree 12 := .split 2 0x43104031 3 4 (98403020531550) box10678_13_gram3 box10678_13_gram8
private theorem box10678_13_gram2_checked : box10678_13_gram2.checkToFrom row10678Orientation.signs (fun _ => false) box10678_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box10678_13_gram2_run box10678_13_gram2_left_eq box10678_13_gram2_right_eq box10678_13_gram3_checked box10678_13_gram8_checked

def box10678_13_gram0 : Tree 12 := .split 9 0x21303210213032102130321074ba90834391 4 7 (-103904103528703) box10678_13_gram1 box10678_13_gram2
private theorem box10678_13_gram0_checked : box10678_13_gram0.checkToFrom row10678Orientation.signs (fun _ => false) box10678_13_start = true :=
  Tree.checkToFrom_split_eq box10678_13_gram0_run box10678_13_gram0_left_eq box10678_13_gram0_right_eq box10678_13_gram1_checked box10678_13_gram2_checked

def box10678_13 : CoherenceTree 12 := .box box10678_13_gram0

theorem box10678_13_checked : box10678_13.withAngles row10678Pattern row10678Orientation.signs row10678Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10678Pattern) (s := row10678Orientation.signs) (cuts := row10678Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box10678_13_gram0)
    box10678_13_start_eq box10678_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

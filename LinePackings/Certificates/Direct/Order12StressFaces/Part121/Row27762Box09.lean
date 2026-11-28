module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27762 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27762_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27762Pattern row27762Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27762_9_start : Option (Grid 12) := box27762_9_startRows.map Grid.ofRows
private theorem box27762_9_start_eq : (some (angleStart row27762Pattern row27762Cuts (208590549928640, 208959985835573))) = box27762_9_start := by decide +kernel

private def box27762_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_9_start.bind (run row27762Orientation.signs 9 0x213032809640756452637382604280323280))).map Grid.toRows)
private def box27762_9_gram0_run0 : Option (Grid 12) := box27762_9_gram0_run0Rows.map Grid.ofRows
private theorem box27762_9_gram0_run0_eq : (box27762_9_start.bind (run row27762Orientation.signs 9 0x213032809640756452637382604280323280)) = box27762_9_gram0_run0 := by decide +kernel

private theorem box27762_9_gram0_run : box27762_9_start.bind (run row27762Orientation.signs 9 0x213032809640756452637382604280323280) = box27762_9_gram0_run0 :=
  box27762_9_gram0_run0_eq

private def box27762_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_9_gram0_run0 0 0 5 7 (-126676915688971) false).map Grid.toRows)
private def box27762_9_gram0_left : Option (Grid 12) := box27762_9_gram0_leftRows.map Grid.ofRows
private theorem box27762_9_gram0_left_eq : splitChild? row27762Orientation.signs box27762_9_gram0_run0 0 0 5 7 (-126676915688971) false = box27762_9_gram0_left := by decide +kernel

private def box27762_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_9_gram0_run0 0 0 5 7 (-126676915688971) true).map Grid.toRows)
private def box27762_9_gram0_right : Option (Grid 12) := box27762_9_gram0_rightRows.map Grid.ofRows
private theorem box27762_9_gram0_right_eq : splitChild? row27762Orientation.signs box27762_9_gram0_run0 0 0 5 7 (-126676915688971) true = box27762_9_gram0_right := by decide +kernel

private def box27762_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_9_gram0_left.bind (run row27762Orientation.signs 21 0x725152412130321032952194715492539152213052b792b5329595747564925376b292b752b797b5b275))).map Grid.toRows)
private def box27762_9_gram1_run0 : Option (Grid 12) := box27762_9_gram1_run0Rows.map Grid.ofRows
private theorem box27762_9_gram1_run0_eq : (box27762_9_gram0_left.bind (run row27762Orientation.signs 21 0x725152412130321032952194715492539152213052b792b5329595747564925376b292b752b797b5b275)) = box27762_9_gram1_run0 := by decide +kernel

private theorem box27762_9_gram1_run : box27762_9_gram0_left.bind (run row27762Orientation.signs 21 0x725152412130321032952194715492539152213052b792b5329595747564925376b292b752b797b5b275) = box27762_9_gram1_run0 :=
  box27762_9_gram1_run0_eq

def box27762_9_gram1 : Tree 12 := .close 21 0x725152412130321032952194715492539152213052b792b5329595747564925376b292b752b797b5b275
private theorem box27762_9_gram1_checked : box27762_9_gram1.checkToFrom row27762Orientation.signs (fun _ => false) box27762_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box27762_9_gram1_run (by decide +kernel)

private def box27762_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_9_gram0_right.bind (run row27762Orientation.signs 2 0x70949754))).map Grid.toRows)
private def box27762_9_gram2_run0 : Option (Grid 12) := box27762_9_gram2_run0Rows.map Grid.ofRows
private theorem box27762_9_gram2_run0_eq : (box27762_9_gram0_right.bind (run row27762Orientation.signs 2 0x70949754)) = box27762_9_gram2_run0 := by decide +kernel

private theorem box27762_9_gram2_run : box27762_9_gram0_right.bind (run row27762Orientation.signs 2 0x70949754) = box27762_9_gram2_run0 :=
  box27762_9_gram2_run0_eq

private def box27762_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_9_gram2_run0 0 0 6 7 (95649094110851) false).map Grid.toRows)
private def box27762_9_gram2_left : Option (Grid 12) := box27762_9_gram2_leftRows.map Grid.ofRows
private theorem box27762_9_gram2_left_eq : splitChild? row27762Orientation.signs box27762_9_gram2_run0 0 0 6 7 (95649094110851) false = box27762_9_gram2_left := by decide +kernel

private def box27762_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_9_gram2_run0 0 0 6 7 (95649094110851) true).map Grid.toRows)
private def box27762_9_gram2_right : Option (Grid 12) := box27762_9_gram2_rightRows.map Grid.ofRows
private theorem box27762_9_gram2_right_eq : splitChild? row27762Orientation.signs box27762_9_gram2_run0 0 0 6 7 (95649094110851) true = box27762_9_gram2_right := by decide +kernel

private def box27762_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_9_gram2_left.bind (run row27762Orientation.signs 1 0xb276))).map Grid.toRows)
private def box27762_9_gram3_run0 : Option (Grid 12) := box27762_9_gram3_run0Rows.map Grid.ofRows
private theorem box27762_9_gram3_run0_eq : (box27762_9_gram2_left.bind (run row27762Orientation.signs 1 0xb276)) = box27762_9_gram3_run0 := by decide +kernel

private theorem box27762_9_gram3_run : box27762_9_gram2_left.bind (run row27762Orientation.signs 1 0xb276) = box27762_9_gram3_run0 :=
  box27762_9_gram3_run0_eq

private def box27762_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_9_gram3_run0 0 0 5 7 (-88646335927271) false).map Grid.toRows)
private def box27762_9_gram3_left : Option (Grid 12) := box27762_9_gram3_leftRows.map Grid.ofRows
private theorem box27762_9_gram3_left_eq : splitChild? row27762Orientation.signs box27762_9_gram3_run0 0 0 5 7 (-88646335927271) false = box27762_9_gram3_left := by decide +kernel

private def box27762_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_9_gram3_run0 0 0 5 7 (-88646335927271) true).map Grid.toRows)
private def box27762_9_gram3_right : Option (Grid 12) := box27762_9_gram3_rightRows.map Grid.ofRows
private theorem box27762_9_gram3_right_eq : splitChild? row27762Orientation.signs box27762_9_gram3_run0 0 0 5 7 (-88646335927271) true = box27762_9_gram3_right := by decide +kernel

private def box27762_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_9_gram3_left.bind (run row27762Orientation.signs 4 0xa28787a1b1757154))).map Grid.toRows)
private def box27762_9_gram4_run0 : Option (Grid 12) := box27762_9_gram4_run0Rows.map Grid.ofRows
private theorem box27762_9_gram4_run0_eq : (box27762_9_gram3_left.bind (run row27762Orientation.signs 4 0xa28787a1b1757154)) = box27762_9_gram4_run0 := by decide +kernel

private theorem box27762_9_gram4_run : box27762_9_gram3_left.bind (run row27762Orientation.signs 4 0xa28787a1b1757154) = box27762_9_gram4_run0 :=
  box27762_9_gram4_run0_eq

private def box27762_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_9_gram4_run0 0 0 6 7 (61665693106589) false).map Grid.toRows)
private def box27762_9_gram4_left : Option (Grid 12) := box27762_9_gram4_leftRows.map Grid.ofRows
private theorem box27762_9_gram4_left_eq : splitChild? row27762Orientation.signs box27762_9_gram4_run0 0 0 6 7 (61665693106589) false = box27762_9_gram4_left := by decide +kernel

private def box27762_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_9_gram4_run0 0 0 6 7 (61665693106589) true).map Grid.toRows)
private def box27762_9_gram4_right : Option (Grid 12) := box27762_9_gram4_rightRows.map Grid.ofRows
private theorem box27762_9_gram4_right_eq : splitChild? row27762Orientation.signs box27762_9_gram4_run0 0 0 6 7 (61665693106589) true = box27762_9_gram4_right := by decide +kernel

private def box27762_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_9_gram4_left.bind (run row27762Orientation.signs 1 0xb762))).map Grid.toRows)
private def box27762_9_gram5_run0 : Option (Grid 12) := box27762_9_gram5_run0Rows.map Grid.ofRows
private theorem box27762_9_gram5_run0_eq : (box27762_9_gram4_left.bind (run row27762Orientation.signs 1 0xb762)) = box27762_9_gram5_run0 := by decide +kernel

private theorem box27762_9_gram5_run : box27762_9_gram4_left.bind (run row27762Orientation.signs 1 0xb762) = box27762_9_gram5_run0 :=
  box27762_9_gram5_run0_eq

def box27762_9_gram5 : Tree 12 := .close 1 0xb762
private theorem box27762_9_gram5_checked : box27762_9_gram5.checkToFrom row27762Orientation.signs (fun _ => false) box27762_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27762_9_gram5_run (by decide +kernel)

private def box27762_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_9_gram4_right.bind (run row27762Orientation.signs 16 0xb593b372b271732153212130321021b7b1a22130321021b7b162618752766175))).map Grid.toRows)
private def box27762_9_gram6_run0 : Option (Grid 12) := box27762_9_gram6_run0Rows.map Grid.ofRows
private theorem box27762_9_gram6_run0_eq : (box27762_9_gram4_right.bind (run row27762Orientation.signs 16 0xb593b372b271732153212130321021b7b1a22130321021b7b162618752766175)) = box27762_9_gram6_run0 := by decide +kernel

private theorem box27762_9_gram6_run : box27762_9_gram4_right.bind (run row27762Orientation.signs 16 0xb593b372b271732153212130321021b7b1a22130321021b7b162618752766175) = box27762_9_gram6_run0 :=
  box27762_9_gram6_run0_eq

def box27762_9_gram6 : Tree 12 := .close 16 0xb593b372b271732153212130321021b7b1a22130321021b7b162618752766175
private theorem box27762_9_gram6_checked : box27762_9_gram6.checkToFrom row27762Orientation.signs (fun _ => false) box27762_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box27762_9_gram6_run (by decide +kernel)

def box27762_9_gram4 : Tree 12 := .split 4 0xa28787a1b1757154 6 7 (61665693106589) box27762_9_gram5 box27762_9_gram6
private theorem box27762_9_gram4_checked : box27762_9_gram4.checkToFrom row27762Orientation.signs (fun _ => false) box27762_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box27762_9_gram4_run box27762_9_gram4_left_eq box27762_9_gram4_right_eq box27762_9_gram5_checked box27762_9_gram6_checked

private def box27762_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_9_gram3_right.bind (run row27762Orientation.signs 12 0x50baa0b950b9b0a9b072a0727094a974a05497b5a4759754))).map Grid.toRows)
private def box27762_9_gram7_run0 : Option (Grid 12) := box27762_9_gram7_run0Rows.map Grid.ofRows
private theorem box27762_9_gram7_run0_eq : (box27762_9_gram3_right.bind (run row27762Orientation.signs 12 0x50baa0b950b9b0a9b072a0727094a974a05497b5a4759754)) = box27762_9_gram7_run0 := by decide +kernel

private theorem box27762_9_gram7_run : box27762_9_gram3_right.bind (run row27762Orientation.signs 12 0x50baa0b950b9b0a9b072a0727094a974a05497b5a4759754) = box27762_9_gram7_run0 :=
  box27762_9_gram7_run0_eq

def box27762_9_gram7 : Tree 12 := .close 12 0x50baa0b950b9b0a9b072a0727094a974a05497b5a4759754
private theorem box27762_9_gram7_checked : box27762_9_gram7.checkToFrom row27762Orientation.signs (fun _ => false) box27762_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box27762_9_gram7_run (by decide +kernel)

def box27762_9_gram3 : Tree 12 := .split 1 0xb276 5 7 (-88646335927271) box27762_9_gram4 box27762_9_gram7
private theorem box27762_9_gram3_checked : box27762_9_gram3.checkToFrom row27762Orientation.signs (fun _ => false) box27762_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box27762_9_gram3_run box27762_9_gram3_left_eq box27762_9_gram3_right_eq box27762_9_gram4_checked box27762_9_gram7_checked

private def box27762_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_9_gram2_right.bind (run row27762Orientation.signs 32 0x40b9b49797b69764b0727681964096b797b6b27661a57094976460727681a671964096b7618797b661a5b07570949764607275a1a6718761964096b7618797b67094976460728761964096b7618770949764607276818761964061a570949764607296407094a674976460727062))).map Grid.toRows)
private def box27762_9_gram8_run0 : Option (Grid 12) := box27762_9_gram8_run0Rows.map Grid.ofRows
private theorem box27762_9_gram8_run0_eq : (box27762_9_gram2_right.bind (run row27762Orientation.signs 32 0x40b9b49797b69764b0727681964096b797b6b27661a57094976460727681a671964096b7618797b661a5b07570949764607275a1a6718761964096b7618797b67094976460728761964096b7618770949764607276818761964061a570949764607296407094a674976460727062)) = box27762_9_gram8_run0 := by decide +kernel

private def box27762_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_9_gram8_run0.bind (run row27762Orientation.signs 23 0x40b9b49797b69764b0727681964096b797b6b27661a57094976460727681a671964096b7618797b661a5b0757094))).map Grid.toRows)
private def box27762_9_gram8_run32 : Option (Grid 12) := box27762_9_gram8_run32Rows.map Grid.ofRows
private theorem box27762_9_gram8_run32_eq : (box27762_9_gram8_run0.bind (run row27762Orientation.signs 23 0x40b9b49797b69764b0727681964096b797b6b27661a57094976460727681a671964096b7618797b661a5b0757094)) = box27762_9_gram8_run32 := by decide +kernel

private theorem box27762_9_gram8_run : box27762_9_gram2_right.bind (run row27762Orientation.signs 55 0x40b9b49797b69764b0727681964096b797b6b27661a57094976460727681a671964096b7618797b661a5b07570949764607275a1a6718761964096b7618797b67094976460728761964096b7618770949764607276818761964061a570949764607296407094a674976460727062) = box27762_9_gram8_run32 :=
  run_from_eq row27762Orientation.signs 32 23 0x40b9b49797b69764b0727681964096b797b6b27661a57094976460727681a671964096b7618797b661a5b07570949764607275a1a6718761964096b7618797b67094976460728761964096b7618770949764607276818761964061a570949764607296407094a674976460727062 box27762_9_gram8_run0_eq (box27762_9_gram8_run32_eq)

def box27762_9_gram8 : Tree 12 := .close 55 0x40b9b49797b69764b0727681964096b797b6b27661a57094976460727681a671964096b7618797b661a5b07570949764607275a1a6718761964096b7618797b67094976460728761964096b7618770949764607276818761964061a570949764607296407094a674976460727062
private theorem box27762_9_gram8_checked : box27762_9_gram8.checkToFrom row27762Orientation.signs (fun _ => false) box27762_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box27762_9_gram8_run (by decide +kernel)

def box27762_9_gram2 : Tree 12 := .split 2 0x70949754 6 7 (95649094110851) box27762_9_gram3 box27762_9_gram8
private theorem box27762_9_gram2_checked : box27762_9_gram2.checkToFrom row27762Orientation.signs (fun _ => false) box27762_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27762_9_gram2_run box27762_9_gram2_left_eq box27762_9_gram2_right_eq box27762_9_gram3_checked box27762_9_gram8_checked

def box27762_9_gram0 : Tree 12 := .split 9 0x213032809640756452637382604280323280 5 7 (-126676915688971) box27762_9_gram1 box27762_9_gram2
private theorem box27762_9_gram0_checked : box27762_9_gram0.checkToFrom row27762Orientation.signs (fun _ => false) box27762_9_start = true :=
  Tree.checkToFrom_split_eq box27762_9_gram0_run box27762_9_gram0_left_eq box27762_9_gram0_right_eq box27762_9_gram1_checked box27762_9_gram2_checked

def box27762_9 : CoherenceTree 12 := .box box27762_9_gram0

theorem box27762_9_checked : box27762_9.withAngles row27762Pattern row27762Orientation.signs row27762Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27762Pattern) (s := row27762Orientation.signs) (cuts := row27762Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27762_9_gram0)
    box27762_9_start_eq box27762_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

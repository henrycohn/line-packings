module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19793 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19793_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19793Pattern row19793Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box19793_11_start : Option (Grid 12) := box19793_11_startRows.map Grid.ofRows
private theorem box19793_11_start_eq : (some (angleStart row19793Pattern row19793Cuts (207851678114774, 208221114021707))) = box19793_11_start := by decide +kernel

private def box19793_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_11_start.bind (run row19793Orientation.signs 25 0x72a3605260325021213032102153213032102153213032102153213032102153213032102153213032106375215321303210))).map Grid.toRows)
private def box19793_11_gram0_run0 : Option (Grid 12) := box19793_11_gram0_run0Rows.map Grid.ofRows
private theorem box19793_11_gram0_run0_eq : (box19793_11_start.bind (run row19793Orientation.signs 25 0x72a3605260325021213032102153213032102153213032102153213032102153213032102153213032106375215321303210)) = box19793_11_gram0_run0 := by decide +kernel

private theorem box19793_11_gram0_run : box19793_11_start.bind (run row19793Orientation.signs 25 0x72a3605260325021213032102153213032102153213032102153213032102153213032102153213032106375215321303210) = box19793_11_gram0_run0 :=
  box19793_11_gram0_run0_eq

private def box19793_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_11_gram0_run0 0 0 3 6 (118597209902837) false).map Grid.toRows)
private def box19793_11_gram0_left : Option (Grid 12) := box19793_11_gram0_leftRows.map Grid.ofRows
private theorem box19793_11_gram0_left_eq : splitChild? row19793Orientation.signs box19793_11_gram0_run0 0 0 3 6 (118597209902837) false = box19793_11_gram0_left := by decide +kernel

private def box19793_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_11_gram0_run0 0 0 3 6 (118597209902837) true).map Grid.toRows)
private def box19793_11_gram0_right : Option (Grid 12) := box19793_11_gram0_rightRows.map Grid.ofRows
private theorem box19793_11_gram0_right_eq : splitChild? row19793Orientation.signs box19793_11_gram0_run0 0 0 3 6 (118597209902837) true = box19793_11_gram0_right := by decide +kernel

private def box19793_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_11_gram0_left.bind (run row19793Orientation.signs 14 0x60328561213032108165827361532153615260526532502121303210))).map Grid.toRows)
private def box19793_11_gram1_run0 : Option (Grid 12) := box19793_11_gram1_run0Rows.map Grid.ofRows
private theorem box19793_11_gram1_run0_eq : (box19793_11_gram0_left.bind (run row19793Orientation.signs 14 0x60328561213032108165827361532153615260526532502121303210)) = box19793_11_gram1_run0 := by decide +kernel

private theorem box19793_11_gram1_run : box19793_11_gram0_left.bind (run row19793Orientation.signs 14 0x60328561213032108165827361532153615260526532502121303210) = box19793_11_gram1_run0 :=
  box19793_11_gram1_run0_eq

private def box19793_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_11_gram1_run0 0 0 0 6 (122637733039600) false).map Grid.toRows)
private def box19793_11_gram1_left : Option (Grid 12) := box19793_11_gram1_leftRows.map Grid.ofRows
private theorem box19793_11_gram1_left_eq : splitChild? row19793Orientation.signs box19793_11_gram1_run0 0 0 0 6 (122637733039600) false = box19793_11_gram1_left := by decide +kernel

private def box19793_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_11_gram1_run0 0 0 0 6 (122637733039600) true).map Grid.toRows)
private def box19793_11_gram1_right : Option (Grid 12) := box19793_11_gram1_rightRows.map Grid.ofRows
private theorem box19793_11_gram1_right_eq : splitChild? row19793Orientation.signs box19793_11_gram1_run0 0 0 0 6 (122637733039600) true = box19793_11_gram1_right := by decide +kernel

private def box19793_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_11_gram1_left.bind (run row19793Orientation.signs 32 0x30616351605165315360613063756153605353626532603253616351536061303210637561755063215360327561536163516130213032106375617521537561536163516130))).map Grid.toRows)
private def box19793_11_gram2_run0 : Option (Grid 12) := box19793_11_gram2_run0Rows.map Grid.ofRows
private theorem box19793_11_gram2_run0_eq : (box19793_11_gram1_left.bind (run row19793Orientation.signs 32 0x30616351605165315360613063756153605353626532603253616351536061303210637561755063215360327561536163516130213032106375617521537561536163516130)) = box19793_11_gram2_run0 := by decide +kernel

private def box19793_11_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_11_gram2_run0.bind (run row19793Orientation.signs 3 0x306163516051))).map Grid.toRows)
private def box19793_11_gram2_run32 : Option (Grid 12) := box19793_11_gram2_run32Rows.map Grid.ofRows
private theorem box19793_11_gram2_run32_eq : (box19793_11_gram2_run0.bind (run row19793Orientation.signs 3 0x306163516051)) = box19793_11_gram2_run32 := by decide +kernel

private theorem box19793_11_gram2_run : box19793_11_gram1_left.bind (run row19793Orientation.signs 35 0x30616351605165315360613063756153605353626532603253616351536061303210637561755063215360327561536163516130213032106375617521537561536163516130) = box19793_11_gram2_run32 :=
  run_from_eq row19793Orientation.signs 32 3 0x30616351605165315360613063756153605353626532603253616351536061303210637561755063215360327561536163516130213032106375617521537561536163516130 box19793_11_gram2_run0_eq (box19793_11_gram2_run32_eq)

def box19793_11_gram2 : Tree 12 := .close 35 0x30616351605165315360613063756153605353626532603253616351536061303210637561755063215360327561536163516130213032106375617521537561536163516130
private theorem box19793_11_gram2_checked : box19793_11_gram2.checkToFrom row19793Orientation.signs (fun _ => false) box19793_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box19793_11_gram2_run (by decide +kernel)

private theorem box19793_11_gram3_run : box19793_11_gram1_right.bind (run row19793Orientation.signs 0 0x0) = box19793_11_gram1_right :=
  run_from_zero row19793Orientation.signs 0 box19793_11_gram1_right

private def box19793_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_11_gram1_right 0 0 3 6 (79083782551203) false).map Grid.toRows)
private def box19793_11_gram3_left : Option (Grid 12) := box19793_11_gram3_leftRows.map Grid.ofRows
private theorem box19793_11_gram3_left_eq : splitChild? row19793Orientation.signs box19793_11_gram1_right 0 0 3 6 (79083782551203) false = box19793_11_gram3_left := by decide +kernel

private def box19793_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19793Orientation.signs box19793_11_gram1_right 0 0 3 6 (79083782551203) true).map Grid.toRows)
private def box19793_11_gram3_right : Option (Grid 12) := box19793_11_gram3_rightRows.map Grid.ofRows
private theorem box19793_11_gram3_right_eq : splitChild? row19793Orientation.signs box19793_11_gram1_right 0 0 3 6 (79083782551203) true = box19793_11_gram3_right := by decide +kernel

private def box19793_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_11_gram3_left.bind (run row19793Orientation.signs 32 0x5362325153212180812082b563758563215353626532b281b2718561536132106175826381636152b781b7617561218086a782b56175b265a673a86385637563816361536152a6326532))).map Grid.toRows)
private def box19793_11_gram4_run0 : Option (Grid 12) := box19793_11_gram4_run0Rows.map Grid.ofRows
private theorem box19793_11_gram4_run0_eq : (box19793_11_gram3_left.bind (run row19793Orientation.signs 32 0x5362325153212180812082b563758563215353626532b281b2718561536132106175826381636152b781b7617561218086a782b56175b265a673a86385637563816361536152a6326532)) = box19793_11_gram4_run0 := by decide +kernel

private def box19793_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_11_gram4_run0.bind (run row19793Orientation.signs 5 0x53623251532121808120))).map Grid.toRows)
private def box19793_11_gram4_run32 : Option (Grid 12) := box19793_11_gram4_run32Rows.map Grid.ofRows
private theorem box19793_11_gram4_run32_eq : (box19793_11_gram4_run0.bind (run row19793Orientation.signs 5 0x53623251532121808120)) = box19793_11_gram4_run32 := by decide +kernel

private theorem box19793_11_gram4_run : box19793_11_gram3_left.bind (run row19793Orientation.signs 37 0x5362325153212180812082b563758563215353626532b281b2718561536132106175826381636152b781b7617561218086a782b56175b265a673a86385637563816361536152a6326532) = box19793_11_gram4_run32 :=
  run_from_eq row19793Orientation.signs 32 5 0x5362325153212180812082b563758563215353626532b281b2718561536132106175826381636152b781b7617561218086a782b56175b265a673a86385637563816361536152a6326532 box19793_11_gram4_run0_eq (box19793_11_gram4_run32_eq)

def box19793_11_gram4 : Tree 12 := .close 37 0x5362325153212180812082b563758563215353626532b281b2718561536132106175826381636152b781b7617561218086a782b56175b265a673a86385637563816361536152a6326532
private theorem box19793_11_gram4_checked : box19793_11_gram4.checkToFrom row19793Orientation.signs (fun _ => false) box19793_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box19793_11_gram4_run (by decide +kernel)

private def box19793_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_11_gram3_right.bind (run row19793Orientation.signs 10 0x6532536132516531213061203210615321535362))).map Grid.toRows)
private def box19793_11_gram5_run0 : Option (Grid 12) := box19793_11_gram5_run0Rows.map Grid.ofRows
private theorem box19793_11_gram5_run0_eq : (box19793_11_gram3_right.bind (run row19793Orientation.signs 10 0x6532536132516531213061203210615321535362)) = box19793_11_gram5_run0 := by decide +kernel

private theorem box19793_11_gram5_run : box19793_11_gram3_right.bind (run row19793Orientation.signs 10 0x6532536132516531213061203210615321535362) = box19793_11_gram5_run0 :=
  box19793_11_gram5_run0_eq

def box19793_11_gram5 : Tree 12 := .close 10 0x6532536132516531213061203210615321535362
private theorem box19793_11_gram5_checked : box19793_11_gram5.checkToFrom row19793Orientation.signs (fun _ => false) box19793_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box19793_11_gram5_run (by decide +kernel)

def box19793_11_gram3 : Tree 12 := .split 0 0x0 3 6 (79083782551203) box19793_11_gram4 box19793_11_gram5
private theorem box19793_11_gram3_checked : box19793_11_gram3.checkToFrom row19793Orientation.signs (fun _ => false) box19793_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box19793_11_gram3_run box19793_11_gram3_left_eq box19793_11_gram3_right_eq box19793_11_gram4_checked box19793_11_gram5_checked

def box19793_11_gram1 : Tree 12 := .split 14 0x60328561213032108165827361532153615260526532502121303210 0 6 (122637733039600) box19793_11_gram2 box19793_11_gram3
private theorem box19793_11_gram1_checked : box19793_11_gram1.checkToFrom row19793Orientation.signs (fun _ => false) box19793_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box19793_11_gram1_run box19793_11_gram1_left_eq box19793_11_gram1_right_eq box19793_11_gram2_checked box19793_11_gram3_checked

private def box19793_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19793_11_gram0_right.bind (run row19793Orientation.signs 15 0x653253616531612032106153215353626052603265315021213061203210))).map Grid.toRows)
private def box19793_11_gram6_run0 : Option (Grid 12) := box19793_11_gram6_run0Rows.map Grid.ofRows
private theorem box19793_11_gram6_run0_eq : (box19793_11_gram0_right.bind (run row19793Orientation.signs 15 0x653253616531612032106153215353626052603265315021213061203210)) = box19793_11_gram6_run0 := by decide +kernel

private theorem box19793_11_gram6_run : box19793_11_gram0_right.bind (run row19793Orientation.signs 15 0x653253616531612032106153215353626052603265315021213061203210) = box19793_11_gram6_run0 :=
  box19793_11_gram6_run0_eq

def box19793_11_gram6 : Tree 12 := .close 15 0x653253616531612032106153215353626052603265315021213061203210
private theorem box19793_11_gram6_checked : box19793_11_gram6.checkToFrom row19793Orientation.signs (fun _ => false) box19793_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box19793_11_gram6_run (by decide +kernel)

def box19793_11_gram0 : Tree 12 := .split 25 0x72a3605260325021213032102153213032102153213032102153213032102153213032102153213032106375215321303210 3 6 (118597209902837) box19793_11_gram1 box19793_11_gram6
private theorem box19793_11_gram0_checked : box19793_11_gram0.checkToFrom row19793Orientation.signs (fun _ => false) box19793_11_start = true :=
  Tree.checkToFrom_split_eq box19793_11_gram0_run box19793_11_gram0_left_eq box19793_11_gram0_right_eq box19793_11_gram1_checked box19793_11_gram6_checked

def box19793_11 : CoherenceTree 12 := .box box19793_11_gram0

theorem box19793_11_checked : box19793_11.withAngles row19793Pattern row19793Orientation.signs row19793Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19793Pattern) (s := row19793Orientation.signs) (cuts := row19793Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box19793_11_gram0)
    box19793_11_start_eq box19793_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

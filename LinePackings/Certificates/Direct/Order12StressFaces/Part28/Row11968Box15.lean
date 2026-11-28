module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11968 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11968_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11968Pattern row11968Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box11968_15_start : Option (Grid 12) := box11968_15_startRows.map Grid.ofRows
private theorem box11968_15_start_eq : (some (angleStart row11968Pattern row11968Cuts (209329421742506, 209698857649439))) = box11968_15_start := by decide +kernel

private def box11968_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_15_start.bind (run row11968Orientation.signs 32 0xb26372638163b063b372917261726132213097b6b376327682738763b263b3726372617276326532713221303276b2637263b372637297627632537632766173b26372636592b37276323270))).map Grid.toRows)
private def box11968_15_gram0_run0 : Option (Grid 12) := box11968_15_gram0_run0Rows.map Grid.ofRows
private theorem box11968_15_gram0_run0_eq : (box11968_15_start.bind (run row11968Orientation.signs 32 0xb26372638163b063b372917261726132213097b6b376327682738763b263b3726372617276326532713221303276b2637263b372637297627632537632766173b26372636592b37276323270)) = box11968_15_gram0_run0 := by decide +kernel

private def box11968_15_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_15_gram0_run0.bind (run row11968Orientation.signs 6 0xb26372638163b063b3729172))).map Grid.toRows)
private def box11968_15_gram0_run32 : Option (Grid 12) := box11968_15_gram0_run32Rows.map Grid.ofRows
private theorem box11968_15_gram0_run32_eq : (box11968_15_gram0_run0.bind (run row11968Orientation.signs 6 0xb26372638163b063b3729172)) = box11968_15_gram0_run32 := by decide +kernel

private theorem box11968_15_gram0_run : box11968_15_start.bind (run row11968Orientation.signs 38 0xb26372638163b063b372917261726132213097b6b376327682738763b263b3726372617276326532713221303276b2637263b372637297627632537632766173b26372636592b37276323270) = box11968_15_gram0_run32 :=
  run_from_eq row11968Orientation.signs 32 6 0xb26372638163b063b372917261726132213097b6b376327682738763b263b3726372617276326532713221303276b2637263b372637297627632537632766173b26372636592b37276323270 box11968_15_gram0_run0_eq (box11968_15_gram0_run32_eq)

private def box11968_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_15_gram0_run32 0 0 5 11 (-97551942538786) false).map Grid.toRows)
private def box11968_15_gram0_left : Option (Grid 12) := box11968_15_gram0_leftRows.map Grid.ofRows
private theorem box11968_15_gram0_left_eq : splitChild? row11968Orientation.signs box11968_15_gram0_run32 0 0 5 11 (-97551942538786) false = box11968_15_gram0_left := by decide +kernel

private def box11968_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_15_gram0_run32 0 0 5 11 (-97551942538786) true).map Grid.toRows)
private def box11968_15_gram0_right : Option (Grid 12) := box11968_15_gram0_rightRows.map Grid.ofRows
private theorem box11968_15_gram0_right_eq : splitChild? row11968Orientation.signs box11968_15_gram0_run32 0 0 5 11 (-97551942538786) true = box11968_15_gram0_right := by decide +kernel

private def box11968_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_15_gram0_left.bind (run row11968Orientation.signs 17 0x93212130321021979176728597837183875393829372972153b853b7928682b5b580))).map Grid.toRows)
private def box11968_15_gram1_run0 : Option (Grid 12) := box11968_15_gram1_run0Rows.map Grid.ofRows
private theorem box11968_15_gram1_run0_eq : (box11968_15_gram0_left.bind (run row11968Orientation.signs 17 0x93212130321021979176728597837183875393829372972153b853b7928682b5b580)) = box11968_15_gram1_run0 := by decide +kernel

private theorem box11968_15_gram1_run : box11968_15_gram0_left.bind (run row11968Orientation.signs 17 0x93212130321021979176728597837183875393829372972153b853b7928682b5b580) = box11968_15_gram1_run0 :=
  box11968_15_gram1_run0_eq

def box11968_15_gram1 : Tree 12 := .close 17 0x93212130321021979176728597837183875393829372972153b853b7928682b5b580
private theorem box11968_15_gram1_checked : box11968_15_gram1.checkToFrom row11968Orientation.signs (fun _ => false) box11968_15_gram0_left = true :=
  Tree.checkToFrom_close_eq box11968_15_gram1_run (by decide +kernel)

private def box11968_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_15_gram0_right.bind (run row11968Orientation.signs 6 0xa3b8a3b75376a7b5b263b372))).map Grid.toRows)
private def box11968_15_gram2_run0 : Option (Grid 12) := box11968_15_gram2_run0Rows.map Grid.ofRows
private theorem box11968_15_gram2_run0_eq : (box11968_15_gram0_right.bind (run row11968Orientation.signs 6 0xa3b8a3b75376a7b5b263b372)) = box11968_15_gram2_run0 := by decide +kernel

private theorem box11968_15_gram2_run : box11968_15_gram0_right.bind (run row11968Orientation.signs 6 0xa3b8a3b75376a7b5b263b372) = box11968_15_gram2_run0 :=
  box11968_15_gram2_run0_eq

private def box11968_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_15_gram2_run0 0 0 5 6 (120935830298710) false).map Grid.toRows)
private def box11968_15_gram2_left : Option (Grid 12) := box11968_15_gram2_leftRows.map Grid.ofRows
private theorem box11968_15_gram2_left_eq : splitChild? row11968Orientation.signs box11968_15_gram2_run0 0 0 5 6 (120935830298710) false = box11968_15_gram2_left := by decide +kernel

private def box11968_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_15_gram2_run0 0 0 5 6 (120935830298710) true).map Grid.toRows)
private def box11968_15_gram2_right : Option (Grid 12) := box11968_15_gram2_rightRows.map Grid.ofRows
private theorem box11968_15_gram2_right_eq : splitChild? row11968Orientation.signs box11968_15_gram2_run0 0 0 5 6 (120935830298710) true = box11968_15_gram2_right := by decide +kernel

private def box11968_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_15_gram2_left.bind (run row11968Orientation.signs 18 0x91a4a1838163a97263729172973271329721a2b792867285a87593658265658387535362))).map Grid.toRows)
private def box11968_15_gram3_run0 : Option (Grid 12) := box11968_15_gram3_run0Rows.map Grid.ofRows
private theorem box11968_15_gram3_run0_eq : (box11968_15_gram2_left.bind (run row11968Orientation.signs 18 0x91a4a1838163a97263729172973271329721a2b792867285a87593658265658387535362)) = box11968_15_gram3_run0 := by decide +kernel

private theorem box11968_15_gram3_run : box11968_15_gram2_left.bind (run row11968Orientation.signs 18 0x91a4a1838163a97263729172973271329721a2b792867285a87593658265658387535362) = box11968_15_gram3_run0 :=
  box11968_15_gram3_run0_eq

def box11968_15_gram3 : Tree 12 := .close 18 0x91a4a1838163a97263729172973271329721a2b792867285a87593658265658387535362
private theorem box11968_15_gram3_checked : box11968_15_gram3.checkToFrom row11968Orientation.signs (fun _ => false) box11968_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box11968_15_gram3_run (by decide +kernel)

private def box11968_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_15_gram2_right.bind (run row11968Orientation.signs 2 0x53765176))).map Grid.toRows)
private def box11968_15_gram4_run0 : Option (Grid 12) := box11968_15_gram4_run0Rows.map Grid.ofRows
private theorem box11968_15_gram4_run0_eq : (box11968_15_gram2_right.bind (run row11968Orientation.signs 2 0x53765176)) = box11968_15_gram4_run0 := by decide +kernel

private theorem box11968_15_gram4_run : box11968_15_gram2_right.bind (run row11968Orientation.signs 2 0x53765176) = box11968_15_gram4_run0 :=
  box11968_15_gram4_run0_eq

private def box11968_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_15_gram4_run0 0 0 5 11 (-63714157246194) false).map Grid.toRows)
private def box11968_15_gram4_left : Option (Grid 12) := box11968_15_gram4_leftRows.map Grid.ofRows
private theorem box11968_15_gram4_left_eq : splitChild? row11968Orientation.signs box11968_15_gram4_run0 0 0 5 11 (-63714157246194) false = box11968_15_gram4_left := by decide +kernel

private def box11968_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_15_gram4_run0 0 0 5 11 (-63714157246194) true).map Grid.toRows)
private def box11968_15_gram4_right : Option (Grid 12) := box11968_15_gram4_rightRows.map Grid.ofRows
private theorem box11968_15_gram4_right_eq : splitChild? row11968Orientation.signs box11968_15_gram4_run0 0 0 5 11 (-63714157246194) true = box11968_15_gram4_right := by decide +kernel

private def box11968_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_15_gram4_left.bind (run row11968Orientation.signs 2 0xa7b5a2b5))).map Grid.toRows)
private def box11968_15_gram5_run0 : Option (Grid 12) := box11968_15_gram5_run0Rows.map Grid.ofRows
private theorem box11968_15_gram5_run0_eq : (box11968_15_gram4_left.bind (run row11968Orientation.signs 2 0xa7b5a2b5)) = box11968_15_gram5_run0 := by decide +kernel

private theorem box11968_15_gram5_run : box11968_15_gram4_left.bind (run row11968Orientation.signs 2 0xa7b5a2b5) = box11968_15_gram5_run0 :=
  box11968_15_gram5_run0_eq

private def box11968_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_15_gram5_run0 0 0 5 6 (148172622147924) false).map Grid.toRows)
private def box11968_15_gram5_left : Option (Grid 12) := box11968_15_gram5_leftRows.map Grid.ofRows
private theorem box11968_15_gram5_left_eq : splitChild? row11968Orientation.signs box11968_15_gram5_run0 0 0 5 6 (148172622147924) false = box11968_15_gram5_left := by decide +kernel

private def box11968_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_15_gram5_run0 0 0 5 6 (148172622147924) true).map Grid.toRows)
private def box11968_15_gram5_right : Option (Grid 12) := box11968_15_gram5_rightRows.map Grid.ofRows
private theorem box11968_15_gram5_right_eq : splitChild? row11968Orientation.signs box11968_15_gram5_run0 0 0 5 6 (148172622147924) true = box11968_15_gram5_right := by decide +kernel

private def box11968_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_15_gram5_left.bind (run row11968Orientation.signs 27 0x9176619591a4a183a3616198a976a87591a4a194a163a9729172a95297328732972195869286a285a875a67593658265518387535362))).map Grid.toRows)
private def box11968_15_gram6_run0 : Option (Grid 12) := box11968_15_gram6_run0Rows.map Grid.ofRows
private theorem box11968_15_gram6_run0_eq : (box11968_15_gram5_left.bind (run row11968Orientation.signs 27 0x9176619591a4a183a3616198a976a87591a4a194a163a9729172a95297328732972195869286a285a875a67593658265518387535362)) = box11968_15_gram6_run0 := by decide +kernel

private theorem box11968_15_gram6_run : box11968_15_gram5_left.bind (run row11968Orientation.signs 27 0x9176619591a4a183a3616198a976a87591a4a194a163a9729172a95297328732972195869286a285a875a67593658265518387535362) = box11968_15_gram6_run0 :=
  box11968_15_gram6_run0_eq

def box11968_15_gram6 : Tree 12 := .close 27 0x9176619591a4a183a3616198a976a87591a4a194a163a9729172a95297328732972195869286a285a875a67593658265518387535362
private theorem box11968_15_gram6_checked : box11968_15_gram6.checkToFrom row11968Orientation.signs (fun _ => false) box11968_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box11968_15_gram6_run (by decide +kernel)

private def box11968_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_15_gram5_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_15_gram7_run0 : Option (Grid 12) := box11968_15_gram7_run0Rows.map Grid.ofRows
private theorem box11968_15_gram7_run0_eq : (box11968_15_gram5_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_15_gram7_run0 := by decide +kernel

private theorem box11968_15_gram7_run : box11968_15_gram5_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_15_gram7_run0 :=
  box11968_15_gram7_run0_eq

def box11968_15_gram7 : Tree 12 := .close 1 0xb065
private theorem box11968_15_gram7_checked : box11968_15_gram7.checkToFrom row11968Orientation.signs (fun _ => false) box11968_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box11968_15_gram7_run (by decide +kernel)

def box11968_15_gram5 : Tree 12 := .split 2 0xa7b5a2b5 5 6 (148172622147924) box11968_15_gram6 box11968_15_gram7
private theorem box11968_15_gram5_checked : box11968_15_gram5.checkToFrom row11968Orientation.signs (fun _ => false) box11968_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box11968_15_gram5_run box11968_15_gram5_left_eq box11968_15_gram5_right_eq box11968_15_gram6_checked box11968_15_gram7_checked

private def box11968_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_15_gram4_right.bind (run row11968Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11968_15_gram8_run0 : Option (Grid 12) := box11968_15_gram8_run0Rows.map Grid.ofRows
private theorem box11968_15_gram8_run0_eq : (box11968_15_gram4_right.bind (run row11968Orientation.signs 1 0xa7b5)) = box11968_15_gram8_run0 := by decide +kernel

private theorem box11968_15_gram8_run : box11968_15_gram4_right.bind (run row11968Orientation.signs 1 0xa7b5) = box11968_15_gram8_run0 :=
  box11968_15_gram8_run0_eq

def box11968_15_gram8 : Tree 12 := .close 1 0xa7b5
private theorem box11968_15_gram8_checked : box11968_15_gram8.checkToFrom row11968Orientation.signs (fun _ => false) box11968_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box11968_15_gram8_run (by decide +kernel)

def box11968_15_gram4 : Tree 12 := .split 2 0x53765176 5 11 (-63714157246194) box11968_15_gram5 box11968_15_gram8
private theorem box11968_15_gram4_checked : box11968_15_gram4.checkToFrom row11968Orientation.signs (fun _ => false) box11968_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box11968_15_gram4_run box11968_15_gram4_left_eq box11968_15_gram4_right_eq box11968_15_gram5_checked box11968_15_gram8_checked

def box11968_15_gram2 : Tree 12 := .split 6 0xa3b8a3b75376a7b5b263b372 5 6 (120935830298710) box11968_15_gram3 box11968_15_gram4
private theorem box11968_15_gram2_checked : box11968_15_gram2.checkToFrom row11968Orientation.signs (fun _ => false) box11968_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box11968_15_gram2_run box11968_15_gram2_left_eq box11968_15_gram2_right_eq box11968_15_gram3_checked box11968_15_gram4_checked

def box11968_15_gram0 : Tree 12 := .split 38 0xb26372638163b063b372917261726132213097b6b376327682738763b263b3726372617276326532713221303276b2637263b372637297627632537632766173b26372636592b37276323270 5 11 (-97551942538786) box11968_15_gram1 box11968_15_gram2
private theorem box11968_15_gram0_checked : box11968_15_gram0.checkToFrom row11968Orientation.signs (fun _ => false) box11968_15_start = true :=
  Tree.checkToFrom_split_eq box11968_15_gram0_run box11968_15_gram0_left_eq box11968_15_gram0_right_eq box11968_15_gram1_checked box11968_15_gram2_checked

def box11968_15 : CoherenceTree 12 := .box box11968_15_gram0

theorem box11968_15_checked : box11968_15.withAngles row11968Pattern row11968Orientation.signs row11968Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11968Pattern) (s := row11968Orientation.signs) (cuts := row11968Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11968_15_gram0)
    box11968_15_start_eq box11968_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

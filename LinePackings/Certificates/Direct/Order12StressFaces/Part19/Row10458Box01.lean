module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10458 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10458_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10458Pattern row10458Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box10458_1_start : Option (Grid 12) := box10458_1_startRows.map Grid.ofRows
private theorem box10458_1_start_eq : (some (angleStart row10458Pattern row10458Cuts (204526754952379, 205265626766245))) = box10458_1_start := by decide +kernel

private def box10458_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_1_start.bind (run row10458Orientation.signs 7 0x8296213086ba4297429692763270))).map Grid.toRows)
private def box10458_1_gram0_run0 : Option (Grid 12) := box10458_1_gram0_run0Rows.map Grid.ofRows
private theorem box10458_1_gram0_run0_eq : (box10458_1_start.bind (run row10458Orientation.signs 7 0x8296213086ba4297429692763270)) = box10458_1_gram0_run0 := by decide +kernel

private theorem box10458_1_gram0_run : box10458_1_start.bind (run row10458Orientation.signs 7 0x8296213086ba4297429692763270) = box10458_1_gram0_run0 :=
  box10458_1_gram0_run0_eq

private def box10458_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_1_gram0_run0 0 0 3 9 (-113146362244195) false).map Grid.toRows)
private def box10458_1_gram0_left : Option (Grid 12) := box10458_1_gram0_leftRows.map Grid.ofRows
private theorem box10458_1_gram0_left_eq : splitChild? row10458Orientation.signs box10458_1_gram0_run0 0 0 3 9 (-113146362244195) false = box10458_1_gram0_left := by decide +kernel

private def box10458_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_1_gram0_run0 0 0 3 9 (-113146362244195) true).map Grid.toRows)
private def box10458_1_gram0_right : Option (Grid 12) := box10458_1_gram0_rightRows.map Grid.ofRows
private theorem box10458_1_gram0_right_eq : splitChild? row10458Orientation.signs box10458_1_gram0_run0 0 0 3 9 (-113146362244195) true = box10458_1_gram0_right := by decide +kernel

private def box10458_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_1_gram0_left.bind (run row10458Orientation.signs 5 0x43804031438040314391))).map Grid.toRows)
private def box10458_1_gram1_run0 : Option (Grid 12) := box10458_1_gram1_run0Rows.map Grid.ofRows
private theorem box10458_1_gram1_run0_eq : (box10458_1_gram0_left.bind (run row10458Orientation.signs 5 0x43804031438040314391)) = box10458_1_gram1_run0 := by decide +kernel

private theorem box10458_1_gram1_run : box10458_1_gram0_left.bind (run row10458Orientation.signs 5 0x43804031438040314391) = box10458_1_gram1_run0 :=
  box10458_1_gram1_run0_eq

private def box10458_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_1_gram1_run0 0 0 3 4 (88562469342881) false).map Grid.toRows)
private def box10458_1_gram1_left : Option (Grid 12) := box10458_1_gram1_leftRows.map Grid.ofRows
private theorem box10458_1_gram1_left_eq : splitChild? row10458Orientation.signs box10458_1_gram1_run0 0 0 3 4 (88562469342881) false = box10458_1_gram1_left := by decide +kernel

private def box10458_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_1_gram1_run0 0 0 3 4 (88562469342881) true).map Grid.toRows)
private def box10458_1_gram1_right : Option (Grid 12) := box10458_1_gram1_rightRows.map Grid.ofRows
private theorem box10458_1_gram1_right_eq : splitChild? row10458Orientation.signs box10458_1_gram1_run0 0 0 3 4 (88562469342881) true = box10458_1_gram1_right := by decide +kernel

private def box10458_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_1_gram1_left.bind (run row10458Orientation.signs 16 0x98218230321021988296927682a4987381437692927142712170874070434031))).map Grid.toRows)
private def box10458_1_gram2_run0 : Option (Grid 12) := box10458_1_gram2_run0Rows.map Grid.ofRows
private theorem box10458_1_gram2_run0_eq : (box10458_1_gram1_left.bind (run row10458Orientation.signs 16 0x98218230321021988296927682a4987381437692927142712170874070434031)) = box10458_1_gram2_run0 := by decide +kernel

private theorem box10458_1_gram2_run : box10458_1_gram1_left.bind (run row10458Orientation.signs 16 0x98218230321021988296927682a4987381437692927142712170874070434031) = box10458_1_gram2_run0 :=
  box10458_1_gram2_run0_eq

def box10458_1_gram2 : Tree 12 := .close 16 0x98218230321021988296927682a4987381437692927142712170874070434031
private theorem box10458_1_gram2_checked : box10458_1_gram2.checkToFrom row10458Orientation.signs (fun _ => false) box10458_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box10458_1_gram2_run (by decide +kernel)

private def box10458_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_1_gram1_right.bind (run row10458Orientation.signs 20 0x82968291927121709286718398738273874381437043874032404310704342714031431042104031))).map Grid.toRows)
private def box10458_1_gram3_run0 : Option (Grid 12) := box10458_1_gram3_run0Rows.map Grid.ofRows
private theorem box10458_1_gram3_run0_eq : (box10458_1_gram1_right.bind (run row10458Orientation.signs 20 0x82968291927121709286718398738273874381437043874032404310704342714031431042104031)) = box10458_1_gram3_run0 := by decide +kernel

private theorem box10458_1_gram3_run : box10458_1_gram1_right.bind (run row10458Orientation.signs 20 0x82968291927121709286718398738273874381437043874032404310704342714031431042104031) = box10458_1_gram3_run0 :=
  box10458_1_gram3_run0_eq

def box10458_1_gram3 : Tree 12 := .close 20 0x82968291927121709286718398738273874381437043874032404310704342714031431042104031
private theorem box10458_1_gram3_checked : box10458_1_gram3.checkToFrom row10458Orientation.signs (fun _ => false) box10458_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box10458_1_gram3_run (by decide +kernel)

def box10458_1_gram1 : Tree 12 := .split 5 0x43804031438040314391 3 4 (88562469342881) box10458_1_gram2 box10458_1_gram3
private theorem box10458_1_gram1_checked : box10458_1_gram1.checkToFrom row10458Orientation.signs (fun _ => false) box10458_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box10458_1_gram1_run box10458_1_gram1_left_eq box10458_1_gram1_right_eq box10458_1_gram2_checked box10458_1_gram3_checked

private def box10458_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_1_gram0_right.bind (run row10458Orientation.signs 19 0x4380403143804310403143804310403143804310403143804310403143804310403143804031))).map Grid.toRows)
private def box10458_1_gram4_run0 : Option (Grid 12) := box10458_1_gram4_run0Rows.map Grid.ofRows
private theorem box10458_1_gram4_run0_eq : (box10458_1_gram0_right.bind (run row10458Orientation.signs 19 0x4380403143804310403143804310403143804310403143804310403143804310403143804031)) = box10458_1_gram4_run0 := by decide +kernel

private theorem box10458_1_gram4_run : box10458_1_gram0_right.bind (run row10458Orientation.signs 19 0x4380403143804310403143804310403143804310403143804310403143804310403143804031) = box10458_1_gram4_run0 :=
  box10458_1_gram4_run0_eq

private def box10458_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_1_gram4_run0 0 0 3 4 (92025819887616) false).map Grid.toRows)
private def box10458_1_gram4_left : Option (Grid 12) := box10458_1_gram4_leftRows.map Grid.ofRows
private theorem box10458_1_gram4_left_eq : splitChild? row10458Orientation.signs box10458_1_gram4_run0 0 0 3 4 (92025819887616) false = box10458_1_gram4_left := by decide +kernel

private def box10458_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_1_gram4_run0 0 0 3 4 (92025819887616) true).map Grid.toRows)
private def box10458_1_gram4_right : Option (Grid 12) := box10458_1_gram4_rightRows.map Grid.ofRows
private theorem box10458_1_gram4_right_eq : splitChild? row10458Orientation.signs box10458_1_gram4_run0 0 0 3 4 (92025819887616) true = box10458_1_gram4_right := by decide +kernel

private def box10458_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_1_gram4_left.bind (run row10458Orientation.signs 32 0x9182986298428291928182319821427021703240982086208296429692769874827381437043769292714031438021708740324098206420321060a882964296927682a4a0949874907370437692a0429271427190314031438021708740704390414031))).map Grid.toRows)
private def box10458_1_gram5_run0 : Option (Grid 12) := box10458_1_gram5_run0Rows.map Grid.ofRows
private theorem box10458_1_gram5_run0_eq : (box10458_1_gram4_left.bind (run row10458Orientation.signs 32 0x9182986298428291928182319821427021703240982086208296429692769874827381437043769292714031438021708740324098206420321060a882964296927682a4a0949874907370437692a0429271427190314031438021708740704390414031)) = box10458_1_gram5_run0 := by decide +kernel

private def box10458_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_1_gram5_run0.bind (run row10458Orientation.signs 18 0x918298629842829192818231982142702170324098208620829642969276987482738143))).map Grid.toRows)
private def box10458_1_gram5_run32 : Option (Grid 12) := box10458_1_gram5_run32Rows.map Grid.ofRows
private theorem box10458_1_gram5_run32_eq : (box10458_1_gram5_run0.bind (run row10458Orientation.signs 18 0x918298629842829192818231982142702170324098208620829642969276987482738143)) = box10458_1_gram5_run32 := by decide +kernel

private theorem box10458_1_gram5_run : box10458_1_gram4_left.bind (run row10458Orientation.signs 50 0x9182986298428291928182319821427021703240982086208296429692769874827381437043769292714031438021708740324098206420321060a882964296927682a4a0949874907370437692a0429271427190314031438021708740704390414031) = box10458_1_gram5_run32 :=
  run_from_eq row10458Orientation.signs 32 18 0x9182986298428291928182319821427021703240982086208296429692769874827381437043769292714031438021708740324098206420321060a882964296927682a4a0949874907370437692a0429271427190314031438021708740704390414031 box10458_1_gram5_run0_eq (box10458_1_gram5_run32_eq)

def box10458_1_gram5 : Tree 12 := .close 50 0x9182986298428291928182319821427021703240982086208296429692769874827381437043769292714031438021708740324098206420321060a882964296927682a4a0949874907370437692a0429271427190314031438021708740704390414031
private theorem box10458_1_gram5_checked : box10458_1_gram5.checkToFrom row10458Orientation.signs (fun _ => false) box10458_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box10458_1_gram5_run (by decide +kernel)

private def box10458_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_1_gram4_right.bind (run row10458Orientation.signs 20 0x82102198829692718271213098747183827387438143874032404310704342714031431042104031))).map Grid.toRows)
private def box10458_1_gram6_run0 : Option (Grid 12) := box10458_1_gram6_run0Rows.map Grid.ofRows
private theorem box10458_1_gram6_run0_eq : (box10458_1_gram4_right.bind (run row10458Orientation.signs 20 0x82102198829692718271213098747183827387438143874032404310704342714031431042104031)) = box10458_1_gram6_run0 := by decide +kernel

private theorem box10458_1_gram6_run : box10458_1_gram4_right.bind (run row10458Orientation.signs 20 0x82102198829692718271213098747183827387438143874032404310704342714031431042104031) = box10458_1_gram6_run0 :=
  box10458_1_gram6_run0_eq

def box10458_1_gram6 : Tree 12 := .close 20 0x82102198829692718271213098747183827387438143874032404310704342714031431042104031
private theorem box10458_1_gram6_checked : box10458_1_gram6.checkToFrom row10458Orientation.signs (fun _ => false) box10458_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box10458_1_gram6_run (by decide +kernel)

def box10458_1_gram4 : Tree 12 := .split 19 0x4380403143804310403143804310403143804310403143804310403143804310403143804031 3 4 (92025819887616) box10458_1_gram5 box10458_1_gram6
private theorem box10458_1_gram4_checked : box10458_1_gram4.checkToFrom row10458Orientation.signs (fun _ => false) box10458_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box10458_1_gram4_run box10458_1_gram4_left_eq box10458_1_gram4_right_eq box10458_1_gram5_checked box10458_1_gram6_checked

def box10458_1_gram0 : Tree 12 := .split 7 0x8296213086ba4297429692763270 3 9 (-113146362244195) box10458_1_gram1 box10458_1_gram4
private theorem box10458_1_gram0_checked : box10458_1_gram0.checkToFrom row10458Orientation.signs (fun _ => false) box10458_1_start = true :=
  Tree.checkToFrom_split_eq box10458_1_gram0_run box10458_1_gram0_left_eq box10458_1_gram0_right_eq box10458_1_gram1_checked box10458_1_gram4_checked

def box10458_1 : CoherenceTree 12 := .box box10458_1_gram0

theorem box10458_1_checked : box10458_1.withAngles row10458Pattern row10458Orientation.signs row10458Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10458Pattern) (s := row10458Orientation.signs) (cuts := row10458Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box10458_1_gram0)
    box10458_1_start_eq box10458_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

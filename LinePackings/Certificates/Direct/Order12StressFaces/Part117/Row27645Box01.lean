module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27645Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27645 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27645_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27645Pattern row27645Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box27645_1_start : Option (Grid 12) := box27645_1_startRows.map Grid.ofRows
private theorem box27645_1_start_eq : (some (angleStart row27645Pattern row27645Cuts (205265626766245, 206743370393976))) = box27645_1_start := by decide +kernel

private def box27645_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_1_start.bind (run row27645Orientation.signs 6 0xa092a0722160a29770924361))).map Grid.toRows)
private def box27645_1_gram0_run0 : Option (Grid 12) := box27645_1_gram0_run0Rows.map Grid.ofRows
private theorem box27645_1_gram0_run0_eq : (box27645_1_start.bind (run row27645Orientation.signs 6 0xa092a0722160a29770924361)) = box27645_1_gram0_run0 := by decide +kernel

private theorem box27645_1_gram0_run : box27645_1_start.bind (run row27645Orientation.signs 6 0xa092a0722160a29770924361) = box27645_1_gram0_run0 :=
  box27645_1_gram0_run0_eq

private def box27645_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_1_gram0_run0 0 0 3 4 (124930100096451) false).map Grid.toRows)
private def box27645_1_gram0_left : Option (Grid 12) := box27645_1_gram0_leftRows.map Grid.ofRows
private theorem box27645_1_gram0_left_eq : splitChild? row27645Orientation.signs box27645_1_gram0_run0 0 0 3 4 (124930100096451) false = box27645_1_gram0_left := by decide +kernel

private def box27645_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_1_gram0_run0 0 0 3 4 (124930100096451) true).map Grid.toRows)
private def box27645_1_gram0_right : Option (Grid 12) := box27645_1_gram0_rightRows.map Grid.ofRows
private theorem box27645_1_gram0_right_eq : splitChild? row27645Orientation.signs box27645_1_gram0_run0 0 0 3 4 (124930100096451) true = box27645_1_gram0_right := by decide +kernel

private def box27645_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_1_gram0_left.bind (run row27645Orientation.signs 14 0x21808230321021808230321021808230321021808230321091438043))).map Grid.toRows)
private def box27645_1_gram1_run0 : Option (Grid 12) := box27645_1_gram1_run0Rows.map Grid.ofRows
private theorem box27645_1_gram1_run0_eq : (box27645_1_gram0_left.bind (run row27645Orientation.signs 14 0x21808230321021808230321021808230321021808230321091438043)) = box27645_1_gram1_run0 := by decide +kernel

private theorem box27645_1_gram1_run : box27645_1_gram0_left.bind (run row27645Orientation.signs 14 0x21808230321021808230321021808230321021808230321091438043) = box27645_1_gram1_run0 :=
  box27645_1_gram1_run0_eq

private def box27645_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_1_gram1_run0 0 0 3 4 (84023464947688) false).map Grid.toRows)
private def box27645_1_gram1_left : Option (Grid 12) := box27645_1_gram1_leftRows.map Grid.ofRows
private theorem box27645_1_gram1_left_eq : splitChild? row27645Orientation.signs box27645_1_gram1_run0 0 0 3 4 (84023464947688) false = box27645_1_gram1_left := by decide +kernel

private def box27645_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_1_gram1_run0 0 0 3 4 (84023464947688) true).map Grid.toRows)
private def box27645_1_gram1_right : Option (Grid 12) := box27645_1_gram1_rightRows.map Grid.ofRows
private theorem box27645_1_gram1_right_eq : splitChild? row27645Orientation.signs box27645_1_gram1_run0 0 0 3 4 (84023464947688) true = box27645_1_gram1_right := by decide +kernel

private def box27645_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_1_gram1_left.bind (run row27645Orientation.signs 17 0x32103265639465b34381526121808230812052a9b38465b395438043526195415431))).map Grid.toRows)
private def box27645_1_gram2_run0 : Option (Grid 12) := box27645_1_gram2_run0Rows.map Grid.ofRows
private theorem box27645_1_gram2_run0_eq : (box27645_1_gram1_left.bind (run row27645Orientation.signs 17 0x32103265639465b34381526121808230812052a9b38465b395438043526195415431)) = box27645_1_gram2_run0 := by decide +kernel

private theorem box27645_1_gram2_run : box27645_1_gram1_left.bind (run row27645Orientation.signs 17 0x32103265639465b34381526121808230812052a9b38465b395438043526195415431) = box27645_1_gram2_run0 :=
  box27645_1_gram2_run0_eq

def box27645_1_gram2 : Tree 12 := .close 17 0x32103265639465b34381526121808230812052a9b38465b395438043526195415431
private theorem box27645_1_gram2_checked : box27645_1_gram2.checkToFrom row27645Orientation.signs (fun _ => false) box27645_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box27645_1_gram2_run (by decide +kernel)

private def box27645_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_1_gram1_right.bind (run row27645Orientation.signs 27 0x419391639132613232616321213032109164326121303210326121303261328021808230612032106394609480434031218082303210))).map Grid.toRows)
private def box27645_1_gram3_run0 : Option (Grid 12) := box27645_1_gram3_run0Rows.map Grid.ofRows
private theorem box27645_1_gram3_run0_eq : (box27645_1_gram1_right.bind (run row27645Orientation.signs 27 0x419391639132613232616321213032109164326121303210326121303261328021808230612032106394609480434031218082303210)) = box27645_1_gram3_run0 := by decide +kernel

private theorem box27645_1_gram3_run : box27645_1_gram1_right.bind (run row27645Orientation.signs 27 0x419391639132613232616321213032109164326121303210326121303261328021808230612032106394609480434031218082303210) = box27645_1_gram3_run0 :=
  box27645_1_gram3_run0_eq

def box27645_1_gram3 : Tree 12 := .close 27 0x419391639132613232616321213032109164326121303210326121303261328021808230612032106394609480434031218082303210
private theorem box27645_1_gram3_checked : box27645_1_gram3.checkToFrom row27645Orientation.signs (fun _ => false) box27645_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27645_1_gram3_run (by decide +kernel)

def box27645_1_gram1 : Tree 12 := .split 14 0x21808230321021808230321021808230321021808230321091438043 3 4 (84023464947688) box27645_1_gram2 box27645_1_gram3
private theorem box27645_1_gram1_checked : box27645_1_gram1.checkToFrom row27645Orientation.signs (fun _ => false) box27645_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27645_1_gram1_run box27645_1_gram1_left_eq box27645_1_gram1_right_eq box27645_1_gram2_checked box27645_1_gram3_checked

private theorem box27645_1_gram4_run : box27645_1_gram0_right.bind (run row27645Orientation.signs 0 0x0) = box27645_1_gram0_right :=
  run_from_zero row27645Orientation.signs 0 box27645_1_gram0_right

private def box27645_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_1_gram0_right 0 0 3 4 (165836735245213) false).map Grid.toRows)
private def box27645_1_gram4_left : Option (Grid 12) := box27645_1_gram4_leftRows.map Grid.ofRows
private theorem box27645_1_gram4_left_eq : splitChild? row27645Orientation.signs box27645_1_gram0_right 0 0 3 4 (165836735245213) false = box27645_1_gram4_left := by decide +kernel

private def box27645_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27645Orientation.signs box27645_1_gram0_right 0 0 3 4 (165836735245213) true).map Grid.toRows)
private def box27645_1_gram4_right : Option (Grid 12) := box27645_1_gram4_rightRows.map Grid.ofRows
private theorem box27645_1_gram4_right_eq : splitChild? row27645Orientation.signs box27645_1_gram0_right 0 0 3 4 (165836735245213) true = box27645_1_gram4_right := by decide +kernel

private def box27645_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_1_gram4_left.bind (run row27645Orientation.signs 32 0x21a552a352632163a3413210a2644231a34021303210a653a19252613261a0512130321032a965b35061a34121902160a340a1406120639460949143a0414031))).map Grid.toRows)
private def box27645_1_gram5_run0 : Option (Grid 12) := box27645_1_gram5_run0Rows.map Grid.ofRows
private theorem box27645_1_gram5_run0_eq : (box27645_1_gram4_left.bind (run row27645Orientation.signs 32 0x21a552a352632163a3413210a2644231a34021303210a653a19252613261a0512130321032a965b35061a34121902160a340a1406120639460949143a0414031)) = box27645_1_gram5_run0 := by decide +kernel

private theorem box27645_1_gram5_run : box27645_1_gram4_left.bind (run row27645Orientation.signs 32 0x21a552a352632163a3413210a2644231a34021303210a653a19252613261a0512130321032a965b35061a34121902160a340a1406120639460949143a0414031) = box27645_1_gram5_run0 :=
  box27645_1_gram5_run0_eq

def box27645_1_gram5 : Tree 12 := .close 32 0x21a552a352632163a3413210a2644231a34021303210a653a19252613261a0512130321032a965b35061a34121902160a340a1406120639460949143a0414031
private theorem box27645_1_gram5_checked : box27645_1_gram5.checkToFrom row27645Orientation.signs (fun _ => false) box27645_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27645_1_gram5_run (by decide +kernel)

private def box27645_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_1_gram4_right.bind (run row27645Orientation.signs 32 0x51a2a152a2512130a297326552a35263a253a392a9403210a0b4b0a4ba535261a341ba40a34021303210b0a4ba53a192326121303210ba63a653a0913261a051a341a34021303210b084b06465b3a192326150618041219060949184849391434031))).map Grid.toRows)
private def box27645_1_gram6_run0 : Option (Grid 12) := box27645_1_gram6_run0Rows.map Grid.ofRows
private theorem box27645_1_gram6_run0_eq : (box27645_1_gram4_right.bind (run row27645Orientation.signs 32 0x51a2a152a2512130a297326552a35263a253a392a9403210a0b4b0a4ba535261a341ba40a34021303210b0a4ba53a192326121303210ba63a653a0913261a051a341a34021303210b084b06465b3a192326150618041219060949184849391434031)) = box27645_1_gram6_run0 := by decide +kernel

private def box27645_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27645_1_gram6_run0.bind (run row27645Orientation.signs 17 0x51a2a152a2512130a297326552a35263a253a392a9403210a0b4b0a4ba535261a341))).map Grid.toRows)
private def box27645_1_gram6_run32 : Option (Grid 12) := box27645_1_gram6_run32Rows.map Grid.ofRows
private theorem box27645_1_gram6_run32_eq : (box27645_1_gram6_run0.bind (run row27645Orientation.signs 17 0x51a2a152a2512130a297326552a35263a253a392a9403210a0b4b0a4ba535261a341)) = box27645_1_gram6_run32 := by decide +kernel

private theorem box27645_1_gram6_run : box27645_1_gram4_right.bind (run row27645Orientation.signs 49 0x51a2a152a2512130a297326552a35263a253a392a9403210a0b4b0a4ba535261a341ba40a34021303210b0a4ba53a192326121303210ba63a653a0913261a051a341a34021303210b084b06465b3a192326150618041219060949184849391434031) = box27645_1_gram6_run32 :=
  run_from_eq row27645Orientation.signs 32 17 0x51a2a152a2512130a297326552a35263a253a392a9403210a0b4b0a4ba535261a341ba40a34021303210b0a4ba53a192326121303210ba63a653a0913261a051a341a34021303210b084b06465b3a192326150618041219060949184849391434031 box27645_1_gram6_run0_eq (box27645_1_gram6_run32_eq)

def box27645_1_gram6 : Tree 12 := .close 49 0x51a2a152a2512130a297326552a35263a253a392a9403210a0b4b0a4ba535261a341ba40a34021303210b0a4ba53a192326121303210ba63a653a0913261a051a341a34021303210b084b06465b3a192326150618041219060949184849391434031
private theorem box27645_1_gram6_checked : box27645_1_gram6.checkToFrom row27645Orientation.signs (fun _ => false) box27645_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box27645_1_gram6_run (by decide +kernel)

def box27645_1_gram4 : Tree 12 := .split 0 0x0 3 4 (165836735245213) box27645_1_gram5 box27645_1_gram6
private theorem box27645_1_gram4_checked : box27645_1_gram4.checkToFrom row27645Orientation.signs (fun _ => false) box27645_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27645_1_gram4_run box27645_1_gram4_left_eq box27645_1_gram4_right_eq box27645_1_gram5_checked box27645_1_gram6_checked

def box27645_1_gram0 : Tree 12 := .split 6 0xa092a0722160a29770924361 3 4 (124930100096451) box27645_1_gram1 box27645_1_gram4
private theorem box27645_1_gram0_checked : box27645_1_gram0.checkToFrom row27645Orientation.signs (fun _ => false) box27645_1_start = true :=
  Tree.checkToFrom_split_eq box27645_1_gram0_run box27645_1_gram0_left_eq box27645_1_gram0_right_eq box27645_1_gram1_checked box27645_1_gram4_checked

def box27645_1 : CoherenceTree 12 := .box box27645_1_gram0

theorem box27645_1_checked : box27645_1.withAngles row27645Pattern row27645Orientation.signs row27645Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27645Pattern) (s := row27645Orientation.signs) (cuts := row27645Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box27645_1_gram0)
    box27645_1_start_eq box27645_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

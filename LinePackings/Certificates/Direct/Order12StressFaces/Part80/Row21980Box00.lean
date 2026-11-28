module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21980 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21980_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21980Pattern row21980Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box21980_0_start : Option (Grid 12) := box21980_0_startRows.map Grid.ofRows
private theorem box21980_0_start_eq : (some (angleStart row21980Pattern row21980Cuts (203787883138514, 205265626766245))) = box21980_0_start := by decide +kernel

private def box21980_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_0_start.bind (run row21980Orientation.signs 3 0x738561859460))).map Grid.toRows)
private def box21980_0_gram0_run0 : Option (Grid 12) := box21980_0_gram0_run0Rows.map Grid.ofRows
private theorem box21980_0_gram0_run0_eq : (box21980_0_start.bind (run row21980Orientation.signs 3 0x738561859460)) = box21980_0_gram0_run0 := by decide +kernel

private theorem box21980_0_gram0_run : box21980_0_start.bind (run row21980Orientation.signs 3 0x738561859460) = box21980_0_gram0_run0 :=
  box21980_0_gram0_run0_eq

private def box21980_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_0_gram0_run0 0 0 1 6 (-100640047168054) false).map Grid.toRows)
private def box21980_0_gram0_left : Option (Grid 12) := box21980_0_gram0_leftRows.map Grid.ofRows
private theorem box21980_0_gram0_left_eq : splitChild? row21980Orientation.signs box21980_0_gram0_run0 0 0 1 6 (-100640047168054) false = box21980_0_gram0_left := by decide +kernel

private def box21980_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_0_gram0_run0 0 0 1 6 (-100640047168054) true).map Grid.toRows)
private def box21980_0_gram0_right : Option (Grid 12) := box21980_0_gram0_rightRows.map Grid.ofRows
private theorem box21980_0_gram0_right_eq : splitChild? row21980Orientation.signs box21980_0_gram0_run0 0 0 1 6 (-100640047168054) true = box21980_0_gram0_right := by decide +kernel

private def box21980_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_0_gram0_left.bind (run row21980Orientation.signs 7 0x2153213032102153b64121303210))).map Grid.toRows)
private def box21980_0_gram1_run0 : Option (Grid 12) := box21980_0_gram1_run0Rows.map Grid.ofRows
private theorem box21980_0_gram1_run0_eq : (box21980_0_gram0_left.bind (run row21980Orientation.signs 7 0x2153213032102153b64121303210)) = box21980_0_gram1_run0 := by decide +kernel

private theorem box21980_0_gram1_run : box21980_0_gram0_left.bind (run row21980Orientation.signs 7 0x2153213032102153b64121303210) = box21980_0_gram1_run0 :=
  box21980_0_gram1_run0_eq

private def box21980_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_0_gram1_run0 0 0 1 2 (79040374257793) false).map Grid.toRows)
private def box21980_0_gram1_left : Option (Grid 12) := box21980_0_gram1_leftRows.map Grid.ofRows
private theorem box21980_0_gram1_left_eq : splitChild? row21980Orientation.signs box21980_0_gram1_run0 0 0 1 2 (79040374257793) false = box21980_0_gram1_left := by decide +kernel

private def box21980_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_0_gram1_run0 0 0 1 2 (79040374257793) true).map Grid.toRows)
private def box21980_0_gram1_right : Option (Grid 12) := box21980_0_gram1_rightRows.map Grid.ofRows
private theorem box21980_0_gram1_right_eq : splitChild? row21980Orientation.signs box21980_0_gram1_run0 0 0 1 2 (79040374257793) true = box21980_0_gram1_right := by decide +kernel

private def box21980_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_0_gram1_left.bind (run row21980Orientation.signs 32 0x7063704360437362703240b1436063b94396b1a5b0656372b352a152653240b1a251b6416541b2415321432194b0b690b490321063b9b1a561a521a590b4b094b352a152b052a1423251b2415021))).map Grid.toRows)
private def box21980_0_gram2_run0 : Option (Grid 12) := box21980_0_gram2_run0Rows.map Grid.ofRows
private theorem box21980_0_gram2_run0_eq : (box21980_0_gram1_left.bind (run row21980Orientation.signs 32 0x7063704360437362703240b1436063b94396b1a5b0656372b352a152653240b1a251b6416541b2415321432194b0b690b490321063b9b1a561a521a590b4b094b352a152b052a1423251b2415021)) = box21980_0_gram2_run0 := by decide +kernel

private def box21980_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_0_gram2_run0.bind (run row21980Orientation.signs 7 0x7063704360437362703240b14360))).map Grid.toRows)
private def box21980_0_gram2_run32 : Option (Grid 12) := box21980_0_gram2_run32Rows.map Grid.ofRows
private theorem box21980_0_gram2_run32_eq : (box21980_0_gram2_run0.bind (run row21980Orientation.signs 7 0x7063704360437362703240b14360)) = box21980_0_gram2_run32 := by decide +kernel

private theorem box21980_0_gram2_run : box21980_0_gram1_left.bind (run row21980Orientation.signs 39 0x7063704360437362703240b1436063b94396b1a5b0656372b352a152653240b1a251b6416541b2415321432194b0b690b490321063b9b1a561a521a590b4b094b352a152b052a1423251b2415021) = box21980_0_gram2_run32 :=
  run_from_eq row21980Orientation.signs 32 7 0x7063704360437362703240b1436063b94396b1a5b0656372b352a152653240b1a251b6416541b2415321432194b0b690b490321063b9b1a561a521a590b4b094b352a152b052a1423251b2415021 box21980_0_gram2_run0_eq (box21980_0_gram2_run32_eq)

def box21980_0_gram2 : Tree 12 := .close 39 0x7063704360437362703240b1436063b94396b1a5b0656372b352a152653240b1a251b6416541b2415321432194b0b690b490321063b9b1a561a521a590b4b094b352a152b052a1423251b2415021
private theorem box21980_0_gram2_checked : box21980_0_gram2.checkToFrom row21980Orientation.signs (fun _ => false) box21980_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box21980_0_gram2_run (by decide +kernel)

private def box21980_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_0_gram1_right.bind (run row21980Orientation.signs 28 0x72636372736263b9b352b640b2403210b0967385b6936372b352b05275324051b641b24150212130321063b961425432b321432121303210))).map Grid.toRows)
private def box21980_0_gram3_run0 : Option (Grid 12) := box21980_0_gram3_run0Rows.map Grid.ofRows
private theorem box21980_0_gram3_run0_eq : (box21980_0_gram1_right.bind (run row21980Orientation.signs 28 0x72636372736263b9b352b640b2403210b0967385b6936372b352b05275324051b641b24150212130321063b961425432b321432121303210)) = box21980_0_gram3_run0 := by decide +kernel

private theorem box21980_0_gram3_run : box21980_0_gram1_right.bind (run row21980Orientation.signs 28 0x72636372736263b9b352b640b2403210b0967385b6936372b352b05275324051b641b24150212130321063b961425432b321432121303210) = box21980_0_gram3_run0 :=
  box21980_0_gram3_run0_eq

def box21980_0_gram3 : Tree 12 := .close 28 0x72636372736263b9b352b640b2403210b0967385b6936372b352b05275324051b641b24150212130321063b961425432b321432121303210
private theorem box21980_0_gram3_checked : box21980_0_gram3.checkToFrom row21980Orientation.signs (fun _ => false) box21980_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box21980_0_gram3_run (by decide +kernel)

def box21980_0_gram1 : Tree 12 := .split 7 0x2153213032102153b64121303210 1 2 (79040374257793) box21980_0_gram2 box21980_0_gram3
private theorem box21980_0_gram1_checked : box21980_0_gram1.checkToFrom row21980Orientation.signs (fun _ => false) box21980_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box21980_0_gram1_run box21980_0_gram1_left_eq box21980_0_gram1_right_eq box21980_0_gram2_checked box21980_0_gram3_checked

private def box21980_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_0_gram0_right.bind (run row21980Orientation.signs 7 0x2153213032102153213063103210))).map Grid.toRows)
private def box21980_0_gram4_run0 : Option (Grid 12) := box21980_0_gram4_run0Rows.map Grid.ofRows
private theorem box21980_0_gram4_run0_eq : (box21980_0_gram0_right.bind (run row21980Orientation.signs 7 0x2153213032102153213063103210)) = box21980_0_gram4_run0 := by decide +kernel

private theorem box21980_0_gram4_run : box21980_0_gram0_right.bind (run row21980Orientation.signs 7 0x2153213032102153213063103210) = box21980_0_gram4_run0 :=
  box21980_0_gram4_run0_eq

private def box21980_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_0_gram4_run0 0 0 1 2 (79040374257793) false).map Grid.toRows)
private def box21980_0_gram4_left : Option (Grid 12) := box21980_0_gram4_leftRows.map Grid.ofRows
private theorem box21980_0_gram4_left_eq : splitChild? row21980Orientation.signs box21980_0_gram4_run0 0 0 1 2 (79040374257793) false = box21980_0_gram4_left := by decide +kernel

private def box21980_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_0_gram4_run0 0 0 1 2 (79040374257793) true).map Grid.toRows)
private def box21980_0_gram4_right : Option (Grid 12) := box21980_0_gram4_rightRows.map Grid.ofRows
private theorem box21980_0_gram4_right_eq : splitChild? row21980Orientation.signs box21980_0_gram4_run0 0 0 1 2 (79040374257793) true = box21980_0_gram4_right := by decide +kernel

private def box21980_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_0_gram4_left.bind (run row21980Orientation.signs 7 0x3160613063106143634143213210))).map Grid.toRows)
private def box21980_0_gram5_run0 : Option (Grid 12) := box21980_0_gram5_run0Rows.map Grid.ofRows
private theorem box21980_0_gram5_run0_eq : (box21980_0_gram4_left.bind (run row21980Orientation.signs 7 0x3160613063106143634143213210)) = box21980_0_gram5_run0 := by decide +kernel

private theorem box21980_0_gram5_run : box21980_0_gram4_left.bind (run row21980Orientation.signs 7 0x3160613063106143634143213210) = box21980_0_gram5_run0 :=
  box21980_0_gram5_run0_eq

def box21980_0_gram5 : Tree 12 := .close 7 0x3160613063106143634143213210
private theorem box21980_0_gram5_checked : box21980_0_gram5.checkToFrom row21980Orientation.signs (fun _ => false) box21980_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box21980_0_gram5_run (by decide +kernel)

private def box21980_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_0_gram4_right.bind (run row21980Orientation.signs 24 0x40b9b096b061b690613063b9b6936372b352b640321063b9b352b052b2415021b64021303210b052b241502121303210))).map Grid.toRows)
private def box21980_0_gram6_run0 : Option (Grid 12) := box21980_0_gram6_run0Rows.map Grid.ofRows
private theorem box21980_0_gram6_run0_eq : (box21980_0_gram4_right.bind (run row21980Orientation.signs 24 0x40b9b096b061b690613063b9b6936372b352b640321063b9b352b052b2415021b64021303210b052b241502121303210)) = box21980_0_gram6_run0 := by decide +kernel

private theorem box21980_0_gram6_run : box21980_0_gram4_right.bind (run row21980Orientation.signs 24 0x40b9b096b061b690613063b9b6936372b352b640321063b9b352b052b2415021b64021303210b052b241502121303210) = box21980_0_gram6_run0 :=
  box21980_0_gram6_run0_eq

def box21980_0_gram6 : Tree 12 := .close 24 0x40b9b096b061b690613063b9b6936372b352b640321063b9b352b052b2415021b64021303210b052b241502121303210
private theorem box21980_0_gram6_checked : box21980_0_gram6.checkToFrom row21980Orientation.signs (fun _ => false) box21980_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box21980_0_gram6_run (by decide +kernel)

def box21980_0_gram4 : Tree 12 := .split 7 0x2153213032102153213063103210 1 2 (79040374257793) box21980_0_gram5 box21980_0_gram6
private theorem box21980_0_gram4_checked : box21980_0_gram4.checkToFrom row21980Orientation.signs (fun _ => false) box21980_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box21980_0_gram4_run box21980_0_gram4_left_eq box21980_0_gram4_right_eq box21980_0_gram5_checked box21980_0_gram6_checked

def box21980_0_gram0 : Tree 12 := .split 3 0x738561859460 1 6 (-100640047168054) box21980_0_gram1 box21980_0_gram4
private theorem box21980_0_gram0_checked : box21980_0_gram0.checkToFrom row21980Orientation.signs (fun _ => false) box21980_0_start = true :=
  Tree.checkToFrom_split_eq box21980_0_gram0_run box21980_0_gram0_left_eq box21980_0_gram0_right_eq box21980_0_gram1_checked box21980_0_gram4_checked

def box21980_0 : CoherenceTree 12 := .box box21980_0_gram0

theorem box21980_0_checked : box21980_0.withAngles row21980Pattern row21980Orientation.signs row21980Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21980Pattern) (s := row21980Orientation.signs) (cuts := row21980Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box21980_0_gram0)
    box21980_0_start_eq box21980_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

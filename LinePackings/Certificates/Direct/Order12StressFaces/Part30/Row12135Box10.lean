module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12135 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12135_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12135Pattern row12135Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12135_10_start : Option (Grid 12) := box12135_10_startRows.map Grid.ofRows
private theorem box12135_10_start_eq : (some (angleStart row12135Pattern row12135Cuts (207482242207841, 207851678114774))) = box12135_10_start := by decide +kernel

private def box12135_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_10_start.bind (run row12135Orientation.signs 28 0x82b5b765b2652130321065b8759864979586b28696b582b59285b865213095b865b89586b28696b582b5b865826565b8b786b86565824371))).map Grid.toRows)
private def box12135_10_gram0_run0 : Option (Grid 12) := box12135_10_gram0_run0Rows.map Grid.ofRows
private theorem box12135_10_gram0_run0_eq : (box12135_10_start.bind (run row12135Orientation.signs 28 0x82b5b765b2652130321065b8759864979586b28696b582b59285b865213095b865b89586b28696b582b5b865826565b8b786b86565824371)) = box12135_10_gram0_run0 := by decide +kernel

private theorem box12135_10_gram0_run : box12135_10_start.bind (run row12135Orientation.signs 28 0x82b5b765b2652130321065b8759864979586b28696b582b59285b865213095b865b89586b28696b582b5b865826565b8b786b86565824371) = box12135_10_gram0_run0 :=
  box12135_10_gram0_run0_eq

private def box12135_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_10_gram0_run0 0 0 7 11 (130039597896424) false).map Grid.toRows)
private def box12135_10_gram0_left : Option (Grid 12) := box12135_10_gram0_leftRows.map Grid.ofRows
private theorem box12135_10_gram0_left_eq : splitChild? row12135Orientation.signs box12135_10_gram0_run0 0 0 7 11 (130039597896424) false = box12135_10_gram0_left := by decide +kernel

private def box12135_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_10_gram0_run0 0 0 7 11 (130039597896424) true).map Grid.toRows)
private def box12135_10_gram0_right : Option (Grid 12) := box12135_10_gram0_rightRows.map Grid.ofRows
private theorem box12135_10_gram0_right_eq : splitChild? row12135Orientation.signs box12135_10_gram0_run0 0 0 7 11 (130039597896424) true = box12135_10_gram0_right := by decide +kernel

private def box12135_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_10_gram0_left.bind (run row12135Orientation.signs 32 0x84b0b840b086b0846084847340314310b086408643a584656084b06240316480431064bab4865486408643a58465608440316480431064bab486548643a58465608440316480431064bab486548643a58465608440316480431054868465608440316480431043a56084403164baa6b754b743a5b495b765846575ba54b7548775b6))).map Grid.toRows)
private def box12135_10_gram1_run0 : Option (Grid 12) := box12135_10_gram1_run0Rows.map Grid.ofRows
private theorem box12135_10_gram1_run0_eq : (box12135_10_gram0_left.bind (run row12135Orientation.signs 32 0x84b0b840b086b0846084847340314310b086408643a584656084b06240316480431064bab4865486408643a58465608440316480431064bab486548643a58465608440316480431064bab486548643a58465608440316480431054868465608440316480431043a56084403164baa6b754b743a5b495b765846575ba54b7548775b6)) = box12135_10_gram1_run0 := by decide +kernel

private def box12135_10_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_10_gram1_run0.bind (run row12135Orientation.signs 32 0x84b0b840b086b0846084847340314310b086408643a584656084b06240316480431064bab4865486408643a58465608440316480431064bab486548643a584656084))).map Grid.toRows)
private def box12135_10_gram1_run32 : Option (Grid 12) := box12135_10_gram1_run32Rows.map Grid.ofRows
private theorem box12135_10_gram1_run32_eq : (box12135_10_gram1_run0.bind (run row12135Orientation.signs 32 0x84b0b840b086b0846084847340314310b086408643a584656084b06240316480431064bab4865486408643a58465608440316480431064bab486548643a584656084)) = box12135_10_gram1_run32 := by decide +kernel

private def box12135_10_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_10_gram1_run32.bind (run row12135Orientation.signs 1 0x84b0))).map Grid.toRows)
private def box12135_10_gram1_run64 : Option (Grid 12) := box12135_10_gram1_run64Rows.map Grid.ofRows
private theorem box12135_10_gram1_run64_eq : (box12135_10_gram1_run32.bind (run row12135Orientation.signs 1 0x84b0)) = box12135_10_gram1_run64 := by decide +kernel

private theorem box12135_10_gram1_run : box12135_10_gram0_left.bind (run row12135Orientation.signs 65 0x84b0b840b086b0846084847340314310b086408643a584656084b06240316480431064bab4865486408643a58465608440316480431064bab486548643a58465608440316480431064bab486548643a58465608440316480431054868465608440316480431043a56084403164baa6b754b743a5b495b765846575ba54b7548775b6) = box12135_10_gram1_run64 :=
  run_from_eq row12135Orientation.signs 32 33 0x84b0b840b086b0846084847340314310b086408643a584656084b06240316480431064bab4865486408643a58465608440316480431064bab486548643a58465608440316480431064bab486548643a58465608440316480431054868465608440316480431043a56084403164baa6b754b743a5b495b765846575ba54b7548775b6 box12135_10_gram1_run0_eq (run_from_eq row12135Orientation.signs 32 1 0x84b0b840b086b0846084847340314310b086408643a584656084b06240316480431064bab4865486408643a58465608440316480431064bab486548643a584656084 box12135_10_gram1_run32_eq (box12135_10_gram1_run64_eq))

def box12135_10_gram1 : Tree 12 := .close 65 0x84b0b840b086b0846084847340314310b086408643a584656084b06240316480431064bab4865486408643a58465608440316480431064bab486548643a58465608440316480431064bab486548643a58465608440316480431054868465608440316480431043a56084403164baa6b754b743a5b495b765846575ba54b7548775b6
private theorem box12135_10_gram1_checked : box12135_10_gram1.checkToFrom row12135Orientation.signs (fun _ => false) box12135_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box12135_10_gram1_run (by decide +kernel)

private def box12135_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_10_gram0_right.bind (run row12135Orientation.signs 1 0xb497))).map Grid.toRows)
private def box12135_10_gram2_run0 : Option (Grid 12) := box12135_10_gram2_run0Rows.map Grid.ofRows
private theorem box12135_10_gram2_run0_eq : (box12135_10_gram0_right.bind (run row12135Orientation.signs 1 0xb497)) = box12135_10_gram2_run0 := by decide +kernel

private theorem box12135_10_gram2_run : box12135_10_gram0_right.bind (run row12135Orientation.signs 1 0xb497) = box12135_10_gram2_run0 :=
  box12135_10_gram2_run0_eq

private def box12135_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_10_gram2_run0 0 0 7 11 (167782122458099) false).map Grid.toRows)
private def box12135_10_gram2_left : Option (Grid 12) := box12135_10_gram2_leftRows.map Grid.ofRows
private theorem box12135_10_gram2_left_eq : splitChild? row12135Orientation.signs box12135_10_gram2_run0 0 0 7 11 (167782122458099) false = box12135_10_gram2_left := by decide +kernel

private def box12135_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_10_gram2_run0 0 0 7 11 (167782122458099) true).map Grid.toRows)
private def box12135_10_gram2_right : Option (Grid 12) := box12135_10_gram2_rightRows.map Grid.ofRows
private theorem box12135_10_gram2_right_eq : splitChild? row12135Orientation.signs box12135_10_gram2_run0 0 0 7 11 (167782122458099) true = box12135_10_gram2_right := by decide +kernel

private def box12135_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_10_gram2_left.bind (run row12135Orientation.signs 11 0x429792712130321021b7b1945194b174917474ba72b6))).map Grid.toRows)
private def box12135_10_gram3_run0 : Option (Grid 12) := box12135_10_gram3_run0Rows.map Grid.ofRows
private theorem box12135_10_gram3_run0_eq : (box12135_10_gram2_left.bind (run row12135Orientation.signs 11 0x429792712130321021b7b1945194b174917474ba72b6)) = box12135_10_gram3_run0 := by decide +kernel

private theorem box12135_10_gram3_run : box12135_10_gram2_left.bind (run row12135Orientation.signs 11 0x429792712130321021b7b1945194b174917474ba72b6) = box12135_10_gram3_run0 :=
  box12135_10_gram3_run0_eq

private def box12135_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_10_gram3_run0 0 0 8 11 (-51883833074627) false).map Grid.toRows)
private def box12135_10_gram3_left : Option (Grid 12) := box12135_10_gram3_leftRows.map Grid.ofRows
private theorem box12135_10_gram3_left_eq : splitChild? row12135Orientation.signs box12135_10_gram3_run0 0 0 8 11 (-51883833074627) false = box12135_10_gram3_left := by decide +kernel

private def box12135_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_10_gram3_run0 0 0 8 11 (-51883833074627) true).map Grid.toRows)
private def box12135_10_gram3_right : Option (Grid 12) := box12135_10_gram3_rightRows.map Grid.ofRows
private theorem box12135_10_gram3_right_eq : splitChild? row12135Orientation.signs box12135_10_gram3_run0 0 0 8 11 (-51883833074627) true = box12135_10_gram3_right := by decide +kernel

private def box12135_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_10_gram3_left.bind (run row12135Orientation.signs 13 0x427172412130321042b721b742a772b6b786b28686b582b5b285))).map Grid.toRows)
private def box12135_10_gram4_run0 : Option (Grid 12) := box12135_10_gram4_run0Rows.map Grid.ofRows
private theorem box12135_10_gram4_run0_eq : (box12135_10_gram3_left.bind (run row12135Orientation.signs 13 0x427172412130321042b721b742a772b6b786b28686b582b5b285)) = box12135_10_gram4_run0 := by decide +kernel

private theorem box12135_10_gram4_run : box12135_10_gram3_left.bind (run row12135Orientation.signs 13 0x427172412130321042b721b742a772b6b786b28686b582b5b285) = box12135_10_gram4_run0 :=
  box12135_10_gram4_run0_eq

def box12135_10_gram4 : Tree 12 := .close 13 0x427172412130321042b721b742a772b6b786b28686b582b5b285
private theorem box12135_10_gram4_checked : box12135_10_gram4.checkToFrom row12135Orientation.signs (fun _ => false) box12135_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box12135_10_gram4_run (by decide +kernel)

private def box12135_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_10_gram3_right.bind (run row12135Orientation.signs 26 0x72412130321042b721b742a772b6b271213032104297b15292712130321021b7b1522130321021b7519775b6b26595b875b865b8))).map Grid.toRows)
private def box12135_10_gram5_run0 : Option (Grid 12) := box12135_10_gram5_run0Rows.map Grid.ofRows
private theorem box12135_10_gram5_run0_eq : (box12135_10_gram3_right.bind (run row12135Orientation.signs 26 0x72412130321042b721b742a772b6b271213032104297b15292712130321021b7b1522130321021b7519775b6b26595b875b865b8)) = box12135_10_gram5_run0 := by decide +kernel

private theorem box12135_10_gram5_run : box12135_10_gram3_right.bind (run row12135Orientation.signs 26 0x72412130321042b721b742a772b6b271213032104297b15292712130321021b7b1522130321021b7519775b6b26595b875b865b8) = box12135_10_gram5_run0 :=
  box12135_10_gram5_run0_eq

def box12135_10_gram5 : Tree 12 := .close 26 0x72412130321042b721b742a772b6b271213032104297b15292712130321021b7b1522130321021b7519775b6b26595b875b865b8
private theorem box12135_10_gram5_checked : box12135_10_gram5.checkToFrom row12135Orientation.signs (fun _ => false) box12135_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box12135_10_gram5_run (by decide +kernel)

def box12135_10_gram3 : Tree 12 := .split 11 0x429792712130321021b7b1945194b174917474ba72b6 8 11 (-51883833074627) box12135_10_gram4 box12135_10_gram5
private theorem box12135_10_gram3_checked : box12135_10_gram3.checkToFrom row12135Orientation.signs (fun _ => false) box12135_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box12135_10_gram3_run box12135_10_gram3_left_eq box12135_10_gram3_right_eq box12135_10_gram4_checked box12135_10_gram5_checked

private def box12135_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_10_gram2_right.bind (run row12135Orientation.signs 32 0xb076b094b0849074607480647064847364737043906270429271904140316480431074ba64ba43ba97b896b8a6b742a74297b7864086b876b376a2859285728563758265608492714031431064ba43ba84b965b886a7b497a687b376728563759174403174ba43ba97b895b875b865b8a8b7a6b7b497b387b087b876))).map Grid.toRows)
private def box12135_10_gram6_run0 : Option (Grid 12) := box12135_10_gram6_run0Rows.map Grid.ofRows
private theorem box12135_10_gram6_run0_eq : (box12135_10_gram2_right.bind (run row12135Orientation.signs 32 0xb076b094b0849074607480647064847364737043906270429271904140316480431074ba64ba43ba97b896b8a6b742a74297b7864086b876b376a2859285728563758265608492714031431064ba43ba84b965b886a7b497a687b376728563759174403174ba43ba97b895b875b865b8a8b7a6b7b497b387b087b876)) = box12135_10_gram6_run0 := by decide +kernel

private def box12135_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_10_gram6_run0.bind (run row12135Orientation.signs 30 0xb076b094b0849074607480647064847364737043906270429271904140316480431074ba64ba43ba97b896b8a6b742a74297b7864086b876b376a285))).map Grid.toRows)
private def box12135_10_gram6_run32 : Option (Grid 12) := box12135_10_gram6_run32Rows.map Grid.ofRows
private theorem box12135_10_gram6_run32_eq : (box12135_10_gram6_run0.bind (run row12135Orientation.signs 30 0xb076b094b0849074607480647064847364737043906270429271904140316480431074ba64ba43ba97b896b8a6b742a74297b7864086b876b376a285)) = box12135_10_gram6_run32 := by decide +kernel

private theorem box12135_10_gram6_run : box12135_10_gram2_right.bind (run row12135Orientation.signs 62 0xb076b094b0849074607480647064847364737043906270429271904140316480431074ba64ba43ba97b896b8a6b742a74297b7864086b876b376a2859285728563758265608492714031431064ba43ba84b965b886a7b497a687b376728563759174403174ba43ba97b895b875b865b8a8b7a6b7b497b387b087b876) = box12135_10_gram6_run32 :=
  run_from_eq row12135Orientation.signs 32 30 0xb076b094b0849074607480647064847364737043906270429271904140316480431074ba64ba43ba97b896b8a6b742a74297b7864086b876b376a2859285728563758265608492714031431064ba43ba84b965b886a7b497a687b376728563759174403174ba43ba97b895b875b865b8a8b7a6b7b497b387b087b876 box12135_10_gram6_run0_eq (box12135_10_gram6_run32_eq)

def box12135_10_gram6 : Tree 12 := .close 62 0xb076b094b0849074607480647064847364737043906270429271904140316480431074ba64ba43ba97b896b8a6b742a74297b7864086b876b376a2859285728563758265608492714031431064ba43ba84b965b886a7b497a687b376728563759174403174ba43ba97b895b875b865b8a8b7a6b7b497b387b087b876
private theorem box12135_10_gram6_checked : box12135_10_gram6.checkToFrom row12135Orientation.signs (fun _ => false) box12135_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box12135_10_gram6_run (by decide +kernel)

def box12135_10_gram2 : Tree 12 := .split 1 0xb497 7 11 (167782122458099) box12135_10_gram3 box12135_10_gram6
private theorem box12135_10_gram2_checked : box12135_10_gram2.checkToFrom row12135Orientation.signs (fun _ => false) box12135_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12135_10_gram2_run box12135_10_gram2_left_eq box12135_10_gram2_right_eq box12135_10_gram3_checked box12135_10_gram6_checked

def box12135_10_gram0 : Tree 12 := .split 28 0x82b5b765b2652130321065b8759864979586b28696b582b59285b865213095b865b89586b28696b582b5b865826565b8b786b86565824371 7 11 (130039597896424) box12135_10_gram1 box12135_10_gram2
private theorem box12135_10_gram0_checked : box12135_10_gram0.checkToFrom row12135Orientation.signs (fun _ => false) box12135_10_start = true :=
  Tree.checkToFrom_split_eq box12135_10_gram0_run box12135_10_gram0_left_eq box12135_10_gram0_right_eq box12135_10_gram1_checked box12135_10_gram2_checked

def box12135_10 : CoherenceTree 12 := .box box12135_10_gram0

theorem box12135_10_checked : box12135_10.withAngles row12135Pattern row12135Orientation.signs row12135Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12135Pattern) (s := row12135Orientation.signs) (cuts := row12135Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12135_10_gram0)
    box12135_10_start_eq box12135_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

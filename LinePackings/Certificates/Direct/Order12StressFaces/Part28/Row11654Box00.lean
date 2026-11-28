module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11654 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11654_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11654Pattern row11654Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11654_0_start : Option (Grid 12) := box11654_0_startRows.map Grid.ofRows
private theorem box11654_0_start_eq : (some (angleStart row11654Pattern row11654Cuts (203787883138514, 204157319045446))) = box11654_0_start := by decide +kernel

private def box11654_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_0_start.bind (run row11654Orientation.signs 4 0xb083603240313260))).map Grid.toRows)
private def box11654_0_gram0_run0 : Option (Grid 12) := box11654_0_gram0_run0Rows.map Grid.ofRows
private theorem box11654_0_gram0_run0_eq : (box11654_0_start.bind (run row11654Orientation.signs 4 0xb083603240313260)) = box11654_0_gram0_run0 := by decide +kernel

private theorem box11654_0_gram0_run : box11654_0_start.bind (run row11654Orientation.signs 4 0xb083603240313260) = box11654_0_gram0_run0 :=
  box11654_0_gram0_run0_eq

private def box11654_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_0_gram0_run0 0 0 0 11 (60059071749934) false).map Grid.toRows)
private def box11654_0_gram0_left : Option (Grid 12) := box11654_0_gram0_leftRows.map Grid.ofRows
private theorem box11654_0_gram0_left_eq : splitChild? row11654Orientation.signs box11654_0_gram0_run0 0 0 0 11 (60059071749934) false = box11654_0_gram0_left := by decide +kernel

private def box11654_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_0_gram0_run0 0 0 0 11 (60059071749934) true).map Grid.toRows)
private def box11654_0_gram0_right : Option (Grid 12) := box11654_0_gram0_rightRows.map Grid.ofRows
private theorem box11654_0_gram0_right_eq : splitChild? row11654Orientation.signs box11654_0_gram0_run0 0 0 0 11 (60059071749934) true = box11654_0_gram0_right := by decide +kernel

private theorem box11654_0_gram1_run : box11654_0_gram0_left.bind (run row11654Orientation.signs 0 0x0) = box11654_0_gram0_left :=
  run_from_zero row11654Orientation.signs 0 box11654_0_gram0_left

private def box11654_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_0_gram0_left 0 0 0 11 (-11990051897822) false).map Grid.toRows)
private def box11654_0_gram1_left : Option (Grid 12) := box11654_0_gram1_leftRows.map Grid.ofRows
private theorem box11654_0_gram1_left_eq : splitChild? row11654Orientation.signs box11654_0_gram0_left 0 0 0 11 (-11990051897822) false = box11654_0_gram1_left := by decide +kernel

private def box11654_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_0_gram0_left 0 0 0 11 (-11990051897822) true).map Grid.toRows)
private def box11654_0_gram1_right : Option (Grid 12) := box11654_0_gram1_rightRows.map Grid.ofRows
private theorem box11654_0_gram1_right_eq : splitChild? row11654Orientation.signs box11654_0_gram0_left 0 0 0 11 (-11990051897822) true = box11654_0_gram1_right := by decide +kernel

private def box11654_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_0_gram1_left.bind (run row11654Orientation.signs 12 0x631063986198819391838163613093b860b893b680b3b380))).map Grid.toRows)
private def box11654_0_gram2_run0 : Option (Grid 12) := box11654_0_gram2_run0Rows.map Grid.ofRows
private theorem box11654_0_gram2_run0_eq : (box11654_0_gram1_left.bind (run row11654Orientation.signs 12 0x631063986198819391838163613093b860b893b680b3b380)) = box11654_0_gram2_run0 := by decide +kernel

private theorem box11654_0_gram2_run : box11654_0_gram1_left.bind (run row11654Orientation.signs 12 0x631063986198819391838163613093b860b893b680b3b380) = box11654_0_gram2_run0 :=
  box11654_0_gram2_run0_eq

def box11654_0_gram2 : Tree 12 := .close 12 0x631063986198819391838163613093b860b893b680b3b380
private theorem box11654_0_gram2_checked : box11654_0_gram2.checkToFrom row11654Orientation.signs (fun _ => false) box11654_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box11654_0_gram2_run (by decide +kernel)

private def box11654_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_0_gram1_right.bind (run row11654Orientation.signs 14 0x304140b8b48084b984b6b48084b6b48084b6b48084b6b48084b6b480))).map Grid.toRows)
private def box11654_0_gram3_run0 : Option (Grid 12) := box11654_0_gram3_run0Rows.map Grid.ofRows
private theorem box11654_0_gram3_run0_eq : (box11654_0_gram1_right.bind (run row11654Orientation.signs 14 0x304140b8b48084b984b6b48084b6b48084b6b48084b6b48084b6b480)) = box11654_0_gram3_run0 := by decide +kernel

private theorem box11654_0_gram3_run : box11654_0_gram1_right.bind (run row11654Orientation.signs 14 0x304140b8b48084b984b6b48084b6b48084b6b48084b6b48084b6b480) = box11654_0_gram3_run0 :=
  box11654_0_gram3_run0_eq

def box11654_0_gram3 : Tree 12 := .close 14 0x304140b8b48084b984b6b48084b6b48084b6b48084b6b48084b6b480
private theorem box11654_0_gram3_checked : box11654_0_gram3.checkToFrom row11654Orientation.signs (fun _ => false) box11654_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box11654_0_gram3_run (by decide +kernel)

def box11654_0_gram1 : Tree 12 := .split 0 0x0 0 11 (-11990051897822) box11654_0_gram2 box11654_0_gram3
private theorem box11654_0_gram1_checked : box11654_0_gram1.checkToFrom row11654Orientation.signs (fun _ => false) box11654_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11654_0_gram1_run box11654_0_gram1_left_eq box11654_0_gram1_right_eq box11654_0_gram2_checked box11654_0_gram3_checked

private theorem box11654_0_gram4_run : box11654_0_gram0_right.bind (run row11654Orientation.signs 0 0x0) = box11654_0_gram0_right :=
  run_from_zero row11654Orientation.signs 0 box11654_0_gram0_right

private def box11654_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_0_gram0_right 0 0 3 11 (95919316689618) false).map Grid.toRows)
private def box11654_0_gram4_left : Option (Grid 12) := box11654_0_gram4_leftRows.map Grid.ofRows
private theorem box11654_0_gram4_left_eq : splitChild? row11654Orientation.signs box11654_0_gram0_right 0 0 3 11 (95919316689618) false = box11654_0_gram4_left := by decide +kernel

private def box11654_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_0_gram0_right 0 0 3 11 (95919316689618) true).map Grid.toRows)
private def box11654_0_gram4_right : Option (Grid 12) := box11654_0_gram4_rightRows.map Grid.ofRows
private theorem box11654_0_gram4_right_eq : splitChild? row11654Orientation.signs box11654_0_gram0_right 0 0 3 11 (95919316689618) true = box11654_0_gram4_right := by decide +kernel

private def box11654_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_0_gram4_left.bind (run row11654Orientation.signs 1 0x93b6))).map Grid.toRows)
private def box11654_0_gram5_run0 : Option (Grid 12) := box11654_0_gram5_run0Rows.map Grid.ofRows
private theorem box11654_0_gram5_run0_eq : (box11654_0_gram4_left.bind (run row11654Orientation.signs 1 0x93b6)) = box11654_0_gram5_run0 := by decide +kernel

private theorem box11654_0_gram5_run : box11654_0_gram4_left.bind (run row11654Orientation.signs 1 0x93b6) = box11654_0_gram5_run0 :=
  box11654_0_gram5_run0_eq

private def box11654_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_0_gram5_run0 0 0 0 11 (132108195397690) false).map Grid.toRows)
private def box11654_0_gram5_left : Option (Grid 12) := box11654_0_gram5_leftRows.map Grid.ofRows
private theorem box11654_0_gram5_left_eq : splitChild? row11654Orientation.signs box11654_0_gram5_run0 0 0 0 11 (132108195397690) false = box11654_0_gram5_left := by decide +kernel

private def box11654_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_0_gram5_run0 0 0 0 11 (132108195397690) true).map Grid.toRows)
private def box11654_0_gram5_right : Option (Grid 12) := box11654_0_gram5_rightRows.map Grid.ofRows
private theorem box11654_0_gram5_right_eq : splitChild? row11654Orientation.signs box11654_0_gram5_run0 0 0 0 11 (132108195397690) true = box11654_0_gram5_right := by decide +kernel

private def box11654_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_0_gram5_left.bind (run row11654Orientation.signs 4 0xb26090b860b890b6))).map Grid.toRows)
private def box11654_0_gram6_run0 : Option (Grid 12) := box11654_0_gram6_run0Rows.map Grid.ofRows
private theorem box11654_0_gram6_run0_eq : (box11654_0_gram5_left.bind (run row11654Orientation.signs 4 0xb26090b860b890b6)) = box11654_0_gram6_run0 := by decide +kernel

private theorem box11654_0_gram6_run : box11654_0_gram5_left.bind (run row11654Orientation.signs 4 0xb26090b860b890b6) = box11654_0_gram6_run0 :=
  box11654_0_gram6_run0_eq

private def box11654_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_0_gram6_run0 0 0 3 11 (54764597381764) false).map Grid.toRows)
private def box11654_0_gram6_left : Option (Grid 12) := box11654_0_gram6_leftRows.map Grid.ofRows
private theorem box11654_0_gram6_left_eq : splitChild? row11654Orientation.signs box11654_0_gram6_run0 0 0 3 11 (54764597381764) false = box11654_0_gram6_left := by decide +kernel

private def box11654_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_0_gram6_run0 0 0 3 11 (54764597381764) true).map Grid.toRows)
private def box11654_0_gram6_right : Option (Grid 12) := box11654_0_gram6_rightRows.map Grid.ofRows
private theorem box11654_0_gram6_right_eq : splitChild? row11654Orientation.signs box11654_0_gram6_run0 0 0 3 11 (54764597381764) true = box11654_0_gram6_right := by decide +kernel

private def box11654_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_0_gram6_left.bind (run row11654Orientation.signs 11 0x64316130639843986198819391838163613093b863b8))).map Grid.toRows)
private def box11654_0_gram7_run0 : Option (Grid 12) := box11654_0_gram7_run0Rows.map Grid.ofRows
private theorem box11654_0_gram7_run0_eq : (box11654_0_gram6_left.bind (run row11654Orientation.signs 11 0x64316130639843986198819391838163613093b863b8)) = box11654_0_gram7_run0 := by decide +kernel

private theorem box11654_0_gram7_run : box11654_0_gram6_left.bind (run row11654Orientation.signs 11 0x64316130639843986198819391838163613093b863b8) = box11654_0_gram7_run0 :=
  box11654_0_gram7_run0_eq

def box11654_0_gram7 : Tree 12 := .close 11 0x64316130639843986198819391838163613093b863b8
private theorem box11654_0_gram7_checked : box11654_0_gram7.checkToFrom row11654Orientation.signs (fun _ => false) box11654_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box11654_0_gram7_run (by decide +kernel)

private def box11654_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_0_gram6_right.bind (run row11654Orientation.signs 20 0x329892b6b2968296923191302130321082b621939183b263816332606130213093b863b8603232b0))).map Grid.toRows)
private def box11654_0_gram8_run0 : Option (Grid 12) := box11654_0_gram8_run0Rows.map Grid.ofRows
private theorem box11654_0_gram8_run0_eq : (box11654_0_gram6_right.bind (run row11654Orientation.signs 20 0x329892b6b2968296923191302130321082b621939183b263816332606130213093b863b8603232b0)) = box11654_0_gram8_run0 := by decide +kernel

private theorem box11654_0_gram8_run : box11654_0_gram6_right.bind (run row11654Orientation.signs 20 0x329892b6b2968296923191302130321082b621939183b263816332606130213093b863b8603232b0) = box11654_0_gram8_run0 :=
  box11654_0_gram8_run0_eq

def box11654_0_gram8 : Tree 12 := .close 20 0x329892b6b2968296923191302130321082b621939183b263816332606130213093b863b8603232b0
private theorem box11654_0_gram8_checked : box11654_0_gram8.checkToFrom row11654Orientation.signs (fun _ => false) box11654_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box11654_0_gram8_run (by decide +kernel)

def box11654_0_gram6 : Tree 12 := .split 4 0xb26090b860b890b6 3 11 (54764597381764) box11654_0_gram7 box11654_0_gram8
private theorem box11654_0_gram6_checked : box11654_0_gram6.checkToFrom row11654Orientation.signs (fun _ => false) box11654_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box11654_0_gram6_run box11654_0_gram6_left_eq box11654_0_gram6_right_eq box11654_0_gram7_checked box11654_0_gram8_checked

private def box11654_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_0_gram5_right.bind (run row11654Orientation.signs 10 0xb06360b2b082b280b230b320329882b682b9b230))).map Grid.toRows)
private def box11654_0_gram9_run0 : Option (Grid 12) := box11654_0_gram9_run0Rows.map Grid.ofRows
private theorem box11654_0_gram9_run0_eq : (box11654_0_gram5_right.bind (run row11654Orientation.signs 10 0xb06360b2b082b280b230b320329882b682b9b230)) = box11654_0_gram9_run0 := by decide +kernel

private theorem box11654_0_gram9_run : box11654_0_gram5_right.bind (run row11654Orientation.signs 10 0xb06360b2b082b280b230b320329882b682b9b230) = box11654_0_gram9_run0 :=
  box11654_0_gram9_run0_eq

def box11654_0_gram9 : Tree 12 := .close 10 0xb06360b2b082b280b230b320329882b682b9b230
private theorem box11654_0_gram9_checked : box11654_0_gram9.checkToFrom row11654Orientation.signs (fun _ => false) box11654_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box11654_0_gram9_run (by decide +kernel)

def box11654_0_gram5 : Tree 12 := .split 1 0x93b6 0 11 (132108195397690) box11654_0_gram6 box11654_0_gram9
private theorem box11654_0_gram5_checked : box11654_0_gram5.checkToFrom row11654Orientation.signs (fun _ => false) box11654_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box11654_0_gram5_run box11654_0_gram5_left_eq box11654_0_gram5_right_eq box11654_0_gram6_checked box11654_0_gram9_checked

private def box11654_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_0_gram4_right.bind (run row11654Orientation.signs 4 0x82b993b8a3b7b263))).map Grid.toRows)
private def box11654_0_gram10_run0 : Option (Grid 12) := box11654_0_gram10_run0Rows.map Grid.ofRows
private theorem box11654_0_gram10_run0_eq : (box11654_0_gram4_right.bind (run row11654Orientation.signs 4 0x82b993b8a3b7b263)) = box11654_0_gram10_run0 := by decide +kernel

private theorem box11654_0_gram10_run : box11654_0_gram4_right.bind (run row11654Orientation.signs 4 0x82b993b8a3b7b263) = box11654_0_gram10_run0 :=
  box11654_0_gram10_run0_eq

private def box11654_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_0_gram10_run0 0 0 0 11 (132108195397690) false).map Grid.toRows)
private def box11654_0_gram10_left : Option (Grid 12) := box11654_0_gram10_leftRows.map Grid.ofRows
private theorem box11654_0_gram10_left_eq : splitChild? row11654Orientation.signs box11654_0_gram10_run0 0 0 0 11 (132108195397690) false = box11654_0_gram10_left := by decide +kernel

private def box11654_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_0_gram10_run0 0 0 0 11 (132108195397690) true).map Grid.toRows)
private def box11654_0_gram10_right : Option (Grid 12) := box11654_0_gram10_rightRows.map Grid.ofRows
private theorem box11654_0_gram10_right_eq : splitChild? row11654Orientation.signs box11654_0_gram10_run0 0 0 0 11 (132108195397690) true = box11654_0_gram10_right := by decide +kernel

private def box11654_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_0_gram10_left.bind (run row11654Orientation.signs 32 0x84b990b692866384a293409360329041403182903290b480431084b9609890b69286409360329041403182b03290b4809380431084b96098b28640939041403182b0b480431084b940b8b28682b08490b48084b984b6b2869031403182b0b4809380913084b6b28643619031403182b0b4809380619884b6b2864361403182b0b46091306198b28660324361903140318290329093809130619843619031938091306130619890319380913082b681b3439190319380b260b130913090b860b890b6b380))).map Grid.toRows)
private def box11654_0_gram11_run0 : Option (Grid 12) := box11654_0_gram11_run0Rows.map Grid.ofRows
private theorem box11654_0_gram11_run0_eq : (box11654_0_gram10_left.bind (run row11654Orientation.signs 32 0x84b990b692866384a293409360329041403182903290b480431084b9609890b69286409360329041403182b03290b4809380431084b96098b28640939041403182b0b480431084b940b8b28682b08490b48084b984b6b2869031403182b0b4809380913084b6b28643619031403182b0b4809380619884b6b2864361403182b0b46091306198b28660324361903140318290329093809130619843619031938091306130619890319380913082b681b3439190319380b260b130913090b860b890b6b380)) = box11654_0_gram11_run0 := by decide +kernel

private def box11654_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_0_gram11_run0.bind (run row11654Orientation.signs 32 0x84b990b692866384a293409360329041403182903290b480431084b9609890b69286409360329041403182b03290b4809380431084b96098b28640939041403182b0b480431084b940b8b28682b08490b48084b984b6b2869031403182b0b4809380913084b6b28643619031403182b0b4809380619884b6b2864361403182b0b4609130))).map Grid.toRows)
private def box11654_0_gram11_run32 : Option (Grid 12) := box11654_0_gram11_run32Rows.map Grid.ofRows
private theorem box11654_0_gram11_run32_eq : (box11654_0_gram11_run0.bind (run row11654Orientation.signs 32 0x84b990b692866384a293409360329041403182903290b480431084b9609890b69286409360329041403182b03290b4809380431084b96098b28640939041403182b0b480431084b940b8b28682b08490b48084b984b6b2869031403182b0b4809380913084b6b28643619031403182b0b4809380619884b6b2864361403182b0b4609130)) = box11654_0_gram11_run32 := by decide +kernel

private def box11654_0_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_0_gram11_run32.bind (run row11654Orientation.signs 32 0x84b990b692866384a293409360329041403182903290b480431084b9609890b69286409360329041403182b03290b4809380431084b96098b28640939041403182b0b480))).map Grid.toRows)
private def box11654_0_gram11_run64 : Option (Grid 12) := box11654_0_gram11_run64Rows.map Grid.ofRows
private theorem box11654_0_gram11_run64_eq : (box11654_0_gram11_run32.bind (run row11654Orientation.signs 32 0x84b990b692866384a293409360329041403182903290b480431084b9609890b69286409360329041403182b03290b4809380431084b96098b28640939041403182b0b480)) = box11654_0_gram11_run64 := by decide +kernel

private def box11654_0_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_0_gram11_run64.bind (run row11654Orientation.signs 2 0x84b990b6))).map Grid.toRows)
private def box11654_0_gram11_run96 : Option (Grid 12) := box11654_0_gram11_run96Rows.map Grid.ofRows
private theorem box11654_0_gram11_run96_eq : (box11654_0_gram11_run64.bind (run row11654Orientation.signs 2 0x84b990b6)) = box11654_0_gram11_run96 := by decide +kernel

private theorem box11654_0_gram11_run : box11654_0_gram10_left.bind (run row11654Orientation.signs 98 0x84b990b692866384a293409360329041403182903290b480431084b9609890b69286409360329041403182b03290b4809380431084b96098b28640939041403182b0b480431084b940b8b28682b08490b48084b984b6b2869031403182b0b4809380913084b6b28643619031403182b0b4809380619884b6b2864361403182b0b46091306198b28660324361903140318290329093809130619843619031938091306130619890319380913082b681b3439190319380b260b130913090b860b890b6b380) = box11654_0_gram11_run96 :=
  run_from_eq row11654Orientation.signs 32 66 0x84b990b692866384a293409360329041403182903290b480431084b9609890b69286409360329041403182b03290b4809380431084b96098b28640939041403182b0b480431084b940b8b28682b08490b48084b984b6b2869031403182b0b4809380913084b6b28643619031403182b0b4809380619884b6b2864361403182b0b46091306198b28660324361903140318290329093809130619843619031938091306130619890319380913082b681b3439190319380b260b130913090b860b890b6b380 box11654_0_gram11_run0_eq (run_from_eq row11654Orientation.signs 32 34 0x84b990b692866384a293409360329041403182903290b480431084b9609890b69286409360329041403182b03290b4809380431084b96098b28640939041403182b0b480431084b940b8b28682b08490b48084b984b6b2869031403182b0b4809380913084b6b28643619031403182b0b4809380619884b6b2864361403182b0b4609130 box11654_0_gram11_run32_eq (run_from_eq row11654Orientation.signs 32 2 0x84b990b692866384a293409360329041403182903290b480431084b9609890b69286409360329041403182b03290b4809380431084b96098b28640939041403182b0b480 box11654_0_gram11_run64_eq (box11654_0_gram11_run96_eq)))

private def box11654_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_0_gram11_run96 0 0 3 11 (131546924310851) false).map Grid.toRows)
private def box11654_0_gram11_left : Option (Grid 12) := box11654_0_gram11_leftRows.map Grid.ofRows
private theorem box11654_0_gram11_left_eq : splitChild? row11654Orientation.signs box11654_0_gram11_run96 0 0 3 11 (131546924310851) false = box11654_0_gram11_left := by decide +kernel

private def box11654_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_0_gram11_run96 0 0 3 11 (131546924310851) true).map Grid.toRows)
private def box11654_0_gram11_right : Option (Grid 12) := box11654_0_gram11_rightRows.map Grid.ofRows
private theorem box11654_0_gram11_right_eq : splitChild? row11654Orientation.signs box11654_0_gram11_run96 0 0 3 11 (131546924310851) true = box11654_0_gram11_right := by decide +kernel

private def box11654_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_0_gram11_left.bind (run row11654Orientation.signs 8 0x42a5a293a4834263a392439032909340))).map Grid.toRows)
private def box11654_0_gram12_run0 : Option (Grid 12) := box11654_0_gram12_run0Rows.map Grid.ofRows
private theorem box11654_0_gram12_run0_eq : (box11654_0_gram11_left.bind (run row11654Orientation.signs 8 0x42a5a293a4834263a392439032909340)) = box11654_0_gram12_run0 := by decide +kernel

private theorem box11654_0_gram12_run : box11654_0_gram11_left.bind (run row11654Orientation.signs 8 0x42a5a293a4834263a392439032909340) = box11654_0_gram12_run0 :=
  box11654_0_gram12_run0_eq

def box11654_0_gram12 : Tree 12 := .close 8 0x42a5a293a4834263a392439032909340
private theorem box11654_0_gram12_checked : box11654_0_gram12.checkToFrom row11654Orientation.signs (fun _ => false) box11654_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box11654_0_gram12_run (by decide +kernel)

private def box11654_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_0_gram11_right.bind (run row11654Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11654_0_gram13_run0 : Option (Grid 12) := box11654_0_gram13_run0Rows.map Grid.ofRows
private theorem box11654_0_gram13_run0_eq : (box11654_0_gram11_right.bind (run row11654Orientation.signs 1 0xb083)) = box11654_0_gram13_run0 := by decide +kernel

private theorem box11654_0_gram13_run : box11654_0_gram11_right.bind (run row11654Orientation.signs 1 0xb083) = box11654_0_gram13_run0 :=
  box11654_0_gram13_run0_eq

def box11654_0_gram13 : Tree 12 := .close 1 0xb083
private theorem box11654_0_gram13_checked : box11654_0_gram13.checkToFrom row11654Orientation.signs (fun _ => false) box11654_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box11654_0_gram13_run (by decide +kernel)

def box11654_0_gram11 : Tree 12 := .split 98 0x84b990b692866384a293409360329041403182903290b480431084b9609890b69286409360329041403182b03290b4809380431084b96098b28640939041403182b0b480431084b940b8b28682b08490b48084b984b6b2869031403182b0b4809380913084b6b28643619031403182b0b4809380619884b6b2864361403182b0b46091306198b28660324361903140318290329093809130619843619031938091306130619890319380913082b681b3439190319380b260b130913090b860b890b6b380 3 11 (131546924310851) box11654_0_gram12 box11654_0_gram13
private theorem box11654_0_gram11_checked : box11654_0_gram11.checkToFrom row11654Orientation.signs (fun _ => false) box11654_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box11654_0_gram11_run box11654_0_gram11_left_eq box11654_0_gram11_right_eq box11654_0_gram12_checked box11654_0_gram13_checked

private theorem box11654_0_gram14_run : box11654_0_gram10_right.bind (run row11654Orientation.signs 0 0x0) = box11654_0_gram10_right :=
  run_from_zero row11654Orientation.signs 0 box11654_0_gram10_right

private def box11654_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_0_gram10_right 0 0 3 11 (137074035997472) false).map Grid.toRows)
private def box11654_0_gram14_left : Option (Grid 12) := box11654_0_gram14_leftRows.map Grid.ofRows
private theorem box11654_0_gram14_left_eq : splitChild? row11654Orientation.signs box11654_0_gram10_right 0 0 3 11 (137074035997472) false = box11654_0_gram14_left := by decide +kernel

private def box11654_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_0_gram10_right 0 0 3 11 (137074035997472) true).map Grid.toRows)
private def box11654_0_gram14_right : Option (Grid 12) := box11654_0_gram14_rightRows.map Grid.ofRows
private theorem box11654_0_gram14_right_eq : splitChild? row11654Orientation.signs box11654_0_gram10_right 0 0 3 11 (137074035997472) true = box11654_0_gram14_right := by decide +kernel

private theorem box11654_0_gram15_run : box11654_0_gram14_left.bind (run row11654Orientation.signs 0 0x0) = box11654_0_gram14_left :=
  run_from_zero row11654Orientation.signs 0 box11654_0_gram14_left

private def box11654_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_0_gram14_left 0 0 0 11 (168132757221568) false).map Grid.toRows)
private def box11654_0_gram15_left : Option (Grid 12) := box11654_0_gram15_leftRows.map Grid.ofRows
private theorem box11654_0_gram15_left_eq : splitChild? row11654Orientation.signs box11654_0_gram14_left 0 0 0 11 (168132757221568) false = box11654_0_gram15_left := by decide +kernel

private def box11654_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_0_gram14_left 0 0 0 11 (168132757221568) true).map Grid.toRows)
private def box11654_0_gram15_right : Option (Grid 12) := box11654_0_gram15_rightRows.map Grid.ofRows
private theorem box11654_0_gram15_right_eq : splitChild? row11654Orientation.signs box11654_0_gram14_left 0 0 0 11 (168132757221568) true = box11654_0_gram15_right := by decide +kernel

private def box11654_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_0_gram15_left.bind (run row11654Orientation.signs 32 0xa054a083a392a4525042403132b0a49090b680b69286b08642a5a493a073426370634063a392a09260324361403132b0a29082909380b26061306320a0b890b860b882b690b680b6b086a0737063a3926032436132b0b2606130632060b8609890b670b3))).map Grid.toRows)
private def box11654_0_gram16_run0 : Option (Grid 12) := box11654_0_gram16_run0Rows.map Grid.ofRows
private theorem box11654_0_gram16_run0_eq : (box11654_0_gram15_left.bind (run row11654Orientation.signs 32 0xa054a083a392a4525042403132b0a49090b680b69286b08642a5a493a073426370634063a392a09260324361403132b0a29082909380b26061306320a0b890b860b882b690b680b6b086a0737063a3926032436132b0b2606130632060b8609890b670b3)) = box11654_0_gram16_run0 := by decide +kernel

private def box11654_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_0_gram16_run0.bind (run row11654Orientation.signs 18 0xa054a083a392a4525042403132b0a49090b680b69286b08642a5a493a073426370634063))).map Grid.toRows)
private def box11654_0_gram16_run32 : Option (Grid 12) := box11654_0_gram16_run32Rows.map Grid.ofRows
private theorem box11654_0_gram16_run32_eq : (box11654_0_gram16_run0.bind (run row11654Orientation.signs 18 0xa054a083a392a4525042403132b0a49090b680b69286b08642a5a493a073426370634063)) = box11654_0_gram16_run32 := by decide +kernel

private theorem box11654_0_gram16_run : box11654_0_gram15_left.bind (run row11654Orientation.signs 50 0xa054a083a392a4525042403132b0a49090b680b69286b08642a5a493a073426370634063a392a09260324361403132b0a29082909380b26061306320a0b890b860b882b690b680b6b086a0737063a3926032436132b0b2606130632060b8609890b670b3) = box11654_0_gram16_run32 :=
  run_from_eq row11654Orientation.signs 32 18 0xa054a083a392a4525042403132b0a49090b680b69286b08642a5a493a073426370634063a392a09260324361403132b0a29082909380b26061306320a0b890b860b882b690b680b6b086a0737063a3926032436132b0b2606130632060b8609890b670b3 box11654_0_gram16_run0_eq (box11654_0_gram16_run32_eq)

def box11654_0_gram16 : Tree 12 := .close 50 0xa054a083a392a4525042403132b0a49090b680b69286b08642a5a493a073426370634063a392a09260324361403132b0a29082909380b26061306320a0b890b860b882b690b680b6b086a0737063a3926032436132b0b2606130632060b8609890b670b3
private theorem box11654_0_gram16_checked : box11654_0_gram16.checkToFrom row11654Orientation.signs (fun _ => false) box11654_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box11654_0_gram16_run (by decide +kernel)

private def box11654_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_0_gram15_right.bind (run row11654Orientation.signs 11 0x90b6908680b260b29082603232b0b28090b882b6b230))).map Grid.toRows)
private def box11654_0_gram17_run0 : Option (Grid 12) := box11654_0_gram17_run0Rows.map Grid.ofRows
private theorem box11654_0_gram17_run0_eq : (box11654_0_gram15_right.bind (run row11654Orientation.signs 11 0x90b6908680b260b29082603232b0b28090b882b6b230)) = box11654_0_gram17_run0 := by decide +kernel

private theorem box11654_0_gram17_run : box11654_0_gram15_right.bind (run row11654Orientation.signs 11 0x90b6908680b260b29082603232b0b28090b882b6b230) = box11654_0_gram17_run0 :=
  box11654_0_gram17_run0_eq

def box11654_0_gram17 : Tree 12 := .close 11 0x90b6908680b260b29082603232b0b28090b882b6b230
private theorem box11654_0_gram17_checked : box11654_0_gram17.checkToFrom row11654Orientation.signs (fun _ => false) box11654_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box11654_0_gram17_run (by decide +kernel)

def box11654_0_gram15 : Tree 12 := .split 0 0x0 0 11 (168132757221568) box11654_0_gram16 box11654_0_gram17
private theorem box11654_0_gram15_checked : box11654_0_gram15.checkToFrom row11654Orientation.signs (fun _ => false) box11654_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box11654_0_gram15_run box11654_0_gram15_left_eq box11654_0_gram15_right_eq box11654_0_gram16_checked box11654_0_gram17_checked

private def box11654_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_0_gram14_right.bind (run row11654Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11654_0_gram18_run0 : Option (Grid 12) := box11654_0_gram18_run0Rows.map Grid.ofRows
private theorem box11654_0_gram18_run0_eq : (box11654_0_gram14_right.bind (run row11654Orientation.signs 1 0x63b7)) = box11654_0_gram18_run0 := by decide +kernel

private theorem box11654_0_gram18_run : box11654_0_gram14_right.bind (run row11654Orientation.signs 1 0x63b7) = box11654_0_gram18_run0 :=
  box11654_0_gram18_run0_eq

def box11654_0_gram18 : Tree 12 := .close 1 0x63b7
private theorem box11654_0_gram18_checked : box11654_0_gram18.checkToFrom row11654Orientation.signs (fun _ => false) box11654_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box11654_0_gram18_run (by decide +kernel)

def box11654_0_gram14 : Tree 12 := .split 0 0x0 3 11 (137074035997472) box11654_0_gram15 box11654_0_gram18
private theorem box11654_0_gram14_checked : box11654_0_gram14.checkToFrom row11654Orientation.signs (fun _ => false) box11654_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box11654_0_gram14_run box11654_0_gram14_left_eq box11654_0_gram14_right_eq box11654_0_gram15_checked box11654_0_gram18_checked

def box11654_0_gram10 : Tree 12 := .split 4 0x82b993b8a3b7b263 0 11 (132108195397690) box11654_0_gram11 box11654_0_gram14
private theorem box11654_0_gram10_checked : box11654_0_gram10.checkToFrom row11654Orientation.signs (fun _ => false) box11654_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box11654_0_gram10_run box11654_0_gram10_left_eq box11654_0_gram10_right_eq box11654_0_gram11_checked box11654_0_gram14_checked

def box11654_0_gram4 : Tree 12 := .split 0 0x0 3 11 (95919316689618) box11654_0_gram5 box11654_0_gram10
private theorem box11654_0_gram4_checked : box11654_0_gram4.checkToFrom row11654Orientation.signs (fun _ => false) box11654_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box11654_0_gram4_run box11654_0_gram4_left_eq box11654_0_gram4_right_eq box11654_0_gram5_checked box11654_0_gram10_checked

def box11654_0_gram0 : Tree 12 := .split 4 0xb083603240313260 0 11 (60059071749934) box11654_0_gram1 box11654_0_gram4
private theorem box11654_0_gram0_checked : box11654_0_gram0.checkToFrom row11654Orientation.signs (fun _ => false) box11654_0_start = true :=
  Tree.checkToFrom_split_eq box11654_0_gram0_run box11654_0_gram0_left_eq box11654_0_gram0_right_eq box11654_0_gram1_checked box11654_0_gram4_checked

def box11654_0 : CoherenceTree 12 := .box box11654_0_gram0

theorem box11654_0_checked : box11654_0.withAngles row11654Pattern row11654Orientation.signs row11654Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11654Pattern) (s := row11654Orientation.signs) (cuts := row11654Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11654_0_gram0)
    box11654_0_start_eq box11654_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

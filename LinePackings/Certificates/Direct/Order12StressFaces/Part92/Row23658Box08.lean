module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23658 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23658_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23658Pattern row23658Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box23658_8_start : Option (Grid 12) := box23658_8_startRows.map Grid.ofRows
private theorem box23658_8_start_eq : (some (angleStart row23658Pattern row23658Cuts (208221114021707, 208590549928640))) = box23658_8_start := by decide +kernel

private def box23658_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_8_start.bind (run row23658Orientation.signs 12 0x213032105021213032107385718585715371735121602130))).map Grid.toRows)
private def box23658_8_gram0_run0 : Option (Grid 12) := box23658_8_gram0_run0Rows.map Grid.ofRows
private theorem box23658_8_gram0_run0_eq : (box23658_8_start.bind (run row23658Orientation.signs 12 0x213032105021213032107385718585715371735121602130)) = box23658_8_gram0_run0 := by decide +kernel

private theorem box23658_8_gram0_run : box23658_8_start.bind (run row23658Orientation.signs 12 0x213032105021213032107385718585715371735121602130) = box23658_8_gram0_run0 :=
  box23658_8_gram0_run0_eq

private def box23658_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_8_gram0_run0 0 0 1 11 (130559381085947) false).map Grid.toRows)
private def box23658_8_gram0_left : Option (Grid 12) := box23658_8_gram0_leftRows.map Grid.ofRows
private theorem box23658_8_gram0_left_eq : splitChild? row23658Orientation.signs box23658_8_gram0_run0 0 0 1 11 (130559381085947) false = box23658_8_gram0_left := by decide +kernel

private def box23658_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_8_gram0_run0 0 0 1 11 (130559381085947) true).map Grid.toRows)
private def box23658_8_gram0_right : Option (Grid 12) := box23658_8_gram0_rightRows.map Grid.ofRows
private theorem box23658_8_gram0_right_eq : splitChild? row23658Orientation.signs box23658_8_gram0_run0 0 0 1 11 (130559381085947) true = box23658_8_gram0_right := by decide +kernel

private def box23658_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_8_gram0_left.bind (run row23658Orientation.signs 13 0x753153967385635253713210539663522130321021b521303210))).map Grid.toRows)
private def box23658_8_gram1_run0 : Option (Grid 12) := box23658_8_gram1_run0Rows.map Grid.ofRows
private theorem box23658_8_gram1_run0_eq : (box23658_8_gram0_left.bind (run row23658Orientation.signs 13 0x753153967385635253713210539663522130321021b521303210)) = box23658_8_gram1_run0 := by decide +kernel

private theorem box23658_8_gram1_run : box23658_8_gram0_left.bind (run row23658Orientation.signs 13 0x753153967385635253713210539663522130321021b521303210) = box23658_8_gram1_run0 :=
  box23658_8_gram1_run0_eq

def box23658_8_gram1 : Tree 12 := .close 13 0x753153967385635253713210539663522130321021b521303210
private theorem box23658_8_gram1_checked : box23658_8_gram1.checkToFrom row23658Orientation.signs (fun _ => false) box23658_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box23658_8_gram1_run (by decide +kernel)

private def box23658_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_8_gram0_right.bind (run row23658Orientation.signs 4 0x537173855371b781))).map Grid.toRows)
private def box23658_8_gram2_run0 : Option (Grid 12) := box23658_8_gram2_run0Rows.map Grid.ofRows
private theorem box23658_8_gram2_run0_eq : (box23658_8_gram0_right.bind (run row23658Orientation.signs 4 0x537173855371b781)) = box23658_8_gram2_run0 := by decide +kernel

private theorem box23658_8_gram2_run : box23658_8_gram0_right.bind (run row23658Orientation.signs 4 0x537173855371b781) = box23658_8_gram2_run0 :=
  box23658_8_gram2_run0_eq

private def box23658_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_8_gram2_run0 0 0 3 11 (-63120844196582) false).map Grid.toRows)
private def box23658_8_gram2_left : Option (Grid 12) := box23658_8_gram2_leftRows.map Grid.ofRows
private theorem box23658_8_gram2_left_eq : splitChild? row23658Orientation.signs box23658_8_gram2_run0 0 0 3 11 (-63120844196582) false = box23658_8_gram2_left := by decide +kernel

private def box23658_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_8_gram2_run0 0 0 3 11 (-63120844196582) true).map Grid.toRows)
private def box23658_8_gram2_right : Option (Grid 12) := box23658_8_gram2_rightRows.map Grid.ofRows
private theorem box23658_8_gram2_right_eq : splitChild? row23658Orientation.signs box23658_8_gram2_run0 0 0 3 11 (-63120844196582) true = box23658_8_gram2_right := by decide +kernel

private def box23658_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_8_gram2_left.bind (run row23658Orientation.signs 23 0x753153967385631061b5b653b153605253715031539673855371631061b571b4b753b653b15363526052b3515031))).map Grid.toRows)
private def box23658_8_gram3_run0 : Option (Grid 12) := box23658_8_gram3_run0Rows.map Grid.ofRows
private theorem box23658_8_gram3_run0_eq : (box23658_8_gram2_left.bind (run row23658Orientation.signs 23 0x753153967385631061b5b653b153605253715031539673855371631061b571b4b753b653b15363526052b3515031)) = box23658_8_gram3_run0 := by decide +kernel

private theorem box23658_8_gram3_run : box23658_8_gram2_left.bind (run row23658Orientation.signs 23 0x753153967385631061b5b653b153605253715031539673855371631061b571b4b753b653b15363526052b3515031) = box23658_8_gram3_run0 :=
  box23658_8_gram3_run0_eq

def box23658_8_gram3 : Tree 12 := .close 23 0x753153967385631061b5b653b153605253715031539673855371631061b571b4b753b653b15363526052b3515031
private theorem box23658_8_gram3_checked : box23658_8_gram3.checkToFrom row23658Orientation.signs (fun _ => false) box23658_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box23658_8_gram3_run (by decide +kernel)

private def box23658_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_8_gram2_right.bind (run row23658Orientation.signs 32 0x2160213032107385b18571b4ba74a0b3a3b2a0726052b7328571537170515031216021303210738571b470b4a2b35371b051503121303210a3b87385b1856052857153715031738571b4ba74b7325371213032107385b185b95321602130321060527532503121303210))).map Grid.toRows)
private def box23658_8_gram4_run0 : Option (Grid 12) := box23658_8_gram4_run0Rows.map Grid.ofRows
private theorem box23658_8_gram4_run0_eq : (box23658_8_gram2_right.bind (run row23658Orientation.signs 32 0x2160213032107385b18571b4ba74a0b3a3b2a0726052b7328571537170515031216021303210738571b470b4a2b35371b051503121303210a3b87385b1856052857153715031738571b4ba74b7325371213032107385b185b95321602130321060527532503121303210)) = box23658_8_gram4_run0 := by decide +kernel

private def box23658_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_8_gram4_run0.bind (run row23658Orientation.signs 21 0x2160213032107385b18571b4ba74a0b3a3b2a0726052b7328571537170515031216021303210738571b4))).map Grid.toRows)
private def box23658_8_gram4_run32 : Option (Grid 12) := box23658_8_gram4_run32Rows.map Grid.ofRows
private theorem box23658_8_gram4_run32_eq : (box23658_8_gram4_run0.bind (run row23658Orientation.signs 21 0x2160213032107385b18571b4ba74a0b3a3b2a0726052b7328571537170515031216021303210738571b4)) = box23658_8_gram4_run32 := by decide +kernel

private theorem box23658_8_gram4_run : box23658_8_gram2_right.bind (run row23658Orientation.signs 53 0x2160213032107385b18571b4ba74a0b3a3b2a0726052b7328571537170515031216021303210738571b470b4a2b35371b051503121303210a3b87385b1856052857153715031738571b4ba74b7325371213032107385b185b95321602130321060527532503121303210) = box23658_8_gram4_run32 :=
  run_from_eq row23658Orientation.signs 32 21 0x2160213032107385b18571b4ba74a0b3a3b2a0726052b7328571537170515031216021303210738571b470b4a2b35371b051503121303210a3b87385b1856052857153715031738571b4ba74b7325371213032107385b185b95321602130321060527532503121303210 box23658_8_gram4_run0_eq (box23658_8_gram4_run32_eq)

private def box23658_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_8_gram4_run32 0 0 1 11 (164681610265554) false).map Grid.toRows)
private def box23658_8_gram4_left : Option (Grid 12) := box23658_8_gram4_leftRows.map Grid.ofRows
private theorem box23658_8_gram4_left_eq : splitChild? row23658Orientation.signs box23658_8_gram4_run32 0 0 1 11 (164681610265554) false = box23658_8_gram4_left := by decide +kernel

private def box23658_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_8_gram4_run32 0 0 1 11 (164681610265554) true).map Grid.toRows)
private def box23658_8_gram4_right : Option (Grid 12) := box23658_8_gram4_rightRows.map Grid.ofRows
private theorem box23658_8_gram4_right_eq : splitChild? row23658Orientation.signs box23658_8_gram4_run32 0 0 1 11 (164681610265554) true = box23658_8_gram4_right := by decide +kernel

private def box23658_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_8_gram4_left.bind (run row23658Orientation.signs 31 0x926595b392b3956292b0b9a0b960ba74a0b3b983b783a07260527351b0517051753150315396926570b4986395638653b751b051631061b571b48671b621))).map Grid.toRows)
private def box23658_8_gram5_run0 : Option (Grid 12) := box23658_8_gram5_run0Rows.map Grid.ofRows
private theorem box23658_8_gram5_run0_eq : (box23658_8_gram4_left.bind (run row23658Orientation.signs 31 0x926595b392b3956292b0b9a0b960ba74a0b3b983b783a07260527351b0517051753150315396926570b4986395638653b751b051631061b571b48671b621)) = box23658_8_gram5_run0 := by decide +kernel

private theorem box23658_8_gram5_run : box23658_8_gram4_left.bind (run row23658Orientation.signs 31 0x926595b392b3956292b0b9a0b960ba74a0b3b983b783a07260527351b0517051753150315396926570b4986395638653b751b051631061b571b48671b621) = box23658_8_gram5_run0 :=
  box23658_8_gram5_run0_eq

def box23658_8_gram5 : Tree 12 := .close 31 0x926595b392b3956292b0b9a0b960ba74a0b3b983b783a07260527351b0517051753150315396926570b4986395638653b751b051631061b571b48671b621
private theorem box23658_8_gram5_checked : box23658_8_gram5.checkToFrom row23658Orientation.signs (fun _ => false) box23658_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box23658_8_gram5_run (by decide +kernel)

private def box23658_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_8_gram4_right.bind (run row23658Orientation.signs 32 0x926595b392b3b9a3b983b2739863a3b295626352b78186715371b321732121303210a3b87385926571b421b4ba7492b3b983b2739863956386536352b732b78186715371b351b9a0213063103210))).map Grid.toRows)
private def box23658_8_gram6_run0 : Option (Grid 12) := box23658_8_gram6_run0Rows.map Grid.ofRows
private theorem box23658_8_gram6_run0_eq : (box23658_8_gram4_right.bind (run row23658Orientation.signs 32 0x926595b392b3b9a3b983b2739863a3b295626352b78186715371b321732121303210a3b87385926571b421b4ba7492b3b983b2739863956386536352b732b78186715371b351b9a0213063103210)) = box23658_8_gram6_run0 := by decide +kernel

private def box23658_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_8_gram6_run0.bind (run row23658Orientation.signs 7 0x926595b392b3b9a3b983b2739863))).map Grid.toRows)
private def box23658_8_gram6_run32 : Option (Grid 12) := box23658_8_gram6_run32Rows.map Grid.ofRows
private theorem box23658_8_gram6_run32_eq : (box23658_8_gram6_run0.bind (run row23658Orientation.signs 7 0x926595b392b3b9a3b983b2739863)) = box23658_8_gram6_run32 := by decide +kernel

private theorem box23658_8_gram6_run : box23658_8_gram4_right.bind (run row23658Orientation.signs 39 0x926595b392b3b9a3b983b2739863a3b295626352b78186715371b321732121303210a3b87385926571b421b4ba7492b3b983b2739863956386536352b732b78186715371b351b9a0213063103210) = box23658_8_gram6_run32 :=
  run_from_eq row23658Orientation.signs 32 7 0x926595b392b3b9a3b983b2739863a3b295626352b78186715371b321732121303210a3b87385926571b421b4ba7492b3b983b2739863956386536352b732b78186715371b351b9a0213063103210 box23658_8_gram6_run0_eq (box23658_8_gram6_run32_eq)

def box23658_8_gram6 : Tree 12 := .close 39 0x926595b392b3b9a3b983b2739863a3b295626352b78186715371b321732121303210a3b87385926571b421b4ba7492b3b983b2739863956386536352b732b78186715371b351b9a0213063103210
private theorem box23658_8_gram6_checked : box23658_8_gram6.checkToFrom row23658Orientation.signs (fun _ => false) box23658_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box23658_8_gram6_run (by decide +kernel)

def box23658_8_gram4 : Tree 12 := .split 53 0x2160213032107385b18571b4ba74a0b3a3b2a0726052b7328571537170515031216021303210738571b470b4a2b35371b051503121303210a3b87385b1856052857153715031738571b4ba74b7325371213032107385b185b95321602130321060527532503121303210 1 11 (164681610265554) box23658_8_gram5 box23658_8_gram6
private theorem box23658_8_gram4_checked : box23658_8_gram4.checkToFrom row23658Orientation.signs (fun _ => false) box23658_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box23658_8_gram4_run box23658_8_gram4_left_eq box23658_8_gram4_right_eq box23658_8_gram5_checked box23658_8_gram6_checked

def box23658_8_gram2 : Tree 12 := .split 4 0x537173855371b781 3 11 (-63120844196582) box23658_8_gram3 box23658_8_gram4
private theorem box23658_8_gram2_checked : box23658_8_gram2.checkToFrom row23658Orientation.signs (fun _ => false) box23658_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box23658_8_gram2_run box23658_8_gram2_left_eq box23658_8_gram2_right_eq box23658_8_gram3_checked box23658_8_gram4_checked

def box23658_8_gram0 : Tree 12 := .split 12 0x213032105021213032107385718585715371735121602130 1 11 (130559381085947) box23658_8_gram1 box23658_8_gram2
private theorem box23658_8_gram0_checked : box23658_8_gram0.checkToFrom row23658Orientation.signs (fun _ => false) box23658_8_start = true :=
  Tree.checkToFrom_split_eq box23658_8_gram0_run box23658_8_gram0_left_eq box23658_8_gram0_right_eq box23658_8_gram1_checked box23658_8_gram2_checked

def box23658_8 : CoherenceTree 12 := .box box23658_8_gram0

theorem box23658_8_checked : box23658_8.withAngles row23658Pattern row23658Orientation.signs row23658Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23658Pattern) (s := row23658Orientation.signs) (cuts := row23658Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box23658_8_gram0)
    box23658_8_start_eq box23658_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

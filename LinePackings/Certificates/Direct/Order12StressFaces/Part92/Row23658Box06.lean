module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23658 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23658_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23658Pattern row23658Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box23658_6_start : Option (Grid 12) := box23658_6_startRows.map Grid.ofRows
private theorem box23658_6_start_eq : (some (angleStart row23658Pattern row23658Cuts (207482242207841, 207851678114774))) = box23658_6_start := by decide +kernel

private def box23658_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_6_start.bind (run row23658Orientation.signs 23 0x21602130321073856052503121602130321060525371503121303210738553715021213032107385537173512160))).map Grid.toRows)
private def box23658_6_gram0_run0 : Option (Grid 12) := box23658_6_gram0_run0Rows.map Grid.ofRows
private theorem box23658_6_gram0_run0_eq : (box23658_6_start.bind (run row23658Orientation.signs 23 0x21602130321073856052503121602130321060525371503121303210738553715021213032107385537173512160)) = box23658_6_gram0_run0 := by decide +kernel

private theorem box23658_6_gram0_run : box23658_6_start.bind (run row23658Orientation.signs 23 0x21602130321073856052503121602130321060525371503121303210738553715021213032107385537173512160) = box23658_6_gram0_run0 :=
  box23658_6_gram0_run0_eq

private def box23658_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_6_gram0_run0 0 0 1 11 (131740790115666) false).map Grid.toRows)
private def box23658_6_gram0_left : Option (Grid 12) := box23658_6_gram0_leftRows.map Grid.ofRows
private theorem box23658_6_gram0_left_eq : splitChild? row23658Orientation.signs box23658_6_gram0_run0 0 0 1 11 (131740790115666) false = box23658_6_gram0_left := by decide +kernel

private def box23658_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_6_gram0_run0 0 0 1 11 (131740790115666) true).map Grid.toRows)
private def box23658_6_gram0_right : Option (Grid 12) := box23658_6_gram0_rightRows.map Grid.ofRows
private theorem box23658_6_gram0_right_eq : splitChild? row23658Orientation.signs box23658_6_gram0_run0 0 0 1 11 (131740790115666) true = box23658_6_gram0_right := by decide +kernel

private def box23658_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_6_gram0_left.bind (run row23658Orientation.signs 10 0x53966352539663523210539663522130321021b5))).map Grid.toRows)
private def box23658_6_gram1_run0 : Option (Grid 12) := box23658_6_gram1_run0Rows.map Grid.ofRows
private theorem box23658_6_gram1_run0_eq : (box23658_6_gram0_left.bind (run row23658Orientation.signs 10 0x53966352539663523210539663522130321021b5)) = box23658_6_gram1_run0 := by decide +kernel

private theorem box23658_6_gram1_run : box23658_6_gram0_left.bind (run row23658Orientation.signs 10 0x53966352539663523210539663522130321021b5) = box23658_6_gram1_run0 :=
  box23658_6_gram1_run0_eq

def box23658_6_gram1 : Tree 12 := .close 10 0x53966352539663523210539663522130321021b5
private theorem box23658_6_gram1_checked : box23658_6_gram1.checkToFrom row23658Orientation.signs (fun _ => false) box23658_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box23658_6_gram1_run (by decide +kernel)

private def box23658_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_6_gram0_right.bind (run row23658Orientation.signs 4 0x6352b78121303210))).map Grid.toRows)
private def box23658_6_gram2_run0 : Option (Grid 12) := box23658_6_gram2_run0Rows.map Grid.ofRows
private theorem box23658_6_gram2_run0_eq : (box23658_6_gram0_right.bind (run row23658Orientation.signs 4 0x6352b78121303210)) = box23658_6_gram2_run0 := by decide +kernel

private theorem box23658_6_gram2_run : box23658_6_gram0_right.bind (run row23658Orientation.signs 4 0x6352b78121303210) = box23658_6_gram2_run0 :=
  box23658_6_gram2_run0_eq

private def box23658_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_6_gram2_run0 0 0 3 11 (-64427022360139) false).map Grid.toRows)
private def box23658_6_gram2_left : Option (Grid 12) := box23658_6_gram2_leftRows.map Grid.ofRows
private theorem box23658_6_gram2_left_eq : splitChild? row23658Orientation.signs box23658_6_gram2_run0 0 0 3 11 (-64427022360139) false = box23658_6_gram2_left := by decide +kernel

private def box23658_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_6_gram2_run0 0 0 3 11 (-64427022360139) true).map Grid.toRows)
private def box23658_6_gram2_right : Option (Grid 12) := box23658_6_gram2_rightRows.map Grid.ofRows
private theorem box23658_6_gram2_right_eq : splitChild? row23658Orientation.signs box23658_6_gram2_run0 0 0 3 11 (-64427022360139) true = box23658_6_gram2_right := by decide +kernel

private def box23658_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_6_gram2_left.bind (run row23658Orientation.signs 32 0xa395a375a5b3a5937532b3517351a5413210a3b8a3965396957697a4ba74a6932153a37295626352b7327532a6715371b751b3517351762194609240213063103210a3b894a7a287539664b561b5738571b497a4ba74a174b6538253b153215363526052543254b143b15371b751b3514051503194603210539664b5738571b421b4b6535432b13254b143b15371b75121306310321061b571b421b4b653b132))).map Grid.toRows)
private def box23658_6_gram3_run0 : Option (Grid 12) := box23658_6_gram3_run0Rows.map Grid.ofRows
private theorem box23658_6_gram3_run0_eq : (box23658_6_gram2_left.bind (run row23658Orientation.signs 32 0xa395a375a5b3a5937532b3517351a5413210a3b8a3965396957697a4ba74a6932153a37295626352b7327532a6715371b751b3517351762194609240213063103210a3b894a7a287539664b561b5738571b497a4ba74a174b6538253b153215363526052543254b143b15371b751b3514051503194603210539664b5738571b421b4b6535432b13254b143b15371b75121306310321061b571b421b4b653b132)) = box23658_6_gram3_run0 := by decide +kernel

private def box23658_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_6_gram3_run0.bind (run row23658Orientation.signs 32 0xa395a375a5b3a5937532b3517351a5413210a3b8a3965396957697a4ba74a6932153a37295626352b7327532a6715371b751b3517351762194609240213063103210a3b894a7a287539664b561b5738571b497a4ba74a174b6538253b1532153))).map Grid.toRows)
private def box23658_6_gram3_run32 : Option (Grid 12) := box23658_6_gram3_run32Rows.map Grid.ofRows
private theorem box23658_6_gram3_run32_eq : (box23658_6_gram3_run0.bind (run row23658Orientation.signs 32 0xa395a375a5b3a5937532b3517351a5413210a3b8a3965396957697a4ba74a6932153a37295626352b7327532a6715371b751b3517351762194609240213063103210a3b894a7a287539664b561b5738571b497a4ba74a174b6538253b1532153)) = box23658_6_gram3_run32 := by decide +kernel

private def box23658_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_6_gram3_run32.bind (run row23658Orientation.signs 16 0xa395a375a5b3a5937532b3517351a5413210a3b8a3965396957697a4ba74a693))).map Grid.toRows)
private def box23658_6_gram3_run64 : Option (Grid 12) := box23658_6_gram3_run64Rows.map Grid.ofRows
private theorem box23658_6_gram3_run64_eq : (box23658_6_gram3_run32.bind (run row23658Orientation.signs 16 0xa395a375a5b3a5937532b3517351a5413210a3b8a3965396957697a4ba74a693)) = box23658_6_gram3_run64 := by decide +kernel

private theorem box23658_6_gram3_run : box23658_6_gram2_left.bind (run row23658Orientation.signs 80 0xa395a375a5b3a5937532b3517351a5413210a3b8a3965396957697a4ba74a6932153a37295626352b7327532a6715371b751b3517351762194609240213063103210a3b894a7a287539664b561b5738571b497a4ba74a174b6538253b153215363526052543254b143b15371b751b3514051503194603210539664b5738571b421b4b6535432b13254b143b15371b75121306310321061b571b421b4b653b132) = box23658_6_gram3_run64 :=
  run_from_eq row23658Orientation.signs 32 48 0xa395a375a5b3a5937532b3517351a5413210a3b8a3965396957697a4ba74a6932153a37295626352b7327532a6715371b751b3517351762194609240213063103210a3b894a7a287539664b561b5738571b497a4ba74a174b6538253b153215363526052543254b143b15371b751b3514051503194603210539664b5738571b421b4b6535432b13254b143b15371b75121306310321061b571b421b4b653b132 box23658_6_gram3_run0_eq (run_from_eq row23658Orientation.signs 32 16 0xa395a375a5b3a5937532b3517351a5413210a3b8a3965396957697a4ba74a6932153a37295626352b7327532a6715371b751b3517351762194609240213063103210a3b894a7a287539664b561b5738571b497a4ba74a174b6538253b1532153 box23658_6_gram3_run32_eq (box23658_6_gram3_run64_eq))

def box23658_6_gram3 : Tree 12 := .close 80 0xa395a375a5b3a5937532b3517351a5413210a3b8a3965396957697a4ba74a6932153a37295626352b7327532a6715371b751b3517351762194609240213063103210a3b894a7a287539664b561b5738571b497a4ba74a174b6538253b153215363526052543254b143b15371b751b3514051503194603210539664b5738571b421b4b6535432b13254b143b15371b75121306310321061b571b421b4b653b132
private theorem box23658_6_gram3_checked : box23658_6_gram3.checkToFrom row23658Orientation.signs (fun _ => false) box23658_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box23658_6_gram3_run (by decide +kernel)

private theorem box23658_6_gram4_run : box23658_6_gram2_right.bind (run row23658Orientation.signs 0 0x0) = box23658_6_gram2_right :=
  run_from_zero row23658Orientation.signs 0 box23658_6_gram2_right

private def box23658_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_6_gram2_right 0 0 1 11 (169796234115220) false).map Grid.toRows)
private def box23658_6_gram4_left : Option (Grid 12) := box23658_6_gram4_leftRows.map Grid.ofRows
private theorem box23658_6_gram4_left_eq : splitChild? row23658Orientation.signs box23658_6_gram2_right 0 0 1 11 (169796234115220) false = box23658_6_gram4_left := by decide +kernel

private def box23658_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_6_gram2_right 0 0 1 11 (169796234115220) true).map Grid.toRows)
private def box23658_6_gram4_right : Option (Grid 12) := box23658_6_gram4_rightRows.map Grid.ofRows
private theorem box23658_6_gram4_right_eq : splitChild? row23658Orientation.signs box23658_6_gram2_right 0 0 1 11 (169796234115220) true = box23658_6_gram4_right := by decide +kernel

private def box23658_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_6_gram4_left.bind (run row23658Orientation.signs 32 0xb963b953b6536352b9a0b6a0a690321063a95396a096ba74b9532153a3b2a072b732b7517351b0515031a6b02130631032105396a09671b470b4ba74a2b3a0b3b7839563b2532153a07263526052a671537170617351b0515031762121303210a3b8539661b5738570b4ba74a174a2b35371b751b621213063103210a3b861b571b421b4ba74b751b0517631b621))).map Grid.toRows)
private def box23658_6_gram5_run0 : Option (Grid 12) := box23658_6_gram5_run0Rows.map Grid.ofRows
private theorem box23658_6_gram5_run0_eq : (box23658_6_gram4_left.bind (run row23658Orientation.signs 32 0xb963b953b6536352b9a0b6a0a690321063a95396a096ba74b9532153a3b2a072b732b7517351b0515031a6b02130631032105396a09671b470b4ba74a2b3a0b3b7839563b2532153a07263526052a671537170617351b0515031762121303210a3b8539661b5738570b4ba74a174a2b35371b751b621213063103210a3b861b571b421b4ba74b751b0517631b621)) = box23658_6_gram5_run0 := by decide +kernel

private def box23658_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_6_gram5_run0.bind (run row23658Orientation.signs 32 0xb963b953b6536352b9a0b6a0a690321063a95396a096ba74b9532153a3b2a072b732b7517351b0515031a6b02130631032105396a09671b470b4ba74a2b3a0b3b7839563b2532153a07263526052))).map Grid.toRows)
private def box23658_6_gram5_run32 : Option (Grid 12) := box23658_6_gram5_run32Rows.map Grid.ofRows
private theorem box23658_6_gram5_run32_eq : (box23658_6_gram5_run0.bind (run row23658Orientation.signs 32 0xb963b953b6536352b9a0b6a0a690321063a95396a096ba74b9532153a3b2a072b732b7517351b0515031a6b02130631032105396a09671b470b4ba74a2b3a0b3b7839563b2532153a07263526052)) = box23658_6_gram5_run32 := by decide +kernel

private def box23658_6_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_6_gram5_run32.bind (run row23658Orientation.signs 7 0xb963b953b6536352b9a0b6a0a690))).map Grid.toRows)
private def box23658_6_gram5_run64 : Option (Grid 12) := box23658_6_gram5_run64Rows.map Grid.ofRows
private theorem box23658_6_gram5_run64_eq : (box23658_6_gram5_run32.bind (run row23658Orientation.signs 7 0xb963b953b6536352b9a0b6a0a690)) = box23658_6_gram5_run64 := by decide +kernel

private theorem box23658_6_gram5_run : box23658_6_gram4_left.bind (run row23658Orientation.signs 71 0xb963b953b6536352b9a0b6a0a690321063a95396a096ba74b9532153a3b2a072b732b7517351b0515031a6b02130631032105396a09671b470b4ba74a2b3a0b3b7839563b2532153a07263526052a671537170617351b0515031762121303210a3b8539661b5738570b4ba74a174a2b35371b751b621213063103210a3b861b571b421b4ba74b751b0517631b621) = box23658_6_gram5_run64 :=
  run_from_eq row23658Orientation.signs 32 39 0xb963b953b6536352b9a0b6a0a690321063a95396a096ba74b9532153a3b2a072b732b7517351b0515031a6b02130631032105396a09671b470b4ba74a2b3a0b3b7839563b2532153a07263526052a671537170617351b0515031762121303210a3b8539661b5738570b4ba74a174a2b35371b751b621213063103210a3b861b571b421b4ba74b751b0517631b621 box23658_6_gram5_run0_eq (run_from_eq row23658Orientation.signs 32 7 0xb963b953b6536352b9a0b6a0a690321063a95396a096ba74b9532153a3b2a072b732b7517351b0515031a6b02130631032105396a09671b470b4ba74a2b3a0b3b7839563b2532153a07263526052 box23658_6_gram5_run32_eq (box23658_6_gram5_run64_eq))

def box23658_6_gram5 : Tree 12 := .close 71 0xb963b953b6536352b9a0b6a0a690321063a95396a096ba74b9532153a3b2a072b732b7517351b0515031a6b02130631032105396a09671b470b4ba74a2b3a0b3b7839563b2532153a07263526052a671537170617351b0515031762121303210a3b8539661b5738570b4ba74a174a2b35371b751b621213063103210a3b861b571b421b4ba74b751b0517631b621
private theorem box23658_6_gram5_checked : box23658_6_gram5.checkToFrom row23658Orientation.signs (fun _ => false) box23658_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box23658_6_gram5_run (by decide +kernel)

private def box23658_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_6_gram4_right.bind (run row23658Orientation.signs 7 0xb072b231321021b4b273b781b351))).map Grid.toRows)
private def box23658_6_gram6_run0 : Option (Grid 12) := box23658_6_gram6_run0Rows.map Grid.ofRows
private theorem box23658_6_gram6_run0_eq : (box23658_6_gram4_right.bind (run row23658Orientation.signs 7 0xb072b231321021b4b273b781b351)) = box23658_6_gram6_run0 := by decide +kernel

private theorem box23658_6_gram6_run : box23658_6_gram4_right.bind (run row23658Orientation.signs 7 0xb072b231321021b4b273b781b351) = box23658_6_gram6_run0 :=
  box23658_6_gram6_run0_eq

def box23658_6_gram6 : Tree 12 := .close 7 0xb072b231321021b4b273b781b351
private theorem box23658_6_gram6_checked : box23658_6_gram6.checkToFrom row23658Orientation.signs (fun _ => false) box23658_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box23658_6_gram6_run (by decide +kernel)

def box23658_6_gram4 : Tree 12 := .split 0 0x0 1 11 (169796234115220) box23658_6_gram5 box23658_6_gram6
private theorem box23658_6_gram4_checked : box23658_6_gram4.checkToFrom row23658Orientation.signs (fun _ => false) box23658_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box23658_6_gram4_run box23658_6_gram4_left_eq box23658_6_gram4_right_eq box23658_6_gram5_checked box23658_6_gram6_checked

def box23658_6_gram2 : Tree 12 := .split 4 0x6352b78121303210 3 11 (-64427022360139) box23658_6_gram3 box23658_6_gram4
private theorem box23658_6_gram2_checked : box23658_6_gram2.checkToFrom row23658Orientation.signs (fun _ => false) box23658_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box23658_6_gram2_run box23658_6_gram2_left_eq box23658_6_gram2_right_eq box23658_6_gram3_checked box23658_6_gram4_checked

def box23658_6_gram0 : Tree 12 := .split 23 0x21602130321073856052503121602130321060525371503121303210738553715021213032107385537173512160 1 11 (131740790115666) box23658_6_gram1 box23658_6_gram2
private theorem box23658_6_gram0_checked : box23658_6_gram0.checkToFrom row23658Orientation.signs (fun _ => false) box23658_6_start = true :=
  Tree.checkToFrom_split_eq box23658_6_gram0_run box23658_6_gram0_left_eq box23658_6_gram0_right_eq box23658_6_gram1_checked box23658_6_gram2_checked

def box23658_6 : CoherenceTree 12 := .box box23658_6_gram0

theorem box23658_6_checked : box23658_6.withAngles row23658Pattern row23658Orientation.signs row23658Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23658Pattern) (s := row23658Orientation.signs) (cuts := row23658Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box23658_6_gram0)
    box23658_6_start_eq box23658_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

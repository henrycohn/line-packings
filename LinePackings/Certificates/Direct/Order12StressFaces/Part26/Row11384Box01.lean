module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11384Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11384 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11384_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11384Pattern row11384Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11384_1_start : Option (Grid 12) := box11384_1_startRows.map Grid.ofRows
private theorem box11384_1_start_eq : (some (angleStart row11384Pattern row11384Cuts (204157319045446, 204526754952379))) = box11384_1_start := by decide +kernel

private def box11384_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_1_start.bind (run row11384Orientation.signs 4 0x53b8b39843813270))).map Grid.toRows)
private def box11384_1_gram0_run0 : Option (Grid 12) := box11384_1_gram0_run0Rows.map Grid.ofRows
private theorem box11384_1_gram0_run0_eq : (box11384_1_start.bind (run row11384Orientation.signs 4 0x53b8b39843813270)) = box11384_1_gram0_run0 := by decide +kernel

private theorem box11384_1_gram0_run : box11384_1_start.bind (run row11384Orientation.signs 4 0x53b8b39843813270) = box11384_1_gram0_run0 :=
  box11384_1_gram0_run0_eq

private def box11384_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_1_gram0_run0 0 0 0 5 (109603744591009) false).map Grid.toRows)
private def box11384_1_gram0_left : Option (Grid 12) := box11384_1_gram0_leftRows.map Grid.ofRows
private theorem box11384_1_gram0_left_eq : splitChild? row11384Orientation.signs box11384_1_gram0_run0 0 0 0 5 (109603744591009) false = box11384_1_gram0_left := by decide +kernel

private def box11384_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_1_gram0_run0 0 0 0 5 (109603744591009) true).map Grid.toRows)
private def box11384_1_gram0_right : Option (Grid 12) := box11384_1_gram0_rightRows.map Grid.ofRows
private theorem box11384_1_gram0_right_eq : splitChild? row11384Orientation.signs box11384_1_gram0_run0 0 0 0 5 (109603744591009) true = box11384_1_gram0_right := by decide +kernel

private def box11384_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_1_gram0_left.bind (run row11384Orientation.signs 8 0x213053b8b39843989843439898438143))).map Grid.toRows)
private def box11384_1_gram1_run0 : Option (Grid 12) := box11384_1_gram1_run0Rows.map Grid.ofRows
private theorem box11384_1_gram1_run0_eq : (box11384_1_gram0_left.bind (run row11384Orientation.signs 8 0x213053b8b39843989843439898438143)) = box11384_1_gram1_run0 := by decide +kernel

private theorem box11384_1_gram1_run : box11384_1_gram0_left.bind (run row11384Orientation.signs 8 0x213053b8b39843989843439898438143) = box11384_1_gram1_run0 :=
  box11384_1_gram1_run0_eq

private def box11384_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_1_gram1_run0 0 0 3 5 (-122338970921957) false).map Grid.toRows)
private def box11384_1_gram1_left : Option (Grid 12) := box11384_1_gram1_leftRows.map Grid.ofRows
private theorem box11384_1_gram1_left_eq : splitChild? row11384Orientation.signs box11384_1_gram1_run0 0 0 3 5 (-122338970921957) false = box11384_1_gram1_left := by decide +kernel

private def box11384_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_1_gram1_run0 0 0 3 5 (-122338970921957) true).map Grid.toRows)
private def box11384_1_gram1_right : Option (Grid 12) := box11384_1_gram1_rightRows.map Grid.ofRows
private theorem box11384_1_gram1_right_eq : splitChild? row11384Orientation.signs box11384_1_gram1_run0 0 0 3 5 (-122338970921957) true = box11384_1_gram1_right := by decide +kernel

private def box11384_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_1_gram1_left.bind (run row11384Orientation.signs 32 0x312021b7b2a632969243b792324121304320421096ba92a7a297b2a6b643b2439243a932643232414031213043204210b498b39892a7a297a376a276b2a5b38464b3b4639843b6439243a372a932763264323241403121304320421064b8b498b39892a7a297a376a27698439243a9327632324140312130432092a7a376a27664527632653232414031213043203210a9b592544253215395434031))).map Grid.toRows)
private def box11384_1_gram2_run0 : Option (Grid 12) := box11384_1_gram2_run0Rows.map Grid.ofRows
private theorem box11384_1_gram2_run0_eq : (box11384_1_gram1_left.bind (run row11384Orientation.signs 32 0x312021b7b2a632969243b792324121304320421096ba92a7a297b2a6b643b2439243a932643232414031213043204210b498b39892a7a297a376a276b2a5b38464b3b4639843b6439243a372a932763264323241403121304320421064b8b498b39892a7a297a376a27698439243a9327632324140312130432092a7a376a27664527632653232414031213043203210a9b592544253215395434031)) = box11384_1_gram2_run0 := by decide +kernel

private def box11384_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_1_gram2_run0.bind (run row11384Orientation.signs 32 0x312021b7b2a632969243b792324121304320421096ba92a7a297b2a6b643b2439243a932643232414031213043204210b498b39892a7a297a376a276b2a5b38464b3b4639843b6439243a372a9327632643232414031213043204210))).map Grid.toRows)
private def box11384_1_gram2_run32 : Option (Grid 12) := box11384_1_gram2_run32Rows.map Grid.ofRows
private theorem box11384_1_gram2_run32_eq : (box11384_1_gram2_run0.bind (run row11384Orientation.signs 32 0x312021b7b2a632969243b792324121304320421096ba92a7a297b2a6b643b2439243a932643232414031213043204210b498b39892a7a297a376a276b2a5b38464b3b4639843b6439243a372a9327632643232414031213043204210)) = box11384_1_gram2_run32 := by decide +kernel

private def box11384_1_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_1_gram2_run32.bind (run row11384Orientation.signs 14 0x312021b7b2a632969243b792324121304320421096ba92a7a297b2a6))).map Grid.toRows)
private def box11384_1_gram2_run64 : Option (Grid 12) := box11384_1_gram2_run64Rows.map Grid.ofRows
private theorem box11384_1_gram2_run64_eq : (box11384_1_gram2_run32.bind (run row11384Orientation.signs 14 0x312021b7b2a632969243b792324121304320421096ba92a7a297b2a6)) = box11384_1_gram2_run64 := by decide +kernel

private theorem box11384_1_gram2_run : box11384_1_gram1_left.bind (run row11384Orientation.signs 78 0x312021b7b2a632969243b792324121304320421096ba92a7a297b2a6b643b2439243a932643232414031213043204210b498b39892a7a297a376a276b2a5b38464b3b4639843b6439243a372a932763264323241403121304320421064b8b498b39892a7a297a376a27698439243a9327632324140312130432092a7a376a27664527632653232414031213043203210a9b592544253215395434031) = box11384_1_gram2_run64 :=
  run_from_eq row11384Orientation.signs 32 46 0x312021b7b2a632969243b792324121304320421096ba92a7a297b2a6b643b2439243a932643232414031213043204210b498b39892a7a297a376a276b2a5b38464b3b4639843b6439243a372a932763264323241403121304320421064b8b498b39892a7a297a376a27698439243a9327632324140312130432092a7a376a27664527632653232414031213043203210a9b592544253215395434031 box11384_1_gram2_run0_eq (run_from_eq row11384Orientation.signs 32 14 0x312021b7b2a632969243b792324121304320421096ba92a7a297b2a6b643b2439243a932643232414031213043204210b498b39892a7a297a376a276b2a5b38464b3b4639843b6439243a372a9327632643232414031213043204210 box11384_1_gram2_run32_eq (box11384_1_gram2_run64_eq))

def box11384_1_gram2 : Tree 12 := .close 78 0x312021b7b2a632969243b792324121304320421096ba92a7a297b2a6b643b2439243a932643232414031213043204210b498b39892a7a297a376a276b2a5b38464b3b4639843b6439243a372a932763264323241403121304320421064b8b498b39892a7a297a376a27698439243a9327632324140312130432092a7a376a27664527632653232414031213043203210a9b592544253215395434031
private theorem box11384_1_gram2_checked : box11384_1_gram2.checkToFrom row11384Orientation.signs (fun _ => false) box11384_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box11384_1_gram2_run (by decide +kernel)

private def box11384_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_1_gram1_right.bind (run row11384Orientation.signs 18 0xb1722130b2a6a376a2763276b2a5768565b3b193a263b785b385a375958365738753b653))).map Grid.toRows)
private def box11384_1_gram3_run0 : Option (Grid 12) := box11384_1_gram3_run0Rows.map Grid.ofRows
private theorem box11384_1_gram3_run0_eq : (box11384_1_gram1_right.bind (run row11384Orientation.signs 18 0xb1722130b2a6a376a2763276b2a5768565b3b193a263b785b385a375958365738753b653)) = box11384_1_gram3_run0 := by decide +kernel

private theorem box11384_1_gram3_run : box11384_1_gram1_right.bind (run row11384Orientation.signs 18 0xb1722130b2a6a376a2763276b2a5768565b3b193a263b785b385a375958365738753b653) = box11384_1_gram3_run0 :=
  box11384_1_gram3_run0_eq

private def box11384_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_1_gram3_run0 0 0 0 5 (62142239410324) false).map Grid.toRows)
private def box11384_1_gram3_left : Option (Grid 12) := box11384_1_gram3_leftRows.map Grid.ofRows
private theorem box11384_1_gram3_left_eq : splitChild? row11384Orientation.signs box11384_1_gram3_run0 0 0 0 5 (62142239410324) false = box11384_1_gram3_left := by decide +kernel

private def box11384_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11384Orientation.signs box11384_1_gram3_run0 0 0 0 5 (62142239410324) true).map Grid.toRows)
private def box11384_1_gram3_right : Option (Grid 12) := box11384_1_gram3_rightRows.map Grid.ofRows
private theorem box11384_1_gram3_right_eq : splitChild? row11384Orientation.signs box11384_1_gram3_run0 0 0 0 5 (62142239410324) true = box11384_1_gram3_right := by decide +kernel

private def box11384_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_1_gram3_left.bind (run row11384Orientation.signs 32 0x918698759164649395638753964381436152643243616450213053104210321096ba65ba64b863b861b88196b18691869875b36551949183956391638163a9538753b653965342538143645261526532603140314321213053205120321096ba61b8a3768163a953b6534253b17276326532613260322130532032106152215051305120))).map Grid.toRows)
private def box11384_1_gram4_run0 : Option (Grid 12) := box11384_1_gram4_run0Rows.map Grid.ofRows
private theorem box11384_1_gram4_run0_eq : (box11384_1_gram3_left.bind (run row11384Orientation.signs 32 0x918698759164649395638753964381436152643243616450213053104210321096ba65ba64b863b861b88196b18691869875b36551949183956391638163a9538753b653965342538143645261526532603140314321213053205120321096ba61b8a3768163a953b6534253b17276326532613260322130532032106152215051305120)) = box11384_1_gram4_run0 := by decide +kernel

private def box11384_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_1_gram4_run0.bind (run row11384Orientation.signs 32 0x918698759164649395638753964381436152643243616450213053104210321096ba65ba64b863b861b88196b18691869875b36551949183956391638163a9538753b653))).map Grid.toRows)
private def box11384_1_gram4_run32 : Option (Grid 12) := box11384_1_gram4_run32Rows.map Grid.ofRows
private theorem box11384_1_gram4_run32_eq : (box11384_1_gram4_run0.bind (run row11384Orientation.signs 32 0x918698759164649395638753964381436152643243616450213053104210321096ba65ba64b863b861b88196b18691869875b36551949183956391638163a9538753b653)) = box11384_1_gram4_run32 := by decide +kernel

private def box11384_1_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_1_gram4_run32.bind (run row11384Orientation.signs 2 0x91869875))).map Grid.toRows)
private def box11384_1_gram4_run64 : Option (Grid 12) := box11384_1_gram4_run64Rows.map Grid.ofRows
private theorem box11384_1_gram4_run64_eq : (box11384_1_gram4_run32.bind (run row11384Orientation.signs 2 0x91869875)) = box11384_1_gram4_run64 := by decide +kernel

private theorem box11384_1_gram4_run : box11384_1_gram3_left.bind (run row11384Orientation.signs 66 0x918698759164649395638753964381436152643243616450213053104210321096ba65ba64b863b861b88196b18691869875b36551949183956391638163a9538753b653965342538143645261526532603140314321213053205120321096ba61b8a3768163a953b6534253b17276326532613260322130532032106152215051305120) = box11384_1_gram4_run64 :=
  run_from_eq row11384Orientation.signs 32 34 0x918698759164649395638753964381436152643243616450213053104210321096ba65ba64b863b861b88196b18691869875b36551949183956391638163a9538753b653965342538143645261526532603140314321213053205120321096ba61b8a3768163a953b6534253b17276326532613260322130532032106152215051305120 box11384_1_gram4_run0_eq (run_from_eq row11384Orientation.signs 32 2 0x918698759164649395638753964381436152643243616450213053104210321096ba65ba64b863b861b88196b18691869875b36551949183956391638163a9538753b653 box11384_1_gram4_run32_eq (box11384_1_gram4_run64_eq))

def box11384_1_gram4 : Tree 12 := .close 66 0x918698759164649395638753964381436152643243616450213053104210321096ba65ba64b863b861b88196b18691869875b36551949183956391638163a9538753b653965342538143645261526532603140314321213053205120321096ba61b8a3768163a953b6534253b17276326532613260322130532032106152215051305120
private theorem box11384_1_gram4_checked : box11384_1_gram4.checkToFrom row11384Orientation.signs (fun _ => false) box11384_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box11384_1_gram4_run (by decide +kernel)

private def box11384_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_1_gram3_right.bind (run row11384Orientation.signs 16 0x3160631061b8b1868163b6536130652061b881434381603161b8816361306052))).map Grid.toRows)
private def box11384_1_gram5_run0 : Option (Grid 12) := box11384_1_gram5_run0Rows.map Grid.ofRows
private theorem box11384_1_gram5_run0_eq : (box11384_1_gram3_right.bind (run row11384Orientation.signs 16 0x3160631061b8b1868163b6536130652061b881434381603161b8816361306052)) = box11384_1_gram5_run0 := by decide +kernel

private theorem box11384_1_gram5_run : box11384_1_gram3_right.bind (run row11384Orientation.signs 16 0x3160631061b8b1868163b6536130652061b881434381603161b8816361306052) = box11384_1_gram5_run0 :=
  box11384_1_gram5_run0_eq

def box11384_1_gram5 : Tree 12 := .close 16 0x3160631061b8b1868163b6536130652061b881434381603161b8816361306052
private theorem box11384_1_gram5_checked : box11384_1_gram5.checkToFrom row11384Orientation.signs (fun _ => false) box11384_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box11384_1_gram5_run (by decide +kernel)

def box11384_1_gram3 : Tree 12 := .split 18 0xb1722130b2a6a376a2763276b2a5768565b3b193a263b785b385a375958365738753b653 0 5 (62142239410324) box11384_1_gram4 box11384_1_gram5
private theorem box11384_1_gram3_checked : box11384_1_gram3.checkToFrom row11384Orientation.signs (fun _ => false) box11384_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box11384_1_gram3_run box11384_1_gram3_left_eq box11384_1_gram3_right_eq box11384_1_gram4_checked box11384_1_gram5_checked

def box11384_1_gram1 : Tree 12 := .split 8 0x213053b8b39843989843439898438143 3 5 (-122338970921957) box11384_1_gram2 box11384_1_gram3
private theorem box11384_1_gram1_checked : box11384_1_gram1.checkToFrom row11384Orientation.signs (fun _ => false) box11384_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11384_1_gram1_run box11384_1_gram1_left_eq box11384_1_gram1_right_eq box11384_1_gram2_checked box11384_1_gram3_checked

private def box11384_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11384_1_gram0_right.bind (run row11384Orientation.signs 16 0x631061b860b8b085b184b0838163b653814360526571613065b3605265805310))).map Grid.toRows)
private def box11384_1_gram6_run0 : Option (Grid 12) := box11384_1_gram6_run0Rows.map Grid.ofRows
private theorem box11384_1_gram6_run0_eq : (box11384_1_gram0_right.bind (run row11384Orientation.signs 16 0x631061b860b8b085b184b0838163b653814360526571613065b3605265805310)) = box11384_1_gram6_run0 := by decide +kernel

private theorem box11384_1_gram6_run : box11384_1_gram0_right.bind (run row11384Orientation.signs 16 0x631061b860b8b085b184b0838163b653814360526571613065b3605265805310) = box11384_1_gram6_run0 :=
  box11384_1_gram6_run0_eq

def box11384_1_gram6 : Tree 12 := .close 16 0x631061b860b8b085b184b0838163b653814360526571613065b3605265805310
private theorem box11384_1_gram6_checked : box11384_1_gram6.checkToFrom row11384Orientation.signs (fun _ => false) box11384_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box11384_1_gram6_run (by decide +kernel)

def box11384_1_gram0 : Tree 12 := .split 4 0x53b8b39843813270 0 5 (109603744591009) box11384_1_gram1 box11384_1_gram6
private theorem box11384_1_gram0_checked : box11384_1_gram0.checkToFrom row11384Orientation.signs (fun _ => false) box11384_1_start = true :=
  Tree.checkToFrom_split_eq box11384_1_gram0_run box11384_1_gram0_left_eq box11384_1_gram0_right_eq box11384_1_gram1_checked box11384_1_gram6_checked

def box11384_1 : CoherenceTree 12 := .box box11384_1_gram0

theorem box11384_1_checked : box11384_1.withAngles row11384Pattern row11384Orientation.signs row11384Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11384Pattern) (s := row11384Orientation.signs) (cuts := row11384Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11384_1_gram0)
    box11384_1_start_eq box11384_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

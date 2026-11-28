module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12415 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12415_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12415Pattern row12415Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12415_9_start : Option (Grid 12) := box12415_9_startRows.map Grid.ofRows
private theorem box12415_9_start_eq : (some (angleStart row12415Pattern row12415Cuts (207112806300908, 207482242207841))) = box12415_9_start := by decide +kernel

private def box12415_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_start.bind (run row12415Orientation.signs 6 0x213061a48143637243813270))).map Grid.toRows)
private def box12415_9_gram0_run0 : Option (Grid 12) := box12415_9_gram0_run0Rows.map Grid.ofRows
private theorem box12415_9_gram0_run0_eq : (box12415_9_start.bind (run row12415Orientation.signs 6 0x213061a48143637243813270)) = box12415_9_gram0_run0 := by decide +kernel

private theorem box12415_9_gram0_run : box12415_9_start.bind (run row12415Orientation.signs 6 0x213061a48143637243813270) = box12415_9_gram0_run0 :=
  box12415_9_gram0_run0_eq

private def box12415_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_9_gram0_run0 0 0 3 5 (-114766995573734) false).map Grid.toRows)
private def box12415_9_gram0_left : Option (Grid 12) := box12415_9_gram0_leftRows.map Grid.ofRows
private theorem box12415_9_gram0_left_eq : splitChild? row12415Orientation.signs box12415_9_gram0_run0 0 0 3 5 (-114766995573734) false = box12415_9_gram0_left := by decide +kernel

private def box12415_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_9_gram0_run0 0 0 3 5 (-114766995573734) true).map Grid.toRows)
private def box12415_9_gram0_right : Option (Grid 12) := box12415_9_gram0_rightRows.map Grid.ofRows
private theorem box12415_9_gram0_right_eq : splitChild? row12415Orientation.signs box12415_9_gram0_run0 0 0 3 5 (-114766995573734) true = box12415_9_gram0_right := by decide +kernel

private def box12415_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram0_left.bind (run row12415Orientation.signs 10 0x53a7a543a32121303210a2412130321021a44253))).map Grid.toRows)
private def box12415_9_gram1_run0 : Option (Grid 12) := box12415_9_gram1_run0Rows.map Grid.ofRows
private theorem box12415_9_gram1_run0_eq : (box12415_9_gram0_left.bind (run row12415Orientation.signs 10 0x53a7a543a32121303210a2412130321021a44253)) = box12415_9_gram1_run0 := by decide +kernel

private theorem box12415_9_gram1_run : box12415_9_gram0_left.bind (run row12415Orientation.signs 10 0x53a7a543a32121303210a2412130321021a44253) = box12415_9_gram1_run0 :=
  box12415_9_gram1_run0_eq

def box12415_9_gram1 : Tree 12 := .close 10 0x53a7a543a32121303210a2412130321021a44253
private theorem box12415_9_gram1_checked : box12415_9_gram1.checkToFrom row12415Orientation.signs (fun _ => false) box12415_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box12415_9_gram1_run (by decide +kernel)

private def box12415_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram0_right.bind (run row12415Orientation.signs 28 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64))).map Grid.toRows)
private def box12415_9_gram2_run0 : Option (Grid 12) := box12415_9_gram2_run0Rows.map Grid.ofRows
private theorem box12415_9_gram2_run0_eq : (box12415_9_gram0_right.bind (run row12415Orientation.signs 28 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64)) = box12415_9_gram2_run0 := by decide +kernel

private theorem box12415_9_gram2_run : box12415_9_gram0_right.bind (run row12415Orientation.signs 28 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64) = box12415_9_gram2_run0 :=
  box12415_9_gram2_run0_eq

private def box12415_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_9_gram2_run0 0 0 1 5 (115545919763295) false).map Grid.toRows)
private def box12415_9_gram2_left : Option (Grid 12) := box12415_9_gram2_leftRows.map Grid.ofRows
private theorem box12415_9_gram2_left_eq : splitChild? row12415Orientation.signs box12415_9_gram2_run0 0 0 1 5 (115545919763295) false = box12415_9_gram2_left := by decide +kernel

private def box12415_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_9_gram2_run0 0 0 1 5 (115545919763295) true).map Grid.toRows)
private def box12415_9_gram2_right : Option (Grid 12) := box12415_9_gram2_rightRows.map Grid.ofRows
private theorem box12415_9_gram2_right_eq : splitChild? row12415Orientation.signs box12415_9_gram2_run0 0 0 1 5 (115545919763295) true = box12415_9_gram2_right := by decide +kernel

private def box12415_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram2_left.bind (run row12415Orientation.signs 3 0x96bab4a9ba94))).map Grid.toRows)
private def box12415_9_gram3_run0 : Option (Grid 12) := box12415_9_gram3_run0Rows.map Grid.ofRows
private theorem box12415_9_gram3_run0_eq : (box12415_9_gram2_left.bind (run row12415Orientation.signs 3 0x96bab4a9ba94)) = box12415_9_gram3_run0 := by decide +kernel

private theorem box12415_9_gram3_run : box12415_9_gram2_left.bind (run row12415Orientation.signs 3 0x96bab4a9ba94) = box12415_9_gram3_run0 :=
  box12415_9_gram3_run0_eq

private def box12415_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_9_gram3_run0 0 0 3 5 (-69042201217824) false).map Grid.toRows)
private def box12415_9_gram3_left : Option (Grid 12) := box12415_9_gram3_leftRows.map Grid.ofRows
private theorem box12415_9_gram3_left_eq : splitChild? row12415Orientation.signs box12415_9_gram3_run0 0 0 3 5 (-69042201217824) false = box12415_9_gram3_left := by decide +kernel

private def box12415_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_9_gram3_run0 0 0 3 5 (-69042201217824) true).map Grid.toRows)
private def box12415_9_gram3_right : Option (Grid 12) := box12415_9_gram3_rightRows.map Grid.ofRows
private theorem box12415_9_gram3_right_eq : splitChild? row12415Orientation.signs box12415_9_gram3_run0 0 0 3 5 (-69042201217824) true = box12415_9_gram3_right := by decide +kernel

private def box12415_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram3_left.bind (run row12415Orientation.signs 1 0x4253))).map Grid.toRows)
private def box12415_9_gram4_run0 : Option (Grid 12) := box12415_9_gram4_run0Rows.map Grid.ofRows
private theorem box12415_9_gram4_run0_eq : (box12415_9_gram3_left.bind (run row12415Orientation.signs 1 0x4253)) = box12415_9_gram4_run0 := by decide +kernel

private theorem box12415_9_gram4_run : box12415_9_gram3_left.bind (run row12415Orientation.signs 1 0x4253) = box12415_9_gram4_run0 :=
  box12415_9_gram4_run0_eq

private def box12415_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_9_gram4_run0 0 0 1 5 (71560407857695) false).map Grid.toRows)
private def box12415_9_gram4_left : Option (Grid 12) := box12415_9_gram4_leftRows.map Grid.ofRows
private theorem box12415_9_gram4_left_eq : splitChild? row12415Orientation.signs box12415_9_gram4_run0 0 0 1 5 (71560407857695) false = box12415_9_gram4_left := by decide +kernel

private def box12415_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_9_gram4_run0 0 0 1 5 (71560407857695) true).map Grid.toRows)
private def box12415_9_gram4_right : Option (Grid 12) := box12415_9_gram4_rightRows.map Grid.ofRows
private theorem box12415_9_gram4_right_eq : splitChild? row12415Orientation.signs box12415_9_gram4_run0 0 0 1 5 (71560407857695) true = box12415_9_gram4_right := by decide +kernel

private def box12415_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram4_left.bind (run row12415Orientation.signs 22 0x10737153705353a17081a371a351a531503153a771a5a37581434391a351a541934191a451a4a1549154a571))).map Grid.toRows)
private def box12415_9_gram5_run0 : Option (Grid 12) := box12415_9_gram5_run0Rows.map Grid.ofRows
private theorem box12415_9_gram5_run0_eq : (box12415_9_gram4_left.bind (run row12415Orientation.signs 22 0x10737153705353a17081a371a351a531503153a771a5a37581434391a351a541934191a451a4a1549154a571)) = box12415_9_gram5_run0 := by decide +kernel

private theorem box12415_9_gram5_run : box12415_9_gram4_left.bind (run row12415Orientation.signs 22 0x10737153705353a17081a371a351a531503153a771a5a37581434391a351a541934191a451a4a1549154a571) = box12415_9_gram5_run0 :=
  box12415_9_gram5_run0_eq

def box12415_9_gram5 : Tree 12 := .close 22 0x10737153705353a17081a371a351a531503153a771a5a37581434391a351a541934191a451a4a1549154a571
private theorem box12415_9_gram5_checked : box12415_9_gram5.checkToFrom row12415Orientation.signs (fun _ => false) box12415_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box12415_9_gram5_run (by decide +kernel)

private def box12415_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram4_right.bind (run row12415Orientation.signs 7 0x2130321021303210213032102153))).map Grid.toRows)
private def box12415_9_gram6_run0 : Option (Grid 12) := box12415_9_gram6_run0Rows.map Grid.ofRows
private theorem box12415_9_gram6_run0_eq : (box12415_9_gram4_right.bind (run row12415Orientation.signs 7 0x2130321021303210213032102153)) = box12415_9_gram6_run0 := by decide +kernel

private theorem box12415_9_gram6_run : box12415_9_gram4_right.bind (run row12415Orientation.signs 7 0x2130321021303210213032102153) = box12415_9_gram6_run0 :=
  box12415_9_gram6_run0_eq

private def box12415_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_9_gram6_run0 0 0 3 5 (-91904598395779) false).map Grid.toRows)
private def box12415_9_gram6_left : Option (Grid 12) := box12415_9_gram6_leftRows.map Grid.ofRows
private theorem box12415_9_gram6_left_eq : splitChild? row12415Orientation.signs box12415_9_gram6_run0 0 0 3 5 (-91904598395779) false = box12415_9_gram6_left := by decide +kernel

private def box12415_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_9_gram6_run0 0 0 3 5 (-91904598395779) true).map Grid.toRows)
private def box12415_9_gram6_right : Option (Grid 12) := box12415_9_gram6_rightRows.map Grid.ofRows
private theorem box12415_9_gram6_right_eq : splitChild? row12415Orientation.signs box12415_9_gram6_run0 0 0 3 5 (-91904598395779) true = box12415_9_gram6_right := by decide +kernel

private def box12415_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram6_left.bind (run row12415Orientation.signs 32 0x81767685876586b4615465838673814363726172713276a176216521432121303210b4a972858475ba8463847483827361727432713276a1a871a861425143218170213061203210728560848273825381437132513270327081425140314321817021303210728586b482737032827142512130321086b984b965a9a8759875875342532153a543))).map Grid.toRows)
private def box12415_9_gram7_run0 : Option (Grid 12) := box12415_9_gram7_run0Rows.map Grid.ofRows
private theorem box12415_9_gram7_run0_eq : (box12415_9_gram6_left.bind (run row12415Orientation.signs 32 0x81767685876586b4615465838673814363726172713276a176216521432121303210b4a972858475ba8463847483827361727432713276a1a871a861425143218170213061203210728560848273825381437132513270327081425140314321817021303210728586b482737032827142512130321086b984b965a9a8759875875342532153a543)) = box12415_9_gram7_run0 := by decide +kernel

private def box12415_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram7_run0.bind (run row12415Orientation.signs 32 0x81767685876586b4615465838673814363726172713276a176216521432121303210b4a972858475ba8463847483827361727432713276a1a871a861425143218170213061203210))).map Grid.toRows)
private def box12415_9_gram7_run32 : Option (Grid 12) := box12415_9_gram7_run32Rows.map Grid.ofRows
private theorem box12415_9_gram7_run32_eq : (box12415_9_gram7_run0.bind (run row12415Orientation.signs 32 0x81767685876586b4615465838673814363726172713276a176216521432121303210b4a972858475ba8463847483827361727432713276a1a871a861425143218170213061203210)) = box12415_9_gram7_run32 := by decide +kernel

private def box12415_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram7_run32.bind (run row12415Orientation.signs 4 0x81767685876586b4))).map Grid.toRows)
private def box12415_9_gram7_run64 : Option (Grid 12) := box12415_9_gram7_run64Rows.map Grid.ofRows
private theorem box12415_9_gram7_run64_eq : (box12415_9_gram7_run32.bind (run row12415Orientation.signs 4 0x81767685876586b4)) = box12415_9_gram7_run64 := by decide +kernel

private theorem box12415_9_gram7_run : box12415_9_gram6_left.bind (run row12415Orientation.signs 68 0x81767685876586b4615465838673814363726172713276a176216521432121303210b4a972858475ba8463847483827361727432713276a1a871a861425143218170213061203210728560848273825381437132513270327081425140314321817021303210728586b482737032827142512130321086b984b965a9a8759875875342532153a543) = box12415_9_gram7_run64 :=
  run_from_eq row12415Orientation.signs 32 36 0x81767685876586b4615465838673814363726172713276a176216521432121303210b4a972858475ba8463847483827361727432713276a1a871a861425143218170213061203210728560848273825381437132513270327081425140314321817021303210728586b482737032827142512130321086b984b965a9a8759875875342532153a543 box12415_9_gram7_run0_eq (run_from_eq row12415Orientation.signs 32 4 0x81767685876586b4615465838673814363726172713276a176216521432121303210b4a972858475ba8463847483827361727432713276a1a871a861425143218170213061203210 box12415_9_gram7_run32_eq (box12415_9_gram7_run64_eq))

def box12415_9_gram7 : Tree 12 := .close 68 0x81767685876586b4615465838673814363726172713276a176216521432121303210b4a972858475ba8463847483827361727432713276a1a871a861425143218170213061203210728560848273825381437132513270327081425140314321817021303210728586b482737032827142512130321086b984b965a9a8759875875342532153a543
private theorem box12415_9_gram7_checked : box12415_9_gram7.checkToFrom row12415Orientation.signs (fun _ => false) box12415_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box12415_9_gram7_run (by decide +kernel)

private def box12415_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram6_right.bind (run row12415Orientation.signs 1 0x8753))).map Grid.toRows)
private def box12415_9_gram8_run0 : Option (Grid 12) := box12415_9_gram8_run0Rows.map Grid.ofRows
private theorem box12415_9_gram8_run0_eq : (box12415_9_gram6_right.bind (run row12415Orientation.signs 1 0x8753)) = box12415_9_gram8_run0 := by decide +kernel

private theorem box12415_9_gram8_run : box12415_9_gram6_right.bind (run row12415Orientation.signs 1 0x8753) = box12415_9_gram8_run0 :=
  box12415_9_gram8_run0_eq

private def box12415_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_9_gram8_run0 0 0 1 5 (93553163810495) false).map Grid.toRows)
private def box12415_9_gram8_left : Option (Grid 12) := box12415_9_gram8_leftRows.map Grid.ofRows
private theorem box12415_9_gram8_left_eq : splitChild? row12415Orientation.signs box12415_9_gram8_run0 0 0 1 5 (93553163810495) false = box12415_9_gram8_left := by decide +kernel

private def box12415_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_9_gram8_run0 0 0 1 5 (93553163810495) true).map Grid.toRows)
private def box12415_9_gram8_right : Option (Grid 12) := box12415_9_gram8_rightRows.map Grid.ofRows
private theorem box12415_9_gram8_right_eq : splitChild? row12415Orientation.signs box12415_9_gram8_run0 0 0 1 5 (93553163810495) true = box12415_9_gram8_right := by decide +kernel

private def box12415_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram8_left.bind (run row12415Orientation.signs 24 0x98b486b495a4a5414031431084b9987595a4a154a571a5414031431086b99875817595a4a1547153a5714051a5415031))).map Grid.toRows)
private def box12415_9_gram9_run0 : Option (Grid 12) := box12415_9_gram9_run0Rows.map Grid.ofRows
private theorem box12415_9_gram9_run0_eq : (box12415_9_gram8_left.bind (run row12415Orientation.signs 24 0x98b486b495a4a5414031431084b9987595a4a154a571a5414031431086b99875817595a4a1547153a5714051a5415031)) = box12415_9_gram9_run0 := by decide +kernel

private theorem box12415_9_gram9_run : box12415_9_gram8_left.bind (run row12415Orientation.signs 24 0x98b486b495a4a5414031431084b9987595a4a154a571a5414031431086b99875817595a4a1547153a5714051a5415031) = box12415_9_gram9_run0 :=
  box12415_9_gram9_run0_eq

private def box12415_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_9_gram9_run0 0 0 3 5 (-80473399806802) false).map Grid.toRows)
private def box12415_9_gram9_left : Option (Grid 12) := box12415_9_gram9_leftRows.map Grid.ofRows
private theorem box12415_9_gram9_left_eq : splitChild? row12415Orientation.signs box12415_9_gram9_run0 0 0 3 5 (-80473399806802) false = box12415_9_gram9_left := by decide +kernel

private def box12415_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_9_gram9_run0 0 0 3 5 (-80473399806802) true).map Grid.toRows)
private def box12415_9_gram9_right : Option (Grid 12) := box12415_9_gram9_rightRows.map Grid.ofRows
private theorem box12415_9_gram9_right_eq : splitChild? row12415Orientation.signs box12415_9_gram9_run0 0 0 3 5 (-80473399806802) true = box12415_9_gram9_right := by decide +kernel

private def box12415_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram9_left.bind (run row12415Orientation.signs 24 0xb8a4ba94a894a854a57184b9b4a9987598b495a4ba84718381434381a871a571a8b984b9987571838753815381434310))).map Grid.toRows)
private def box12415_9_gram10_run0 : Option (Grid 12) := box12415_9_gram10_run0Rows.map Grid.ofRows
private theorem box12415_9_gram10_run0_eq : (box12415_9_gram9_left.bind (run row12415Orientation.signs 24 0xb8a4ba94a894a854a57184b9b4a9987598b495a4ba84718381434381a871a571a8b984b9987571838753815381434310)) = box12415_9_gram10_run0 := by decide +kernel

private theorem box12415_9_gram10_run : box12415_9_gram9_left.bind (run row12415Orientation.signs 24 0xb8a4ba94a894a854a57184b9b4a9987598b495a4ba84718381434381a871a571a8b984b9987571838753815381434310) = box12415_9_gram10_run0 :=
  box12415_9_gram10_run0_eq

def box12415_9_gram10 : Tree 12 := .close 24 0xb8a4ba94a894a854a57184b9b4a9987598b495a4ba84718381434381a871a571a8b984b9987571838753815381434310
private theorem box12415_9_gram10_checked : box12415_9_gram10.checkToFrom row12415Orientation.signs (fun _ => false) box12415_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box12415_9_gram10_run (by decide +kernel)

private def box12415_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram9_right.bind (run row12415Orientation.signs 32 0xa086a87586b4a062605265a1a251a051a541503161502130652084b961a8a875987595a451a46084a154a5715041803140313240718387538153814343514251405150314310))).map Grid.toRows)
private def box12415_9_gram11_run0 : Option (Grid 12) := box12415_9_gram11_run0Rows.map Grid.ofRows
private theorem box12415_9_gram11_run0_eq : (box12415_9_gram9_right.bind (run row12415Orientation.signs 32 0xa086a87586b4a062605265a1a251a051a541503161502130652084b961a8a875987595a451a46084a154a5715041803140313240718387538153814343514251405150314310)) = box12415_9_gram11_run0 := by decide +kernel

private def box12415_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram11_run0.bind (run row12415Orientation.signs 3 0xa086a87586b4))).map Grid.toRows)
private def box12415_9_gram11_run32 : Option (Grid 12) := box12415_9_gram11_run32Rows.map Grid.ofRows
private theorem box12415_9_gram11_run32_eq : (box12415_9_gram11_run0.bind (run row12415Orientation.signs 3 0xa086a87586b4)) = box12415_9_gram11_run32 := by decide +kernel

private theorem box12415_9_gram11_run : box12415_9_gram9_right.bind (run row12415Orientation.signs 35 0xa086a87586b4a062605265a1a251a051a541503161502130652084b961a8a875987595a451a46084a154a5715041803140313240718387538153814343514251405150314310) = box12415_9_gram11_run32 :=
  run_from_eq row12415Orientation.signs 32 3 0xa086a87586b4a062605265a1a251a051a541503161502130652084b961a8a875987595a451a46084a154a5715041803140313240718387538153814343514251405150314310 box12415_9_gram11_run0_eq (box12415_9_gram11_run32_eq)

def box12415_9_gram11 : Tree 12 := .close 35 0xa086a87586b4a062605265a1a251a051a541503161502130652084b961a8a875987595a451a46084a154a5715041803140313240718387538153814343514251405150314310
private theorem box12415_9_gram11_checked : box12415_9_gram11.checkToFrom row12415Orientation.signs (fun _ => false) box12415_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box12415_9_gram11_run (by decide +kernel)

def box12415_9_gram9 : Tree 12 := .split 24 0x98b486b495a4a5414031431084b9987595a4a154a571a5414031431086b99875817595a4a1547153a5714051a5415031 3 5 (-80473399806802) box12415_9_gram10 box12415_9_gram11
private theorem box12415_9_gram9_checked : box12415_9_gram9.checkToFrom row12415Orientation.signs (fun _ => false) box12415_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box12415_9_gram9_run box12415_9_gram9_left_eq box12415_9_gram9_right_eq box12415_9_gram10_checked box12415_9_gram11_checked

private def box12415_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram8_right.bind (run row12415Orientation.signs 32 0x642121306120321064b9b4a996b8987598b486b496a495a4ba94ba8461542154a8738673a573a5634263a3726372b46263426532643276a1a861a26142519641a3214321213061203210a2b691a672858475b264615474538253b24381436372634265327432713276a1a87163514251605143215021213061203210728586b4b38421548253864363424251605165214321502121306120321042b663b46543b243824342516051432150212130321063b4b3846152425143212130321065a92153a57142515031))).map Grid.toRows)
private def box12415_9_gram12_run0 : Option (Grid 12) := box12415_9_gram12_run0Rows.map Grid.ofRows
private theorem box12415_9_gram12_run0_eq : (box12415_9_gram8_right.bind (run row12415Orientation.signs 32 0x642121306120321064b9b4a996b8987598b486b496a495a4ba94ba8461542154a8738673a573a5634263a3726372b46263426532643276a1a861a26142519641a3214321213061203210a2b691a672858475b264615474538253b24381436372634265327432713276a1a87163514251605143215021213061203210728586b4b38421548253864363424251605165214321502121306120321042b663b46543b243824342516051432150212130321063b4b3846152425143212130321065a92153a57142515031)) = box12415_9_gram12_run0 := by decide +kernel

private def box12415_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram12_run0.bind (run row12415Orientation.signs 32 0x642121306120321064b9b4a996b8987598b486b496a495a4ba94ba8461542154a8738673a573a5634263a3726372b46263426532643276a1a861a26142519641a3214321213061203210a2b691a672858475b264615474538253b24381436372634265327432713276a1a87163514251605143215021213061203210728586b4b384215482538643))).map Grid.toRows)
private def box12415_9_gram12_run32 : Option (Grid 12) := box12415_9_gram12_run32Rows.map Grid.ofRows
private theorem box12415_9_gram12_run32_eq : (box12415_9_gram12_run0.bind (run row12415Orientation.signs 32 0x642121306120321064b9b4a996b8987598b486b496a495a4ba94ba8461542154a8738673a573a5634263a3726372b46263426532643276a1a861a26142519641a3214321213061203210a2b691a672858475b264615474538253b24381436372634265327432713276a1a87163514251605143215021213061203210728586b4b384215482538643)) = box12415_9_gram12_run32 := by decide +kernel

private def box12415_9_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram12_run32.bind (run row12415Orientation.signs 32 0x642121306120321064b9b4a996b8987598b486b496a495a4ba94ba8461542154a8738673a573a5634263a3726372b46263426532643276a1a861a26142519641a321432121306120))).map Grid.toRows)
private def box12415_9_gram12_run64 : Option (Grid 12) := box12415_9_gram12_run64Rows.map Grid.ofRows
private theorem box12415_9_gram12_run64_eq : (box12415_9_gram12_run32.bind (run row12415Orientation.signs 32 0x642121306120321064b9b4a996b8987598b486b496a495a4ba94ba8461542154a8738673a573a5634263a3726372b46263426532643276a1a861a26142519641a321432121306120)) = box12415_9_gram12_run64 := by decide +kernel

private def box12415_9_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram12_run64.bind (run row12415Orientation.signs 4 0x6421213061203210))).map Grid.toRows)
private def box12415_9_gram12_run96 : Option (Grid 12) := box12415_9_gram12_run96Rows.map Grid.ofRows
private theorem box12415_9_gram12_run96_eq : (box12415_9_gram12_run64.bind (run row12415Orientation.signs 4 0x6421213061203210)) = box12415_9_gram12_run96 := by decide +kernel

private theorem box12415_9_gram12_run : box12415_9_gram8_right.bind (run row12415Orientation.signs 100 0x642121306120321064b9b4a996b8987598b486b496a495a4ba94ba8461542154a8738673a573a5634263a3726372b46263426532643276a1a861a26142519641a3214321213061203210a2b691a672858475b264615474538253b24381436372634265327432713276a1a87163514251605143215021213061203210728586b4b38421548253864363424251605165214321502121306120321042b663b46543b243824342516051432150212130321063b4b3846152425143212130321065a92153a57142515031) = box12415_9_gram12_run96 :=
  run_from_eq row12415Orientation.signs 32 68 0x642121306120321064b9b4a996b8987598b486b496a495a4ba94ba8461542154a8738673a573a5634263a3726372b46263426532643276a1a861a26142519641a3214321213061203210a2b691a672858475b264615474538253b24381436372634265327432713276a1a87163514251605143215021213061203210728586b4b38421548253864363424251605165214321502121306120321042b663b46543b243824342516051432150212130321063b4b3846152425143212130321065a92153a57142515031 box12415_9_gram12_run0_eq (run_from_eq row12415Orientation.signs 32 36 0x642121306120321064b9b4a996b8987598b486b496a495a4ba94ba8461542154a8738673a573a5634263a3726372b46263426532643276a1a861a26142519641a3214321213061203210a2b691a672858475b264615474538253b24381436372634265327432713276a1a87163514251605143215021213061203210728586b4b384215482538643 box12415_9_gram12_run32_eq (run_from_eq row12415Orientation.signs 32 4 0x642121306120321064b9b4a996b8987598b486b496a495a4ba94ba8461542154a8738673a573a5634263a3726372b46263426532643276a1a861a26142519641a321432121306120 box12415_9_gram12_run64_eq (box12415_9_gram12_run96_eq)))

def box12415_9_gram12 : Tree 12 := .close 100 0x642121306120321064b9b4a996b8987598b486b496a495a4ba94ba8461542154a8738673a573a5634263a3726372b46263426532643276a1a861a26142519641a3214321213061203210a2b691a672858475b264615474538253b24381436372634265327432713276a1a87163514251605143215021213061203210728586b4b38421548253864363424251605165214321502121306120321042b663b46543b243824342516051432150212130321063b4b3846152425143212130321065a92153a57142515031
private theorem box12415_9_gram12_checked : box12415_9_gram12.checkToFrom row12415Orientation.signs (fun _ => false) box12415_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box12415_9_gram12_run (by decide +kernel)

def box12415_9_gram8 : Tree 12 := .split 1 0x8753 1 5 (93553163810495) box12415_9_gram9 box12415_9_gram12
private theorem box12415_9_gram8_checked : box12415_9_gram8.checkToFrom row12415Orientation.signs (fun _ => false) box12415_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box12415_9_gram8_run box12415_9_gram8_left_eq box12415_9_gram8_right_eq box12415_9_gram9_checked box12415_9_gram12_checked

def box12415_9_gram6 : Tree 12 := .split 7 0x2130321021303210213032102153 3 5 (-91904598395779) box12415_9_gram7 box12415_9_gram8
private theorem box12415_9_gram6_checked : box12415_9_gram6.checkToFrom row12415Orientation.signs (fun _ => false) box12415_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box12415_9_gram6_run box12415_9_gram6_left_eq box12415_9_gram6_right_eq box12415_9_gram7_checked box12415_9_gram8_checked

def box12415_9_gram4 : Tree 12 := .split 1 0x4253 1 5 (71560407857695) box12415_9_gram5 box12415_9_gram6
private theorem box12415_9_gram4_checked : box12415_9_gram4.checkToFrom row12415Orientation.signs (fun _ => false) box12415_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box12415_9_gram4_run box12415_9_gram4_left_eq box12415_9_gram4_right_eq box12415_9_gram5_checked box12415_9_gram6_checked

private def box12415_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram3_right.bind (run row12415Orientation.signs 9 0x875353878753538787535387875353878753))).map Grid.toRows)
private def box12415_9_gram13_run0 : Option (Grid 12) := box12415_9_gram13_run0Rows.map Grid.ofRows
private theorem box12415_9_gram13_run0_eq : (box12415_9_gram3_right.bind (run row12415Orientation.signs 9 0x875353878753538787535387875353878753)) = box12415_9_gram13_run0 := by decide +kernel

private theorem box12415_9_gram13_run : box12415_9_gram3_right.bind (run row12415Orientation.signs 9 0x875353878753538787535387875353878753) = box12415_9_gram13_run0 :=
  box12415_9_gram13_run0_eq

def box12415_9_gram13 : Tree 12 := .close 9 0x875353878753538787535387875353878753
private theorem box12415_9_gram13_checked : box12415_9_gram13.checkToFrom row12415Orientation.signs (fun _ => false) box12415_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box12415_9_gram13_run (by decide +kernel)

def box12415_9_gram3 : Tree 12 := .split 3 0x96bab4a9ba94 3 5 (-69042201217824) box12415_9_gram4 box12415_9_gram13
private theorem box12415_9_gram3_checked : box12415_9_gram3.checkToFrom row12415Orientation.signs (fun _ => false) box12415_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box12415_9_gram3_run box12415_9_gram3_left_eq box12415_9_gram3_right_eq box12415_9_gram4_checked box12415_9_gram13_checked

private def box12415_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram2_right.bind (run row12415Orientation.signs 5 0x21303210213032102175))).map Grid.toRows)
private def box12415_9_gram14_run0 : Option (Grid 12) := box12415_9_gram14_run0Rows.map Grid.ofRows
private theorem box12415_9_gram14_run0_eq : (box12415_9_gram2_right.bind (run row12415Orientation.signs 5 0x21303210213032102175)) = box12415_9_gram14_run0 := by decide +kernel

private theorem box12415_9_gram14_run : box12415_9_gram2_right.bind (run row12415Orientation.signs 5 0x21303210213032102175) = box12415_9_gram14_run0 :=
  box12415_9_gram14_run0_eq

private def box12415_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_9_gram14_run0 0 0 3 5 (-69042201217824) false).map Grid.toRows)
private def box12415_9_gram14_left : Option (Grid 12) := box12415_9_gram14_leftRows.map Grid.ofRows
private theorem box12415_9_gram14_left_eq : splitChild? row12415Orientation.signs box12415_9_gram14_run0 0 0 3 5 (-69042201217824) false = box12415_9_gram14_left := by decide +kernel

private def box12415_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_9_gram14_run0 0 0 3 5 (-69042201217824) true).map Grid.toRows)
private def box12415_9_gram14_right : Option (Grid 12) := box12415_9_gram14_rightRows.map Grid.ofRows
private theorem box12415_9_gram14_right_eq : splitChild? row12415Orientation.signs box12415_9_gram14_run0 0 0 3 5 (-69042201217824) true = box12415_9_gram14_right := by decide +kernel

private def box12415_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram14_left.bind (run row12415Orientation.signs 2 0x31202153))).map Grid.toRows)
private def box12415_9_gram15_run0 : Option (Grid 12) := box12415_9_gram15_run0Rows.map Grid.ofRows
private theorem box12415_9_gram15_run0_eq : (box12415_9_gram14_left.bind (run row12415Orientation.signs 2 0x31202153)) = box12415_9_gram15_run0 := by decide +kernel

private theorem box12415_9_gram15_run : box12415_9_gram14_left.bind (run row12415Orientation.signs 2 0x31202153) = box12415_9_gram15_run0 :=
  box12415_9_gram15_run0_eq

def box12415_9_gram15 : Tree 12 := .close 2 0x31202153
private theorem box12415_9_gram15_checked : box12415_9_gram15.checkToFrom row12415Orientation.signs (fun _ => false) box12415_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box12415_9_gram15_run (by decide +kernel)

private def box12415_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_9_gram14_right.bind (run row12415Orientation.signs 25 0x71626142713276a1425121306120321072858253425321536072713251327081213032105387827387538153215353878753))).map Grid.toRows)
private def box12415_9_gram16_run0 : Option (Grid 12) := box12415_9_gram16_run0Rows.map Grid.ofRows
private theorem box12415_9_gram16_run0_eq : (box12415_9_gram14_right.bind (run row12415Orientation.signs 25 0x71626142713276a1425121306120321072858253425321536072713251327081213032105387827387538153215353878753)) = box12415_9_gram16_run0 := by decide +kernel

private theorem box12415_9_gram16_run : box12415_9_gram14_right.bind (run row12415Orientation.signs 25 0x71626142713276a1425121306120321072858253425321536072713251327081213032105387827387538153215353878753) = box12415_9_gram16_run0 :=
  box12415_9_gram16_run0_eq

def box12415_9_gram16 : Tree 12 := .close 25 0x71626142713276a1425121306120321072858253425321536072713251327081213032105387827387538153215353878753
private theorem box12415_9_gram16_checked : box12415_9_gram16.checkToFrom row12415Orientation.signs (fun _ => false) box12415_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box12415_9_gram16_run (by decide +kernel)

def box12415_9_gram14 : Tree 12 := .split 5 0x21303210213032102175 3 5 (-69042201217824) box12415_9_gram15 box12415_9_gram16
private theorem box12415_9_gram14_checked : box12415_9_gram14.checkToFrom row12415Orientation.signs (fun _ => false) box12415_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box12415_9_gram14_run box12415_9_gram14_left_eq box12415_9_gram14_right_eq box12415_9_gram15_checked box12415_9_gram16_checked

def box12415_9_gram2 : Tree 12 := .split 28 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64 1 5 (115545919763295) box12415_9_gram3 box12415_9_gram14
private theorem box12415_9_gram2_checked : box12415_9_gram2.checkToFrom row12415Orientation.signs (fun _ => false) box12415_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12415_9_gram2_run box12415_9_gram2_left_eq box12415_9_gram2_right_eq box12415_9_gram3_checked box12415_9_gram14_checked

def box12415_9_gram0 : Tree 12 := .split 6 0x213061a48143637243813270 3 5 (-114766995573734) box12415_9_gram1 box12415_9_gram2
private theorem box12415_9_gram0_checked : box12415_9_gram0.checkToFrom row12415Orientation.signs (fun _ => false) box12415_9_start = true :=
  Tree.checkToFrom_split_eq box12415_9_gram0_run box12415_9_gram0_left_eq box12415_9_gram0_right_eq box12415_9_gram1_checked box12415_9_gram2_checked

def box12415_9 : CoherenceTree 12 := .box box12415_9_gram0

theorem box12415_9_checked : box12415_9.withAngles row12415Pattern row12415Orientation.signs row12415Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12415Pattern) (s := row12415Orientation.signs) (cuts := row12415Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12415_9_gram0)
    box12415_9_start_eq box12415_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

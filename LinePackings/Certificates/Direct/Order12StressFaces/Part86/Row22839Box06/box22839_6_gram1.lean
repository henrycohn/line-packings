module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box06.Bounds

/-! # Gram checks for row 22839 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram0_left.bind (run row22839Orientation.signs 13 0x5021213032102153213032102153213032102153954121303210))).map Grid.toRows)
private def box22839_6_gram1_run0 : Option (Grid 12) := box22839_6_gram1_run0Rows.map Grid.ofRows
private theorem box22839_6_gram1_run0_eq : (box22839_6_gram0_left.bind (run row22839Orientation.signs 13 0x5021213032102153213032102153213032102153954121303210)) = box22839_6_gram1_run0 := by decide +kernel

private theorem box22839_6_gram1_run : box22839_6_gram0_left.bind (run row22839Orientation.signs 13 0x5021213032102153213032102153213032102153954121303210) = box22839_6_gram1_run0 :=
  box22839_6_gram1_run0_eq

private def box22839_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram1_run0 0 0 4 5 (69984104083915) false).map Grid.toRows)
private def box22839_6_gram1_left : Option (Grid 12) := box22839_6_gram1_leftRows.map Grid.ofRows
private theorem box22839_6_gram1_left_eq : splitChild? row22839Orientation.signs box22839_6_gram1_run0 0 0 4 5 (69984104083915) false = box22839_6_gram1_left := by decide +kernel

private def box22839_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram1_run0 0 0 4 5 (69984104083915) true).map Grid.toRows)
private def box22839_6_gram1_right : Option (Grid 12) := box22839_6_gram1_rightRows.map Grid.ofRows
private theorem box22839_6_gram1_right_eq : splitChild? row22839Orientation.signs box22839_6_gram1_run0 0 0 4 5 (69984104083915) true = box22839_6_gram1_right := by decide +kernel

private def box22839_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram1_left.bind (run row22839Orientation.signs 5 0x50646540a74343515041))).map Grid.toRows)
private def box22839_6_gram2_run0 : Option (Grid 12) := box22839_6_gram2_run0Rows.map Grid.ofRows
private theorem box22839_6_gram2_run0_eq : (box22839_6_gram1_left.bind (run row22839Orientation.signs 5 0x50646540a74343515041)) = box22839_6_gram2_run0 := by decide +kernel

private theorem box22839_6_gram2_run : box22839_6_gram1_left.bind (run row22839Orientation.signs 5 0x50646540a74343515041) = box22839_6_gram2_run0 :=
  box22839_6_gram2_run0_eq

private def box22839_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram2_run0 0 0 0 5 (170589355160721) false).map Grid.toRows)
private def box22839_6_gram2_left : Option (Grid 12) := box22839_6_gram2_leftRows.map Grid.ofRows
private theorem box22839_6_gram2_left_eq : splitChild? row22839Orientation.signs box22839_6_gram2_run0 0 0 0 5 (170589355160721) false = box22839_6_gram2_left := by decide +kernel

private def box22839_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram2_run0 0 0 0 5 (170589355160721) true).map Grid.toRows)
private def box22839_6_gram2_right : Option (Grid 12) := box22839_6_gram2_rightRows.map Grid.ofRows
private theorem box22839_6_gram2_right_eq : splitChild? row22839Orientation.signs box22839_6_gram2_run0 0 0 0 5 (170589355160721) true = box22839_6_gram2_right := by decide +kernel

private def box22839_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram2_left.bind (run row22839Orientation.signs 10 0x54baa5b6a6b5b465a57475327351546065405310))).map Grid.toRows)
private def box22839_6_gram3_run0 : Option (Grid 12) := box22839_6_gram3_run0Rows.map Grid.ofRows
private theorem box22839_6_gram3_run0_eq : (box22839_6_gram2_left.bind (run row22839Orientation.signs 10 0x54baa5b6a6b5b465a57475327351546065405310)) = box22839_6_gram3_run0 := by decide +kernel

private theorem box22839_6_gram3_run : box22839_6_gram2_left.bind (run row22839Orientation.signs 10 0x54baa5b6a6b5b465a57475327351546065405310) = box22839_6_gram3_run0 :=
  box22839_6_gram3_run0_eq

def box22839_6_gram3 : Tree 12 := .close 10 0x54baa5b6a6b5b465a57475327351546065405310
private theorem box22839_6_gram3_checked : box22839_6_gram3.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box22839_6_gram3_run (by decide +kernel)

private def box22839_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram2_right.bind (run row22839Orientation.signs 26 0x21303210215360527532649065403210213032102153605264906540213032102153605264906540213032102153605265405310))).map Grid.toRows)
private def box22839_6_gram4_run0 : Option (Grid 12) := box22839_6_gram4_run0Rows.map Grid.ofRows
private theorem box22839_6_gram4_run0_eq : (box22839_6_gram2_right.bind (run row22839Orientation.signs 26 0x21303210215360527532649065403210213032102153605264906540213032102153605264906540213032102153605265405310)) = box22839_6_gram4_run0 := by decide +kernel

private theorem box22839_6_gram4_run : box22839_6_gram2_right.bind (run row22839Orientation.signs 26 0x21303210215360527532649065403210213032102153605264906540213032102153605264906540213032102153605265405310) = box22839_6_gram4_run0 :=
  box22839_6_gram4_run0_eq

private def box22839_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram4_run0 0 0 4 5 (47252465683394) false).map Grid.toRows)
private def box22839_6_gram4_left : Option (Grid 12) := box22839_6_gram4_leftRows.map Grid.ofRows
private theorem box22839_6_gram4_left_eq : splitChild? row22839Orientation.signs box22839_6_gram4_run0 0 0 4 5 (47252465683394) false = box22839_6_gram4_left := by decide +kernel

private def box22839_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram4_run0 0 0 4 5 (47252465683394) true).map Grid.toRows)
private def box22839_6_gram4_right : Option (Grid 12) := box22839_6_gram4_rightRows.map Grid.ofRows
private theorem box22839_6_gram4_right_eq : splitChild? row22839Orientation.signs box22839_6_gram4_run0 0 0 4 5 (47252465683394) true = box22839_6_gram4_right := by decide +kernel

private def box22839_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram4_left.bind (run row22839Orientation.signs 4 0x54bab465a5746540))).map Grid.toRows)
private def box22839_6_gram5_run0 : Option (Grid 12) := box22839_6_gram5_run0Rows.map Grid.ofRows
private theorem box22839_6_gram5_run0_eq : (box22839_6_gram4_left.bind (run row22839Orientation.signs 4 0x54bab465a5746540)) = box22839_6_gram5_run0 := by decide +kernel

private theorem box22839_6_gram5_run : box22839_6_gram4_left.bind (run row22839Orientation.signs 4 0x54bab465a5746540) = box22839_6_gram5_run0 :=
  box22839_6_gram5_run0_eq

def box22839_6_gram5 : Tree 12 := .close 4 0x54bab465a5746540
private theorem box22839_6_gram5_checked : box22839_6_gram5.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box22839_6_gram5_run (by decide +kernel)

private def box22839_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram4_right.bind (run row22839Orientation.signs 32 0x64b5b4a5a57465ba54baa5b6a6b5b4606540a5b6a6b5b054b0624031a690a5b6b4a54375b465b265a574a054753264906540a5b6a6b5a5747354605275324031a6906490654043757354a054753240314375a57473543210))).map Grid.toRows)
private def box22839_6_gram6_run0 : Option (Grid 12) := box22839_6_gram6_run0Rows.map Grid.ofRows
private theorem box22839_6_gram6_run0_eq : (box22839_6_gram4_right.bind (run row22839Orientation.signs 32 0x64b5b4a5a57465ba54baa5b6a6b5b4606540a5b6a6b5b054b0624031a690a5b6b4a54375b465b265a574a054753264906540a5b6a6b5a5747354605275324031a6906490654043757354a054753240314375a57473543210)) = box22839_6_gram6_run0 := by decide +kernel

private def box22839_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram6_run0.bind (run row22839Orientation.signs 12 0x64b5b4a5a57465ba54baa5b6a6b5b4606540a5b6a6b5b054))).map Grid.toRows)
private def box22839_6_gram6_run32 : Option (Grid 12) := box22839_6_gram6_run32Rows.map Grid.ofRows
private theorem box22839_6_gram6_run32_eq : (box22839_6_gram6_run0.bind (run row22839Orientation.signs 12 0x64b5b4a5a57465ba54baa5b6a6b5b4606540a5b6a6b5b054)) = box22839_6_gram6_run32 := by decide +kernel

private theorem box22839_6_gram6_run : box22839_6_gram4_right.bind (run row22839Orientation.signs 44 0x64b5b4a5a57465ba54baa5b6a6b5b4606540a5b6a6b5b054b0624031a690a5b6b4a54375b465b265a574a054753264906540a5b6a6b5a5747354605275324031a6906490654043757354a054753240314375a57473543210) = box22839_6_gram6_run32 :=
  run_from_eq row22839Orientation.signs 32 12 0x64b5b4a5a57465ba54baa5b6a6b5b4606540a5b6a6b5b054b0624031a690a5b6b4a54375b465b265a574a054753264906540a5b6a6b5a5747354605275324031a6906490654043757354a054753240314375a57473543210 box22839_6_gram6_run0_eq (box22839_6_gram6_run32_eq)

def box22839_6_gram6 : Tree 12 := .close 44 0x64b5b4a5a57465ba54baa5b6a6b5b4606540a5b6a6b5b054b0624031a690a5b6b4a54375b465b265a574a054753264906540a5b6a6b5a5747354605275324031a6906490654043757354a054753240314375a57473543210
private theorem box22839_6_gram6_checked : box22839_6_gram6.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box22839_6_gram6_run (by decide +kernel)

def box22839_6_gram4 : Tree 12 := .split 26 0x21303210215360527532649065403210213032102153605264906540213032102153605264906540213032102153605265405310 4 5 (47252465683394) box22839_6_gram5 box22839_6_gram6
private theorem box22839_6_gram4_checked : box22839_6_gram4.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box22839_6_gram4_run box22839_6_gram4_left_eq box22839_6_gram4_right_eq box22839_6_gram5_checked box22839_6_gram6_checked

def box22839_6_gram2 : Tree 12 := .split 5 0x50646540a74343515041 0 5 (170589355160721) box22839_6_gram3 box22839_6_gram4
private theorem box22839_6_gram2_checked : box22839_6_gram2.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box22839_6_gram2_run box22839_6_gram2_left_eq box22839_6_gram2_right_eq box22839_6_gram3_checked box22839_6_gram4_checked

private theorem box22839_6_gram7_run : box22839_6_gram1_right.bind (run row22839Orientation.signs 0 0x0) = box22839_6_gram1_right :=
  run_from_zero row22839Orientation.signs 0 box22839_6_gram1_right

private def box22839_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram1_right 0 0 0 5 (163466032778168) false).map Grid.toRows)
private def box22839_6_gram7_left : Option (Grid 12) := box22839_6_gram7_leftRows.map Grid.ofRows
private theorem box22839_6_gram7_left_eq : splitChild? row22839Orientation.signs box22839_6_gram1_right 0 0 0 5 (163466032778168) false = box22839_6_gram7_left := by decide +kernel

private def box22839_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram1_right 0 0 0 5 (163466032778168) true).map Grid.toRows)
private def box22839_6_gram7_right : Option (Grid 12) := box22839_6_gram7_rightRows.map Grid.ofRows
private theorem box22839_6_gram7_right_eq : splitChild? row22839Orientation.signs box22839_6_gram1_right 0 0 0 5 (163466032778168) true = box22839_6_gram7_right := by decide +kernel

private def box22839_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram7_left.bind (run row22839Orientation.signs 32 0x65baa587a5b6a6b5a674a574a743764275327351435185314231649042606540213053103210a587a743605275327351435140515021649021502130532032106052502121506540))).map Grid.toRows)
private def box22839_6_gram8_run0 : Option (Grid 12) := box22839_6_gram8_run0Rows.map Grid.ofRows
private theorem box22839_6_gram8_run0_eq : (box22839_6_gram7_left.bind (run row22839Orientation.signs 32 0x65baa587a5b6a6b5a674a574a743764275327351435185314231649042606540213053103210a587a743605275327351435140515021649021502130532032106052502121506540)) = box22839_6_gram8_run0 := by decide +kernel

private def box22839_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram8_run0.bind (run row22839Orientation.signs 4 0x65baa587a5b6a6b5))).map Grid.toRows)
private def box22839_6_gram8_run32 : Option (Grid 12) := box22839_6_gram8_run32Rows.map Grid.ofRows
private theorem box22839_6_gram8_run32_eq : (box22839_6_gram8_run0.bind (run row22839Orientation.signs 4 0x65baa587a5b6a6b5)) = box22839_6_gram8_run32 := by decide +kernel

private theorem box22839_6_gram8_run : box22839_6_gram7_left.bind (run row22839Orientation.signs 36 0x65baa587a5b6a6b5a674a574a743764275327351435185314231649042606540213053103210a587a743605275327351435140515021649021502130532032106052502121506540) = box22839_6_gram8_run32 :=
  run_from_eq row22839Orientation.signs 32 4 0x65baa587a5b6a6b5a674a574a743764275327351435185314231649042606540213053103210a587a743605275327351435140515021649021502130532032106052502121506540 box22839_6_gram8_run0_eq (box22839_6_gram8_run32_eq)

def box22839_6_gram8 : Tree 12 := .close 36 0x65baa587a5b6a6b5a674a574a743764275327351435185314231649042606540213053103210a587a743605275327351435140515021649021502130532032106052502121506540
private theorem box22839_6_gram8_checked : box22839_6_gram8.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box22839_6_gram8_run (by decide +kernel)

private def box22839_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram7_right.bind (run row22839Orientation.signs 9 0x2130321021303210b3962153635265405310))).map Grid.toRows)
private def box22839_6_gram9_run0 : Option (Grid 12) := box22839_6_gram9_run0Rows.map Grid.ofRows
private theorem box22839_6_gram9_run0_eq : (box22839_6_gram7_right.bind (run row22839Orientation.signs 9 0x2130321021303210b3962153635265405310)) = box22839_6_gram9_run0 := by decide +kernel

private theorem box22839_6_gram9_run : box22839_6_gram7_right.bind (run row22839Orientation.signs 9 0x2130321021303210b3962153635265405310) = box22839_6_gram9_run0 :=
  box22839_6_gram9_run0_eq

private def box22839_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram9_run0 0 0 4 5 (92715742484436) false).map Grid.toRows)
private def box22839_6_gram9_left : Option (Grid 12) := box22839_6_gram9_leftRows.map Grid.ofRows
private theorem box22839_6_gram9_left_eq : splitChild? row22839Orientation.signs box22839_6_gram9_run0 0 0 4 5 (92715742484436) false = box22839_6_gram9_left := by decide +kernel

private def box22839_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram9_run0 0 0 4 5 (92715742484436) true).map Grid.toRows)
private def box22839_6_gram9_right : Option (Grid 12) := box22839_6_gram9_rightRows.map Grid.ofRows
private theorem box22839_6_gram9_right_eq : splitChild? row22839Orientation.signs box22839_6_gram9_run0 0 0 4 5 (92715742484436) true = box22839_6_gram9_right := by decide +kernel

private def box22839_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram9_left.bind (run row22839Orientation.signs 4 0x6490a74343514051))).map Grid.toRows)
private def box22839_6_gram10_run0 : Option (Grid 12) := box22839_6_gram10_run0Rows.map Grid.ofRows
private theorem box22839_6_gram10_run0_eq : (box22839_6_gram9_left.bind (run row22839Orientation.signs 4 0x6490a74343514051)) = box22839_6_gram10_run0 := by decide +kernel

private theorem box22839_6_gram10_run : box22839_6_gram9_left.bind (run row22839Orientation.signs 4 0x6490a74343514051) = box22839_6_gram10_run0 :=
  box22839_6_gram10_run0_eq

private def box22839_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram10_run0 0 0 0 5 (184919983632605) false).map Grid.toRows)
private def box22839_6_gram10_left : Option (Grid 12) := box22839_6_gram10_leftRows.map Grid.ofRows
private theorem box22839_6_gram10_left_eq : splitChild? row22839Orientation.signs box22839_6_gram10_run0 0 0 0 5 (184919983632605) false = box22839_6_gram10_left := by decide +kernel

private def box22839_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram10_run0 0 0 0 5 (184919983632605) true).map Grid.toRows)
private def box22839_6_gram10_right : Option (Grid 12) := box22839_6_gram10_rightRows.map Grid.ofRows
private theorem box22839_6_gram10_right_eq : splitChild? row22839Orientation.signs box22839_6_gram10_run0 0 0 0 5 (184919983632605) true = box22839_6_gram10_right := by decide +kernel

private def box22839_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram10_left.bind (run row22839Orientation.signs 32 0x40b6b0a6a6b5b4a5b0a4a674a574a0647654b054a05476427532425140514260321054baa6b5b465a574b05275326490654021303210b265a7436052735143514051215065405310))).map Grid.toRows)
private def box22839_6_gram11_run0 : Option (Grid 12) := box22839_6_gram11_run0Rows.map Grid.ofRows
private theorem box22839_6_gram11_run0_eq : (box22839_6_gram10_left.bind (run row22839Orientation.signs 32 0x40b6b0a6a6b5b4a5b0a4a674a574a0647654b054a05476427532425140514260321054baa6b5b465a574b05275326490654021303210b265a7436052735143514051215065405310)) = box22839_6_gram11_run0 := by decide +kernel

private def box22839_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram11_run0.bind (run row22839Orientation.signs 4 0x40b6b0a6a6b5b4a5))).map Grid.toRows)
private def box22839_6_gram11_run32 : Option (Grid 12) := box22839_6_gram11_run32Rows.map Grid.ofRows
private theorem box22839_6_gram11_run32_eq : (box22839_6_gram11_run0.bind (run row22839Orientation.signs 4 0x40b6b0a6a6b5b4a5)) = box22839_6_gram11_run32 := by decide +kernel

private theorem box22839_6_gram11_run : box22839_6_gram10_left.bind (run row22839Orientation.signs 36 0x40b6b0a6a6b5b4a5b0a4a674a574a0647654b054a05476427532425140514260321054baa6b5b465a574b05275326490654021303210b265a7436052735143514051215065405310) = box22839_6_gram11_run32 :=
  run_from_eq row22839Orientation.signs 32 4 0x40b6b0a6a6b5b4a5b0a4a674a574a0647654b054a05476427532425140514260321054baa6b5b465a574b05275326490654021303210b265a7436052735143514051215065405310 box22839_6_gram11_run0_eq (box22839_6_gram11_run32_eq)

def box22839_6_gram11 : Tree 12 := .close 36 0x40b6b0a6a6b5b4a5b0a4a674a574a0647654b054a05476427532425140514260321054baa6b5b465a574b05275326490654021303210b265a7436052735143514051215065405310
private theorem box22839_6_gram11_checked : box22839_6_gram11.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box22839_6_gram11_run (by decide +kernel)

private def box22839_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram10_right.bind (run row22839Orientation.signs 16 0x753264903210a574a57321536052753265403210a35421534351405121505310))).map Grid.toRows)
private def box22839_6_gram12_run0 : Option (Grid 12) := box22839_6_gram12_run0Rows.map Grid.ofRows
private theorem box22839_6_gram12_run0_eq : (box22839_6_gram10_right.bind (run row22839Orientation.signs 16 0x753264903210a574a57321536052753265403210a35421534351405121505310)) = box22839_6_gram12_run0 := by decide +kernel

private theorem box22839_6_gram12_run : box22839_6_gram10_right.bind (run row22839Orientation.signs 16 0x753264903210a574a57321536052753265403210a35421534351405121505310) = box22839_6_gram12_run0 :=
  box22839_6_gram12_run0_eq

private def box22839_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram12_run0 0 0 4 5 (81349923284175) false).map Grid.toRows)
private def box22839_6_gram12_left : Option (Grid 12) := box22839_6_gram12_leftRows.map Grid.ofRows
private theorem box22839_6_gram12_left_eq : splitChild? row22839Orientation.signs box22839_6_gram12_run0 0 0 4 5 (81349923284175) false = box22839_6_gram12_left := by decide +kernel

private def box22839_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram12_run0 0 0 4 5 (81349923284175) true).map Grid.toRows)
private def box22839_6_gram12_right : Option (Grid 12) := box22839_6_gram12_rightRows.map Grid.ofRows
private theorem box22839_6_gram12_right_eq : splitChild? row22839Orientation.signs box22839_6_gram12_run0 0 0 4 5 (81349923284175) true = box22839_6_gram12_right := by decide +kernel

private def box22839_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram12_left.bind (run row22839Orientation.signs 16 0x54baa5b6a6b5b465a57475326490a64065407354a054a7436052435140516540))).map Grid.toRows)
private def box22839_6_gram13_run0 : Option (Grid 12) := box22839_6_gram13_run0Rows.map Grid.ofRows
private theorem box22839_6_gram13_run0_eq : (box22839_6_gram12_left.bind (run row22839Orientation.signs 16 0x54baa5b6a6b5b465a57475326490a64065407354a054a7436052435140516540)) = box22839_6_gram13_run0 := by decide +kernel

private theorem box22839_6_gram13_run : box22839_6_gram12_left.bind (run row22839Orientation.signs 16 0x54baa5b6a6b5b465a57475326490a64065407354a054a7436052435140516540) = box22839_6_gram13_run0 :=
  box22839_6_gram13_run0_eq

def box22839_6_gram13 : Tree 12 := .close 16 0x54baa5b6a6b5b465a57475326490a64065407354a054a7436052435140516540
private theorem box22839_6_gram13_checked : box22839_6_gram13.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box22839_6_gram13_run (by decide +kernel)

private def box22839_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram12_right.bind (run row22839Orientation.signs 23 0xb4a5b465a564a654645065baa5b6a6b5a574a754a6406540a5b6a6b5a0546052a6406540a574a054605240516540))).map Grid.toRows)
private def box22839_6_gram14_run0 : Option (Grid 12) := box22839_6_gram14_run0Rows.map Grid.ofRows
private theorem box22839_6_gram14_run0_eq : (box22839_6_gram12_right.bind (run row22839Orientation.signs 23 0xb4a5b465a564a654645065baa5b6a6b5a574a754a6406540a5b6a6b5a0546052a6406540a574a054605240516540)) = box22839_6_gram14_run0 := by decide +kernel

private theorem box22839_6_gram14_run : box22839_6_gram12_right.bind (run row22839Orientation.signs 23 0xb4a5b465a564a654645065baa5b6a6b5a574a754a6406540a5b6a6b5a0546052a6406540a574a054605240516540) = box22839_6_gram14_run0 :=
  box22839_6_gram14_run0_eq

def box22839_6_gram14 : Tree 12 := .close 23 0xb4a5b465a564a654645065baa5b6a6b5a574a754a6406540a5b6a6b5a0546052a6406540a574a054605240516540
private theorem box22839_6_gram14_checked : box22839_6_gram14.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box22839_6_gram14_run (by decide +kernel)

def box22839_6_gram12 : Tree 12 := .split 16 0x753264903210a574a57321536052753265403210a35421534351405121505310 4 5 (81349923284175) box22839_6_gram13 box22839_6_gram14
private theorem box22839_6_gram12_checked : box22839_6_gram12.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box22839_6_gram12_run box22839_6_gram12_left_eq box22839_6_gram12_right_eq box22839_6_gram13_checked box22839_6_gram14_checked

def box22839_6_gram10 : Tree 12 := .split 4 0x6490a74343514051 0 5 (184919983632605) box22839_6_gram11 box22839_6_gram12
private theorem box22839_6_gram10_checked : box22839_6_gram10.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box22839_6_gram10_run box22839_6_gram10_left_eq box22839_6_gram10_right_eq box22839_6_gram11_checked box22839_6_gram12_checked

private def box22839_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram9_right.bind (run row22839Orientation.signs 2 0x64904051))).map Grid.toRows)
private def box22839_6_gram15_run0 : Option (Grid 12) := box22839_6_gram15_run0Rows.map Grid.ofRows
private theorem box22839_6_gram15_run0_eq : (box22839_6_gram9_right.bind (run row22839Orientation.signs 2 0x64904051)) = box22839_6_gram15_run0 := by decide +kernel

private theorem box22839_6_gram15_run : box22839_6_gram9_right.bind (run row22839Orientation.signs 2 0x64904051) = box22839_6_gram15_run0 :=
  box22839_6_gram15_run0_eq

private def box22839_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram15_run0 0 0 0 5 (184919983632605) false).map Grid.toRows)
private def box22839_6_gram15_left : Option (Grid 12) := box22839_6_gram15_leftRows.map Grid.ofRows
private theorem box22839_6_gram15_left_eq : splitChild? row22839Orientation.signs box22839_6_gram15_run0 0 0 0 5 (184919983632605) false = box22839_6_gram15_left := by decide +kernel

private def box22839_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram15_run0 0 0 0 5 (184919983632605) true).map Grid.toRows)
private def box22839_6_gram15_right : Option (Grid 12) := box22839_6_gram15_rightRows.map Grid.ofRows
private theorem box22839_6_gram15_right_eq : splitChild? row22839Orientation.signs box22839_6_gram15_run0 0 0 0 5 (184919983632605) true = box22839_6_gram15_right := by decide +kernel

private def box22839_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram15_left.bind (run row22839Orientation.signs 32 0xb4a5b4858475b8a4a5848574b8548541b46084ba54bab4a88475a5748574b854b05460527532857140518541b4606540321084ba54ba8475a574b8547154b05421536052753240516490b46065402130321084ba54ba8475a574b854b05421536052753285716490b46065402130321084baa587b8958475a7847154b05421536052753285716490b960b46065402130321084bab8957154b054605275326490b960b460654021303210b9a6b065b054b062605264909540654021303210b2656052735140518531215065405310))).map Grid.toRows)
private def box22839_6_gram16_run0 : Option (Grid 12) := box22839_6_gram16_run0Rows.map Grid.ofRows
private theorem box22839_6_gram16_run0_eq : (box22839_6_gram15_left.bind (run row22839Orientation.signs 32 0xb4a5b4858475b8a4a5848574b8548541b46084ba54bab4a88475a5748574b854b05460527532857140518541b4606540321084ba54ba8475a574b8547154b05421536052753240516490b46065402130321084ba54ba8475a574b854b05421536052753285716490b46065402130321084baa587b8958475a7847154b05421536052753285716490b960b46065402130321084bab8957154b054605275326490b960b460654021303210b9a6b065b054b062605264909540654021303210b2656052735140518531215065405310)) = box22839_6_gram16_run0 := by decide +kernel

private def box22839_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram16_run0.bind (run row22839Orientation.signs 32 0xb4a5b4858475b8a4a5848574b8548541b46084ba54bab4a88475a5748574b854b05460527532857140518541b4606540321084ba54ba8475a574b8547154b05421536052753240516490b46065402130321084ba54ba8475a574b854b05421536052753285716490b46065402130321084baa587b8958475a7847154b05421536052753285716490b960b4606540))).map Grid.toRows)
private def box22839_6_gram16_run32 : Option (Grid 12) := box22839_6_gram16_run32Rows.map Grid.ofRows
private theorem box22839_6_gram16_run32_eq : (box22839_6_gram16_run0.bind (run row22839Orientation.signs 32 0xb4a5b4858475b8a4a5848574b8548541b46084ba54bab4a88475a5748574b854b05460527532857140518541b4606540321084ba54ba8475a574b8547154b05421536052753240516490b46065402130321084ba54ba8475a574b854b05421536052753285716490b46065402130321084baa587b8958475a7847154b05421536052753285716490b960b4606540)) = box22839_6_gram16_run32 := by decide +kernel

private def box22839_6_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram16_run32.bind (run row22839Orientation.signs 32 0xb4a5b4858475b8a4a5848574b8548541b46084ba54bab4a88475a5748574b854b05460527532857140518541b4606540321084ba54ba8475a574b8547154b05421536052753240516490b4606540))).map Grid.toRows)
private def box22839_6_gram16_run64 : Option (Grid 12) := box22839_6_gram16_run64Rows.map Grid.ofRows
private theorem box22839_6_gram16_run64_eq : (box22839_6_gram16_run32.bind (run row22839Orientation.signs 32 0xb4a5b4858475b8a4a5848574b8548541b46084ba54bab4a88475a5748574b854b05460527532857140518541b4606540321084ba54ba8475a574b8547154b05421536052753240516490b4606540)) = box22839_6_gram16_run64 := by decide +kernel

private def box22839_6_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram16_run64.bind (run row22839Orientation.signs 7 0xb4a5b4858475b8a4a5848574b854))).map Grid.toRows)
private def box22839_6_gram16_run96 : Option (Grid 12) := box22839_6_gram16_run96Rows.map Grid.ofRows
private theorem box22839_6_gram16_run96_eq : (box22839_6_gram16_run64.bind (run row22839Orientation.signs 7 0xb4a5b4858475b8a4a5848574b854)) = box22839_6_gram16_run96 := by decide +kernel

private theorem box22839_6_gram16_run : box22839_6_gram15_left.bind (run row22839Orientation.signs 103 0xb4a5b4858475b8a4a5848574b8548541b46084ba54bab4a88475a5748574b854b05460527532857140518541b4606540321084ba54ba8475a574b8547154b05421536052753240516490b46065402130321084ba54ba8475a574b854b05421536052753285716490b46065402130321084baa587b8958475a7847154b05421536052753285716490b960b46065402130321084bab8957154b054605275326490b960b460654021303210b9a6b065b054b062605264909540654021303210b2656052735140518531215065405310) = box22839_6_gram16_run96 :=
  run_from_eq row22839Orientation.signs 32 71 0xb4a5b4858475b8a4a5848574b8548541b46084ba54bab4a88475a5748574b854b05460527532857140518541b4606540321084ba54ba8475a574b8547154b05421536052753240516490b46065402130321084ba54ba8475a574b854b05421536052753285716490b46065402130321084baa587b8958475a7847154b05421536052753285716490b960b46065402130321084bab8957154b054605275326490b960b460654021303210b9a6b065b054b062605264909540654021303210b2656052735140518531215065405310 box22839_6_gram16_run0_eq (run_from_eq row22839Orientation.signs 32 39 0xb4a5b4858475b8a4a5848574b8548541b46084ba54bab4a88475a5748574b854b05460527532857140518541b4606540321084ba54ba8475a574b8547154b05421536052753240516490b46065402130321084ba54ba8475a574b854b05421536052753285716490b46065402130321084baa587b8958475a7847154b05421536052753285716490b960b4606540 box22839_6_gram16_run32_eq (run_from_eq row22839Orientation.signs 32 7 0xb4a5b4858475b8a4a5848574b8548541b46084ba54bab4a88475a5748574b854b05460527532857140518541b4606540321084ba54ba8475a574b8547154b05421536052753240516490b4606540 box22839_6_gram16_run64_eq (box22839_6_gram16_run96_eq)))

def box22839_6_gram16 : Tree 12 := .close 103 0xb4a5b4858475b8a4a5848574b8548541b46084ba54bab4a88475a5748574b854b05460527532857140518541b4606540321084ba54ba8475a574b8547154b05421536052753240516490b46065402130321084ba54ba8475a574b854b05421536052753285716490b46065402130321084baa587b8958475a7847154b05421536052753285716490b960b46065402130321084bab8957154b054605275326490b960b460654021303210b9a6b065b054b062605264909540654021303210b2656052735140518531215065405310
private theorem box22839_6_gram16_checked : box22839_6_gram16.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box22839_6_gram16_run (by decide +kernel)

private def box22839_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram15_right.bind (run row22839Orientation.signs 1 0x5310))).map Grid.toRows)
private def box22839_6_gram17_run0 : Option (Grid 12) := box22839_6_gram17_run0Rows.map Grid.ofRows
private theorem box22839_6_gram17_run0_eq : (box22839_6_gram15_right.bind (run row22839Orientation.signs 1 0x5310)) = box22839_6_gram17_run0 := by decide +kernel

private theorem box22839_6_gram17_run : box22839_6_gram15_right.bind (run row22839Orientation.signs 1 0x5310) = box22839_6_gram17_run0 :=
  box22839_6_gram17_run0_eq

private def box22839_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram17_run0 0 0 4 5 (104081561684697) false).map Grid.toRows)
private def box22839_6_gram17_left : Option (Grid 12) := box22839_6_gram17_leftRows.map Grid.ofRows
private theorem box22839_6_gram17_left_eq : splitChild? row22839Orientation.signs box22839_6_gram17_run0 0 0 4 5 (104081561684697) false = box22839_6_gram17_left := by decide +kernel

private def box22839_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram17_run0 0 0 4 5 (104081561684697) true).map Grid.toRows)
private def box22839_6_gram17_right : Option (Grid 12) := box22839_6_gram17_rightRows.map Grid.ofRows
private theorem box22839_6_gram17_right_eq : splitChild? row22839Orientation.signs box22839_6_gram17_run0 0 0 4 5 (104081561684697) true = box22839_6_gram17_right := by decide +kernel

private def box22839_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram17_left.bind (run row22839Orientation.signs 4 0x8571a35471544351))).map Grid.toRows)
private def box22839_6_gram18_run0 : Option (Grid 12) := box22839_6_gram18_run0Rows.map Grid.ofRows
private theorem box22839_6_gram18_run0_eq : (box22839_6_gram17_left.bind (run row22839Orientation.signs 4 0x8571a35471544351)) = box22839_6_gram18_run0 := by decide +kernel

private theorem box22839_6_gram18_run : box22839_6_gram17_left.bind (run row22839Orientation.signs 4 0x8571a35471544351) = box22839_6_gram18_run0 :=
  box22839_6_gram18_run0_eq

private def box22839_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram18_run0 0 0 0 5 (195646959059824) false).map Grid.toRows)
private def box22839_6_gram18_left : Option (Grid 12) := box22839_6_gram18_leftRows.map Grid.ofRows
private theorem box22839_6_gram18_left_eq : splitChild? row22839Orientation.signs box22839_6_gram18_run0 0 0 0 5 (195646959059824) false = box22839_6_gram18_left := by decide +kernel

private def box22839_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram18_run0 0 0 0 5 (195646959059824) true).map Grid.toRows)
private def box22839_6_gram18_right : Option (Grid 12) := box22839_6_gram18_rightRows.map Grid.ofRows
private theorem box22839_6_gram18_right_eq : splitChild? row22839Orientation.signs box22839_6_gram18_run0 0 0 0 5 (195646959059824) true = box22839_6_gram18_right := by decide +kernel

private def box22839_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram18_left.bind (run row22839Orientation.signs 30 0xb4a5b465a574a754654065baa5b6a6b5a674a574764275326490425065403210a587a5734253a7436052753273514351405185313250215065405310))).map Grid.toRows)
private def box22839_6_gram19_run0 : Option (Grid 12) := box22839_6_gram19_run0Rows.map Grid.ofRows
private theorem box22839_6_gram19_run0_eq : (box22839_6_gram18_left.bind (run row22839Orientation.signs 30 0xb4a5b465a574a754654065baa5b6a6b5a674a574764275326490425065403210a587a5734253a7436052753273514351405185313250215065405310)) = box22839_6_gram19_run0 := by decide +kernel

private theorem box22839_6_gram19_run : box22839_6_gram18_left.bind (run row22839Orientation.signs 30 0xb4a5b465a574a754654065baa5b6a6b5a674a574764275326490425065403210a587a5734253a7436052753273514351405185313250215065405310) = box22839_6_gram19_run0 :=
  box22839_6_gram19_run0_eq

def box22839_6_gram19 : Tree 12 := .close 30 0xb4a5b465a574a754654065baa5b6a6b5a674a574764275326490425065403210a587a5734253a7436052753273514351405185313250215065405310
private theorem box22839_6_gram19_checked : box22839_6_gram19.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box22839_6_gram19_run (by decide +kernel)

private def box22839_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram18_right.bind (run row22839Orientation.signs 32 0x548384bab895857498a38541b960b46084bab895a354b05498a3b960b460b054b0626490b460b9a6b265b054b06260526540b265605264906540605295406540435140515310))).map Grid.toRows)
private def box22839_6_gram20_run0 : Option (Grid 12) := box22839_6_gram20_run0Rows.map Grid.ofRows
private theorem box22839_6_gram20_run0_eq : (box22839_6_gram18_right.bind (run row22839Orientation.signs 32 0x548384bab895857498a38541b960b46084bab895a354b05498a3b960b460b054b0626490b460b9a6b265b054b06260526540b265605264906540605295406540435140515310)) = box22839_6_gram20_run0 := by decide +kernel

private def box22839_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram20_run0.bind (run row22839Orientation.signs 3 0x548384bab895))).map Grid.toRows)
private def box22839_6_gram20_run32 : Option (Grid 12) := box22839_6_gram20_run32Rows.map Grid.ofRows
private theorem box22839_6_gram20_run32_eq : (box22839_6_gram20_run0.bind (run row22839Orientation.signs 3 0x548384bab895)) = box22839_6_gram20_run32 := by decide +kernel

private theorem box22839_6_gram20_run : box22839_6_gram18_right.bind (run row22839Orientation.signs 35 0x548384bab895857498a38541b960b46084bab895a354b05498a3b960b460b054b0626490b460b9a6b265b054b06260526540b265605264906540605295406540435140515310) = box22839_6_gram20_run32 :=
  run_from_eq row22839Orientation.signs 32 3 0x548384bab895857498a38541b960b46084bab895a354b05498a3b960b460b054b0626490b460b9a6b265b054b06260526540b265605264906540605295406540435140515310 box22839_6_gram20_run0_eq (box22839_6_gram20_run32_eq)

def box22839_6_gram20 : Tree 12 := .close 35 0x548384bab895857498a38541b960b46084bab895a354b05498a3b960b460b054b0626490b460b9a6b265b054b06260526540b265605264906540605295406540435140515310
private theorem box22839_6_gram20_checked : box22839_6_gram20.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box22839_6_gram20_run (by decide +kernel)

def box22839_6_gram18 : Tree 12 := .split 4 0x8571a35471544351 0 5 (195646959059824) box22839_6_gram19 box22839_6_gram20
private theorem box22839_6_gram18_checked : box22839_6_gram18.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box22839_6_gram18_run box22839_6_gram18_left_eq box22839_6_gram18_right_eq box22839_6_gram19_checked box22839_6_gram20_checked

private def box22839_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram17_right.bind (run row22839Orientation.signs 1 0x4051))).map Grid.toRows)
private def box22839_6_gram21_run0 : Option (Grid 12) := box22839_6_gram21_run0Rows.map Grid.ofRows
private theorem box22839_6_gram21_run0_eq : (box22839_6_gram17_right.bind (run row22839Orientation.signs 1 0x4051)) = box22839_6_gram21_run0 := by decide +kernel

private theorem box22839_6_gram21_run : box22839_6_gram17_right.bind (run row22839Orientation.signs 1 0x4051) = box22839_6_gram21_run0 :=
  box22839_6_gram21_run0_eq

private def box22839_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram21_run0 0 0 0 5 (195646959059824) false).map Grid.toRows)
private def box22839_6_gram21_left : Option (Grid 12) := box22839_6_gram21_leftRows.map Grid.ofRows
private theorem box22839_6_gram21_left_eq : splitChild? row22839Orientation.signs box22839_6_gram21_run0 0 0 0 5 (195646959059824) false = box22839_6_gram21_left := by decide +kernel

private def box22839_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram21_run0 0 0 0 5 (195646959059824) true).map Grid.toRows)
private def box22839_6_gram21_right : Option (Grid 12) := box22839_6_gram21_rightRows.map Grid.ofRows
private theorem box22839_6_gram21_right_eq : splitChild? row22839Orientation.signs box22839_6_gram21_run0 0 0 0 5 (195646959059824) true = box22839_6_gram21_right := by decide +kernel

private def box22839_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram21_left.bind (run row22839Orientation.signs 32 0xb4858475b8a48574b85485438541b46084bab895b054985360528571b960b4606540b9a684757154b054b06260527532649095406540b26560527351435140518531325065405310))).map Grid.toRows)
private def box22839_6_gram22_run0 : Option (Grid 12) := box22839_6_gram22_run0Rows.map Grid.ofRows
private theorem box22839_6_gram22_run0_eq : (box22839_6_gram21_left.bind (run row22839Orientation.signs 32 0xb4858475b8a48574b85485438541b46084bab895b054985360528571b960b4606540b9a684757154b054b06260527532649095406540b26560527351435140518531325065405310)) = box22839_6_gram22_run0 := by decide +kernel

private def box22839_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram22_run0.bind (run row22839Orientation.signs 4 0xb4858475b8a48574))).map Grid.toRows)
private def box22839_6_gram22_run32 : Option (Grid 12) := box22839_6_gram22_run32Rows.map Grid.ofRows
private theorem box22839_6_gram22_run32_eq : (box22839_6_gram22_run0.bind (run row22839Orientation.signs 4 0xb4858475b8a48574)) = box22839_6_gram22_run32 := by decide +kernel

private theorem box22839_6_gram22_run : box22839_6_gram21_left.bind (run row22839Orientation.signs 36 0xb4858475b8a48574b85485438541b46084bab895b054985360528571b960b4606540b9a684757154b054b06260527532649095406540b26560527351435140518531325065405310) = box22839_6_gram22_run32 :=
  run_from_eq row22839Orientation.signs 32 4 0xb4858475b8a48574b85485438541b46084bab895b054985360528571b960b4606540b9a684757154b054b06260527532649095406540b26560527351435140518531325065405310 box22839_6_gram22_run0_eq (box22839_6_gram22_run32_eq)

def box22839_6_gram22 : Tree 12 := .close 36 0xb4858475b8a48574b85485438541b46084bab895b054985360528571b960b4606540b9a684757154b054b06260527532649095406540b26560527351435140518531325065405310
private theorem box22839_6_gram22_checked : box22839_6_gram22.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box22839_6_gram22_run (by decide +kernel)

private def box22839_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram21_right.bind (run row22839Orientation.signs 2 0x32505310))).map Grid.toRows)
private def box22839_6_gram23_run0 : Option (Grid 12) := box22839_6_gram23_run0Rows.map Grid.ofRows
private theorem box22839_6_gram23_run0_eq : (box22839_6_gram21_right.bind (run row22839Orientation.signs 2 0x32505310)) = box22839_6_gram23_run0 := by decide +kernel

private theorem box22839_6_gram23_run : box22839_6_gram21_right.bind (run row22839Orientation.signs 2 0x32505310) = box22839_6_gram23_run0 :=
  box22839_6_gram23_run0_eq

private def box22839_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram23_run0 0 0 4 5 (109764471284827) false).map Grid.toRows)
private def box22839_6_gram23_left : Option (Grid 12) := box22839_6_gram23_leftRows.map Grid.ofRows
private theorem box22839_6_gram23_left_eq : splitChild? row22839Orientation.signs box22839_6_gram23_run0 0 0 4 5 (109764471284827) false = box22839_6_gram23_left := by decide +kernel

private def box22839_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram23_run0 0 0 4 5 (109764471284827) true).map Grid.toRows)
private def box22839_6_gram23_right : Option (Grid 12) := box22839_6_gram23_rightRows.map Grid.ofRows
private theorem box22839_6_gram23_right_eq : splitChild? row22839Orientation.signs box22839_6_gram23_run0 0 0 4 5 (109764471284827) true = box22839_6_gram23_right := by decide +kernel

private def box22839_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram23_left.bind (run row22839Orientation.signs 10 0xa354a532a274a1544253a743a243435140514250))).map Grid.toRows)
private def box22839_6_gram24_run0 : Option (Grid 12) := box22839_6_gram24_run0Rows.map Grid.ofRows
private theorem box22839_6_gram24_run0_eq : (box22839_6_gram23_left.bind (run row22839Orientation.signs 10 0xa354a532a274a1544253a743a243435140514250)) = box22839_6_gram24_run0 := by decide +kernel

private theorem box22839_6_gram24_run : box22839_6_gram23_left.bind (run row22839Orientation.signs 10 0xa354a532a274a1544253a743a243435140514250) = box22839_6_gram24_run0 :=
  box22839_6_gram24_run0_eq

private def box22839_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram24_run0 0 0 0 5 (201010446773433) false).map Grid.toRows)
private def box22839_6_gram24_left : Option (Grid 12) := box22839_6_gram24_leftRows.map Grid.ofRows
private theorem box22839_6_gram24_left_eq : splitChild? row22839Orientation.signs box22839_6_gram24_run0 0 0 0 5 (201010446773433) false = box22839_6_gram24_left := by decide +kernel

private def box22839_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram24_run0 0 0 0 5 (201010446773433) true).map Grid.toRows)
private def box22839_6_gram24_right : Option (Grid 12) := box22839_6_gram24_rightRows.map Grid.ofRows
private theorem box22839_6_gram24_right_eq : splitChild? row22839Orientation.signs box22839_6_gram24_run0 0 0 0 5 (201010446773433) true = box22839_6_gram24_right := by decide +kernel

private def box22839_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram24_left.bind (run row22839Orientation.signs 30 0x65baa5b6a6b5a674a5747642a732a53275327321649042506540a2403210a3547354a054a0436052a532753243514051a24142503250215065405310))).map Grid.toRows)
private def box22839_6_gram25_run0 : Option (Grid 12) := box22839_6_gram25_run0Rows.map Grid.ofRows
private theorem box22839_6_gram25_run0_eq : (box22839_6_gram24_left.bind (run row22839Orientation.signs 30 0x65baa5b6a6b5a674a5747642a732a53275327321649042506540a2403210a3547354a054a0436052a532753243514051a24142503250215065405310)) = box22839_6_gram25_run0 := by decide +kernel

private theorem box22839_6_gram25_run : box22839_6_gram24_left.bind (run row22839Orientation.signs 30 0x65baa5b6a6b5a674a5747642a732a53275327321649042506540a2403210a3547354a054a0436052a532753243514051a24142503250215065405310) = box22839_6_gram25_run0 :=
  box22839_6_gram25_run0_eq

def box22839_6_gram25 : Tree 12 := .close 30 0x65baa5b6a6b5a674a5747642a732a53275327321649042506540a2403210a3547354a054a0436052a532753243514051a24142503250215065405310
private theorem box22839_6_gram25_checked : box22839_6_gram25.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box22839_6_gram25_run (by decide +kernel)

private def box22839_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram24_right.bind (run row22839Orientation.signs 32 0x64936352645065baa5b6a6b5a674a574a74360527642a5327532649065403210a274a35473544253a24390436052a53275324351405142503250215065405310))).map Grid.toRows)
private def box22839_6_gram26_run0 : Option (Grid 12) := box22839_6_gram26_run0Rows.map Grid.ofRows
private theorem box22839_6_gram26_run0_eq : (box22839_6_gram24_right.bind (run row22839Orientation.signs 32 0x64936352645065baa5b6a6b5a674a574a74360527642a5327532649065403210a274a35473544253a24390436052a53275324351405142503250215065405310)) = box22839_6_gram26_run0 := by decide +kernel

private theorem box22839_6_gram26_run : box22839_6_gram24_right.bind (run row22839Orientation.signs 32 0x64936352645065baa5b6a6b5a674a574a74360527642a5327532649065403210a274a35473544253a24390436052a53275324351405142503250215065405310) = box22839_6_gram26_run0 :=
  box22839_6_gram26_run0_eq

def box22839_6_gram26 : Tree 12 := .close 32 0x64936352645065baa5b6a6b5a674a574a74360527642a5327532649065403210a274a35473544253a24390436052a53275324351405142503250215065405310
private theorem box22839_6_gram26_checked : box22839_6_gram26.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box22839_6_gram26_run (by decide +kernel)

def box22839_6_gram24 : Tree 12 := .split 10 0xa354a532a274a1544253a743a243435140514250 0 5 (201010446773433) box22839_6_gram25 box22839_6_gram26
private theorem box22839_6_gram24_checked : box22839_6_gram24.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box22839_6_gram24_run box22839_6_gram24_left_eq box22839_6_gram24_right_eq box22839_6_gram25_checked box22839_6_gram26_checked

private def box22839_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram23_right.bind (run row22839Orientation.signs 1 0x4051))).map Grid.toRows)
private def box22839_6_gram27_run0 : Option (Grid 12) := box22839_6_gram27_run0Rows.map Grid.ofRows
private theorem box22839_6_gram27_run0_eq : (box22839_6_gram23_right.bind (run row22839Orientation.signs 1 0x4051)) = box22839_6_gram27_run0 := by decide +kernel

private theorem box22839_6_gram27_run : box22839_6_gram23_right.bind (run row22839Orientation.signs 1 0x4051) = box22839_6_gram27_run0 :=
  box22839_6_gram27_run0_eq

private def box22839_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram27_run0 0 0 0 5 (201010446773433) false).map Grid.toRows)
private def box22839_6_gram27_left : Option (Grid 12) := box22839_6_gram27_leftRows.map Grid.ofRows
private theorem box22839_6_gram27_left_eq : splitChild? row22839Orientation.signs box22839_6_gram27_run0 0 0 0 5 (201010446773433) false = box22839_6_gram27_left := by decide +kernel

private def box22839_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_6_gram27_run0 0 0 0 5 (201010446773433) true).map Grid.toRows)
private def box22839_6_gram27_right : Option (Grid 12) := box22839_6_gram27_rightRows.map Grid.ofRows
private theorem box22839_6_gram27_right_eq : splitChild? row22839Orientation.signs box22839_6_gram27_run0 0 0 0 5 (201010446773433) true = box22839_6_gram27_right := by decide +kernel

private def box22839_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram27_left.bind (run row22839Orientation.signs 26 0x84bab895b8a49853853284328271b960b4608430b9a6b0544253b043b495b3547154954360527532435140513250215095405310))).map Grid.toRows)
private def box22839_6_gram28_run0 : Option (Grid 12) := box22839_6_gram28_run0Rows.map Grid.ofRows
private theorem box22839_6_gram28_run0_eq : (box22839_6_gram27_left.bind (run row22839Orientation.signs 26 0x84bab895b8a49853853284328271b960b4608430b9a6b0544253b043b495b3547154954360527532435140513250215095405310)) = box22839_6_gram28_run0 := by decide +kernel

private theorem box22839_6_gram28_run : box22839_6_gram27_left.bind (run row22839Orientation.signs 26 0x84bab895b8a49853853284328271b960b4608430b9a6b0544253b043b495b3547154954360527532435140513250215095405310) = box22839_6_gram28_run0 :=
  box22839_6_gram28_run0_eq

def box22839_6_gram28 : Tree 12 := .close 26 0x84bab895b8a49853853284328271b960b4608430b9a6b0544253b043b495b3547154954360527532435140513250215095405310
private theorem box22839_6_gram28_checked : box22839_6_gram28.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box22839_6_gram28_run (by decide +kernel)

private def box22839_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_6_gram27_right.bind (run row22839Orientation.signs 22 0x84bab895b8a49853853284328271b960b460b9a67154b0544253b043b3547532435140513250215095405310))).map Grid.toRows)
private def box22839_6_gram29_run0 : Option (Grid 12) := box22839_6_gram29_run0Rows.map Grid.ofRows
private theorem box22839_6_gram29_run0_eq : (box22839_6_gram27_right.bind (run row22839Orientation.signs 22 0x84bab895b8a49853853284328271b960b460b9a67154b0544253b043b3547532435140513250215095405310)) = box22839_6_gram29_run0 := by decide +kernel

private theorem box22839_6_gram29_run : box22839_6_gram27_right.bind (run row22839Orientation.signs 22 0x84bab895b8a49853853284328271b960b460b9a67154b0544253b043b3547532435140513250215095405310) = box22839_6_gram29_run0 :=
  box22839_6_gram29_run0_eq

def box22839_6_gram29 : Tree 12 := .close 22 0x84bab895b8a49853853284328271b960b460b9a67154b0544253b043b3547532435140513250215095405310
private theorem box22839_6_gram29_checked : box22839_6_gram29.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box22839_6_gram29_run (by decide +kernel)

def box22839_6_gram27 : Tree 12 := .split 1 0x4051 0 5 (201010446773433) box22839_6_gram28 box22839_6_gram29
private theorem box22839_6_gram27_checked : box22839_6_gram27.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box22839_6_gram27_run box22839_6_gram27_left_eq box22839_6_gram27_right_eq box22839_6_gram28_checked box22839_6_gram29_checked

def box22839_6_gram23 : Tree 12 := .split 2 0x32505310 4 5 (109764471284827) box22839_6_gram24 box22839_6_gram27
private theorem box22839_6_gram23_checked : box22839_6_gram23.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box22839_6_gram23_run box22839_6_gram23_left_eq box22839_6_gram23_right_eq box22839_6_gram24_checked box22839_6_gram27_checked

def box22839_6_gram21 : Tree 12 := .split 1 0x4051 0 5 (195646959059824) box22839_6_gram22 box22839_6_gram23
private theorem box22839_6_gram21_checked : box22839_6_gram21.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box22839_6_gram21_run box22839_6_gram21_left_eq box22839_6_gram21_right_eq box22839_6_gram22_checked box22839_6_gram23_checked

def box22839_6_gram17 : Tree 12 := .split 1 0x5310 4 5 (104081561684697) box22839_6_gram18 box22839_6_gram21
private theorem box22839_6_gram17_checked : box22839_6_gram17.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box22839_6_gram17_run box22839_6_gram17_left_eq box22839_6_gram17_right_eq box22839_6_gram18_checked box22839_6_gram21_checked

def box22839_6_gram15 : Tree 12 := .split 2 0x64904051 0 5 (184919983632605) box22839_6_gram16 box22839_6_gram17
private theorem box22839_6_gram15_checked : box22839_6_gram15.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box22839_6_gram15_run box22839_6_gram15_left_eq box22839_6_gram15_right_eq box22839_6_gram16_checked box22839_6_gram17_checked

def box22839_6_gram9 : Tree 12 := .split 9 0x2130321021303210b3962153635265405310 4 5 (92715742484436) box22839_6_gram10 box22839_6_gram15
private theorem box22839_6_gram9_checked : box22839_6_gram9.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box22839_6_gram9_run box22839_6_gram9_left_eq box22839_6_gram9_right_eq box22839_6_gram10_checked box22839_6_gram15_checked

def box22839_6_gram7 : Tree 12 := .split 0 0x0 0 5 (163466032778168) box22839_6_gram8 box22839_6_gram9
private theorem box22839_6_gram7_checked : box22839_6_gram7.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box22839_6_gram7_run box22839_6_gram7_left_eq box22839_6_gram7_right_eq box22839_6_gram8_checked box22839_6_gram9_checked

def box22839_6_gram1 : Tree 12 := .split 13 0x5021213032102153213032102153213032102153954121303210 4 5 (69984104083915) box22839_6_gram2 box22839_6_gram7
theorem box22839_6_gram1_checked : box22839_6_gram1.checkToFrom row22839Orientation.signs (fun _ => false) box22839_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box22839_6_gram1_run box22839_6_gram1_left_eq box22839_6_gram1_right_eq box22839_6_gram2_checked box22839_6_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box12.Bounds

/-! # Gram checks for row 18909 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_12_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram308_left.bind (run row18909Orientation.signs 1 0x9251))).map Grid.toRows)
private def box18909_12_gram309_run0 : Option (Grid 12) := box18909_12_gram309_run0Rows.map Grid.ofRows
private theorem box18909_12_gram309_run0_eq : (box18909_12_gram308_left.bind (run row18909Orientation.signs 1 0x9251)) = box18909_12_gram309_run0 := by decide +kernel

private theorem box18909_12_gram309_run : box18909_12_gram308_left.bind (run row18909Orientation.signs 1 0x9251) = box18909_12_gram309_run0 :=
  box18909_12_gram309_run0_eq

private def box18909_12_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram309_run0 0 0 3 9 (-72088758595504) false).map Grid.toRows)
private def box18909_12_gram309_left : Option (Grid 12) := box18909_12_gram309_leftRows.map Grid.ofRows
private theorem box18909_12_gram309_left_eq : splitChild? row18909Orientation.signs box18909_12_gram309_run0 0 0 3 9 (-72088758595504) false = box18909_12_gram309_left := by decide +kernel

private def box18909_12_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram309_run0 0 0 3 9 (-72088758595504) true).map Grid.toRows)
private def box18909_12_gram309_right : Option (Grid 12) := box18909_12_gram309_rightRows.map Grid.ofRows
private theorem box18909_12_gram309_right_eq : splitChild? row18909Orientation.signs box18909_12_gram309_run0 0 0 3 9 (-72088758595504) true = box18909_12_gram309_right := by decide +kernel

private def box18909_12_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram309_left.bind (run row18909Orientation.signs 1 0x9083))).map Grid.toRows)
private def box18909_12_gram310_run0 : Option (Grid 12) := box18909_12_gram310_run0Rows.map Grid.ofRows
private theorem box18909_12_gram310_run0_eq : (box18909_12_gram309_left.bind (run row18909Orientation.signs 1 0x9083)) = box18909_12_gram310_run0 := by decide +kernel

private theorem box18909_12_gram310_run : box18909_12_gram309_left.bind (run row18909Orientation.signs 1 0x9083) = box18909_12_gram310_run0 :=
  box18909_12_gram310_run0_eq

private def box18909_12_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram310_run0 0 0 1 9 (55829898340168) false).map Grid.toRows)
private def box18909_12_gram310_left : Option (Grid 12) := box18909_12_gram310_leftRows.map Grid.ofRows
private theorem box18909_12_gram310_left_eq : splitChild? row18909Orientation.signs box18909_12_gram310_run0 0 0 1 9 (55829898340168) false = box18909_12_gram310_left := by decide +kernel

private def box18909_12_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram310_run0 0 0 1 9 (55829898340168) true).map Grid.toRows)
private def box18909_12_gram310_right : Option (Grid 12) := box18909_12_gram310_rightRows.map Grid.ofRows
private theorem box18909_12_gram310_right_eq : splitChild? row18909Orientation.signs box18909_12_gram310_run0 0 0 1 9 (55829898340168) true = box18909_12_gram310_right := by decide +kernel

private def box18909_12_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram310_left.bind (run row18909Orientation.signs 21 0x615265912130612032106195219560926052953265919321502121306120321021959532329192519031))).map Grid.toRows)
private def box18909_12_gram311_run0 : Option (Grid 12) := box18909_12_gram311_run0Rows.map Grid.ofRows
private theorem box18909_12_gram311_run0_eq : (box18909_12_gram310_left.bind (run row18909Orientation.signs 21 0x615265912130612032106195219560926052953265919321502121306120321021959532329192519031)) = box18909_12_gram311_run0 := by decide +kernel

private theorem box18909_12_gram311_run : box18909_12_gram310_left.bind (run row18909Orientation.signs 21 0x615265912130612032106195219560926052953265919321502121306120321021959532329192519031) = box18909_12_gram311_run0 :=
  box18909_12_gram311_run0_eq

def box18909_12_gram311 : Tree 12 := .close 21 0x615265912130612032106195219560926052953265919321502121306120321021959532329192519031
private theorem box18909_12_gram311_checked : box18909_12_gram311.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram310_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram311_run (by decide +kernel)

private theorem box18909_12_gram312_run : box18909_12_gram310_right.bind (run row18909Orientation.signs 0 0x0) = box18909_12_gram310_right :=
  run_from_zero row18909Orientation.signs 0 box18909_12_gram310_right

private def box18909_12_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram310_right 0 0 5 9 (161332369466187) false).map Grid.toRows)
private def box18909_12_gram312_left : Option (Grid 12) := box18909_12_gram312_leftRows.map Grid.ofRows
private theorem box18909_12_gram312_left_eq : splitChild? row18909Orientation.signs box18909_12_gram310_right 0 0 5 9 (161332369466187) false = box18909_12_gram312_left := by decide +kernel

private def box18909_12_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram310_right 0 0 5 9 (161332369466187) true).map Grid.toRows)
private def box18909_12_gram312_right : Option (Grid 12) := box18909_12_gram312_rightRows.map Grid.ofRows
private theorem box18909_12_gram312_right_eq : splitChild? row18909Orientation.signs box18909_12_gram310_right 0 0 5 9 (161332369466187) true = box18909_12_gram312_right := by decide +kernel

private def box18909_12_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram312_left.bind (run row18909Orientation.signs 32 0xa397a195a971a951a195a971a9513210a19560526591a971a951a1956152a971a951a195a971502121303210a195a971a951925121303210a195a97121303210639561952195))).map Grid.toRows)
private def box18909_12_gram313_run0 : Option (Grid 12) := box18909_12_gram313_run0Rows.map Grid.ofRows
private theorem box18909_12_gram313_run0_eq : (box18909_12_gram312_left.bind (run row18909Orientation.signs 32 0xa397a195a971a951a195a971a9513210a19560526591a971a951a1956152a971a951a195a971502121303210a195a971a951925121303210a195a97121303210639561952195)) = box18909_12_gram313_run0 := by decide +kernel

private def box18909_12_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram313_run0.bind (run row18909Orientation.signs 3 0xa397a195a971))).map Grid.toRows)
private def box18909_12_gram313_run32 : Option (Grid 12) := box18909_12_gram313_run32Rows.map Grid.ofRows
private theorem box18909_12_gram313_run32_eq : (box18909_12_gram313_run0.bind (run row18909Orientation.signs 3 0xa397a195a971)) = box18909_12_gram313_run32 := by decide +kernel

private theorem box18909_12_gram313_run : box18909_12_gram312_left.bind (run row18909Orientation.signs 35 0xa397a195a971a951a195a971a9513210a19560526591a971a951a1956152a971a951a195a971502121303210a195a971a951925121303210a195a97121303210639561952195) = box18909_12_gram313_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0xa397a195a971a951a195a971a9513210a19560526591a971a951a1956152a971a951a195a971502121303210a195a971a951925121303210a195a97121303210639561952195 box18909_12_gram313_run0_eq (box18909_12_gram313_run32_eq)

private def box18909_12_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram313_run32 0 0 3 9 (-94839057151027) false).map Grid.toRows)
private def box18909_12_gram313_left : Option (Grid 12) := box18909_12_gram313_leftRows.map Grid.ofRows
private theorem box18909_12_gram313_left_eq : splitChild? row18909Orientation.signs box18909_12_gram313_run32 0 0 3 9 (-94839057151027) false = box18909_12_gram313_left := by decide +kernel

private def box18909_12_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram313_run32 0 0 3 9 (-94839057151027) true).map Grid.toRows)
private def box18909_12_gram313_right : Option (Grid 12) := box18909_12_gram313_rightRows.map Grid.ofRows
private theorem box18909_12_gram313_right_eq : splitChild? row18909Orientation.signs box18909_12_gram313_run32 0 0 3 9 (-94839057151027) true = box18909_12_gram313_right := by decide +kernel

private def box18909_12_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram313_left.bind (run row18909Orientation.signs 12 0x10a3a052a231a031a397a195a973a352a052a291a971a951))).map Grid.toRows)
private def box18909_12_gram314_run0 : Option (Grid 12) := box18909_12_gram314_run0Rows.map Grid.ofRows
private theorem box18909_12_gram314_run0_eq : (box18909_12_gram313_left.bind (run row18909Orientation.signs 12 0x10a3a052a231a031a397a195a973a352a052a291a971a951)) = box18909_12_gram314_run0 := by decide +kernel

private theorem box18909_12_gram314_run : box18909_12_gram313_left.bind (run row18909Orientation.signs 12 0x10a3a052a231a031a397a195a973a352a052a291a971a951) = box18909_12_gram314_run0 :=
  box18909_12_gram314_run0_eq

def box18909_12_gram314 : Tree 12 := .close 12 0x10a3a052a231a031a397a195a973a352a052a291a971a951
private theorem box18909_12_gram314_checked : box18909_12_gram314.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram313_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram314_run (by decide +kernel)

private def box18909_12_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram313_right.bind (run row18909Orientation.signs 32 0xa39791a5a1956194a973a253a352615265326391a951645163216390a39791a5a1956194a973a253a3526152653260a1a95164519051a0319031a62163216390a39791a5a1956194a973a253a352a95164519051a39791a5a195a973a253a352a0525491a95191a5a195a973a253a352a951a253a352a691a397a195a293a35261526532a971a9516390a397a195a293a352a971a951a195a293a971a951a397a195a971a951a195a97171936092a9519031))).map Grid.toRows)
private def box18909_12_gram315_run0 : Option (Grid 12) := box18909_12_gram315_run0Rows.map Grid.ofRows
private theorem box18909_12_gram315_run0_eq : (box18909_12_gram313_right.bind (run row18909Orientation.signs 32 0xa39791a5a1956194a973a253a352615265326391a951645163216390a39791a5a1956194a973a253a3526152653260a1a95164519051a0319031a62163216390a39791a5a1956194a973a253a352a95164519051a39791a5a195a973a253a352a0525491a95191a5a195a973a253a352a951a253a352a691a397a195a293a35261526532a971a9516390a397a195a293a352a971a951a195a293a971a951a397a195a971a951a195a97171936092a9519031)) = box18909_12_gram315_run0 := by decide +kernel

private def box18909_12_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram315_run0.bind (run row18909Orientation.signs 32 0xa39791a5a1956194a973a253a352615265326391a951645163216390a39791a5a1956194a973a253a3526152653260a1a95164519051a0319031a62163216390a39791a5a1956194a973a253a352a95164519051a39791a5a195a973a253a352a0525491a95191a5a195a973a253a352a951))).map Grid.toRows)
private def box18909_12_gram315_run32 : Option (Grid 12) := box18909_12_gram315_run32Rows.map Grid.ofRows
private theorem box18909_12_gram315_run32_eq : (box18909_12_gram315_run0.bind (run row18909Orientation.signs 32 0xa39791a5a1956194a973a253a352615265326391a951645163216390a39791a5a1956194a973a253a3526152653260a1a95164519051a0319031a62163216390a39791a5a1956194a973a253a352a95164519051a39791a5a195a973a253a352a0525491a95191a5a195a973a253a352a951)) = box18909_12_gram315_run32 := by decide +kernel

private def box18909_12_gram315_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram315_run32.bind (run row18909Orientation.signs 25 0xa39791a5a1956194a973a253a352615265326391a951645163216390a39791a5a1956194a973a253a3526152653260a1a951))).map Grid.toRows)
private def box18909_12_gram315_run64 : Option (Grid 12) := box18909_12_gram315_run64Rows.map Grid.ofRows
private theorem box18909_12_gram315_run64_eq : (box18909_12_gram315_run32.bind (run row18909Orientation.signs 25 0xa39791a5a1956194a973a253a352615265326391a951645163216390a39791a5a1956194a973a253a3526152653260a1a951)) = box18909_12_gram315_run64 := by decide +kernel

private theorem box18909_12_gram315_run : box18909_12_gram313_right.bind (run row18909Orientation.signs 89 0xa39791a5a1956194a973a253a352615265326391a951645163216390a39791a5a1956194a973a253a3526152653260a1a95164519051a0319031a62163216390a39791a5a1956194a973a253a352a95164519051a39791a5a195a973a253a352a0525491a95191a5a195a973a253a352a951a253a352a691a397a195a293a35261526532a971a9516390a397a195a293a352a971a951a195a293a971a951a397a195a971a951a195a97171936092a9519031) = box18909_12_gram315_run64 :=
  run_from_eq row18909Orientation.signs 32 57 0xa39791a5a1956194a973a253a352615265326391a951645163216390a39791a5a1956194a973a253a3526152653260a1a95164519051a0319031a62163216390a39791a5a1956194a973a253a352a95164519051a39791a5a195a973a253a352a0525491a95191a5a195a973a253a352a951a253a352a691a397a195a293a35261526532a971a9516390a397a195a293a352a971a951a195a293a971a951a397a195a971a951a195a97171936092a9519031 box18909_12_gram315_run0_eq (run_from_eq row18909Orientation.signs 32 25 0xa39791a5a1956194a973a253a352615265326391a951645163216390a39791a5a1956194a973a253a3526152653260a1a95164519051a0319031a62163216390a39791a5a1956194a973a253a352a95164519051a39791a5a195a973a253a352a0525491a95191a5a195a973a253a352a951 box18909_12_gram315_run32_eq (box18909_12_gram315_run64_eq))

private def box18909_12_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram315_run64 0 0 5 9 (146797396830753) false).map Grid.toRows)
private def box18909_12_gram315_left : Option (Grid 12) := box18909_12_gram315_leftRows.map Grid.ofRows
private theorem box18909_12_gram315_left_eq : splitChild? row18909Orientation.signs box18909_12_gram315_run64 0 0 5 9 (146797396830753) false = box18909_12_gram315_left := by decide +kernel

private def box18909_12_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_12_gram315_run64 0 0 5 9 (146797396830753) true).map Grid.toRows)
private def box18909_12_gram315_right : Option (Grid 12) := box18909_12_gram315_rightRows.map Grid.ofRows
private theorem box18909_12_gram315_right_eq : splitChild? row18909Orientation.signs box18909_12_gram315_run64 0 0 5 9 (146797396830753) true = box18909_12_gram315_right := by decide +kernel

private def box18909_12_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram315_left.bind (run row18909Orientation.signs 32 0xa4b0b48080bab0a6a495a653b062a352a0526052a632653254a163a160a140a1a691a49154916391a951a451a931a831a031a6215021a8402130a3103210a3975397b2a691a5a495a1952195619475938193a973a653a253a3526152a052653275a154916391a951a031a6216321))).map Grid.toRows)
private def box18909_12_gram316_run0 : Option (Grid 12) := box18909_12_gram316_run0Rows.map Grid.ofRows
private theorem box18909_12_gram316_run0_eq : (box18909_12_gram315_left.bind (run row18909Orientation.signs 32 0xa4b0b48080bab0a6a495a653b062a352a0526052a632653254a163a160a140a1a691a49154916391a951a451a931a831a031a6215021a8402130a3103210a3975397b2a691a5a495a1952195619475938193a973a653a253a3526152a052653275a154916391a951a031a6216321)) = box18909_12_gram316_run0 := by decide +kernel

private def box18909_12_gram316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram316_run0.bind (run row18909Orientation.signs 23 0xa4b0b48080bab0a6a495a653b062a352a0526052a632653254a163a160a140a1a691a49154916391a951a451a931))).map Grid.toRows)
private def box18909_12_gram316_run32 : Option (Grid 12) := box18909_12_gram316_run32Rows.map Grid.ofRows
private theorem box18909_12_gram316_run32_eq : (box18909_12_gram316_run0.bind (run row18909Orientation.signs 23 0xa4b0b48080bab0a6a495a653b062a352a0526052a632653254a163a160a140a1a691a49154916391a951a451a931)) = box18909_12_gram316_run32 := by decide +kernel

private theorem box18909_12_gram316_run : box18909_12_gram315_left.bind (run row18909Orientation.signs 55 0xa4b0b48080bab0a6a495a653b062a352a0526052a632653254a163a160a140a1a691a49154916391a951a451a931a831a031a6215021a8402130a3103210a3975397b2a691a5a495a1952195619475938193a973a653a253a3526152a052653275a154916391a951a031a6216321) = box18909_12_gram316_run32 :=
  run_from_eq row18909Orientation.signs 32 23 0xa4b0b48080bab0a6a495a653b062a352a0526052a632653254a163a160a140a1a691a49154916391a951a451a931a831a031a6215021a8402130a3103210a3975397b2a691a5a495a1952195619475938193a973a653a253a3526152a052653275a154916391a951a031a6216321 box18909_12_gram316_run0_eq (box18909_12_gram316_run32_eq)

def box18909_12_gram316 : Tree 12 := .close 55 0xa4b0b48080bab0a6a495a653b062a352a0526052a632653254a163a160a140a1a691a49154916391a951a451a931a831a031a6215021a8402130a3103210a3975397b2a691a5a495a1952195619475938193a973a653a253a3526152a052653275a154916391a951a031a6216321
private theorem box18909_12_gram316_checked : box18909_12_gram316.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram315_left = true :=
  Tree.checkToFrom_close_eq box18909_12_gram316_run (by decide +kernel)

private def box18909_12_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram315_right.bind (run row18909Orientation.signs 7 0xa32121303210a397a1952195a951))).map Grid.toRows)
private def box18909_12_gram317_run0 : Option (Grid 12) := box18909_12_gram317_run0Rows.map Grid.ofRows
private theorem box18909_12_gram317_run0_eq : (box18909_12_gram315_right.bind (run row18909Orientation.signs 7 0xa32121303210a397a1952195a951)) = box18909_12_gram317_run0 := by decide +kernel

private theorem box18909_12_gram317_run : box18909_12_gram315_right.bind (run row18909Orientation.signs 7 0xa32121303210a397a1952195a951) = box18909_12_gram317_run0 :=
  box18909_12_gram317_run0_eq

def box18909_12_gram317 : Tree 12 := .close 7 0xa32121303210a397a1952195a951
private theorem box18909_12_gram317_checked : box18909_12_gram317.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram315_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram317_run (by decide +kernel)

def box18909_12_gram315 : Tree 12 := .split 89 0xa39791a5a1956194a973a253a352615265326391a951645163216390a39791a5a1956194a973a253a3526152653260a1a95164519051a0319031a62163216390a39791a5a1956194a973a253a352a95164519051a39791a5a195a973a253a352a0525491a95191a5a195a973a253a352a951a253a352a691a397a195a293a35261526532a971a9516390a397a195a293a352a971a951a195a293a971a951a397a195a971a951a195a97171936092a9519031 5 9 (146797396830753) box18909_12_gram316 box18909_12_gram317
private theorem box18909_12_gram315_checked : box18909_12_gram315.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram313_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram315_run box18909_12_gram315_left_eq box18909_12_gram315_right_eq box18909_12_gram316_checked box18909_12_gram317_checked

def box18909_12_gram313 : Tree 12 := .split 35 0xa397a195a971a951a195a971a9513210a19560526591a971a951a1956152a971a951a195a971502121303210a195a971a951925121303210a195a97121303210639561952195 3 9 (-94839057151027) box18909_12_gram314 box18909_12_gram315
private theorem box18909_12_gram313_checked : box18909_12_gram313.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram312_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram313_run box18909_12_gram313_left_eq box18909_12_gram313_right_eq box18909_12_gram314_checked box18909_12_gram315_checked

private def box18909_12_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram312_right.bind (run row18909Orientation.signs 2 0x91529251))).map Grid.toRows)
private def box18909_12_gram318_run0 : Option (Grid 12) := box18909_12_gram318_run0Rows.map Grid.ofRows
private theorem box18909_12_gram318_run0_eq : (box18909_12_gram312_right.bind (run row18909Orientation.signs 2 0x91529251)) = box18909_12_gram318_run0 := by decide +kernel

private theorem box18909_12_gram318_run : box18909_12_gram312_right.bind (run row18909Orientation.signs 2 0x91529251) = box18909_12_gram318_run0 :=
  box18909_12_gram318_run0_eq

def box18909_12_gram318 : Tree 12 := .close 2 0x91529251
private theorem box18909_12_gram318_checked : box18909_12_gram318.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram312_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram318_run (by decide +kernel)

def box18909_12_gram312 : Tree 12 := .split 0 0x0 5 9 (161332369466187) box18909_12_gram313 box18909_12_gram318
private theorem box18909_12_gram312_checked : box18909_12_gram312.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram310_right = true :=
  Tree.checkToFrom_split_eq box18909_12_gram312_run box18909_12_gram312_left_eq box18909_12_gram312_right_eq box18909_12_gram313_checked box18909_12_gram318_checked

def box18909_12_gram310 : Tree 12 := .split 1 0x9083 1 9 (55829898340168) box18909_12_gram311 box18909_12_gram312
private theorem box18909_12_gram310_checked : box18909_12_gram310.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram309_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram310_run box18909_12_gram310_left_eq box18909_12_gram310_right_eq box18909_12_gram311_checked box18909_12_gram312_checked

private def box18909_12_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_12_gram309_right.bind (run row18909Orientation.signs 5 0x91529231213032102193))).map Grid.toRows)
private def box18909_12_gram319_run0 : Option (Grid 12) := box18909_12_gram319_run0Rows.map Grid.ofRows
private theorem box18909_12_gram319_run0_eq : (box18909_12_gram309_right.bind (run row18909Orientation.signs 5 0x91529231213032102193)) = box18909_12_gram319_run0 := by decide +kernel

private theorem box18909_12_gram319_run : box18909_12_gram309_right.bind (run row18909Orientation.signs 5 0x91529231213032102193) = box18909_12_gram319_run0 :=
  box18909_12_gram319_run0_eq

def box18909_12_gram319 : Tree 12 := .close 5 0x91529231213032102193
private theorem box18909_12_gram319_checked : box18909_12_gram319.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram309_right = true :=
  Tree.checkToFrom_close_eq box18909_12_gram319_run (by decide +kernel)

def box18909_12_gram309 : Tree 12 := .split 1 0x9251 3 9 (-72088758595504) box18909_12_gram310 box18909_12_gram319
theorem box18909_12_gram309_checked : box18909_12_gram309.checkToFrom row18909Orientation.signs (fun _ => false) box18909_12_gram308_left = true :=
  Tree.checkToFrom_split_eq box18909_12_gram309_run box18909_12_gram309_left_eq box18909_12_gram309_right_eq box18909_12_gram310_checked box18909_12_gram319_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

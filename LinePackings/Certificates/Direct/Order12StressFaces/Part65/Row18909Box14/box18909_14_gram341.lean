module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

/-! # Gram checks for row 18909 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_14_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram340_left.bind (run row18909Orientation.signs 1 0x9251))).map Grid.toRows)
private def box18909_14_gram341_run0 : Option (Grid 12) := box18909_14_gram341_run0Rows.map Grid.ofRows
private theorem box18909_14_gram341_run0_eq : (box18909_14_gram340_left.bind (run row18909Orientation.signs 1 0x9251)) = box18909_14_gram341_run0 := by decide +kernel

private theorem box18909_14_gram341_run : box18909_14_gram340_left.bind (run row18909Orientation.signs 1 0x9251) = box18909_14_gram341_run0 :=
  box18909_14_gram341_run0_eq

private def box18909_14_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram341_run0 0 0 3 9 (-73916127129659) false).map Grid.toRows)
private def box18909_14_gram341_left : Option (Grid 12) := box18909_14_gram341_leftRows.map Grid.ofRows
private theorem box18909_14_gram341_left_eq : splitChild? row18909Orientation.signs box18909_14_gram341_run0 0 0 3 9 (-73916127129659) false = box18909_14_gram341_left := by decide +kernel

private def box18909_14_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram341_run0 0 0 3 9 (-73916127129659) true).map Grid.toRows)
private def box18909_14_gram341_right : Option (Grid 12) := box18909_14_gram341_rightRows.map Grid.ofRows
private theorem box18909_14_gram341_right_eq : splitChild? row18909Orientation.signs box18909_14_gram341_run0 0 0 3 9 (-73916127129659) true = box18909_14_gram341_right := by decide +kernel

private def box18909_14_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram341_left.bind (run row18909Orientation.signs 32 0x219595322130321021959532213032102195953221303210219595322130321021959532213032102195953221303210219595322130321021959532321021303210219590839532))).map Grid.toRows)
private def box18909_14_gram342_run0 : Option (Grid 12) := box18909_14_gram342_run0Rows.map Grid.ofRows
private theorem box18909_14_gram342_run0_eq : (box18909_14_gram341_left.bind (run row18909Orientation.signs 32 0x219595322130321021959532213032102195953221303210219595322130321021959532213032102195953221303210219595322130321021959532321021303210219590839532)) = box18909_14_gram342_run0 := by decide +kernel

private def box18909_14_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram342_run0.bind (run row18909Orientation.signs 4 0x2195953221303210))).map Grid.toRows)
private def box18909_14_gram342_run32 : Option (Grid 12) := box18909_14_gram342_run32Rows.map Grid.ofRows
private theorem box18909_14_gram342_run32_eq : (box18909_14_gram342_run0.bind (run row18909Orientation.signs 4 0x2195953221303210)) = box18909_14_gram342_run32 := by decide +kernel

private theorem box18909_14_gram342_run : box18909_14_gram341_left.bind (run row18909Orientation.signs 36 0x219595322130321021959532213032102195953221303210219595322130321021959532213032102195953221303210219595322130321021959532321021303210219590839532) = box18909_14_gram342_run32 :=
  run_from_eq row18909Orientation.signs 32 4 0x219595322130321021959532213032102195953221303210219595322130321021959532213032102195953221303210219595322130321021959532321021303210219590839532 box18909_14_gram342_run0_eq (box18909_14_gram342_run32_eq)

private def box18909_14_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram342_run32 0 0 1 9 (57458644422568) false).map Grid.toRows)
private def box18909_14_gram342_left : Option (Grid 12) := box18909_14_gram342_leftRows.map Grid.ofRows
private theorem box18909_14_gram342_left_eq : splitChild? row18909Orientation.signs box18909_14_gram342_run32 0 0 1 9 (57458644422568) false = box18909_14_gram342_left := by decide +kernel

private def box18909_14_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram342_run32 0 0 1 9 (57458644422568) true).map Grid.toRows)
private def box18909_14_gram342_right : Option (Grid 12) := box18909_14_gram342_rightRows.map Grid.ofRows
private theorem box18909_14_gram342_right_eq : splitChild? row18909Orientation.signs box18909_14_gram342_run32 0 0 1 9 (57458644422568) true = box18909_14_gram342_right := by decide +kernel

private def box18909_14_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram342_left.bind (run row18909Orientation.signs 28 0x6120619521536092536260526591956192519031932163215021213063206120321061952195609260529532329192519031502121303210))).map Grid.toRows)
private def box18909_14_gram343_run0 : Option (Grid 12) := box18909_14_gram343_run0Rows.map Grid.ofRows
private theorem box18909_14_gram343_run0_eq : (box18909_14_gram342_left.bind (run row18909Orientation.signs 28 0x6120619521536092536260526591956192519031932163215021213063206120321061952195609260529532329192519031502121303210)) = box18909_14_gram343_run0 := by decide +kernel

private theorem box18909_14_gram343_run : box18909_14_gram342_left.bind (run row18909Orientation.signs 28 0x6120619521536092536260526591956192519031932163215021213063206120321061952195609260529532329192519031502121303210) = box18909_14_gram343_run0 :=
  box18909_14_gram343_run0_eq

def box18909_14_gram343 : Tree 12 := .close 28 0x6120619521536092536260526591956192519031932163215021213063206120321061952195609260529532329192519031502121303210
private theorem box18909_14_gram343_checked : box18909_14_gram343.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram342_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram343_run (by decide +kernel)

private theorem box18909_14_gram344_run : box18909_14_gram342_right.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram342_right :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram342_right

private def box18909_14_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram342_right 0 0 5 9 (156606395548827) false).map Grid.toRows)
private def box18909_14_gram344_left : Option (Grid 12) := box18909_14_gram344_leftRows.map Grid.ofRows
private theorem box18909_14_gram344_left_eq : splitChild? row18909Orientation.signs box18909_14_gram342_right 0 0 5 9 (156606395548827) false = box18909_14_gram344_left := by decide +kernel

private def box18909_14_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram342_right 0 0 5 9 (156606395548827) true).map Grid.toRows)
private def box18909_14_gram344_right : Option (Grid 12) := box18909_14_gram344_rightRows.map Grid.ofRows
private theorem box18909_14_gram344_right_eq : splitChild? row18909Orientation.signs box18909_14_gram342_right 0 0 5 9 (156606395548827) true = box18909_14_gram344_right := by decide +kernel

private def box18909_14_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram344_left.bind (run row18909Orientation.signs 32 0xa195a971a951a195a971a9513210a397a195a971a95121303210a195a971a951925121303210a19560526591a971a951a19561526591a971a951a1956152a971a951502121303210a195a971a951213032106395a19561952195))).map Grid.toRows)
private def box18909_14_gram345_run0 : Option (Grid 12) := box18909_14_gram345_run0Rows.map Grid.ofRows
private theorem box18909_14_gram345_run0_eq : (box18909_14_gram344_left.bind (run row18909Orientation.signs 32 0xa195a971a951a195a971a9513210a397a195a971a95121303210a195a971a951925121303210a19560526591a971a951a19561526591a971a951a1956152a971a951502121303210a195a971a951213032106395a19561952195)) = box18909_14_gram345_run0 := by decide +kernel

private def box18909_14_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram345_run0.bind (run row18909Orientation.signs 13 0xa195a971a951a195a971a9513210a397a195a971a95121303210))).map Grid.toRows)
private def box18909_14_gram345_run32 : Option (Grid 12) := box18909_14_gram345_run32Rows.map Grid.ofRows
private theorem box18909_14_gram345_run32_eq : (box18909_14_gram345_run0.bind (run row18909Orientation.signs 13 0xa195a971a951a195a971a9513210a397a195a971a95121303210)) = box18909_14_gram345_run32 := by decide +kernel

private theorem box18909_14_gram345_run : box18909_14_gram344_left.bind (run row18909Orientation.signs 45 0xa195a971a951a195a971a9513210a397a195a971a95121303210a195a971a951925121303210a19560526591a971a951a19561526591a971a951a1956152a971a951502121303210a195a971a951213032106395a19561952195) = box18909_14_gram345_run32 :=
  run_from_eq row18909Orientation.signs 32 13 0xa195a971a951a195a971a9513210a397a195a971a95121303210a195a971a951925121303210a19560526591a971a951a19561526591a971a951a1956152a971a951502121303210a195a971a951213032106395a19561952195 box18909_14_gram345_run0_eq (box18909_14_gram345_run32_eq)

private def box18909_14_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram345_run32 0 0 3 9 (-96485009565134) false).map Grid.toRows)
private def box18909_14_gram345_left : Option (Grid 12) := box18909_14_gram345_leftRows.map Grid.ofRows
private theorem box18909_14_gram345_left_eq : splitChild? row18909Orientation.signs box18909_14_gram345_run32 0 0 3 9 (-96485009565134) false = box18909_14_gram345_left := by decide +kernel

private def box18909_14_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram345_run32 0 0 3 9 (-96485009565134) true).map Grid.toRows)
private def box18909_14_gram345_right : Option (Grid 12) := box18909_14_gram345_rightRows.map Grid.ofRows
private theorem box18909_14_gram345_right_eq : splitChild? row18909Orientation.signs box18909_14_gram345_run32 0 0 3 9 (-96485009565134) true = box18909_14_gram345_right := by decide +kernel

private def box18909_14_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram345_left.bind (run row18909Orientation.signs 14 0xa2535362a352a231a39753976395a1957593a973a35275a1a291a951))).map Grid.toRows)
private def box18909_14_gram346_run0 : Option (Grid 12) := box18909_14_gram346_run0Rows.map Grid.ofRows
private theorem box18909_14_gram346_run0_eq : (box18909_14_gram345_left.bind (run row18909Orientation.signs 14 0xa2535362a352a231a39753976395a1957593a973a35275a1a291a951)) = box18909_14_gram346_run0 := by decide +kernel

private theorem box18909_14_gram346_run : box18909_14_gram345_left.bind (run row18909Orientation.signs 14 0xa2535362a352a231a39753976395a1957593a973a35275a1a291a951) = box18909_14_gram346_run0 :=
  box18909_14_gram346_run0_eq

def box18909_14_gram346 : Tree 12 := .close 14 0xa2535362a352a231a39753976395a1957593a973a35275a1a291a951
private theorem box18909_14_gram346_checked : box18909_14_gram346.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram345_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram346_run (by decide +kernel)

private def box18909_14_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram345_right.bind (run row18909Orientation.signs 32 0xb298a397a195619498a3a973a253a3526152a05265325491a95164519251a8318231b9a0639082baa397b2a691a5a195a973a253b062a352a05260a1a9519051a831a0319031a840a397b2a6a1958193a253a4915491a95191a5a495a195a973a652a352a052a621a253a35261526532a397a293a973a352a951a397a195a293a973a352a9516390a195a293a973a352a397a293a352a971a951a397a195a971a951a195a293a691a9717193609261529031))).map Grid.toRows)
private def box18909_14_gram347_run0 : Option (Grid 12) := box18909_14_gram347_run0Rows.map Grid.ofRows
private theorem box18909_14_gram347_run0_eq : (box18909_14_gram345_right.bind (run row18909Orientation.signs 32 0xb298a397a195619498a3a973a253a3526152a05265325491a95164519251a8318231b9a0639082baa397b2a691a5a195a973a253b062a352a05260a1a9519051a831a0319031a840a397b2a6a1958193a253a4915491a95191a5a495a195a973a652a352a052a621a253a35261526532a397a293a973a352a951a397a195a293a973a352a9516390a195a293a973a352a397a293a352a971a951a397a195a971a951a195a293a691a9717193609261529031)) = box18909_14_gram347_run0 := by decide +kernel

private def box18909_14_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram347_run0.bind (run row18909Orientation.signs 32 0xb298a397a195619498a3a973a253a3526152a05265325491a95164519251a8318231b9a0639082baa397b2a691a5a195a973a253b062a352a05260a1a9519051a831a0319031a840a397b2a6a1958193a253a4915491a95191a5a495a195a973a652a352a052a621a253a35261526532a397))).map Grid.toRows)
private def box18909_14_gram347_run32 : Option (Grid 12) := box18909_14_gram347_run32Rows.map Grid.ofRows
private theorem box18909_14_gram347_run32_eq : (box18909_14_gram347_run0.bind (run row18909Orientation.signs 32 0xb298a397a195619498a3a973a253a3526152a05265325491a95164519251a8318231b9a0639082baa397b2a691a5a195a973a253b062a352a05260a1a9519051a831a0319031a840a397b2a6a1958193a253a4915491a95191a5a495a195a973a652a352a052a621a253a35261526532a397)) = box18909_14_gram347_run32 := by decide +kernel

private def box18909_14_gram347_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram347_run32.bind (run row18909Orientation.signs 25 0xb298a397a195619498a3a973a253a3526152a05265325491a95164519251a8318231b9a0639082baa397b2a691a5a195a973))).map Grid.toRows)
private def box18909_14_gram347_run64 : Option (Grid 12) := box18909_14_gram347_run64Rows.map Grid.ofRows
private theorem box18909_14_gram347_run64_eq : (box18909_14_gram347_run32.bind (run row18909Orientation.signs 25 0xb298a397a195619498a3a973a253a3526152a05265325491a95164519251a8318231b9a0639082baa397b2a691a5a195a973)) = box18909_14_gram347_run64 := by decide +kernel

private theorem box18909_14_gram347_run : box18909_14_gram345_right.bind (run row18909Orientation.signs 89 0xb298a397a195619498a3a973a253a3526152a05265325491a95164519251a8318231b9a0639082baa397b2a691a5a195a973a253b062a352a05260a1a9519051a831a0319031a840a397b2a6a1958193a253a4915491a95191a5a495a195a973a652a352a052a621a253a35261526532a397a293a973a352a951a397a195a293a973a352a9516390a195a293a973a352a397a293a352a971a951a397a195a971a951a195a293a691a9717193609261529031) = box18909_14_gram347_run64 :=
  run_from_eq row18909Orientation.signs 32 57 0xb298a397a195619498a3a973a253a3526152a05265325491a95164519251a8318231b9a0639082baa397b2a691a5a195a973a253b062a352a05260a1a9519051a831a0319031a840a397b2a6a1958193a253a4915491a95191a5a495a195a973a652a352a052a621a253a35261526532a397a293a973a352a951a397a195a293a973a352a9516390a195a293a973a352a397a293a352a971a951a397a195a971a951a195a293a691a9717193609261529031 box18909_14_gram347_run0_eq (run_from_eq row18909Orientation.signs 32 25 0xb298a397a195619498a3a973a253a3526152a05265325491a95164519251a8318231b9a0639082baa397b2a691a5a195a973a253b062a352a05260a1a9519051a831a0319031a840a397b2a6a1958193a253a4915491a95191a5a495a195a973a652a352a052a621a253a35261526532a397 box18909_14_gram347_run32_eq (box18909_14_gram347_run64_eq))

private def box18909_14_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram347_run64 0 0 1 9 (73307989966020) false).map Grid.toRows)
private def box18909_14_gram347_left : Option (Grid 12) := box18909_14_gram347_leftRows.map Grid.ofRows
private theorem box18909_14_gram347_left_eq : splitChild? row18909Orientation.signs box18909_14_gram347_run64 0 0 1 9 (73307989966020) false = box18909_14_gram347_left := by decide +kernel

private def box18909_14_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram347_run64 0 0 1 9 (73307989966020) true).map Grid.toRows)
private def box18909_14_gram347_right : Option (Grid 12) := box18909_14_gram347_rightRows.map Grid.ofRows
private theorem box18909_14_gram347_right_eq : splitChild? row18909Orientation.signs box18909_14_gram347_run64 0 0 1 9 (73307989966020) true = box18909_14_gram347_right := by decide +kernel

private def box18909_14_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram347_left.bind (run row18909Orientation.signs 4 0x52a3a253a3525391))).map Grid.toRows)
private def box18909_14_gram348_run0 : Option (Grid 12) := box18909_14_gram348_run0Rows.map Grid.ofRows
private theorem box18909_14_gram348_run0_eq : (box18909_14_gram347_left.bind (run row18909Orientation.signs 4 0x52a3a253a3525391)) = box18909_14_gram348_run0 := by decide +kernel

private theorem box18909_14_gram348_run : box18909_14_gram347_left.bind (run row18909Orientation.signs 4 0x52a3a253a3525391) = box18909_14_gram348_run0 :=
  box18909_14_gram348_run0_eq

def box18909_14_gram348 : Tree 12 := .close 4 0x52a3a253a3525391
private theorem box18909_14_gram348_checked : box18909_14_gram348.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram347_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram348_run (by decide +kernel)

private def box18909_14_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram347_right.bind (run row18909Orientation.signs 32 0x80baa0b8b098b0a6a653b062a632653263a160a163915361a031a6216321b9a0a840984093a7a397a1956194a973b062a652a3526152a052653260a140a1a691a4916391a951a4519051a0319031))).map Grid.toRows)
private def box18909_14_gram349_run0 : Option (Grid 12) := box18909_14_gram349_run0Rows.map Grid.ofRows
private theorem box18909_14_gram349_run0_eq : (box18909_14_gram347_right.bind (run row18909Orientation.signs 32 0x80baa0b8b098b0a6a653b062a632653263a160a163915361a031a6216321b9a0a840984093a7a397a1956194a973b062a652a3526152a052653260a140a1a691a4916391a951a4519051a0319031)) = box18909_14_gram349_run0 := by decide +kernel

private def box18909_14_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram349_run0.bind (run row18909Orientation.signs 7 0x80baa0b8b098b0a6a653b062a632))).map Grid.toRows)
private def box18909_14_gram349_run32 : Option (Grid 12) := box18909_14_gram349_run32Rows.map Grid.ofRows
private theorem box18909_14_gram349_run32_eq : (box18909_14_gram349_run0.bind (run row18909Orientation.signs 7 0x80baa0b8b098b0a6a653b062a632)) = box18909_14_gram349_run32 := by decide +kernel

private theorem box18909_14_gram349_run : box18909_14_gram347_right.bind (run row18909Orientation.signs 39 0x80baa0b8b098b0a6a653b062a632653263a160a163915361a031a6216321b9a0a840984093a7a397a1956194a973b062a652a3526152a052653260a140a1a691a4916391a951a4519051a0319031) = box18909_14_gram349_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x80baa0b8b098b0a6a653b062a632653263a160a163915361a031a6216321b9a0a840984093a7a397a1956194a973b062a652a3526152a052653260a140a1a691a4916391a951a4519051a0319031 box18909_14_gram349_run0_eq (box18909_14_gram349_run32_eq)

def box18909_14_gram349 : Tree 12 := .close 39 0x80baa0b8b098b0a6a653b062a632653263a160a163915361a031a6216321b9a0a840984093a7a397a1956194a973b062a652a3526152a052653260a140a1a691a4916391a951a4519051a0319031
private theorem box18909_14_gram349_checked : box18909_14_gram349.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram347_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram349_run (by decide +kernel)

def box18909_14_gram347 : Tree 12 := .split 89 0xb298a397a195619498a3a973a253a3526152a05265325491a95164519251a8318231b9a0639082baa397b2a691a5a195a973a253b062a352a05260a1a9519051a831a0319031a840a397b2a6a1958193a253a4915491a95191a5a495a195a973a652a352a052a621a253a35261526532a397a293a973a352a951a397a195a293a973a352a9516390a195a293a973a352a397a293a352a971a951a397a195a971a951a195a293a691a9717193609261529031 1 9 (73307989966020) box18909_14_gram348 box18909_14_gram349
private theorem box18909_14_gram347_checked : box18909_14_gram347.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram345_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram347_run box18909_14_gram347_left_eq box18909_14_gram347_right_eq box18909_14_gram348_checked box18909_14_gram349_checked

def box18909_14_gram345 : Tree 12 := .split 45 0xa195a971a951a195a971a9513210a397a195a971a95121303210a195a971a951925121303210a19560526591a971a951a19561526591a971a951a1956152a971a951502121303210a195a971a951213032106395a19561952195 3 9 (-96485009565134) box18909_14_gram346 box18909_14_gram347
private theorem box18909_14_gram345_checked : box18909_14_gram345.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram344_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram345_run box18909_14_gram345_left_eq box18909_14_gram345_right_eq box18909_14_gram346_checked box18909_14_gram347_checked

private def box18909_14_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram344_right.bind (run row18909Orientation.signs 2 0x91529251))).map Grid.toRows)
private def box18909_14_gram350_run0 : Option (Grid 12) := box18909_14_gram350_run0Rows.map Grid.ofRows
private theorem box18909_14_gram350_run0_eq : (box18909_14_gram344_right.bind (run row18909Orientation.signs 2 0x91529251)) = box18909_14_gram350_run0 := by decide +kernel

private theorem box18909_14_gram350_run : box18909_14_gram344_right.bind (run row18909Orientation.signs 2 0x91529251) = box18909_14_gram350_run0 :=
  box18909_14_gram350_run0_eq

def box18909_14_gram350 : Tree 12 := .close 2 0x91529251
private theorem box18909_14_gram350_checked : box18909_14_gram350.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram344_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram350_run (by decide +kernel)

def box18909_14_gram344 : Tree 12 := .split 0 0x0 5 9 (156606395548827) box18909_14_gram345 box18909_14_gram350
private theorem box18909_14_gram344_checked : box18909_14_gram344.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram342_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram344_run box18909_14_gram344_left_eq box18909_14_gram344_right_eq box18909_14_gram345_checked box18909_14_gram350_checked

def box18909_14_gram342 : Tree 12 := .split 36 0x219595322130321021959532213032102195953221303210219595322130321021959532213032102195953221303210219595322130321021959532321021303210219590839532 1 9 (57458644422568) box18909_14_gram343 box18909_14_gram344
private theorem box18909_14_gram342_checked : box18909_14_gram342.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram341_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram342_run box18909_14_gram342_left_eq box18909_14_gram342_right_eq box18909_14_gram343_checked box18909_14_gram344_checked

private def box18909_14_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram341_right.bind (run row18909Orientation.signs 7 0x3120219595329231213032102193))).map Grid.toRows)
private def box18909_14_gram351_run0 : Option (Grid 12) := box18909_14_gram351_run0Rows.map Grid.ofRows
private theorem box18909_14_gram351_run0_eq : (box18909_14_gram341_right.bind (run row18909Orientation.signs 7 0x3120219595329231213032102193)) = box18909_14_gram351_run0 := by decide +kernel

private theorem box18909_14_gram351_run : box18909_14_gram341_right.bind (run row18909Orientation.signs 7 0x3120219595329231213032102193) = box18909_14_gram351_run0 :=
  box18909_14_gram351_run0_eq

def box18909_14_gram351 : Tree 12 := .close 7 0x3120219595329231213032102193
private theorem box18909_14_gram351_checked : box18909_14_gram351.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram341_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram351_run (by decide +kernel)

def box18909_14_gram341 : Tree 12 := .split 1 0x9251 3 9 (-73916127129659) box18909_14_gram342 box18909_14_gram351
theorem box18909_14_gram341_checked : box18909_14_gram341.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram340_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram341_run box18909_14_gram341_left_eq box18909_14_gram341_right_eq box18909_14_gram342_checked box18909_14_gram351_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box10.Bounds

/-! # Gram checks for row 22007 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram2_left.bind (run row22007Orientation.signs 2 0x60727420))).map Grid.toRows)
private def box22007_10_gram3_run0 : Option (Grid 12) := box22007_10_gram3_run0Rows.map Grid.ofRows
private theorem box22007_10_gram3_run0_eq : (box22007_10_gram2_left.bind (run row22007Orientation.signs 2 0x60727420)) = box22007_10_gram3_run0 := by decide +kernel

private theorem box22007_10_gram3_run : box22007_10_gram2_left.bind (run row22007Orientation.signs 2 0x60727420) = box22007_10_gram3_run0 :=
  box22007_10_gram3_run0_eq

private def box22007_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram3_run0 0 0 1 2 (84284520460655) false).map Grid.toRows)
private def box22007_10_gram3_left : Option (Grid 12) := box22007_10_gram3_leftRows.map Grid.ofRows
private theorem box22007_10_gram3_left_eq : splitChild? row22007Orientation.signs box22007_10_gram3_run0 0 0 1 2 (84284520460655) false = box22007_10_gram3_left := by decide +kernel

private def box22007_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram3_run0 0 0 1 2 (84284520460655) true).map Grid.toRows)
private def box22007_10_gram3_right : Option (Grid 12) := box22007_10_gram3_rightRows.map Grid.ofRows
private theorem box22007_10_gram3_right_eq : splitChild? row22007Orientation.signs box22007_10_gram3_run0 0 0 1 2 (84284520460655) true = box22007_10_gram3_right := by decide +kernel

private def box22007_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram3_left.bind (run row22007Orientation.signs 29 0x54324051427654327460321042762153405153215021746032102153543240515321321021535432532143213210427621535321502174603210))).map Grid.toRows)
private def box22007_10_gram4_run0 : Option (Grid 12) := box22007_10_gram4_run0Rows.map Grid.ofRows
private theorem box22007_10_gram4_run0_eq : (box22007_10_gram3_left.bind (run row22007Orientation.signs 29 0x54324051427654327460321042762153405153215021746032102153543240515321321021535432532143213210427621535321502174603210)) = box22007_10_gram4_run0 := by decide +kernel

private theorem box22007_10_gram4_run : box22007_10_gram3_left.bind (run row22007Orientation.signs 29 0x54324051427654327460321042762153405153215021746032102153543240515321321021535432532143213210427621535321502174603210) = box22007_10_gram4_run0 :=
  box22007_10_gram4_run0_eq

private def box22007_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram4_run0 0 0 0 7 (148131866482754) false).map Grid.toRows)
private def box22007_10_gram4_left : Option (Grid 12) := box22007_10_gram4_leftRows.map Grid.ofRows
private theorem box22007_10_gram4_left_eq : splitChild? row22007Orientation.signs box22007_10_gram4_run0 0 0 0 7 (148131866482754) false = box22007_10_gram4_left := by decide +kernel

private def box22007_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram4_run0 0 0 0 7 (148131866482754) true).map Grid.toRows)
private def box22007_10_gram4_right : Option (Grid 12) := box22007_10_gram4_rightRows.map Grid.ofRows
private theorem box22007_10_gram4_right_eq : splitChild? row22007Orientation.signs box22007_10_gram4_run0 0 0 0 7 (148131866482754) true = box22007_10_gram4_right := by decide +kernel

private def box22007_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram4_left.bind (run row22007Orientation.signs 17 0x54205410427640766074506265424051542174602140541042764076607240517460))).map Grid.toRows)
private def box22007_10_gram5_run0 : Option (Grid 12) := box22007_10_gram5_run0Rows.map Grid.ofRows
private theorem box22007_10_gram5_run0_eq : (box22007_10_gram4_left.bind (run row22007Orientation.signs 17 0x54205410427640766074506265424051542174602140541042764076607240517460)) = box22007_10_gram5_run0 := by decide +kernel

private theorem box22007_10_gram5_run : box22007_10_gram4_left.bind (run row22007Orientation.signs 17 0x54205410427640766074506265424051542174602140541042764076607240517460) = box22007_10_gram5_run0 :=
  box22007_10_gram5_run0_eq

def box22007_10_gram5 : Tree 12 := .close 17 0x54205410427640766074506265424051542174602140541042764076607240517460
private theorem box22007_10_gram5_checked : box22007_10_gram5.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box22007_10_gram5_run (by decide +kernel)

private def box22007_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram4_right.bind (run row22007Orientation.signs 3 0x865360726542))).map Grid.toRows)
private def box22007_10_gram6_run0 : Option (Grid 12) := box22007_10_gram6_run0Rows.map Grid.ofRows
private theorem box22007_10_gram6_run0_eq : (box22007_10_gram4_right.bind (run row22007Orientation.signs 3 0x865360726542)) = box22007_10_gram6_run0 := by decide +kernel

private theorem box22007_10_gram6_run : box22007_10_gram4_right.bind (run row22007Orientation.signs 3 0x865360726542) = box22007_10_gram6_run0 :=
  box22007_10_gram6_run0_eq

private def box22007_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram6_run0 0 0 1 2 (69096919650119) false).map Grid.toRows)
private def box22007_10_gram6_left : Option (Grid 12) := box22007_10_gram6_leftRows.map Grid.ofRows
private theorem box22007_10_gram6_left_eq : splitChild? row22007Orientation.signs box22007_10_gram6_run0 0 0 1 2 (69096919650119) false = box22007_10_gram6_left := by decide +kernel

private def box22007_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram6_run0 0 0 1 2 (69096919650119) true).map Grid.toRows)
private def box22007_10_gram6_right : Option (Grid 12) := box22007_10_gram6_rightRows.map Grid.ofRows
private theorem box22007_10_gram6_right_eq : splitChild? row22007Orientation.signs box22007_10_gram6_run0 0 0 1 2 (69096919650119) true = box22007_10_gram6_right := by decide +kernel

private def box22007_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram6_left.bind (run row22007Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box22007_10_gram7_run0 : Option (Grid 12) := box22007_10_gram7_run0Rows.map Grid.ofRows
private theorem box22007_10_gram7_run0_eq : (box22007_10_gram6_left.bind (run row22007Orientation.signs 2 0x31203251)) = box22007_10_gram7_run0 := by decide +kernel

private theorem box22007_10_gram7_run : box22007_10_gram6_left.bind (run row22007Orientation.signs 2 0x31203251) = box22007_10_gram7_run0 :=
  box22007_10_gram7_run0_eq

def box22007_10_gram7 : Tree 12 := .close 2 0x31203251
private theorem box22007_10_gram7_checked : box22007_10_gram7.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box22007_10_gram7_run (by decide +kernel)

private def box22007_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram6_right.bind (run row22007Orientation.signs 12 0x427686757460652075328571405154215021732071203210))).map Grid.toRows)
private def box22007_10_gram8_run0 : Option (Grid 12) := box22007_10_gram8_run0Rows.map Grid.ofRows
private theorem box22007_10_gram8_run0_eq : (box22007_10_gram6_right.bind (run row22007Orientation.signs 12 0x427686757460652075328571405154215021732071203210)) = box22007_10_gram8_run0 := by decide +kernel

private theorem box22007_10_gram8_run : box22007_10_gram6_right.bind (run row22007Orientation.signs 12 0x427686757460652075328571405154215021732071203210) = box22007_10_gram8_run0 :=
  box22007_10_gram8_run0_eq

private def box22007_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram8_run0 0 0 0 7 (158085168421424) false).map Grid.toRows)
private def box22007_10_gram8_left : Option (Grid 12) := box22007_10_gram8_leftRows.map Grid.ofRows
private theorem box22007_10_gram8_left_eq : splitChild? row22007Orientation.signs box22007_10_gram8_run0 0 0 0 7 (158085168421424) false = box22007_10_gram8_left := by decide +kernel

private def box22007_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram8_run0 0 0 0 7 (158085168421424) true).map Grid.toRows)
private def box22007_10_gram8_right : Option (Grid 12) := box22007_10_gram8_rightRows.map Grid.ofRows
private theorem box22007_10_gram8_right_eq : splitChild? row22007Orientation.signs box22007_10_gram8_run0 0 0 0 7 (158085168421424) true = box22007_10_gram8_right := by decide +kernel

private def box22007_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram8_left.bind (run row22007Orientation.signs 7 0x4062405154214260421040766072))).map Grid.toRows)
private def box22007_10_gram9_run0 : Option (Grid 12) := box22007_10_gram9_run0Rows.map Grid.ofRows
private theorem box22007_10_gram9_run0_eq : (box22007_10_gram8_left.bind (run row22007Orientation.signs 7 0x4062405154214260421040766072)) = box22007_10_gram9_run0 := by decide +kernel

private theorem box22007_10_gram9_run : box22007_10_gram8_left.bind (run row22007Orientation.signs 7 0x4062405154214260421040766072) = box22007_10_gram9_run0 :=
  box22007_10_gram9_run0_eq

def box22007_10_gram9 : Tree 12 := .close 7 0x4062405154214260421040766072
private theorem box22007_10_gram9_checked : box22007_10_gram9.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box22007_10_gram9_run (by decide +kernel)

private def box22007_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram8_right.bind (run row22007Orientation.signs 32 0xa5b9a5864276a0657460a940a6409510a5b9a086a0659143904340515421432195609460a940a6409510a5b9a0864276a06591439043956094607460a940a6409510a5b9a086a065904340515421432195609460a940a640a5b9a0864276a0659043956094607460a940a6409510a586a086914390434051542143219460a640a0864276904394607460a640a0869043853280328671827140515421432194604276a674a76471649043a0429460746065206120a287a764617260728271405154217120))).map Grid.toRows)
private def box22007_10_gram10_run0 : Option (Grid 12) := box22007_10_gram10_run0Rows.map Grid.ofRows
private theorem box22007_10_gram10_run0_eq : (box22007_10_gram8_right.bind (run row22007Orientation.signs 32 0xa5b9a5864276a0657460a940a6409510a5b9a086a0659143904340515421432195609460a940a6409510a5b9a0864276a06591439043956094607460a940a6409510a5b9a086a065904340515421432195609460a940a640a5b9a0864276a0659043956094607460a940a6409510a586a086914390434051542143219460a640a0864276904394607460a640a0869043853280328671827140515421432194604276a674a76471649043a0429460746065206120a287a764617260728271405154217120)) = box22007_10_gram10_run0 := by decide +kernel

private def box22007_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram10_run0.bind (run row22007Orientation.signs 32 0xa5b9a5864276a0657460a940a6409510a5b9a086a0659143904340515421432195609460a940a6409510a5b9a0864276a06591439043956094607460a940a6409510a5b9a086a065904340515421432195609460a940a640a5b9a0864276a0659043956094607460a940a6409510a586a086914390434051542143219460a640a0864276))).map Grid.toRows)
private def box22007_10_gram10_run32 : Option (Grid 12) := box22007_10_gram10_run32Rows.map Grid.ofRows
private theorem box22007_10_gram10_run32_eq : (box22007_10_gram10_run0.bind (run row22007Orientation.signs 32 0xa5b9a5864276a0657460a940a6409510a5b9a086a0659143904340515421432195609460a940a6409510a5b9a0864276a06591439043956094607460a940a6409510a5b9a086a065904340515421432195609460a940a640a5b9a0864276a0659043956094607460a940a6409510a586a086914390434051542143219460a640a0864276)) = box22007_10_gram10_run32 := by decide +kernel

private def box22007_10_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram10_run32.bind (run row22007Orientation.signs 32 0xa5b9a5864276a0657460a940a6409510a5b9a086a0659143904340515421432195609460a940a6409510a5b9a0864276a06591439043956094607460a940a6409510a5b9))).map Grid.toRows)
private def box22007_10_gram10_run64 : Option (Grid 12) := box22007_10_gram10_run64Rows.map Grid.ofRows
private theorem box22007_10_gram10_run64_eq : (box22007_10_gram10_run32.bind (run row22007Orientation.signs 32 0xa5b9a5864276a0657460a940a6409510a5b9a086a0659143904340515421432195609460a940a6409510a5b9a0864276a06591439043956094607460a940a6409510a5b9)) = box22007_10_gram10_run64 := by decide +kernel

private def box22007_10_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram10_run64.bind (run row22007Orientation.signs 2 0xa5b9a586))).map Grid.toRows)
private def box22007_10_gram10_run96 : Option (Grid 12) := box22007_10_gram10_run96Rows.map Grid.ofRows
private theorem box22007_10_gram10_run96_eq : (box22007_10_gram10_run64.bind (run row22007Orientation.signs 2 0xa5b9a586)) = box22007_10_gram10_run96 := by decide +kernel

private theorem box22007_10_gram10_run : box22007_10_gram8_right.bind (run row22007Orientation.signs 98 0xa5b9a5864276a0657460a940a6409510a5b9a086a0659143904340515421432195609460a940a6409510a5b9a0864276a06591439043956094607460a940a6409510a5b9a086a065904340515421432195609460a940a640a5b9a0864276a0659043956094607460a940a6409510a586a086914390434051542143219460a640a0864276904394607460a640a0869043853280328671827140515421432194604276a674a76471649043a0429460746065206120a287a764617260728271405154217120) = box22007_10_gram10_run96 :=
  run_from_eq row22007Orientation.signs 32 66 0xa5b9a5864276a0657460a940a6409510a5b9a086a0659143904340515421432195609460a940a6409510a5b9a0864276a06591439043956094607460a940a6409510a5b9a086a065904340515421432195609460a940a640a5b9a0864276a0659043956094607460a940a6409510a586a086914390434051542143219460a640a0864276904394607460a640a0869043853280328671827140515421432194604276a674a76471649043a0429460746065206120a287a764617260728271405154217120 box22007_10_gram10_run0_eq (run_from_eq row22007Orientation.signs 32 34 0xa5b9a5864276a0657460a940a6409510a5b9a086a0659143904340515421432195609460a940a6409510a5b9a0864276a06591439043956094607460a940a6409510a5b9a086a065904340515421432195609460a940a640a5b9a0864276a0659043956094607460a940a6409510a586a086914390434051542143219460a640a0864276 box22007_10_gram10_run32_eq (run_from_eq row22007Orientation.signs 32 2 0xa5b9a5864276a0657460a940a6409510a5b9a086a0659143904340515421432195609460a940a6409510a5b9a0864276a06591439043956094607460a940a6409510a5b9 box22007_10_gram10_run64_eq (box22007_10_gram10_run96_eq)))

private def box22007_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram10_run96 0 0 1 2 (76690720055387) false).map Grid.toRows)
private def box22007_10_gram10_left : Option (Grid 12) := box22007_10_gram10_leftRows.map Grid.ofRows
private theorem box22007_10_gram10_left_eq : splitChild? row22007Orientation.signs box22007_10_gram10_run96 0 0 1 2 (76690720055387) false = box22007_10_gram10_left := by decide +kernel

private def box22007_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram10_run96 0 0 1 2 (76690720055387) true).map Grid.toRows)
private def box22007_10_gram10_right : Option (Grid 12) := box22007_10_gram10_rightRows.map Grid.ofRows
private theorem box22007_10_gram10_right_eq : splitChild? row22007Orientation.signs box22007_10_gram10_run96 0 0 1 2 (76690720055387) true = box22007_10_gram10_right := by decide +kernel

private def box22007_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram10_left.bind (run row22007Orientation.signs 29 0xa5b9a586a9b5853282719560a940a6406520a5b9a586a08686757164954390438532753282714051654154217321532143215021712061203210))).map Grid.toRows)
private def box22007_10_gram11_run0 : Option (Grid 12) := box22007_10_gram11_run0Rows.map Grid.ofRows
private theorem box22007_10_gram11_run0_eq : (box22007_10_gram10_left.bind (run row22007Orientation.signs 29 0xa5b9a586a9b5853282719560a940a6406520a5b9a586a08686757164954390438532753282714051654154217321532143215021712061203210)) = box22007_10_gram11_run0 := by decide +kernel

private theorem box22007_10_gram11_run : box22007_10_gram10_left.bind (run row22007Orientation.signs 29 0xa5b9a586a9b5853282719560a940a6406520a5b9a586a08686757164954390438532753282714051654154217321532143215021712061203210) = box22007_10_gram11_run0 :=
  box22007_10_gram11_run0_eq

def box22007_10_gram11 : Tree 12 := .close 29 0xa5b9a586a9b5853282719560a940a6406520a5b9a586a08686757164954390438532753282714051654154217321532143215021712061203210
private theorem box22007_10_gram11_checked : box22007_10_gram11.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box22007_10_gram11_run (by decide +kernel)

private def box22007_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram10_right.bind (run row22007Orientation.signs 32 0x95baa5b9a586a9b5867585328271a5609560a940a640652095baa5b9a586a08686757164a05495739543904385327532813282714051542173215321432150219760a940712061203210))).map Grid.toRows)
private def box22007_10_gram12_run0 : Option (Grid 12) := box22007_10_gram12_run0Rows.map Grid.ofRows
private theorem box22007_10_gram12_run0_eq : (box22007_10_gram10_right.bind (run row22007Orientation.signs 32 0x95baa5b9a586a9b5867585328271a5609560a940a640652095baa5b9a586a08686757164a05495739543904385327532813282714051542173215321432150219760a940712061203210)) = box22007_10_gram12_run0 := by decide +kernel

private def box22007_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram12_run0.bind (run row22007Orientation.signs 5 0x95baa5b9a586a9b58675))).map Grid.toRows)
private def box22007_10_gram12_run32 : Option (Grid 12) := box22007_10_gram12_run32Rows.map Grid.ofRows
private theorem box22007_10_gram12_run32_eq : (box22007_10_gram12_run0.bind (run row22007Orientation.signs 5 0x95baa5b9a586a9b58675)) = box22007_10_gram12_run32 := by decide +kernel

private theorem box22007_10_gram12_run : box22007_10_gram10_right.bind (run row22007Orientation.signs 37 0x95baa5b9a586a9b5867585328271a5609560a940a640652095baa5b9a586a08686757164a05495739543904385327532813282714051542173215321432150219760a940712061203210) = box22007_10_gram12_run32 :=
  run_from_eq row22007Orientation.signs 32 5 0x95baa5b9a586a9b5867585328271a5609560a940a640652095baa5b9a586a08686757164a05495739543904385327532813282714051542173215321432150219760a940712061203210 box22007_10_gram12_run0_eq (box22007_10_gram12_run32_eq)

def box22007_10_gram12 : Tree 12 := .close 37 0x95baa5b9a586a9b5867585328271a5609560a940a640652095baa5b9a586a08686757164a05495739543904385327532813282714051542173215321432150219760a940712061203210
private theorem box22007_10_gram12_checked : box22007_10_gram12.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box22007_10_gram12_run (by decide +kernel)

def box22007_10_gram10 : Tree 12 := .split 98 0xa5b9a5864276a0657460a940a6409510a5b9a086a0659143904340515421432195609460a940a6409510a5b9a0864276a06591439043956094607460a940a6409510a5b9a086a065904340515421432195609460a940a640a5b9a0864276a0659043956094607460a940a6409510a586a086914390434051542143219460a640a0864276904394607460a640a0869043853280328671827140515421432194604276a674a76471649043a0429460746065206120a287a764617260728271405154217120 1 2 (76690720055387) box22007_10_gram11 box22007_10_gram12
private theorem box22007_10_gram10_checked : box22007_10_gram10.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box22007_10_gram10_run box22007_10_gram10_left_eq box22007_10_gram10_right_eq box22007_10_gram11_checked box22007_10_gram12_checked

def box22007_10_gram8 : Tree 12 := .split 12 0x427686757460652075328571405154215021732071203210 0 7 (158085168421424) box22007_10_gram9 box22007_10_gram10
private theorem box22007_10_gram8_checked : box22007_10_gram8.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box22007_10_gram8_run box22007_10_gram8_left_eq box22007_10_gram8_right_eq box22007_10_gram9_checked box22007_10_gram10_checked

def box22007_10_gram6 : Tree 12 := .split 3 0x865360726542 1 2 (69096919650119) box22007_10_gram7 box22007_10_gram8
private theorem box22007_10_gram6_checked : box22007_10_gram6.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box22007_10_gram6_run box22007_10_gram6_left_eq box22007_10_gram6_right_eq box22007_10_gram7_checked box22007_10_gram8_checked

def box22007_10_gram4 : Tree 12 := .split 29 0x54324051427654327460321042762153405153215021746032102153543240515321321021535432532143213210427621535321502174603210 0 7 (148131866482754) box22007_10_gram5 box22007_10_gram6
private theorem box22007_10_gram4_checked : box22007_10_gram4.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box22007_10_gram4_run box22007_10_gram4_left_eq box22007_10_gram4_right_eq box22007_10_gram5_checked box22007_10_gram6_checked

private def box22007_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram3_right.bind (run row22007Orientation.signs 14 0x42765021746021303210405154212130321054324321502121303210))).map Grid.toRows)
private def box22007_10_gram13_run0 : Option (Grid 12) := box22007_10_gram13_run0Rows.map Grid.ofRows
private theorem box22007_10_gram13_run0_eq : (box22007_10_gram3_right.bind (run row22007Orientation.signs 14 0x42765021746021303210405154212130321054324321502121303210)) = box22007_10_gram13_run0 := by decide +kernel

private theorem box22007_10_gram13_run : box22007_10_gram3_right.bind (run row22007Orientation.signs 14 0x42765021746021303210405154212130321054324321502121303210) = box22007_10_gram13_run0 :=
  box22007_10_gram13_run0_eq

private def box22007_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram13_run0 0 0 0 7 (148131866482754) false).map Grid.toRows)
private def box22007_10_gram13_left : Option (Grid 12) := box22007_10_gram13_leftRows.map Grid.ofRows
private theorem box22007_10_gram13_left_eq : splitChild? row22007Orientation.signs box22007_10_gram13_run0 0 0 0 7 (148131866482754) false = box22007_10_gram13_left := by decide +kernel

private def box22007_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram13_run0 0 0 0 7 (148131866482754) true).map Grid.toRows)
private def box22007_10_gram13_right : Option (Grid 12) := box22007_10_gram13_rightRows.map Grid.ofRows
private theorem box22007_10_gram13_right_eq : splitChild? row22007Orientation.signs box22007_10_gram13_run0 0 0 0 7 (148131866482754) true = box22007_10_gram13_right := by decide +kernel

private def box22007_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram13_left.bind (run row22007Orientation.signs 5 0x42104076607240515421))).map Grid.toRows)
private def box22007_10_gram14_run0 : Option (Grid 12) := box22007_10_gram14_run0Rows.map Grid.ofRows
private theorem box22007_10_gram14_run0_eq : (box22007_10_gram13_left.bind (run row22007Orientation.signs 5 0x42104076607240515421)) = box22007_10_gram14_run0 := by decide +kernel

private theorem box22007_10_gram14_run : box22007_10_gram13_left.bind (run row22007Orientation.signs 5 0x42104076607240515421) = box22007_10_gram14_run0 :=
  box22007_10_gram14_run0_eq

def box22007_10_gram14 : Tree 12 := .close 5 0x42104076607240515421
private theorem box22007_10_gram14_checked : box22007_10_gram14.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box22007_10_gram14_run (by decide +kernel)

private def box22007_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram13_right.bind (run row22007Orientation.signs 32 0xa287904381328271405154214276a7647164614274604276405154214321946074604276405154217460427640515421746042606120637261726072405154217120))).map Grid.toRows)
private def box22007_10_gram15_run0 : Option (Grid 12) := box22007_10_gram15_run0Rows.map Grid.ofRows
private theorem box22007_10_gram15_run0_eq : (box22007_10_gram13_right.bind (run row22007Orientation.signs 32 0xa287904381328271405154214276a7647164614274604276405154214321946074604276405154217460427640515421746042606120637261726072405154217120)) = box22007_10_gram15_run0 := by decide +kernel

private def box22007_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram15_run0.bind (run row22007Orientation.signs 1 0xa287))).map Grid.toRows)
private def box22007_10_gram15_run32 : Option (Grid 12) := box22007_10_gram15_run32Rows.map Grid.ofRows
private theorem box22007_10_gram15_run32_eq : (box22007_10_gram15_run0.bind (run row22007Orientation.signs 1 0xa287)) = box22007_10_gram15_run32 := by decide +kernel

private theorem box22007_10_gram15_run : box22007_10_gram13_right.bind (run row22007Orientation.signs 33 0xa287904381328271405154214276a7647164614274604276405154214321946074604276405154217460427640515421746042606120637261726072405154217120) = box22007_10_gram15_run32 :=
  run_from_eq row22007Orientation.signs 32 1 0xa287904381328271405154214276a7647164614274604276405154214321946074604276405154217460427640515421746042606120637261726072405154217120 box22007_10_gram15_run0_eq (box22007_10_gram15_run32_eq)

private def box22007_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram15_run32 0 0 1 2 (94381462124681) false).map Grid.toRows)
private def box22007_10_gram15_left : Option (Grid 12) := box22007_10_gram15_leftRows.map Grid.ofRows
private theorem box22007_10_gram15_left_eq : splitChild? row22007Orientation.signs box22007_10_gram15_run32 0 0 1 2 (94381462124681) false = box22007_10_gram15_left := by decide +kernel

private def box22007_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_10_gram15_run32 0 0 1 2 (94381462124681) true).map Grid.toRows)
private def box22007_10_gram15_right : Option (Grid 12) := box22007_10_gram15_rightRows.map Grid.ofRows
private theorem box22007_10_gram15_right_eq : splitChild? row22007Orientation.signs box22007_10_gram15_run32 0 0 1 2 (94381462124681) true = box22007_10_gram15_right := by decide +kernel

private def box22007_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram15_left.bind (run row22007Orientation.signs 32 0xa096a9b5a06595739043432165909760a560a640654095baa5b9a0864276a9b5a05495739043867140515421432197607460a940a640a54095baa5b9a586a08642767164957390436172614285328132803286718271405154214321976094607460a940a64095406540a0864276867571649043617261428532813280328271405154214321946074604260a64065406520a0868675a674a7647164904386726572a042853275326532813280328271405165418531823154217321532143215021946074606320712061203210))).map Grid.toRows)
private def box22007_10_gram16_run0 : Option (Grid 12) := box22007_10_gram16_run0Rows.map Grid.ofRows
private theorem box22007_10_gram16_run0_eq : (box22007_10_gram15_left.bind (run row22007Orientation.signs 32 0xa096a9b5a06595739043432165909760a560a640654095baa5b9a0864276a9b5a05495739043867140515421432197607460a940a640a54095baa5b9a586a08642767164957390436172614285328132803286718271405154214321976094607460a940a64095406540a0864276867571649043617261428532813280328271405154214321946074604260a64065406520a0868675a674a7647164904386726572a042853275326532813280328271405165418531823154217321532143215021946074606320712061203210)) = box22007_10_gram16_run0 := by decide +kernel

private def box22007_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram16_run0.bind (run row22007Orientation.signs 32 0xa096a9b5a06595739043432165909760a560a640654095baa5b9a0864276a9b5a05495739043867140515421432197607460a940a640a54095baa5b9a586a08642767164957390436172614285328132803286718271405154214321976094607460a940a64095406540a0864276867571649043617261428532813280328271405154214321946074604260a640))).map Grid.toRows)
private def box22007_10_gram16_run32 : Option (Grid 12) := box22007_10_gram16_run32Rows.map Grid.ofRows
private theorem box22007_10_gram16_run32_eq : (box22007_10_gram16_run0.bind (run row22007Orientation.signs 32 0xa096a9b5a06595739043432165909760a560a640654095baa5b9a0864276a9b5a05495739043867140515421432197607460a940a640a54095baa5b9a586a08642767164957390436172614285328132803286718271405154214321976094607460a940a64095406540a0864276867571649043617261428532813280328271405154214321946074604260a640)) = box22007_10_gram16_run32 := by decide +kernel

private def box22007_10_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram16_run32.bind (run row22007Orientation.signs 32 0xa096a9b5a06595739043432165909760a560a640654095baa5b9a0864276a9b5a05495739043867140515421432197607460a940a640a54095baa5b9a586a0864276716495739043617261428532))).map Grid.toRows)
private def box22007_10_gram16_run64 : Option (Grid 12) := box22007_10_gram16_run64Rows.map Grid.ofRows
private theorem box22007_10_gram16_run64_eq : (box22007_10_gram16_run32.bind (run row22007Orientation.signs 32 0xa096a9b5a06595739043432165909760a560a640654095baa5b9a0864276a9b5a05495739043867140515421432197607460a940a640a54095baa5b9a586a0864276716495739043617261428532)) = box22007_10_gram16_run64 := by decide +kernel

private def box22007_10_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram16_run64.bind (run row22007Orientation.signs 7 0xa096a9b5a0659573904343216590))).map Grid.toRows)
private def box22007_10_gram16_run96 : Option (Grid 12) := box22007_10_gram16_run96Rows.map Grid.ofRows
private theorem box22007_10_gram16_run96_eq : (box22007_10_gram16_run64.bind (run row22007Orientation.signs 7 0xa096a9b5a0659573904343216590)) = box22007_10_gram16_run96 := by decide +kernel

private theorem box22007_10_gram16_run : box22007_10_gram15_left.bind (run row22007Orientation.signs 103 0xa096a9b5a06595739043432165909760a560a640654095baa5b9a0864276a9b5a05495739043867140515421432197607460a940a640a54095baa5b9a586a08642767164957390436172614285328132803286718271405154214321976094607460a940a64095406540a0864276867571649043617261428532813280328271405154214321946074604260a64065406520a0868675a674a7647164904386726572a042853275326532813280328271405165418531823154217321532143215021946074606320712061203210) = box22007_10_gram16_run96 :=
  run_from_eq row22007Orientation.signs 32 71 0xa096a9b5a06595739043432165909760a560a640654095baa5b9a0864276a9b5a05495739043867140515421432197607460a940a640a54095baa5b9a586a08642767164957390436172614285328132803286718271405154214321976094607460a940a64095406540a0864276867571649043617261428532813280328271405154214321946074604260a64065406520a0868675a674a7647164904386726572a042853275326532813280328271405165418531823154217321532143215021946074606320712061203210 box22007_10_gram16_run0_eq (run_from_eq row22007Orientation.signs 32 39 0xa096a9b5a06595739043432165909760a560a640654095baa5b9a0864276a9b5a05495739043867140515421432197607460a940a640a54095baa5b9a586a08642767164957390436172614285328132803286718271405154214321976094607460a940a64095406540a0864276867571649043617261428532813280328271405154214321946074604260a640 box22007_10_gram16_run32_eq (run_from_eq row22007Orientation.signs 32 7 0xa096a9b5a06595739043432165909760a560a640654095baa5b9a0864276a9b5a05495739043867140515421432197607460a940a640a54095baa5b9a586a0864276716495739043617261428532 box22007_10_gram16_run64_eq (box22007_10_gram16_run96_eq)))

def box22007_10_gram16 : Tree 12 := .close 103 0xa096a9b5a06595739043432165909760a560a640654095baa5b9a0864276a9b5a05495739043867140515421432197607460a940a640a54095baa5b9a586a08642767164957390436172614285328132803286718271405154214321976094607460a940a64095406540a0864276867571649043617261428532813280328271405154214321946074604260a64065406520a0868675a674a7647164904386726572a042853275326532813280328271405165418531823154217321532143215021946074606320712061203210
private theorem box22007_10_gram16_checked : box22007_10_gram16.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box22007_10_gram16_run (by decide +kernel)

private def box22007_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram15_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b5957386728532753282718231732153219760a940a640a5406540652071203210a0867064a054542194604260a640a54021303210a587a08673858675a67480739043a04285327532653281328271405165418531823154217321532143215021213071203210))).map Grid.toRows)
private def box22007_10_gram17_run0 : Option (Grid 12) := box22007_10_gram17_run0Rows.map Grid.ofRows
private theorem box22007_10_gram17_run0_eq : (box22007_10_gram15_right.bind (run row22007Orientation.signs 32 0xa5b9a586a9b5957386728532753282718231732153219760a940a640a5406540652071203210a0867064a054542194604260a640a54021303210a587a08673858675a67480739043a04285327532653281328271405165418531823154217321532143215021213071203210)) = box22007_10_gram17_run0 := by decide +kernel

private def box22007_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_10_gram17_run0.bind (run row22007Orientation.signs 22 0xa5b9a586a9b5957386728532753282718231732153219760a940a640a5406540652071203210a0867064a054))).map Grid.toRows)
private def box22007_10_gram17_run32 : Option (Grid 12) := box22007_10_gram17_run32Rows.map Grid.ofRows
private theorem box22007_10_gram17_run32_eq : (box22007_10_gram17_run0.bind (run row22007Orientation.signs 22 0xa5b9a586a9b5957386728532753282718231732153219760a940a640a5406540652071203210a0867064a054)) = box22007_10_gram17_run32 := by decide +kernel

private theorem box22007_10_gram17_run : box22007_10_gram15_right.bind (run row22007Orientation.signs 54 0xa5b9a586a9b5957386728532753282718231732153219760a940a640a5406540652071203210a0867064a054542194604260a640a54021303210a587a08673858675a67480739043a04285327532653281328271405165418531823154217321532143215021213071203210) = box22007_10_gram17_run32 :=
  run_from_eq row22007Orientation.signs 32 22 0xa5b9a586a9b5957386728532753282718231732153219760a940a640a5406540652071203210a0867064a054542194604260a640a54021303210a587a08673858675a67480739043a04285327532653281328271405165418531823154217321532143215021213071203210 box22007_10_gram17_run0_eq (box22007_10_gram17_run32_eq)

def box22007_10_gram17 : Tree 12 := .close 54 0xa5b9a586a9b5957386728532753282718231732153219760a940a640a5406540652071203210a0867064a054542194604260a640a54021303210a587a08673858675a67480739043a04285327532653281328271405165418531823154217321532143215021213071203210
private theorem box22007_10_gram17_checked : box22007_10_gram17.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box22007_10_gram17_run (by decide +kernel)

def box22007_10_gram15 : Tree 12 := .split 33 0xa287904381328271405154214276a7647164614274604276405154214321946074604276405154217460427640515421746042606120637261726072405154217120 1 2 (94381462124681) box22007_10_gram16 box22007_10_gram17
private theorem box22007_10_gram15_checked : box22007_10_gram15.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box22007_10_gram15_run box22007_10_gram15_left_eq box22007_10_gram15_right_eq box22007_10_gram16_checked box22007_10_gram17_checked

def box22007_10_gram13 : Tree 12 := .split 14 0x42765021746021303210405154212130321054324321502121303210 0 7 (148131866482754) box22007_10_gram14 box22007_10_gram15
private theorem box22007_10_gram13_checked : box22007_10_gram13.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box22007_10_gram13_run box22007_10_gram13_left_eq box22007_10_gram13_right_eq box22007_10_gram14_checked box22007_10_gram15_checked

def box22007_10_gram3 : Tree 12 := .split 2 0x60727420 1 2 (84284520460655) box22007_10_gram4 box22007_10_gram13
theorem box22007_10_gram3_checked : box22007_10_gram3.checkToFrom row22007Orientation.signs (fun _ => false) box22007_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box22007_10_gram3_run box22007_10_gram3_left_eq box22007_10_gram3_right_eq box22007_10_gram4_checked box22007_10_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

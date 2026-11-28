module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box13.Bounds

/-! # Gram checks for row 23830 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23830_13_gram42_run : box23830_13_gram30_right.bind (run row23830Orientation.signs 0 0x0) = box23830_13_gram30_right :=
  run_from_zero row23830Orientation.signs 0 box23830_13_gram30_right

private def box23830_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram30_right 0 0 0 5 (198219201960087) false).map Grid.toRows)
private def box23830_13_gram42_left : Option (Grid 12) := box23830_13_gram42_leftRows.map Grid.ofRows
private theorem box23830_13_gram42_left_eq : splitChild? row23830Orientation.signs box23830_13_gram30_right 0 0 0 5 (198219201960087) false = box23830_13_gram42_left := by decide +kernel

private def box23830_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram30_right 0 0 0 5 (198219201960087) true).map Grid.toRows)
private def box23830_13_gram42_right : Option (Grid 12) := box23830_13_gram42_rightRows.map Grid.ofRows
private theorem box23830_13_gram42_right_eq : splitChild? row23830Orientation.signs box23830_13_gram30_right 0 0 0 5 (198219201960087) true = box23830_13_gram42_right := by decide +kernel

private def box23830_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram42_left.bind (run row23830Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23830_13_gram43_run0 : Option (Grid 12) := box23830_13_gram43_run0Rows.map Grid.ofRows
private theorem box23830_13_gram43_run0_eq : (box23830_13_gram42_left.bind (run row23830Orientation.signs 1 0x5310)) = box23830_13_gram43_run0 := by decide +kernel

private theorem box23830_13_gram43_run : box23830_13_gram42_left.bind (run row23830Orientation.signs 1 0x5310) = box23830_13_gram43_run0 :=
  box23830_13_gram43_run0_eq

private def box23830_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram43_run0 0 0 1 11 (86893680194448) false).map Grid.toRows)
private def box23830_13_gram43_left : Option (Grid 12) := box23830_13_gram43_leftRows.map Grid.ofRows
private theorem box23830_13_gram43_left_eq : splitChild? row23830Orientation.signs box23830_13_gram43_run0 0 0 1 11 (86893680194448) false = box23830_13_gram43_left := by decide +kernel

private def box23830_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram43_run0 0 0 1 11 (86893680194448) true).map Grid.toRows)
private def box23830_13_gram43_right : Option (Grid 12) := box23830_13_gram43_rightRows.map Grid.ofRows
private theorem box23830_13_gram43_right_eq : splitChild? row23830Orientation.signs box23830_13_gram43_run0 0 0 1 11 (86893680194448) true = box23830_13_gram43_right := by decide +kernel

private def box23830_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram43_left.bind (run row23830Orientation.signs 18 0x94b064b0b690649032407420425390437432703294b03240738542534351405154b1b051))).map Grid.toRows)
private def box23830_13_gram44_run0 : Option (Grid 12) := box23830_13_gram44_run0Rows.map Grid.ofRows
private theorem box23830_13_gram44_run0_eq : (box23830_13_gram43_left.bind (run row23830Orientation.signs 18 0x94b064b0b690649032407420425390437432703294b03240738542534351405154b1b051)) = box23830_13_gram44_run0 := by decide +kernel

private theorem box23830_13_gram44_run : box23830_13_gram43_left.bind (run row23830Orientation.signs 18 0x94b064b0b690649032407420425390437432703294b03240738542534351405154b1b051) = box23830_13_gram44_run0 :=
  box23830_13_gram44_run0_eq

private def box23830_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram44_run0 0 0 0 5 (192848810022344) false).map Grid.toRows)
private def box23830_13_gram44_left : Option (Grid 12) := box23830_13_gram44_leftRows.map Grid.ofRows
private theorem box23830_13_gram44_left_eq : splitChild? row23830Orientation.signs box23830_13_gram44_run0 0 0 0 5 (192848810022344) false = box23830_13_gram44_left := by decide +kernel

private def box23830_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram44_run0 0 0 0 5 (192848810022344) true).map Grid.toRows)
private def box23830_13_gram44_right : Option (Grid 12) := box23830_13_gram44_rightRows.map Grid.ofRows
private theorem box23830_13_gram44_right_eq : splitChild? row23830Orientation.signs box23830_13_gram44_run0 0 0 0 5 (192848810022344) true = box23830_13_gram44_right := by decide +kernel

private def box23830_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram44_left.bind (run row23830Orientation.signs 32 0x9064904360727642704294b064b0b690742064a774a676a4425390436072705276427532743294b064b0b690649032407420738576a44253904375324351b05140515310))).map Grid.toRows)
private def box23830_13_gram45_run0 : Option (Grid 12) := box23830_13_gram45_run0Rows.map Grid.ofRows
private theorem box23830_13_gram45_run0_eq : (box23830_13_gram44_left.bind (run row23830Orientation.signs 32 0x9064904360727642704294b064b0b690742064a774a676a4425390436072705276427532743294b064b0b690649032407420738576a44253904375324351b05140515310)) = box23830_13_gram45_run0 := by decide +kernel

private def box23830_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram45_run0.bind (run row23830Orientation.signs 2 0x90649043))).map Grid.toRows)
private def box23830_13_gram45_run32 : Option (Grid 12) := box23830_13_gram45_run32Rows.map Grid.ofRows
private theorem box23830_13_gram45_run32_eq : (box23830_13_gram45_run0.bind (run row23830Orientation.signs 2 0x90649043)) = box23830_13_gram45_run32 := by decide +kernel

private theorem box23830_13_gram45_run : box23830_13_gram44_left.bind (run row23830Orientation.signs 34 0x9064904360727642704294b064b0b690742064a774a676a4425390436072705276427532743294b064b0b690649032407420738576a44253904375324351b05140515310) = box23830_13_gram45_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0x9064904360727642704294b064b0b690742064a774a676a4425390436072705276427532743294b064b0b690649032407420738576a44253904375324351b05140515310 box23830_13_gram45_run0_eq (box23830_13_gram45_run32_eq)

def box23830_13_gram45 : Tree 12 := .close 34 0x9064904360727642704294b064b0b690742064a774a676a4425390436072705276427532743294b064b0b690649032407420738576a44253904375324351b05140515310
private theorem box23830_13_gram45_checked : box23830_13_gram45.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram45_run (by decide +kernel)

private def box23830_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram44_right.bind (run row23830Orientation.signs 28 0x76a4764264b0b69064a774a676a4425390436072705276427532743294b064b0b690649032407420738576a4425390434351b05140515310))).map Grid.toRows)
private def box23830_13_gram46_run0 : Option (Grid 12) := box23830_13_gram46_run0Rows.map Grid.ofRows
private theorem box23830_13_gram46_run0_eq : (box23830_13_gram44_right.bind (run row23830Orientation.signs 28 0x76a4764264b0b69064a774a676a4425390436072705276427532743294b064b0b690649032407420738576a4425390434351b05140515310)) = box23830_13_gram46_run0 := by decide +kernel

private theorem box23830_13_gram46_run : box23830_13_gram44_right.bind (run row23830Orientation.signs 28 0x76a4764264b0b69064a774a676a4425390436072705276427532743294b064b0b690649032407420738576a4425390434351b05140515310) = box23830_13_gram46_run0 :=
  box23830_13_gram46_run0_eq

def box23830_13_gram46 : Tree 12 := .close 28 0x76a4764264b0b69064a774a676a4425390436072705276427532743294b064b0b690649032407420738576a4425390434351b05140515310
private theorem box23830_13_gram46_checked : box23830_13_gram46.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram46_run (by decide +kernel)

def box23830_13_gram44 : Tree 12 := .split 18 0x94b064b0b690649032407420425390437432703294b03240738542534351405154b1b051 0 5 (192848810022344) box23830_13_gram45 box23830_13_gram46
private theorem box23830_13_gram44_checked : box23830_13_gram44.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram44_run box23830_13_gram44_left_eq box23830_13_gram44_right_eq box23830_13_gram45_checked box23830_13_gram46_checked

private def box23830_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram43_right.bind (run row23830Orientation.signs 18 0x3240742073854253703294b064b0b69032404253904394b090434351405194b054b1b051))).map Grid.toRows)
private def box23830_13_gram47_run0 : Option (Grid 12) := box23830_13_gram47_run0Rows.map Grid.ofRows
private theorem box23830_13_gram47_run0_eq : (box23830_13_gram43_right.bind (run row23830Orientation.signs 18 0x3240742073854253703294b064b0b69032404253904394b090434351405194b054b1b051)) = box23830_13_gram47_run0 := by decide +kernel

private theorem box23830_13_gram47_run : box23830_13_gram43_right.bind (run row23830Orientation.signs 18 0x3240742073854253703294b064b0b69032404253904394b090434351405194b054b1b051) = box23830_13_gram47_run0 :=
  box23830_13_gram47_run0_eq

private def box23830_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram47_run0 0 0 0 5 (192848810022344) false).map Grid.toRows)
private def box23830_13_gram47_left : Option (Grid 12) := box23830_13_gram47_leftRows.map Grid.ofRows
private theorem box23830_13_gram47_left_eq : splitChild? row23830Orientation.signs box23830_13_gram47_run0 0 0 0 5 (192848810022344) false = box23830_13_gram47_left := by decide +kernel

private def box23830_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram47_run0 0 0 0 5 (192848810022344) true).map Grid.toRows)
private def box23830_13_gram47_right : Option (Grid 12) := box23830_13_gram47_rightRows.map Grid.ofRows
private theorem box23830_13_gram47_right_eq : splitChild? row23830Orientation.signs box23830_13_gram47_run0 0 0 0 5 (192848810022344) true = box23830_13_gram47_right := by decide +kernel

private def box23830_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram47_left.bind (run row23830Orientation.signs 30 0x60a4a0946094a07294b064b0b69064a774a6a296a27676a4a9649243904376427432703294b064b0b690649032407420425390434351b05140515310))).map Grid.toRows)
private def box23830_13_gram48_run0 : Option (Grid 12) := box23830_13_gram48_run0Rows.map Grid.ofRows
private theorem box23830_13_gram48_run0_eq : (box23830_13_gram47_left.bind (run row23830Orientation.signs 30 0x60a4a0946094a07294b064b0b69064a774a6a296a27676a4a9649243904376427432703294b064b0b690649032407420425390434351b05140515310)) = box23830_13_gram48_run0 := by decide +kernel

private theorem box23830_13_gram48_run : box23830_13_gram47_left.bind (run row23830Orientation.signs 30 0x60a4a0946094a07294b064b0b69064a774a6a296a27676a4a9649243904376427432703294b064b0b690649032407420425390434351b05140515310) = box23830_13_gram48_run0 :=
  box23830_13_gram48_run0_eq

def box23830_13_gram48 : Tree 12 := .close 30 0x60a4a0946094a07294b064b0b69064a774a6a296a27676a4a9649243904376427432703294b064b0b690649032407420425390434351b05140515310
private theorem box23830_13_gram48_checked : box23830_13_gram48.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram48_run (by decide +kernel)

private def box23830_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram47_right.bind (run row23830Orientation.signs 32 0xa07676a460a4a0946094a9649043a072764294b064b0b690b640742064a774a6a296a27676a442539243904360727052764275327432703294b064b0b690649032407420738576a44253904375324351b05140515310))).map Grid.toRows)
private def box23830_13_gram49_run0 : Option (Grid 12) := box23830_13_gram49_run0Rows.map Grid.ofRows
private theorem box23830_13_gram49_run0_eq : (box23830_13_gram47_right.bind (run row23830Orientation.signs 32 0xa07676a460a4a0946094a9649043a072764294b064b0b690b640742064a774a6a296a27676a442539243904360727052764275327432703294b064b0b690649032407420738576a44253904375324351b05140515310)) = box23830_13_gram49_run0 := by decide +kernel

private def box23830_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram49_run0.bind (run row23830Orientation.signs 11 0xa07676a460a4a0946094a9649043a072764294b064b0))).map Grid.toRows)
private def box23830_13_gram49_run32 : Option (Grid 12) := box23830_13_gram49_run32Rows.map Grid.ofRows
private theorem box23830_13_gram49_run32_eq : (box23830_13_gram49_run0.bind (run row23830Orientation.signs 11 0xa07676a460a4a0946094a9649043a072764294b064b0)) = box23830_13_gram49_run32 := by decide +kernel

private theorem box23830_13_gram49_run : box23830_13_gram47_right.bind (run row23830Orientation.signs 43 0xa07676a460a4a0946094a9649043a072764294b064b0b690b640742064a774a6a296a27676a442539243904360727052764275327432703294b064b0b690649032407420738576a44253904375324351b05140515310) = box23830_13_gram49_run32 :=
  run_from_eq row23830Orientation.signs 32 11 0xa07676a460a4a0946094a9649043a072764294b064b0b690b640742064a774a6a296a27676a442539243904360727052764275327432703294b064b0b690649032407420738576a44253904375324351b05140515310 box23830_13_gram49_run0_eq (box23830_13_gram49_run32_eq)

def box23830_13_gram49 : Tree 12 := .close 43 0xa07676a460a4a0946094a9649043a072764294b064b0b690b640742064a774a6a296a27676a442539243904360727052764275327432703294b064b0b690649032407420738576a44253904375324351b05140515310
private theorem box23830_13_gram49_checked : box23830_13_gram49.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram49_run (by decide +kernel)

def box23830_13_gram47 : Tree 12 := .split 18 0x3240742073854253703294b064b0b69032404253904394b090434351405194b054b1b051 0 5 (192848810022344) box23830_13_gram48 box23830_13_gram49
private theorem box23830_13_gram47_checked : box23830_13_gram47.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram43_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram47_run box23830_13_gram47_left_eq box23830_13_gram47_right_eq box23830_13_gram48_checked box23830_13_gram49_checked

def box23830_13_gram43 : Tree 12 := .split 1 0x5310 1 11 (86893680194448) box23830_13_gram44 box23830_13_gram47
private theorem box23830_13_gram43_checked : box23830_13_gram43.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram42_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram43_run box23830_13_gram43_left_eq box23830_13_gram43_right_eq box23830_13_gram44_checked box23830_13_gram47_checked

private def box23830_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram42_right.bind (run row23830Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23830_13_gram50_run0 : Option (Grid 12) := box23830_13_gram50_run0Rows.map Grid.ofRows
private theorem box23830_13_gram50_run0_eq : (box23830_13_gram42_right.bind (run row23830Orientation.signs 1 0x5310)) = box23830_13_gram50_run0 := by decide +kernel

private theorem box23830_13_gram50_run : box23830_13_gram42_right.bind (run row23830Orientation.signs 1 0x5310) = box23830_13_gram50_run0 :=
  box23830_13_gram50_run0_eq

private def box23830_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram50_run0 0 0 1 11 (86893680194448) false).map Grid.toRows)
private def box23830_13_gram50_left : Option (Grid 12) := box23830_13_gram50_leftRows.map Grid.ofRows
private theorem box23830_13_gram50_left_eq : splitChild? row23830Orientation.signs box23830_13_gram50_run0 0 0 1 11 (86893680194448) false = box23830_13_gram50_left := by decide +kernel

private def box23830_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram50_run0 0 0 1 11 (86893680194448) true).map Grid.toRows)
private def box23830_13_gram50_right : Option (Grid 12) := box23830_13_gram50_rightRows.map Grid.ofRows
private theorem box23830_13_gram50_right_eq : splitChild? row23830Orientation.signs box23830_13_gram50_run0 0 0 1 11 (86893680194448) true = box23830_13_gram50_right := by decide +kernel

private def box23830_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram50_left.bind (run row23830Orientation.signs 32 0xa372a29676a4a2439243a37294b064b0b690a2439043a372743294b0649032407420a296738582534253a24392439043a3727532703294b032407385a3944253753232407385425390434351405194b054b1b051))).map Grid.toRows)
private def box23830_13_gram51_run0 : Option (Grid 12) := box23830_13_gram51_run0Rows.map Grid.ofRows
private theorem box23830_13_gram51_run0_eq : (box23830_13_gram50_left.bind (run row23830Orientation.signs 32 0xa372a29676a4a2439243a37294b064b0b690a2439043a372743294b0649032407420a296738582534253a24392439043a3727532703294b032407385a3944253753232407385425390434351405194b054b1b051)) = box23830_13_gram51_run0 := by decide +kernel

private def box23830_13_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram51_run0.bind (run row23830Orientation.signs 10 0xa372a29676a4a2439243a37294b064b0b690a243))).map Grid.toRows)
private def box23830_13_gram51_run32 : Option (Grid 12) := box23830_13_gram51_run32Rows.map Grid.ofRows
private theorem box23830_13_gram51_run32_eq : (box23830_13_gram51_run0.bind (run row23830Orientation.signs 10 0xa372a29676a4a2439243a37294b064b0b690a243)) = box23830_13_gram51_run32 := by decide +kernel

private theorem box23830_13_gram51_run : box23830_13_gram50_left.bind (run row23830Orientation.signs 42 0xa372a29676a4a2439243a37294b064b0b690a2439043a372743294b0649032407420a296738582534253a24392439043a3727532703294b032407385a3944253753232407385425390434351405194b054b1b051) = box23830_13_gram51_run32 :=
  run_from_eq row23830Orientation.signs 32 10 0xa372a29676a4a2439243a37294b064b0b690a2439043a372743294b0649032407420a296738582534253a24392439043a3727532703294b032407385a3944253753232407385425390434351405194b054b1b051 box23830_13_gram51_run0_eq (box23830_13_gram51_run32_eq)

private def box23830_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram51_run32 0 0 0 5 (203589593897830) false).map Grid.toRows)
private def box23830_13_gram51_left : Option (Grid 12) := box23830_13_gram51_leftRows.map Grid.ofRows
private theorem box23830_13_gram51_left_eq : splitChild? row23830Orientation.signs box23830_13_gram51_run32 0 0 0 5 (203589593897830) false = box23830_13_gram51_left := by decide +kernel

private def box23830_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram51_run32 0 0 0 5 (203589593897830) true).map Grid.toRows)
private def box23830_13_gram51_right : Option (Grid 12) := box23830_13_gram51_rightRows.map Grid.ofRows
private theorem box23830_13_gram51_right_eq : splitChild? row23830Orientation.signs box23830_13_gram51_run32 0 0 0 5 (203589593897830) true = box23830_13_gram51_right := by decide +kernel

private def box23830_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram51_left.bind (run row23830Orientation.signs 32 0xa493a943a37294b0a96073b8a08770b6a296a276a875b765a8b4a5b480b476a4a394a094a8749243904365b265726072b762705276427532843294b064b0b690ba60a96032408430742064a774a6738580b476a4a094a964825342539043a07260727052764275328432743294b064b0b6906490324084307420b310a296738580b442538053a24392439043753284324351b251b051405121505310))).map Grid.toRows)
private def box23830_13_gram52_run0 : Option (Grid 12) := box23830_13_gram52_run0Rows.map Grid.ofRows
private theorem box23830_13_gram52_run0_eq : (box23830_13_gram51_left.bind (run row23830Orientation.signs 32 0xa493a943a37294b0a96073b8a08770b6a296a276a875b765a8b4a5b480b476a4a394a094a8749243904365b265726072b762705276427532843294b064b0b690ba60a96032408430742064a774a6738580b476a4a094a964825342539043a07260727052764275328432743294b064b0b6906490324084307420b310a296738580b442538053a24392439043753284324351b251b051405121505310)) = box23830_13_gram52_run0 := by decide +kernel

private def box23830_13_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram52_run0.bind (run row23830Orientation.signs 32 0xa493a943a37294b0a96073b8a08770b6a296a276a875b765a8b4a5b480b476a4a394a094a8749243904365b265726072b762705276427532843294b064b0b690ba60a96032408430742064a774a6738580b476a4a094a96482534253))).map Grid.toRows)
private def box23830_13_gram52_run32 : Option (Grid 12) := box23830_13_gram52_run32Rows.map Grid.ofRows
private theorem box23830_13_gram52_run32_eq : (box23830_13_gram52_run0.bind (run row23830Orientation.signs 32 0xa493a943a37294b0a96073b8a08770b6a296a276a875b765a8b4a5b480b476a4a394a094a8749243904365b265726072b762705276427532843294b064b0b690ba60a96032408430742064a774a6738580b476a4a094a96482534253)) = box23830_13_gram52_run32 := by decide +kernel

private def box23830_13_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram52_run32.bind (run row23830Orientation.signs 14 0xa493a943a37294b0a96073b8a08770b6a296a276a875b765a8b4a5b4))).map Grid.toRows)
private def box23830_13_gram52_run64 : Option (Grid 12) := box23830_13_gram52_run64Rows.map Grid.ofRows
private theorem box23830_13_gram52_run64_eq : (box23830_13_gram52_run32.bind (run row23830Orientation.signs 14 0xa493a943a37294b0a96073b8a08770b6a296a276a875b765a8b4a5b4)) = box23830_13_gram52_run64 := by decide +kernel

private theorem box23830_13_gram52_run : box23830_13_gram51_left.bind (run row23830Orientation.signs 78 0xa493a943a37294b0a96073b8a08770b6a296a276a875b765a8b4a5b480b476a4a394a094a8749243904365b265726072b762705276427532843294b064b0b690ba60a96032408430742064a774a6738580b476a4a094a964825342539043a07260727052764275328432743294b064b0b6906490324084307420b310a296738580b442538053a24392439043753284324351b251b051405121505310) = box23830_13_gram52_run64 :=
  run_from_eq row23830Orientation.signs 32 46 0xa493a943a37294b0a96073b8a08770b6a296a276a875b765a8b4a5b480b476a4a394a094a8749243904365b265726072b762705276427532843294b064b0b690ba60a96032408430742064a774a6738580b476a4a094a964825342539043a07260727052764275328432743294b064b0b6906490324084307420b310a296738580b442538053a24392439043753284324351b251b051405121505310 box23830_13_gram52_run0_eq (run_from_eq row23830Orientation.signs 32 14 0xa493a943a37294b0a96073b8a08770b6a296a276a875b765a8b4a5b480b476a4a394a094a8749243904365b265726072b762705276427532843294b064b0b690ba60a96032408430742064a774a6738580b476a4a094a96482534253 box23830_13_gram52_run32_eq (box23830_13_gram52_run64_eq))

def box23830_13_gram52 : Tree 12 := .close 78 0xa493a943a37294b0a96073b8a08770b6a296a276a875b765a8b4a5b480b476a4a394a094a8749243904365b265726072b762705276427532843294b064b0b690ba60a96032408430742064a774a6738580b476a4a094a964825342539043a07260727052764275328432743294b064b0b6906490324084307420b310a296738580b442538053a24392439043753284324351b251b051405121505310
private theorem box23830_13_gram52_checked : box23830_13_gram52.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram52_run (by decide +kernel)

private def box23830_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram51_right.bind (run row23830Orientation.signs 32 0x652060b880a770a6a8758675a8b4a5b476a460a4a094ba74904365926572a0727562765285b194b0b6906490ba60a96076a4a094a9648153a243924390436592a0726072b76270527642753285b194b0b69064909240324084307420951086b974a6a296738580b476a4a394a964425381539543a24392439043a372764275328432743294b064b091b0b6906490324084307420a296738580b498b3825342538053a2439243904375328432b3514351b251b051405121505310))).map Grid.toRows)
private def box23830_13_gram53_run0 : Option (Grid 12) := box23830_13_gram53_run0Rows.map Grid.ofRows
private theorem box23830_13_gram53_run0_eq : (box23830_13_gram51_right.bind (run row23830Orientation.signs 32 0x652060b880a770a6a8758675a8b4a5b476a460a4a094ba74904365926572a0727562765285b194b0b6906490ba60a96076a4a094a9648153a243924390436592a0726072b76270527642753285b194b0b69064909240324084307420951086b974a6a296738580b476a4a394a964425381539543a24392439043a372764275328432743294b064b091b0b6906490324084307420a296738580b498b3825342538053a2439243904375328432b3514351b251b051405121505310)) = box23830_13_gram53_run0 := by decide +kernel

private def box23830_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram53_run0.bind (run row23830Orientation.signs 32 0x652060b880a770a6a8758675a8b4a5b476a460a4a094ba74904365926572a0727562765285b194b0b6906490ba60a96076a4a094a9648153a243924390436592a0726072b76270527642753285b194b0b69064909240324084307420951086b974a6a296738580b476a4a394a964425381539543a24392439043))).map Grid.toRows)
private def box23830_13_gram53_run32 : Option (Grid 12) := box23830_13_gram53_run32Rows.map Grid.ofRows
private theorem box23830_13_gram53_run32_eq : (box23830_13_gram53_run0.bind (run row23830Orientation.signs 32 0x652060b880a770a6a8758675a8b4a5b476a460a4a094ba74904365926572a0727562765285b194b0b6906490ba60a96076a4a094a9648153a243924390436592a0726072b76270527642753285b194b0b69064909240324084307420951086b974a6a296738580b476a4a394a964425381539543a24392439043)) = box23830_13_gram53_run32 := by decide +kernel

private def box23830_13_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram53_run32.bind (run row23830Orientation.signs 29 0x652060b880a770a6a8758675a8b4a5b476a460a4a094ba74904365926572a0727562765285b194b0b6906490ba60a96076a4a094a9648153a243))).map Grid.toRows)
private def box23830_13_gram53_run64 : Option (Grid 12) := box23830_13_gram53_run64Rows.map Grid.ofRows
private theorem box23830_13_gram53_run64_eq : (box23830_13_gram53_run32.bind (run row23830Orientation.signs 29 0x652060b880a770a6a8758675a8b4a5b476a460a4a094ba74904365926572a0727562765285b194b0b6906490ba60a96076a4a094a9648153a243)) = box23830_13_gram53_run64 := by decide +kernel

private theorem box23830_13_gram53_run : box23830_13_gram51_right.bind (run row23830Orientation.signs 93 0x652060b880a770a6a8758675a8b4a5b476a460a4a094ba74904365926572a0727562765285b194b0b6906490ba60a96076a4a094a9648153a243924390436592a0726072b76270527642753285b194b0b69064909240324084307420951086b974a6a296738580b476a4a394a964425381539543a24392439043a372764275328432743294b064b091b0b6906490324084307420a296738580b498b3825342538053a2439243904375328432b3514351b251b051405121505310) = box23830_13_gram53_run64 :=
  run_from_eq row23830Orientation.signs 32 61 0x652060b880a770a6a8758675a8b4a5b476a460a4a094ba74904365926572a0727562765285b194b0b6906490ba60a96076a4a094a9648153a243924390436592a0726072b76270527642753285b194b0b69064909240324084307420951086b974a6a296738580b476a4a394a964425381539543a24392439043a372764275328432743294b064b091b0b6906490324084307420a296738580b498b3825342538053a2439243904375328432b3514351b251b051405121505310 box23830_13_gram53_run0_eq (run_from_eq row23830Orientation.signs 32 29 0x652060b880a770a6a8758675a8b4a5b476a460a4a094ba74904365926572a0727562765285b194b0b6906490ba60a96076a4a094a9648153a243924390436592a0726072b76270527642753285b194b0b69064909240324084307420951086b974a6a296738580b476a4a394a964425381539543a24392439043 box23830_13_gram53_run32_eq (box23830_13_gram53_run64_eq))

def box23830_13_gram53 : Tree 12 := .close 93 0x652060b880a770a6a8758675a8b4a5b476a460a4a094ba74904365926572a0727562765285b194b0b6906490ba60a96076a4a094a9648153a243924390436592a0726072b76270527642753285b194b0b69064909240324084307420951086b974a6a296738580b476a4a394a964425381539543a24392439043a372764275328432743294b064b091b0b6906490324084307420a296738580b498b3825342538053a2439243904375328432b3514351b251b051405121505310
private theorem box23830_13_gram53_checked : box23830_13_gram53.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram53_run (by decide +kernel)

def box23830_13_gram51 : Tree 12 := .split 42 0xa372a29676a4a2439243a37294b064b0b690a2439043a372743294b0649032407420a296738582534253a24392439043a3727532703294b032407385a3944253753232407385425390434351405194b054b1b051 0 5 (203589593897830) box23830_13_gram52 box23830_13_gram53
private theorem box23830_13_gram51_checked : box23830_13_gram51.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram50_left = true :=
  Tree.checkToFrom_split_eq box23830_13_gram51_run box23830_13_gram51_left_eq box23830_13_gram51_right_eq box23830_13_gram52_checked box23830_13_gram53_checked

private def box23830_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram50_right.bind (run row23830Orientation.signs 32 0xa372a296a2439243a37294b0a2439043a37294b0a2967385a394a24392439043a3727532703294b03240a296738582534253a24392439043a372753294b032407385a39442539043753294b032407385425390434351405154b1b051))).map Grid.toRows)
private def box23830_13_gram54_run0 : Option (Grid 12) := box23830_13_gram54_run0Rows.map Grid.ofRows
private theorem box23830_13_gram54_run0_eq : (box23830_13_gram50_right.bind (run row23830Orientation.signs 32 0xa372a296a2439243a37294b0a2439043a37294b0a2967385a394a24392439043a3727532703294b03240a296738582534253a24392439043a372753294b032407385a39442539043753294b032407385425390434351405154b1b051)) = box23830_13_gram54_run0 := by decide +kernel

private def box23830_13_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram54_run0.bind (run row23830Orientation.signs 14 0xa372a296a2439243a37294b0a2439043a37294b0a2967385a394a243))).map Grid.toRows)
private def box23830_13_gram54_run32 : Option (Grid 12) := box23830_13_gram54_run32Rows.map Grid.ofRows
private theorem box23830_13_gram54_run32_eq : (box23830_13_gram54_run0.bind (run row23830Orientation.signs 14 0xa372a296a2439243a37294b0a2439043a37294b0a2967385a394a243)) = box23830_13_gram54_run32 := by decide +kernel

private theorem box23830_13_gram54_run : box23830_13_gram50_right.bind (run row23830Orientation.signs 46 0xa372a296a2439243a37294b0a2439043a37294b0a2967385a394a24392439043a3727532703294b03240a296738582534253a24392439043a372753294b032407385a39442539043753294b032407385425390434351405154b1b051) = box23830_13_gram54_run32 :=
  run_from_eq row23830Orientation.signs 32 14 0xa372a296a2439243a37294b0a2439043a37294b0a2967385a394a24392439043a3727532703294b03240a296738582534253a24392439043a372753294b032407385a39442539043753294b032407385425390434351405154b1b051 box23830_13_gram54_run0_eq (box23830_13_gram54_run32_eq)

private def box23830_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram54_run32 0 0 0 5 (203589593897830) false).map Grid.toRows)
private def box23830_13_gram54_left : Option (Grid 12) := box23830_13_gram54_leftRows.map Grid.ofRows
private theorem box23830_13_gram54_left_eq : splitChild? row23830Orientation.signs box23830_13_gram54_run32 0 0 0 5 (203589593897830) false = box23830_13_gram54_left := by decide +kernel

private def box23830_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram54_run32 0 0 0 5 (203589593897830) true).map Grid.toRows)
private def box23830_13_gram54_right : Option (Grid 12) := box23830_13_gram54_rightRows.map Grid.ofRows
private theorem box23830_13_gram54_right_eq : splitChild? row23830Orientation.signs box23830_13_gram54_run32 0 0 0 5 (203589593897830) true = box23830_13_gram54_right := by decide +kernel

private def box23830_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram54_left.bind (run row23830Orientation.signs 32 0x205442a3a273a3727342a271a240324073b8a187a08771b674a6a296a875a8b4a5b4a1b471b480b4b7a476a4a394a0947094ba74a87442538153924390436172b76297627642972194b064b0b690ba60a960924032408430742064a774a680b476a4a094a96442539043a072705276427532743294b064b091b0b69064903240843074207120b310a296738580b442538053a24392439043753284324351b251b051405121505310))).map Grid.toRows)
private def box23830_13_gram55_run0 : Option (Grid 12) := box23830_13_gram55_run0Rows.map Grid.ofRows
private theorem box23830_13_gram55_run0_eq : (box23830_13_gram54_left.bind (run row23830Orientation.signs 32 0x205442a3a273a3727342a271a240324073b8a187a08771b674a6a296a875a8b4a5b4a1b471b480b4b7a476a4a394a0947094ba74a87442538153924390436172b76297627642972194b064b0b690ba60a960924032408430742064a774a680b476a4a094a96442539043a072705276427532743294b064b091b0b69064903240843074207120b310a296738580b442538053a24392439043753284324351b251b051405121505310)) = box23830_13_gram55_run0 := by decide +kernel

private def box23830_13_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram55_run0.bind (run row23830Orientation.signs 32 0x205442a3a273a3727342a271a240324073b8a187a08771b674a6a296a875a8b4a5b4a1b471b480b4b7a476a4a394a0947094ba74a87442538153924390436172b76297627642972194b064b0b690ba60a960924032408430742064a774a680b476a4a094a9644253))).map Grid.toRows)
private def box23830_13_gram55_run32 : Option (Grid 12) := box23830_13_gram55_run32Rows.map Grid.ofRows
private theorem box23830_13_gram55_run32_eq : (box23830_13_gram55_run0.bind (run row23830Orientation.signs 32 0x205442a3a273a3727342a271a240324073b8a187a08771b674a6a296a875a8b4a5b4a1b471b480b4b7a476a4a394a0947094ba74a87442538153924390436172b76297627642972194b064b0b690ba60a960924032408430742064a774a680b476a4a094a9644253)) = box23830_13_gram55_run32 := by decide +kernel

private def box23830_13_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram55_run32.bind (run row23830Orientation.signs 20 0x205442a3a273a3727342a271a240324073b8a187a08771b674a6a296a875a8b4a5b4a1b471b480b4))).map Grid.toRows)
private def box23830_13_gram55_run64 : Option (Grid 12) := box23830_13_gram55_run64Rows.map Grid.ofRows
private theorem box23830_13_gram55_run64_eq : (box23830_13_gram55_run32.bind (run row23830Orientation.signs 20 0x205442a3a273a3727342a271a240324073b8a187a08771b674a6a296a875a8b4a5b4a1b471b480b4)) = box23830_13_gram55_run64 := by decide +kernel

private theorem box23830_13_gram55_run : box23830_13_gram54_left.bind (run row23830Orientation.signs 84 0x205442a3a273a3727342a271a240324073b8a187a08771b674a6a296a875a8b4a5b4a1b471b480b4b7a476a4a394a0947094ba74a87442538153924390436172b76297627642972194b064b0b690ba60a960924032408430742064a774a680b476a4a094a96442539043a072705276427532743294b064b091b0b69064903240843074207120b310a296738580b442538053a24392439043753284324351b251b051405121505310) = box23830_13_gram55_run64 :=
  run_from_eq row23830Orientation.signs 32 52 0x205442a3a273a3727342a271a240324073b8a187a08771b674a6a296a875a8b4a5b4a1b471b480b4b7a476a4a394a0947094ba74a87442538153924390436172b76297627642972194b064b0b690ba60a960924032408430742064a774a680b476a4a094a96442539043a072705276427532743294b064b091b0b69064903240843074207120b310a296738580b442538053a24392439043753284324351b251b051405121505310 box23830_13_gram55_run0_eq (run_from_eq row23830Orientation.signs 32 20 0x205442a3a273a3727342a271a240324073b8a187a08771b674a6a296a875a8b4a5b4a1b471b480b4b7a476a4a394a0947094ba74a87442538153924390436172b76297627642972194b064b0b690ba60a960924032408430742064a774a680b476a4a094a9644253 box23830_13_gram55_run32_eq (box23830_13_gram55_run64_eq))

def box23830_13_gram55 : Tree 12 := .close 84 0x205442a3a273a3727342a271a240324073b8a187a08771b674a6a296a875a8b4a5b4a1b471b480b4b7a476a4a394a0947094ba74a87442538153924390436172b76297627642972194b064b0b690ba60a960924032408430742064a774a680b476a4a094a96442539043a072705276427532743294b064b091b0b69064903240843074207120b310a296738580b442538053a24392439043753284324351b251b051405121505310
private theorem box23830_13_gram55_checked : box23830_13_gram55.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram54_left = true :=
  Tree.checkToFrom_close_eq box23830_13_gram55_run (by decide +kernel)

private def box23830_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram54_right.bind (run row23830Orientation.signs 32 0x10b8b0a880a7a087a875a8b4a5b4a09470948153ba60a9609760ba40843074a6978576a4a094ba74a964a072b7629762764294b0b6906490951074a6a29680b476a4a24392439043a372764285b194b064b091b0b6906490324084307420a296738580b498b3425381538053a2439243904375328432b3514351b251b051405121505310))).map Grid.toRows)
private def box23830_13_gram56_run0 : Option (Grid 12) := box23830_13_gram56_run0Rows.map Grid.ofRows
private theorem box23830_13_gram56_run0_eq : (box23830_13_gram54_right.bind (run row23830Orientation.signs 32 0x10b8b0a880a7a087a875a8b4a5b4a09470948153ba60a9609760ba40843074a6978576a4a094ba74a964a072b7629762764294b0b6906490951074a6a29680b476a4a24392439043a372764285b194b064b091b0b6906490324084307420a296738580b498b3425381538053a2439243904375328432b3514351b251b051405121505310)) = box23830_13_gram56_run0 := by decide +kernel

private def box23830_13_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram56_run0.bind (run row23830Orientation.signs 32 0x10b8b0a880a7a087a875a8b4a5b4a09470948153ba60a9609760ba40843074a6978576a4a094ba74a964a072b7629762764294b0b6906490951074a6a29680b476a4a243))).map Grid.toRows)
private def box23830_13_gram56_run32 : Option (Grid 12) := box23830_13_gram56_run32Rows.map Grid.ofRows
private theorem box23830_13_gram56_run32_eq : (box23830_13_gram56_run0.bind (run row23830Orientation.signs 32 0x10b8b0a880a7a087a875a8b4a5b4a09470948153ba60a9609760ba40843074a6978576a4a094ba74a964a072b7629762764294b0b6906490951074a6a29680b476a4a243)) = box23830_13_gram56_run32 := by decide +kernel

private def box23830_13_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram56_run32.bind (run row23830Orientation.signs 2 0x10b8b0a8))).map Grid.toRows)
private def box23830_13_gram56_run64 : Option (Grid 12) := box23830_13_gram56_run64Rows.map Grid.ofRows
private theorem box23830_13_gram56_run64_eq : (box23830_13_gram56_run32.bind (run row23830Orientation.signs 2 0x10b8b0a8)) = box23830_13_gram56_run64 := by decide +kernel

private theorem box23830_13_gram56_run : box23830_13_gram54_right.bind (run row23830Orientation.signs 66 0x10b8b0a880a7a087a875a8b4a5b4a09470948153ba60a9609760ba40843074a6978576a4a094ba74a964a072b7629762764294b0b6906490951074a6a29680b476a4a24392439043a372764285b194b064b091b0b6906490324084307420a296738580b498b3425381538053a2439243904375328432b3514351b251b051405121505310) = box23830_13_gram56_run64 :=
  run_from_eq row23830Orientation.signs 32 34 0x10b8b0a880a7a087a875a8b4a5b4a09470948153ba60a9609760ba40843074a6978576a4a094ba74a964a072b7629762764294b0b6906490951074a6a29680b476a4a24392439043a372764285b194b064b091b0b6906490324084307420a296738580b498b3425381538053a2439243904375328432b3514351b251b051405121505310 box23830_13_gram56_run0_eq (run_from_eq row23830Orientation.signs 32 2 0x10b8b0a880a7a087a875a8b4a5b4a09470948153ba60a9609760ba40843074a6978576a4a094ba74a964a072b7629762764294b0b6906490951074a6a29680b476a4a243 box23830_13_gram56_run32_eq (box23830_13_gram56_run64_eq))

def box23830_13_gram56 : Tree 12 := .close 66 0x10b8b0a880a7a087a875a8b4a5b4a09470948153ba60a9609760ba40843074a6978576a4a094ba74a964a072b7629762764294b0b6906490951074a6a29680b476a4a24392439043a372764285b194b064b091b0b6906490324084307420a296738580b498b3425381538053a2439243904375328432b3514351b251b051405121505310
private theorem box23830_13_gram56_checked : box23830_13_gram56.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram54_right = true :=
  Tree.checkToFrom_close_eq box23830_13_gram56_run (by decide +kernel)

def box23830_13_gram54 : Tree 12 := .split 46 0xa372a296a2439243a37294b0a2439043a37294b0a2967385a394a24392439043a3727532703294b03240a296738582534253a24392439043a372753294b032407385a39442539043753294b032407385425390434351405154b1b051 0 5 (203589593897830) box23830_13_gram55 box23830_13_gram56
private theorem box23830_13_gram54_checked : box23830_13_gram54.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram50_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram54_run box23830_13_gram54_left_eq box23830_13_gram54_right_eq box23830_13_gram55_checked box23830_13_gram56_checked

def box23830_13_gram50 : Tree 12 := .split 1 0x5310 1 11 (86893680194448) box23830_13_gram51 box23830_13_gram54
private theorem box23830_13_gram50_checked : box23830_13_gram50.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram50_run box23830_13_gram50_left_eq box23830_13_gram50_right_eq box23830_13_gram51_checked box23830_13_gram54_checked

def box23830_13_gram42 : Tree 12 := .split 0 0x0 0 5 (198219201960087) box23830_13_gram43 box23830_13_gram50
theorem box23830_13_gram42_checked : box23830_13_gram42.checkToFrom row23830Orientation.signs (fun _ => false) box23830_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box23830_13_gram42_run box23830_13_gram42_left_eq box23830_13_gram42_right_eq box23830_13_gram43_checked box23830_13_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

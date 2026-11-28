module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box07.Bounds

/-! # Gram checks for row 27970 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_7_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram51_right.bind (run row27970Orientation.signs 16 0xb39898b3b39898b3b39898b3b39898b3b093b39898b3b39898b363b8b39898b3))).map Grid.toRows)
private def box27970_7_gram91_run0 : Option (Grid 12) := box27970_7_gram91_run0Rows.map Grid.ofRows
private theorem box27970_7_gram91_run0_eq : (box27970_7_gram51_right.bind (run row27970Orientation.signs 16 0xb39898b3b39898b3b39898b3b39898b3b093b39898b3b39898b363b8b39898b3)) = box27970_7_gram91_run0 := by decide +kernel

private theorem box27970_7_gram91_run : box27970_7_gram51_right.bind (run row27970Orientation.signs 16 0xb39898b3b39898b3b39898b3b39898b3b093b39898b3b39898b363b8b39898b3) = box27970_7_gram91_run0 :=
  box27970_7_gram91_run0_eq

private def box27970_7_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram91_run0 0 0 1 11 (67167443027604) false).map Grid.toRows)
private def box27970_7_gram91_left : Option (Grid 12) := box27970_7_gram91_leftRows.map Grid.ofRows
private theorem box27970_7_gram91_left_eq : splitChild? row27970Orientation.signs box27970_7_gram91_run0 0 0 1 11 (67167443027604) false = box27970_7_gram91_left := by decide +kernel

private def box27970_7_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram91_run0 0 0 1 11 (67167443027604) true).map Grid.toRows)
private def box27970_7_gram91_right : Option (Grid 12) := box27970_7_gram91_rightRows.map Grid.ofRows
private theorem box27970_7_gram91_right_eq : splitChild? row27970Orientation.signs box27970_7_gram91_run0 0 0 1 11 (67167443027604) true = box27970_7_gram91_right := by decide +kernel

private def box27970_7_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram91_left.bind (run row27970Orientation.signs 32 0xa890a820a2b690a494b3ba43a04380a2a382a082a072a281708182712180b2103210a8b9a3b9b398a2b671b498b3b453ba43b043a04343b1b781a0818271903180312180b210a8b9a395a19571b495b382b380b38193ba53b453b04343b1b7812180b210321082b391b380b38193b45343b1437121b0b21073b891b8b39898b391b381b3b781b451b031))).map Grid.toRows)
private def box27970_7_gram92_run0 : Option (Grid 12) := box27970_7_gram92_run0Rows.map Grid.ofRows
private theorem box27970_7_gram92_run0_eq : (box27970_7_gram91_left.bind (run row27970Orientation.signs 32 0xa890a820a2b690a494b3ba43a04380a2a382a082a072a281708182712180b2103210a8b9a3b9b398a2b671b498b3b453ba43b043a04343b1b781a0818271903180312180b210a8b9a395a19571b495b382b380b38193ba53b453b04343b1b7812180b210321082b391b380b38193b45343b1437121b0b21073b891b8b39898b391b381b3b781b451b031)) = box27970_7_gram92_run0 := by decide +kernel

private def box27970_7_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram92_run0.bind (run row27970Orientation.signs 32 0xa890a820a2b690a494b3ba43a04380a2a382a082a072a281708182712180b2103210a8b9a3b9b398a2b671b498b3b453ba43b043a04343b1b781a0818271903180312180b210a8b9a395))).map Grid.toRows)
private def box27970_7_gram92_run32 : Option (Grid 12) := box27970_7_gram92_run32Rows.map Grid.ofRows
private theorem box27970_7_gram92_run32_eq : (box27970_7_gram92_run0.bind (run row27970Orientation.signs 32 0xa890a820a2b690a494b3ba43a04380a2a382a082a072a281708182712180b2103210a8b9a3b9b398a2b671b498b3b453ba43b043a04343b1b781a0818271903180312180b210a8b9a395)) = box27970_7_gram92_run32 := by decide +kernel

private def box27970_7_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram92_run32.bind (run row27970Orientation.signs 5 0xa890a820a2b690a494b3))).map Grid.toRows)
private def box27970_7_gram92_run64 : Option (Grid 12) := box27970_7_gram92_run64Rows.map Grid.ofRows
private theorem box27970_7_gram92_run64_eq : (box27970_7_gram92_run32.bind (run row27970Orientation.signs 5 0xa890a820a2b690a494b3)) = box27970_7_gram92_run64 := by decide +kernel

private theorem box27970_7_gram92_run : box27970_7_gram91_left.bind (run row27970Orientation.signs 69 0xa890a820a2b690a494b3ba43a04380a2a382a082a072a281708182712180b2103210a8b9a3b9b398a2b671b498b3b453ba43b043a04343b1b781a0818271903180312180b210a8b9a395a19571b495b382b380b38193ba53b453b04343b1b7812180b210321082b391b380b38193b45343b1437121b0b21073b891b8b39898b391b381b3b781b451b031) = box27970_7_gram92_run64 :=
  run_from_eq row27970Orientation.signs 32 37 0xa890a820a2b690a494b3ba43a04380a2a382a082a072a281708182712180b2103210a8b9a3b9b398a2b671b498b3b453ba43b043a04343b1b781a0818271903180312180b210a8b9a395a19571b495b382b380b38193ba53b453b04343b1b7812180b210321082b391b380b38193b45343b1437121b0b21073b891b8b39898b391b381b3b781b451b031 box27970_7_gram92_run0_eq (run_from_eq row27970Orientation.signs 32 5 0xa890a820a2b690a494b3ba43a04380a2a382a082a072a281708182712180b2103210a8b9a3b9b398a2b671b498b3b453ba43b043a04343b1b781a0818271903180312180b210a8b9a395 box27970_7_gram92_run32_eq (box27970_7_gram92_run64_eq))

def box27970_7_gram92 : Tree 12 := .close 69 0xa890a820a2b690a494b3ba43a04380a2a382a082a072a281708182712180b2103210a8b9a3b9b398a2b671b498b3b453ba43b043a04343b1b781a0818271903180312180b210a8b9a395a19571b495b382b380b38193ba53b453b04343b1b7812180b210321082b391b380b38193b45343b1437121b0b21073b891b8b39898b391b381b3b781b451b031
private theorem box27970_7_gram92_checked : box27970_7_gram92.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram91_left = true :=
  Tree.checkToFrom_close_eq box27970_7_gram92_run (by decide +kernel)

private def box27970_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram91_right.bind (run row27970Orientation.signs 5 0xa8b991b881b361b3ba53))).map Grid.toRows)
private def box27970_7_gram93_run0 : Option (Grid 12) := box27970_7_gram93_run0Rows.map Grid.ofRows
private theorem box27970_7_gram93_run0_eq : (box27970_7_gram91_right.bind (run row27970Orientation.signs 5 0xa8b991b881b361b3ba53)) = box27970_7_gram93_run0 := by decide +kernel

private theorem box27970_7_gram93_run : box27970_7_gram91_right.bind (run row27970Orientation.signs 5 0xa8b991b881b361b3ba53) = box27970_7_gram93_run0 :=
  box27970_7_gram93_run0_eq

private def box27970_7_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram93_run0 0 0 1 11 (90177863805016) false).map Grid.toRows)
private def box27970_7_gram93_left : Option (Grid 12) := box27970_7_gram93_leftRows.map Grid.ofRows
private theorem box27970_7_gram93_left_eq : splitChild? row27970Orientation.signs box27970_7_gram93_run0 0 0 1 11 (90177863805016) false = box27970_7_gram93_left := by decide +kernel

private def box27970_7_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram93_run0 0 0 1 11 (90177863805016) true).map Grid.toRows)
private def box27970_7_gram93_right : Option (Grid 12) := box27970_7_gram93_rightRows.map Grid.ofRows
private theorem box27970_7_gram93_right_eq : splitChild? row27970Orientation.signs box27970_7_gram93_run0 0 0 1 11 (90177863805016) true = box27970_7_gram93_right := by decide +kernel

private def box27970_7_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram93_left.bind (run row27970Orientation.signs 32 0xb0a6a086ba43a0436072ba62709197817681a28160818271b26161b021b0b21097b861a860a8a0b6a395a095a194b27495b394b391b381b380b353b143b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_7_gram94_run0 : Option (Grid 12) := box27970_7_gram94_run0Rows.map Grid.ofRows
private theorem box27970_7_gram94_run0_eq : (box27970_7_gram93_left.bind (run row27970Orientation.signs 32 0xb0a6a086ba43a0436072ba62709197817681a28160818271b26161b021b0b21097b861a860a8a0b6a395a095a194b27495b394b391b381b380b353b143b150b140b1b781b451b031)) = box27970_7_gram94_run0 := by decide +kernel

private def box27970_7_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram94_run0.bind (run row27970Orientation.signs 4 0xb0a6a086ba43a043))).map Grid.toRows)
private def box27970_7_gram94_run32 : Option (Grid 12) := box27970_7_gram94_run32Rows.map Grid.ofRows
private theorem box27970_7_gram94_run32_eq : (box27970_7_gram94_run0.bind (run row27970Orientation.signs 4 0xb0a6a086ba43a043)) = box27970_7_gram94_run32 := by decide +kernel

private theorem box27970_7_gram94_run : box27970_7_gram93_left.bind (run row27970Orientation.signs 36 0xb0a6a086ba43a0436072ba62709197817681a28160818271b26161b021b0b21097b861a860a8a0b6a395a095a194b27495b394b391b381b380b353b143b150b140b1b781b451b031) = box27970_7_gram94_run32 :=
  run_from_eq row27970Orientation.signs 32 4 0xb0a6a086ba43a0436072ba62709197817681a28160818271b26161b021b0b21097b861a860a8a0b6a395a095a194b27495b394b391b381b380b353b143b150b140b1b781b451b031 box27970_7_gram94_run0_eq (box27970_7_gram94_run32_eq)

def box27970_7_gram94 : Tree 12 := .close 36 0xb0a6a086ba43a0436072ba62709197817681a28160818271b26161b021b0b21097b861a860a8a0b6a395a095a194b27495b394b391b381b380b353b143b150b140b1b781b451b031
private theorem box27970_7_gram94_checked : box27970_7_gram94.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram93_left = true :=
  Tree.checkToFrom_close_eq box27970_7_gram94_run (by decide +kernel)

private def box27970_7_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram93_right.bind (run row27970Orientation.signs 32 0x40a9a0b660b4ba53607253b1709197817681b031903161b097b864a860a8a0b6a395a09571b4b15495b394b364b391b381b380b3ba5384b153b143b160b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_7_gram95_run0 : Option (Grid 12) := box27970_7_gram95_run0Rows.map Grid.ofRows
private theorem box27970_7_gram95_run0_eq : (box27970_7_gram93_right.bind (run row27970Orientation.signs 32 0x40a9a0b660b4ba53607253b1709197817681b031903161b097b864a860a8a0b6a395a09571b4b15495b394b364b391b381b380b3ba5384b153b143b160b150b140b1b781b451b031)) = box27970_7_gram95_run0 := by decide +kernel

private def box27970_7_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram95_run0.bind (run row27970Orientation.signs 4 0x40a9a0b660b4ba53))).map Grid.toRows)
private def box27970_7_gram95_run32 : Option (Grid 12) := box27970_7_gram95_run32Rows.map Grid.ofRows
private theorem box27970_7_gram95_run32_eq : (box27970_7_gram95_run0.bind (run row27970Orientation.signs 4 0x40a9a0b660b4ba53)) = box27970_7_gram95_run32 := by decide +kernel

private theorem box27970_7_gram95_run : box27970_7_gram93_right.bind (run row27970Orientation.signs 36 0x40a9a0b660b4ba53607253b1709197817681b031903161b097b864a860a8a0b6a395a09571b4b15495b394b364b391b381b380b3ba5384b153b143b160b150b140b1b781b451b031) = box27970_7_gram95_run32 :=
  run_from_eq row27970Orientation.signs 32 4 0x40a9a0b660b4ba53607253b1709197817681b031903161b097b864a860a8a0b6a395a09571b4b15495b394b364b391b381b380b3ba5384b153b143b160b150b140b1b781b451b031 box27970_7_gram95_run0_eq (box27970_7_gram95_run32_eq)

def box27970_7_gram95 : Tree 12 := .close 36 0x40a9a0b660b4ba53607253b1709197817681b031903161b097b864a860a8a0b6a395a09571b4b15495b394b364b391b381b380b3ba5384b153b143b160b150b140b1b781b451b031
private theorem box27970_7_gram95_checked : box27970_7_gram95.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram93_right = true :=
  Tree.checkToFrom_close_eq box27970_7_gram95_run (by decide +kernel)

def box27970_7_gram93 : Tree 12 := .split 5 0xa8b991b881b361b3ba53 1 11 (90177863805016) box27970_7_gram94 box27970_7_gram95
private theorem box27970_7_gram93_checked : box27970_7_gram93.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram91_right = true :=
  Tree.checkToFrom_split_eq box27970_7_gram93_run box27970_7_gram93_left_eq box27970_7_gram93_right_eq box27970_7_gram94_checked box27970_7_gram95_checked

def box27970_7_gram91 : Tree 12 := .split 16 0xb39898b3b39898b3b39898b3b39898b3b093b39898b3b39898b363b8b39898b3 1 11 (67167443027604) box27970_7_gram92 box27970_7_gram93
theorem box27970_7_gram91_checked : box27970_7_gram91.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram51_right = true :=
  Tree.checkToFrom_split_eq box27970_7_gram91_run box27970_7_gram91_left_eq box27970_7_gram91_right_eq box27970_7_gram92_checked box27970_7_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

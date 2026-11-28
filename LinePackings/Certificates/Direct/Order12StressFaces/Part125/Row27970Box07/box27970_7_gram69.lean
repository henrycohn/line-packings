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
private theorem box27970_7_gram69_run : box27970_7_gram68_left.bind (run row27970Orientation.signs 0 0x0) = box27970_7_gram68_left :=
  run_from_zero row27970Orientation.signs 0 box27970_7_gram68_left

private def box27970_7_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram68_left 0 0 1 11 (90177863805016) false).map Grid.toRows)
private def box27970_7_gram69_left : Option (Grid 12) := box27970_7_gram69_leftRows.map Grid.ofRows
private theorem box27970_7_gram69_left_eq : splitChild? row27970Orientation.signs box27970_7_gram68_left 0 0 1 11 (90177863805016) false = box27970_7_gram69_left := by decide +kernel

private def box27970_7_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram68_left 0 0 1 11 (90177863805016) true).map Grid.toRows)
private def box27970_7_gram69_right : Option (Grid 12) := box27970_7_gram69_rightRows.map Grid.ofRows
private theorem box27970_7_gram69_right_eq : splitChild? row27970Orientation.signs box27970_7_gram68_left 0 0 1 11 (90177863805016) true = box27970_7_gram69_right := by decide +kernel

private def box27970_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram69_left.bind (run row27970Orientation.signs 4 0xb27443b8b781b451))).map Grid.toRows)
private def box27970_7_gram70_run0 : Option (Grid 12) := box27970_7_gram70_run0Rows.map Grid.ofRows
private theorem box27970_7_gram70_run0_eq : (box27970_7_gram69_left.bind (run row27970Orientation.signs 4 0xb27443b8b781b451)) = box27970_7_gram70_run0 := by decide +kernel

private theorem box27970_7_gram70_run : box27970_7_gram69_left.bind (run row27970Orientation.signs 4 0xb27443b8b781b451) = box27970_7_gram70_run0 :=
  box27970_7_gram70_run0_eq

private def box27970_7_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram70_run0 0 0 3 11 (-102345187875804) false).map Grid.toRows)
private def box27970_7_gram70_left : Option (Grid 12) := box27970_7_gram70_leftRows.map Grid.ofRows
private theorem box27970_7_gram70_left_eq : splitChild? row27970Orientation.signs box27970_7_gram70_run0 0 0 3 11 (-102345187875804) false = box27970_7_gram70_left := by decide +kernel

private def box27970_7_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram70_run0 0 0 3 11 (-102345187875804) true).map Grid.toRows)
private def box27970_7_gram70_right : Option (Grid 12) := box27970_7_gram70_rightRows.map Grid.ofRows
private theorem box27970_7_gram70_right_eq : splitChild? row27970Orientation.signs box27970_7_gram70_run0 0 0 3 11 (-102345187875804) true = box27970_7_gram70_right := by decide +kernel

private def box27970_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram70_left.bind (run row27970Orientation.signs 4 0xb083809198b391b3))).map Grid.toRows)
private def box27970_7_gram71_run0 : Option (Grid 12) := box27970_7_gram71_run0Rows.map Grid.ofRows
private theorem box27970_7_gram71_run0_eq : (box27970_7_gram70_left.bind (run row27970Orientation.signs 4 0xb083809198b391b3)) = box27970_7_gram71_run0 := by decide +kernel

private theorem box27970_7_gram71_run : box27970_7_gram70_left.bind (run row27970Orientation.signs 4 0xb083809198b391b3) = box27970_7_gram71_run0 :=
  box27970_7_gram71_run0_eq

private def box27970_7_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram71_run0 0 0 1 11 (78672653416310) false).map Grid.toRows)
private def box27970_7_gram71_left : Option (Grid 12) := box27970_7_gram71_leftRows.map Grid.ofRows
private theorem box27970_7_gram71_left_eq : splitChild? row27970Orientation.signs box27970_7_gram71_run0 0 0 1 11 (78672653416310) false = box27970_7_gram71_left := by decide +kernel

private def box27970_7_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram71_run0 0 0 1 11 (78672653416310) true).map Grid.toRows)
private def box27970_7_gram71_right : Option (Grid 12) := box27970_7_gram71_rightRows.map Grid.ofRows
private theorem box27970_7_gram71_right_eq : splitChild? row27970Orientation.signs box27970_7_gram71_run0 0 0 1 11 (78672653416310) true = box27970_7_gram71_right := by decide +kernel

private def box27970_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram71_left.bind (run row27970Orientation.signs 23 0x21b661b46182b281827121b0b2a661b3a253ba4352b063b9a39596b495b394b381b353b143b152b150b1b451b031))).map Grid.toRows)
private def box27970_7_gram72_run0 : Option (Grid 12) := box27970_7_gram72_run0Rows.map Grid.ofRows
private theorem box27970_7_gram72_run0_eq : (box27970_7_gram71_left.bind (run row27970Orientation.signs 23 0x21b661b46182b281827121b0b2a661b3a253ba4352b063b9a39596b495b394b381b353b143b152b150b1b451b031)) = box27970_7_gram72_run0 := by decide +kernel

private theorem box27970_7_gram72_run : box27970_7_gram71_left.bind (run row27970Orientation.signs 23 0x21b661b46182b281827121b0b2a661b3a253ba4352b063b9a39596b495b394b381b353b143b152b150b1b451b031) = box27970_7_gram72_run0 :=
  box27970_7_gram72_run0_eq

def box27970_7_gram72 : Tree 12 := .close 23 0x21b661b46182b281827121b0b2a661b3a253ba4352b063b9a39596b495b394b381b353b143b152b150b1b451b031
private theorem box27970_7_gram72_checked : box27970_7_gram72.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram71_left = true :=
  Tree.checkToFrom_close_eq box27970_7_gram72_run (by decide +kernel)

private def box27970_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram71_right.bind (run row27970Orientation.signs 32 0xa895a39595b385b35273b05375415341a1b0a8b963b973b8a09571b4859396839083ba5343b150b1b781534163b943b875b463b471b480b484b143b152b1b781b451b031))).map Grid.toRows)
private def box27970_7_gram73_run0 : Option (Grid 12) := box27970_7_gram73_run0Rows.map Grid.ofRows
private theorem box27970_7_gram73_run0_eq : (box27970_7_gram71_right.bind (run row27970Orientation.signs 32 0xa895a39595b385b35273b05375415341a1b0a8b963b973b8a09571b4859396839083ba5343b150b1b781534163b943b875b463b471b480b484b143b152b1b781b451b031)) = box27970_7_gram73_run0 := by decide +kernel

private def box27970_7_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram73_run0.bind (run row27970Orientation.signs 2 0xa895a395))).map Grid.toRows)
private def box27970_7_gram73_run32 : Option (Grid 12) := box27970_7_gram73_run32Rows.map Grid.ofRows
private theorem box27970_7_gram73_run32_eq : (box27970_7_gram73_run0.bind (run row27970Orientation.signs 2 0xa895a395)) = box27970_7_gram73_run32 := by decide +kernel

private theorem box27970_7_gram73_run : box27970_7_gram71_right.bind (run row27970Orientation.signs 34 0xa895a39595b385b35273b05375415341a1b0a8b963b973b8a09571b4859396839083ba5343b150b1b781534163b943b875b463b471b480b484b143b152b1b781b451b031) = box27970_7_gram73_run32 :=
  run_from_eq row27970Orientation.signs 32 2 0xa895a39595b385b35273b05375415341a1b0a8b963b973b8a09571b4859396839083ba5343b150b1b781534163b943b875b463b471b480b484b143b152b1b781b451b031 box27970_7_gram73_run0_eq (box27970_7_gram73_run32_eq)

private def box27970_7_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram73_run32 0 0 3 11 (-108145086904591) false).map Grid.toRows)
private def box27970_7_gram73_left : Option (Grid 12) := box27970_7_gram73_leftRows.map Grid.ofRows
private theorem box27970_7_gram73_left_eq : splitChild? row27970Orientation.signs box27970_7_gram73_run32 0 0 3 11 (-108145086904591) false = box27970_7_gram73_left := by decide +kernel

private def box27970_7_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram73_run32 0 0 3 11 (-108145086904591) true).map Grid.toRows)
private def box27970_7_gram73_right : Option (Grid 12) := box27970_7_gram73_rightRows.map Grid.ofRows
private theorem box27970_7_gram73_right_eq : splitChild? row27970Orientation.signs box27970_7_gram73_run32 0 0 3 11 (-108145086904591) true = box27970_7_gram73_right := by decide +kernel

private def box27970_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram73_left.bind (run row27970Orientation.signs 32 0x90a4a062a281827194b094a02190a18460b2a0629281827121909230a8b960b9b2a692a6a095968391839083ba53a253b0535341403152b6a895a39563b498b395b365b391b380b3b05343b150b1b031))).map Grid.toRows)
private def box27970_7_gram74_run0 : Option (Grid 12) := box27970_7_gram74_run0Rows.map Grid.ofRows
private theorem box27970_7_gram74_run0_eq : (box27970_7_gram73_left.bind (run row27970Orientation.signs 32 0x90a4a062a281827194b094a02190a18460b2a0629281827121909230a8b960b9b2a692a6a095968391839083ba53a253b0535341403152b6a895a39563b498b395b365b391b380b3b05343b150b1b031)) = box27970_7_gram74_run0 := by decide +kernel

private def box27970_7_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram74_run0.bind (run row27970Orientation.signs 8 0x90a4a062a281827194b094a02190a184))).map Grid.toRows)
private def box27970_7_gram74_run32 : Option (Grid 12) := box27970_7_gram74_run32Rows.map Grid.ofRows
private theorem box27970_7_gram74_run32_eq : (box27970_7_gram74_run0.bind (run row27970Orientation.signs 8 0x90a4a062a281827194b094a02190a184)) = box27970_7_gram74_run32 := by decide +kernel

private theorem box27970_7_gram74_run : box27970_7_gram73_left.bind (run row27970Orientation.signs 40 0x90a4a062a281827194b094a02190a18460b2a0629281827121909230a8b960b9b2a692a6a095968391839083ba53a253b0535341403152b6a895a39563b498b395b365b391b380b3b05343b150b1b031) = box27970_7_gram74_run32 :=
  run_from_eq row27970Orientation.signs 32 8 0x90a4a062a281827194b094a02190a18460b2a0629281827121909230a8b960b9b2a692a6a095968391839083ba53a253b0535341403152b6a895a39563b498b395b365b391b380b3b05343b150b1b031 box27970_7_gram74_run0_eq (box27970_7_gram74_run32_eq)

def box27970_7_gram74 : Tree 12 := .close 40 0x90a4a062a281827194b094a02190a18460b2a0629281827121909230a8b960b9b2a692a6a095968391839083ba53a253b0535341403152b6a895a39563b498b395b365b391b380b3b05343b150b1b031
private theorem box27970_7_gram74_checked : box27970_7_gram74.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram73_left = true :=
  Tree.checkToFrom_close_eq box27970_7_gram74_run (by decide +kernel)

private def box27970_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram73_right.bind (run row27970Orientation.signs 30 0x40a990a49083a062a281a871827121b09450a74060b9b2a6a895a095a184705498b395b385b394b381b380b38593ba53a25353b143b150b140b1b031))).map Grid.toRows)
private def box27970_7_gram75_run0 : Option (Grid 12) := box27970_7_gram75_run0Rows.map Grid.ofRows
private theorem box27970_7_gram75_run0_eq : (box27970_7_gram73_right.bind (run row27970Orientation.signs 30 0x40a990a49083a062a281a871827121b09450a74060b9b2a6a895a095a184705498b395b385b394b381b380b38593ba53a25353b143b150b140b1b031)) = box27970_7_gram75_run0 := by decide +kernel

private theorem box27970_7_gram75_run : box27970_7_gram73_right.bind (run row27970Orientation.signs 30 0x40a990a49083a062a281a871827121b09450a74060b9b2a6a895a095a184705498b395b385b394b381b380b38593ba53a25353b143b150b140b1b031) = box27970_7_gram75_run0 :=
  box27970_7_gram75_run0_eq

def box27970_7_gram75 : Tree 12 := .close 30 0x40a990a49083a062a281a871827121b09450a74060b9b2a6a895a095a184705498b395b385b394b381b380b38593ba53a25353b143b150b140b1b031
private theorem box27970_7_gram75_checked : box27970_7_gram75.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram73_right = true :=
  Tree.checkToFrom_close_eq box27970_7_gram75_run (by decide +kernel)

def box27970_7_gram73 : Tree 12 := .split 34 0xa895a39595b385b35273b05375415341a1b0a8b963b973b8a09571b4859396839083ba5343b150b1b781534163b943b875b463b471b480b484b143b152b1b781b451b031 3 11 (-108145086904591) box27970_7_gram74 box27970_7_gram75
private theorem box27970_7_gram73_checked : box27970_7_gram73.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram71_right = true :=
  Tree.checkToFrom_split_eq box27970_7_gram73_run box27970_7_gram73_left_eq box27970_7_gram73_right_eq box27970_7_gram74_checked box27970_7_gram75_checked

def box27970_7_gram71 : Tree 12 := .split 4 0xb083809198b391b3 1 11 (78672653416310) box27970_7_gram72 box27970_7_gram73
private theorem box27970_7_gram71_checked : box27970_7_gram71.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram70_left = true :=
  Tree.checkToFrom_split_eq box27970_7_gram71_run box27970_7_gram71_left_eq box27970_7_gram71_right_eq box27970_7_gram72_checked box27970_7_gram73_checked

private def box27970_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram70_right.bind (run row27970Orientation.signs 14 0x321021b061b3b03163b991b8a39596b498b395b381b3b04353b143b1))).map Grid.toRows)
private def box27970_7_gram76_run0 : Option (Grid 12) := box27970_7_gram76_run0Rows.map Grid.ofRows
private theorem box27970_7_gram76_run0_eq : (box27970_7_gram70_right.bind (run row27970Orientation.signs 14 0x321021b061b3b03163b991b8a39596b498b395b381b3b04353b143b1)) = box27970_7_gram76_run0 := by decide +kernel

private theorem box27970_7_gram76_run : box27970_7_gram70_right.bind (run row27970Orientation.signs 14 0x321021b061b3b03163b991b8a39596b498b395b381b3b04353b143b1) = box27970_7_gram76_run0 :=
  box27970_7_gram76_run0_eq

private def box27970_7_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram76_run0 0 0 1 11 (78672653416310) false).map Grid.toRows)
private def box27970_7_gram76_left : Option (Grid 12) := box27970_7_gram76_leftRows.map Grid.ofRows
private theorem box27970_7_gram76_left_eq : splitChild? row27970Orientation.signs box27970_7_gram76_run0 0 0 1 11 (78672653416310) false = box27970_7_gram76_left := by decide +kernel

private def box27970_7_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram76_run0 0 0 1 11 (78672653416310) true).map Grid.toRows)
private def box27970_7_gram76_right : Option (Grid 12) := box27970_7_gram76_rightRows.map Grid.ofRows
private theorem box27970_7_gram76_right_eq : splitChild? row27970Orientation.signs box27970_7_gram76_run0 0 0 1 11 (78672653416310) true = box27970_7_gram76_right := by decide +kernel

private def box27970_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram76_left.bind (run row27970Orientation.signs 20 0xb0a6a053607270b160b1b781768161b0ba40a3b9a0b6a09581b39053ba4343b150b140b1b451b031))).map Grid.toRows)
private def box27970_7_gram77_run0 : Option (Grid 12) := box27970_7_gram77_run0Rows.map Grid.ofRows
private theorem box27970_7_gram77_run0_eq : (box27970_7_gram76_left.bind (run row27970Orientation.signs 20 0xb0a6a053607270b160b1b781768161b0ba40a3b9a0b6a09581b39053ba4343b150b140b1b451b031)) = box27970_7_gram77_run0 := by decide +kernel

private theorem box27970_7_gram77_run : box27970_7_gram76_left.bind (run row27970Orientation.signs 20 0xb0a6a053607270b160b1b781768161b0ba40a3b9a0b6a09581b39053ba4343b150b140b1b451b031) = box27970_7_gram77_run0 :=
  box27970_7_gram77_run0_eq

def box27970_7_gram77 : Tree 12 := .close 20 0xb0a6a053607270b160b1b781768161b0ba40a3b9a0b6a09581b39053ba4343b150b140b1b451b031
private theorem box27970_7_gram77_checked : box27970_7_gram77.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram76_left = true :=
  Tree.checkToFrom_close_eq box27970_7_gram77_run (by decide +kernel)

private def box27970_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram76_right.bind (run row27970Orientation.signs 32 0xa083a0b2ba62a862a062a85285b182b152b1b281a281827121b0a8b9b2a6a39580b495b38193ba53a253a14384b152b1534152b021b0a395b27495b391b353b143b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_7_gram78_run0 : Option (Grid 12) := box27970_7_gram78_run0Rows.map Grid.ofRows
private theorem box27970_7_gram78_run0_eq : (box27970_7_gram76_right.bind (run row27970Orientation.signs 32 0xa083a0b2ba62a862a062a85285b182b152b1b281a281827121b0a8b9b2a6a39580b495b38193ba53a253a14384b152b1534152b021b0a395b27495b391b353b143b150b140b1b781b451b031)) = box27970_7_gram78_run0 := by decide +kernel

private def box27970_7_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram78_run0.bind (run row27970Orientation.signs 6 0xa083a0b2ba62a862a062a852))).map Grid.toRows)
private def box27970_7_gram78_run32 : Option (Grid 12) := box27970_7_gram78_run32Rows.map Grid.ofRows
private theorem box27970_7_gram78_run32_eq : (box27970_7_gram78_run0.bind (run row27970Orientation.signs 6 0xa083a0b2ba62a862a062a852)) = box27970_7_gram78_run32 := by decide +kernel

private theorem box27970_7_gram78_run : box27970_7_gram76_right.bind (run row27970Orientation.signs 38 0xa083a0b2ba62a862a062a85285b182b152b1b281a281827121b0a8b9b2a6a39580b495b38193ba53a253a14384b152b1534152b021b0a395b27495b391b353b143b150b140b1b781b451b031) = box27970_7_gram78_run32 :=
  run_from_eq row27970Orientation.signs 32 6 0xa083a0b2ba62a862a062a85285b182b152b1b281a281827121b0a8b9b2a6a39580b495b38193ba53a253a14384b152b1534152b021b0a395b27495b391b353b143b150b140b1b781b451b031 box27970_7_gram78_run0_eq (box27970_7_gram78_run32_eq)

def box27970_7_gram78 : Tree 12 := .close 38 0xa083a0b2ba62a862a062a85285b182b152b1b281a281827121b0a8b9b2a6a39580b495b38193ba53a253a14384b152b1534152b021b0a395b27495b391b353b143b150b140b1b781b451b031
private theorem box27970_7_gram78_checked : box27970_7_gram78.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram76_right = true :=
  Tree.checkToFrom_close_eq box27970_7_gram78_run (by decide +kernel)

def box27970_7_gram76 : Tree 12 := .split 14 0x321021b061b3b03163b991b8a39596b498b395b381b3b04353b143b1 1 11 (78672653416310) box27970_7_gram77 box27970_7_gram78
private theorem box27970_7_gram76_checked : box27970_7_gram76.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram70_right = true :=
  Tree.checkToFrom_split_eq box27970_7_gram76_run box27970_7_gram76_left_eq box27970_7_gram76_right_eq box27970_7_gram77_checked box27970_7_gram78_checked

def box27970_7_gram70 : Tree 12 := .split 4 0xb27443b8b781b451 3 11 (-102345187875804) box27970_7_gram71 box27970_7_gram76
private theorem box27970_7_gram70_checked : box27970_7_gram70.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram69_left = true :=
  Tree.checkToFrom_split_eq box27970_7_gram70_run box27970_7_gram70_left_eq box27970_7_gram70_right_eq box27970_7_gram71_checked box27970_7_gram76_checked

private def box27970_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram69_right.bind (run row27970Orientation.signs 18 0x43b871b443b1b781b45171b4b154b781b45171b4b154b451b154b45175b4b154b781b451))).map Grid.toRows)
private def box27970_7_gram79_run0 : Option (Grid 12) := box27970_7_gram79_run0Rows.map Grid.ofRows
private theorem box27970_7_gram79_run0_eq : (box27970_7_gram69_right.bind (run row27970Orientation.signs 18 0x43b871b443b1b781b45171b4b154b781b45171b4b154b451b154b45175b4b154b781b451)) = box27970_7_gram79_run0 := by decide +kernel

private theorem box27970_7_gram79_run : box27970_7_gram69_right.bind (run row27970Orientation.signs 18 0x43b871b443b1b781b45171b4b154b781b45171b4b154b451b154b45175b4b154b781b451) = box27970_7_gram79_run0 :=
  box27970_7_gram79_run0_eq

private def box27970_7_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram79_run0 0 0 3 11 (-102345187875804) false).map Grid.toRows)
private def box27970_7_gram79_left : Option (Grid 12) := box27970_7_gram79_leftRows.map Grid.ofRows
private theorem box27970_7_gram79_left_eq : splitChild? row27970Orientation.signs box27970_7_gram79_run0 0 0 3 11 (-102345187875804) false = box27970_7_gram79_left := by decide +kernel

private def box27970_7_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram79_run0 0 0 3 11 (-102345187875804) true).map Grid.toRows)
private def box27970_7_gram79_right : Option (Grid 12) := box27970_7_gram79_rightRows.map Grid.ofRows
private theorem box27970_7_gram79_right_eq : splitChild? row27970Orientation.signs box27970_7_gram79_run0 0 0 3 11 (-102345187875804) true = box27970_7_gram79_right := by decide +kernel

private def box27970_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram79_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a55273ba53a253928182715290219052b692a665b35273a25350b1928175415341b041b0314031219063b973b843b892b7528792a6a39571b4b15495b385939683918390835273a2538091b7818271b4517541534163b997b873b843b8a39596b463b481b471b45274b15498b395b352b391b384b143b1b781b74175415341))).map Grid.toRows)
private def box27970_7_gram80_run0 : Option (Grid 12) := box27970_7_gram80_run0Rows.map Grid.ofRows
private theorem box27970_7_gram80_run0_eq : (box27970_7_gram79_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a55273ba53a253928182715290219052b692a665b35273a25350b1928175415341b041b0314031219063b973b843b892b7528792a6a39571b4b15495b385939683918390835273a2538091b7818271b4517541534163b997b873b843b8a39596b463b481b471b45274b15498b395b352b391b384b143b1b781b74175415341)) = box27970_7_gram80_run0 := by decide +kernel

private def box27970_7_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram80_run0.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a55273ba53a253928182715290219052b692a665b35273a25350b1928175415341b041b0314031219063b973b843b892b7528792a6a39571b4b15495b38593))).map Grid.toRows)
private def box27970_7_gram80_run32 : Option (Grid 12) := box27970_7_gram80_run32Rows.map Grid.ofRows
private theorem box27970_7_gram80_run32_eq : (box27970_7_gram80_run0.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a55273ba53a253928182715290219052b692a665b35273a25350b1928175415341b041b0314031219063b973b843b892b7528792a6a39571b4b15495b38593)) = box27970_7_gram80_run32 := by decide +kernel

private def box27970_7_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram80_run32.bind (run row27970Orientation.signs 4 0x321032b92197b2a6))).map Grid.toRows)
private def box27970_7_gram80_run64 : Option (Grid 12) := box27970_7_gram80_run64Rows.map Grid.ofRows
private theorem box27970_7_gram80_run64_eq : (box27970_7_gram80_run32.bind (run row27970Orientation.signs 4 0x321032b92197b2a6)) = box27970_7_gram80_run64 := by decide +kernel

private theorem box27970_7_gram80_run : box27970_7_gram79_left.bind (run row27970Orientation.signs 68 0x321032b92197b2a692a55273ba53a253928182715290219052b692a665b35273a25350b1928175415341b041b0314031219063b973b843b892b7528792a6a39571b4b15495b385939683918390835273a2538091b7818271b4517541534163b997b873b843b8a39596b463b481b471b45274b15498b395b352b391b384b143b1b781b74175415341) = box27970_7_gram80_run64 :=
  run_from_eq row27970Orientation.signs 32 36 0x321032b92197b2a692a55273ba53a253928182715290219052b692a665b35273a25350b1928175415341b041b0314031219063b973b843b892b7528792a6a39571b4b15495b385939683918390835273a2538091b7818271b4517541534163b997b873b843b8a39596b463b481b471b45274b15498b395b352b391b384b143b1b781b74175415341 box27970_7_gram80_run0_eq (run_from_eq row27970Orientation.signs 32 4 0x321032b92197b2a692a55273ba53a253928182715290219052b692a665b35273a25350b1928175415341b041b0314031219063b973b843b892b7528792a6a39571b4b15495b38593 box27970_7_gram80_run32_eq (box27970_7_gram80_run64_eq))

def box27970_7_gram80 : Tree 12 := .close 68 0x321032b92197b2a692a55273ba53a253928182715290219052b692a665b35273a25350b1928175415341b041b0314031219063b973b843b892b7528792a6a39571b4b15495b385939683918390835273a2538091b7818271b4517541534163b997b873b843b8a39596b463b481b471b45274b15498b395b352b391b384b143b1b781b74175415341
private theorem box27970_7_gram80_checked : box27970_7_gram80.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram79_left = true :=
  Tree.checkToFrom_close_eq box27970_7_gram80_run (by decide +kernel)

private def box27970_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram79_right.bind (run row27970Orientation.signs 21 0x95b35273ba53b0537541534197b873b843b8a39581b498b395b391b384b150b1b7415341b041b0314031))).map Grid.toRows)
private def box27970_7_gram81_run0 : Option (Grid 12) := box27970_7_gram81_run0Rows.map Grid.ofRows
private theorem box27970_7_gram81_run0_eq : (box27970_7_gram79_right.bind (run row27970Orientation.signs 21 0x95b35273ba53b0537541534197b873b843b8a39581b498b395b391b384b150b1b7415341b041b0314031)) = box27970_7_gram81_run0 := by decide +kernel

private theorem box27970_7_gram81_run : box27970_7_gram79_right.bind (run row27970Orientation.signs 21 0x95b35273ba53b0537541534197b873b843b8a39581b498b395b391b384b150b1b7415341b041b0314031) = box27970_7_gram81_run0 :=
  box27970_7_gram81_run0_eq

private def box27970_7_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram81_run0 0 0 1 11 (99800057704891) false).map Grid.toRows)
private def box27970_7_gram81_left : Option (Grid 12) := box27970_7_gram81_leftRows.map Grid.ofRows
private theorem box27970_7_gram81_left_eq : splitChild? row27970Orientation.signs box27970_7_gram81_run0 0 0 1 11 (99800057704891) false = box27970_7_gram81_left := by decide +kernel

private def box27970_7_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram81_run0 0 0 1 11 (99800057704891) true).map Grid.toRows)
private def box27970_7_gram81_right : Option (Grid 12) := box27970_7_gram81_rightRows.map Grid.ofRows
private theorem box27970_7_gram81_right_eq : splitChild? row27970Orientation.signs box27970_7_gram81_run0 0 0 1 11 (99800057704891) true = box27970_7_gram81_right := by decide +kernel

private def box27970_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram81_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a5a2955274927142b021b0529097b8b2a692a696b495b39083ba53a253925352b192818271b741534152b021b0327094b892b7b2a671b480b470b481b3a25384b143b152b170b150b140b1b451b741b031))).map Grid.toRows)
private def box27970_7_gram82_run0 : Option (Grid 12) := box27970_7_gram82_run0Rows.map Grid.ofRows
private theorem box27970_7_gram82_run0_eq : (box27970_7_gram81_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a5a2955274927142b021b0529097b8b2a692a696b495b39083ba53a253925352b192818271b741534152b021b0327094b892b7b2a671b480b470b481b3a25384b143b152b170b150b140b1b451b741b031)) = box27970_7_gram82_run0 := by decide +kernel

private def box27970_7_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram82_run0.bind (run row27970Orientation.signs 13 0x321032b92197b2a692a5a2955274927142b021b0529097b8b2a6))).map Grid.toRows)
private def box27970_7_gram82_run32 : Option (Grid 12) := box27970_7_gram82_run32Rows.map Grid.ofRows
private theorem box27970_7_gram82_run32_eq : (box27970_7_gram82_run0.bind (run row27970Orientation.signs 13 0x321032b92197b2a692a5a2955274927142b021b0529097b8b2a6)) = box27970_7_gram82_run32 := by decide +kernel

private theorem box27970_7_gram82_run : box27970_7_gram81_left.bind (run row27970Orientation.signs 45 0x321032b92197b2a692a5a2955274927142b021b0529097b8b2a692a696b495b39083ba53a253925352b192818271b741534152b021b0327094b892b7b2a671b480b470b481b3a25384b143b152b170b150b140b1b451b741b031) = box27970_7_gram82_run32 :=
  run_from_eq row27970Orientation.signs 32 13 0x321032b92197b2a692a5a2955274927142b021b0529097b8b2a692a696b495b39083ba53a253925352b192818271b741534152b021b0327094b892b7b2a671b480b470b481b3a25384b143b152b170b150b140b1b451b741b031 box27970_7_gram82_run0_eq (box27970_7_gram82_run32_eq)

def box27970_7_gram82 : Tree 12 := .close 45 0x321032b92197b2a692a5a2955274927142b021b0529097b8b2a692a696b495b39083ba53a253925352b192818271b741534152b021b0327094b892b7b2a671b480b470b481b3a25384b143b152b170b150b140b1b451b741b031
private theorem box27970_7_gram82_checked : box27970_7_gram82.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram81_left = true :=
  Tree.checkToFrom_close_eq box27970_7_gram82_run (by decide +kernel)

private def box27970_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram81_right.bind (run row27970Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27970_7_gram83_run0 : Option (Grid 12) := box27970_7_gram83_run0Rows.map Grid.ofRows
private theorem box27970_7_gram83_run0_eq : (box27970_7_gram81_right.bind (run row27970Orientation.signs 1 0x41b5)) = box27970_7_gram83_run0 := by decide +kernel

private theorem box27970_7_gram83_run : box27970_7_gram81_right.bind (run row27970Orientation.signs 1 0x41b5) = box27970_7_gram83_run0 :=
  box27970_7_gram83_run0_eq

def box27970_7_gram83 : Tree 12 := .close 1 0x41b5
private theorem box27970_7_gram83_checked : box27970_7_gram83.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram81_right = true :=
  Tree.checkToFrom_close_eq box27970_7_gram83_run (by decide +kernel)

def box27970_7_gram81 : Tree 12 := .split 21 0x95b35273ba53b0537541534197b873b843b8a39581b498b395b391b384b150b1b7415341b041b0314031 1 11 (99800057704891) box27970_7_gram82 box27970_7_gram83
private theorem box27970_7_gram81_checked : box27970_7_gram81.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram79_right = true :=
  Tree.checkToFrom_split_eq box27970_7_gram81_run box27970_7_gram81_left_eq box27970_7_gram81_right_eq box27970_7_gram82_checked box27970_7_gram83_checked

def box27970_7_gram79 : Tree 12 := .split 18 0x43b871b443b1b781b45171b4b154b781b45171b4b154b451b154b45175b4b154b781b451 3 11 (-102345187875804) box27970_7_gram80 box27970_7_gram81
private theorem box27970_7_gram79_checked : box27970_7_gram79.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram69_right = true :=
  Tree.checkToFrom_split_eq box27970_7_gram79_run box27970_7_gram79_left_eq box27970_7_gram79_right_eq box27970_7_gram80_checked box27970_7_gram81_checked

def box27970_7_gram69 : Tree 12 := .split 0 0x0 1 11 (90177863805016) box27970_7_gram70 box27970_7_gram79
theorem box27970_7_gram69_checked : box27970_7_gram69.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram68_left = true :=
  Tree.checkToFrom_split_eq box27970_7_gram69_run box27970_7_gram69_left_eq box27970_7_gram69_right_eq box27970_7_gram70_checked box27970_7_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

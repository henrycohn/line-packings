module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box09.Bounds

/-! # Gram checks for row 27970 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram66_left.bind (run row27970Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27970_9_gram67_run0 : Option (Grid 12) := box27970_9_gram67_run0Rows.map Grid.ofRows
private theorem box27970_9_gram67_run0_eq : (box27970_9_gram66_left.bind (run row27970Orientation.signs 1 0x98b3)) = box27970_9_gram67_run0 := by decide +kernel

private theorem box27970_9_gram67_run : box27970_9_gram66_left.bind (run row27970Orientation.signs 1 0x98b3) = box27970_9_gram67_run0 :=
  box27970_9_gram67_run0_eq

private def box27970_9_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram67_run0 0 0 1 11 (90892233129131) false).map Grid.toRows)
private def box27970_9_gram67_left : Option (Grid 12) := box27970_9_gram67_leftRows.map Grid.ofRows
private theorem box27970_9_gram67_left_eq : splitChild? row27970Orientation.signs box27970_9_gram67_run0 0 0 1 11 (90892233129131) false = box27970_9_gram67_left := by decide +kernel

private def box27970_9_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram67_run0 0 0 1 11 (90892233129131) true).map Grid.toRows)
private def box27970_9_gram67_right : Option (Grid 12) := box27970_9_gram67_rightRows.map Grid.ofRows
private theorem box27970_9_gram67_right_eq : splitChild? row27970Orientation.signs box27970_9_gram67_run0 0 0 1 11 (90892233129131) true = box27970_9_gram67_right := by decide +kernel

private def box27970_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram67_left.bind (run row27970Orientation.signs 5 0xb27443b871b4b781b451))).map Grid.toRows)
private def box27970_9_gram68_run0 : Option (Grid 12) := box27970_9_gram68_run0Rows.map Grid.ofRows
private theorem box27970_9_gram68_run0_eq : (box27970_9_gram67_left.bind (run row27970Orientation.signs 5 0xb27443b871b4b781b451)) = box27970_9_gram68_run0 := by decide +kernel

private theorem box27970_9_gram68_run : box27970_9_gram67_left.bind (run row27970Orientation.signs 5 0xb27443b871b4b781b451) = box27970_9_gram68_run0 :=
  box27970_9_gram68_run0_eq

private def box27970_9_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram68_run0 0 0 3 11 (-103889522325758) false).map Grid.toRows)
private def box27970_9_gram68_left : Option (Grid 12) := box27970_9_gram68_leftRows.map Grid.ofRows
private theorem box27970_9_gram68_left_eq : splitChild? row27970Orientation.signs box27970_9_gram68_run0 0 0 3 11 (-103889522325758) false = box27970_9_gram68_left := by decide +kernel

private def box27970_9_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram68_run0 0 0 3 11 (-103889522325758) true).map Grid.toRows)
private def box27970_9_gram68_right : Option (Grid 12) := box27970_9_gram68_rightRows.map Grid.ofRows
private theorem box27970_9_gram68_right_eq : splitChild? row27970Orientation.signs box27970_9_gram68_run0 0 0 3 11 (-103889522325758) true = box27970_9_gram68_right := by decide +kernel

private def box27970_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram68_left.bind (run row27970Orientation.signs 9 0xa3958593b0838091534143b898b391b343b1))).map Grid.toRows)
private def box27970_9_gram69_run0 : Option (Grid 12) := box27970_9_gram69_run0Rows.map Grid.ofRows
private theorem box27970_9_gram69_run0_eq : (box27970_9_gram68_left.bind (run row27970Orientation.signs 9 0xa3958593b0838091534143b898b391b343b1)) = box27970_9_gram69_run0 := by decide +kernel

private theorem box27970_9_gram69_run : box27970_9_gram68_left.bind (run row27970Orientation.signs 9 0xa3958593b0838091534143b898b391b343b1) = box27970_9_gram69_run0 :=
  box27970_9_gram69_run0_eq

private def box27970_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram69_run0 0 0 1 11 (79629762084595) false).map Grid.toRows)
private def box27970_9_gram69_left : Option (Grid 12) := box27970_9_gram69_leftRows.map Grid.ofRows
private theorem box27970_9_gram69_left_eq : splitChild? row27970Orientation.signs box27970_9_gram69_run0 0 0 1 11 (79629762084595) false = box27970_9_gram69_left := by decide +kernel

private def box27970_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram69_run0 0 0 1 11 (79629762084595) true).map Grid.toRows)
private def box27970_9_gram69_right : Option (Grid 12) := box27970_9_gram69_rightRows.map Grid.ofRows
private theorem box27970_9_gram69_right_eq : splitChild? row27970Orientation.signs box27970_9_gram69_run0 0 0 1 11 (79629762084595) true = box27970_9_gram69_right := by decide +kernel

private def box27970_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram69_left.bind (run row27970Orientation.signs 32 0xb4212130321032b942b792b6b2a696b4ba74a25352b142b1a791b7819781b2819281827194b052b021b0321097b8b2a692a696b4a18481939083ba53a25352b1b78194b052b021b03210b2a6a895a39571b480b495b391b3a8938593a253ba4385b184b153b152b1534152b021b0a3b991b8b27481b3ba43a14343b142b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_9_gram70_run0 : Option (Grid 12) := box27970_9_gram70_run0Rows.map Grid.ofRows
private theorem box27970_9_gram70_run0_eq : (box27970_9_gram69_left.bind (run row27970Orientation.signs 32 0xb4212130321032b942b792b6b2a696b4ba74a25352b142b1a791b7819781b2819281827194b052b021b0321097b8b2a692a696b4a18481939083ba53a25352b1b78194b052b021b03210b2a6a895a39571b480b495b391b3a8938593a253ba4385b184b153b152b1534152b021b0a3b991b8b27481b3ba43a14343b142b150b140b1b781b451b031)) = box27970_9_gram70_run0 := by decide +kernel

private def box27970_9_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram70_run0.bind (run row27970Orientation.signs 32 0xb4212130321032b942b792b6b2a696b4ba74a25352b142b1a791b7819781b2819281827194b052b021b0321097b8b2a692a696b4a18481939083ba53a25352b1b78194b052b021b0))).map Grid.toRows)
private def box27970_9_gram70_run32 : Option (Grid 12) := box27970_9_gram70_run32Rows.map Grid.ofRows
private theorem box27970_9_gram70_run32_eq : (box27970_9_gram70_run0.bind (run row27970Orientation.signs 32 0xb4212130321032b942b792b6b2a696b4ba74a25352b142b1a791b7819781b2819281827194b052b021b0321097b8b2a692a696b4a18481939083ba53a25352b1b78194b052b021b0)) = box27970_9_gram70_run32 := by decide +kernel

private def box27970_9_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram70_run32.bind (run row27970Orientation.signs 4 0xb4212130321032b9))).map Grid.toRows)
private def box27970_9_gram70_run64 : Option (Grid 12) := box27970_9_gram70_run64Rows.map Grid.ofRows
private theorem box27970_9_gram70_run64_eq : (box27970_9_gram70_run32.bind (run row27970Orientation.signs 4 0xb4212130321032b9)) = box27970_9_gram70_run64 := by decide +kernel

private theorem box27970_9_gram70_run : box27970_9_gram69_left.bind (run row27970Orientation.signs 68 0xb4212130321032b942b792b6b2a696b4ba74a25352b142b1a791b7819781b2819281827194b052b021b0321097b8b2a692a696b4a18481939083ba53a25352b1b78194b052b021b03210b2a6a895a39571b480b495b391b3a8938593a253ba4385b184b153b152b1534152b021b0a3b991b8b27481b3ba43a14343b142b150b140b1b781b451b031) = box27970_9_gram70_run64 :=
  run_from_eq row27970Orientation.signs 32 36 0xb4212130321032b942b792b6b2a696b4ba74a25352b142b1a791b7819781b2819281827194b052b021b0321097b8b2a692a696b4a18481939083ba53a25352b1b78194b052b021b03210b2a6a895a39571b480b495b391b3a8938593a253ba4385b184b153b152b1534152b021b0a3b991b8b27481b3ba43a14343b142b150b140b1b781b451b031 box27970_9_gram70_run0_eq (run_from_eq row27970Orientation.signs 32 4 0xb4212130321032b942b792b6b2a696b4ba74a25352b142b1a791b7819781b2819281827194b052b021b0321097b8b2a692a696b4a18481939083ba53a25352b1b78194b052b021b0 box27970_9_gram70_run32_eq (box27970_9_gram70_run64_eq))

def box27970_9_gram70 : Tree 12 := .close 68 0xb4212130321032b942b792b6b2a696b4ba74a25352b142b1a791b7819781b2819281827194b052b021b0321097b8b2a692a696b4a18481939083ba53a25352b1b78194b052b021b03210b2a6a895a39571b480b495b391b3a8938593a253ba4385b184b153b152b1534152b021b0a3b991b8b27481b3ba43a14343b142b150b140b1b781b451b031
private theorem box27970_9_gram70_checked : box27970_9_gram70.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram69_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram70_run (by decide +kernel)

private def box27970_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram69_right.bind (run row27970Orientation.signs 23 0x754171b45273b78163b973b871b49683b781b7417541534163b943b875b463b471b480b484b143b1b781b451b031))).map Grid.toRows)
private def box27970_9_gram71_run0 : Option (Grid 12) := box27970_9_gram71_run0Rows.map Grid.ofRows
private theorem box27970_9_gram71_run0_eq : (box27970_9_gram69_right.bind (run row27970Orientation.signs 23 0x754171b45273b78163b973b871b49683b781b7417541534163b943b875b463b471b480b484b143b1b781b451b031)) = box27970_9_gram71_run0 := by decide +kernel

private theorem box27970_9_gram71_run : box27970_9_gram69_right.bind (run row27970Orientation.signs 23 0x754171b45273b78163b973b871b49683b781b7417541534163b943b875b463b471b480b484b143b1b781b451b031) = box27970_9_gram71_run0 :=
  box27970_9_gram71_run0_eq

private def box27970_9_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram71_run0 0 0 3 11 (-109644673430318) false).map Grid.toRows)
private def box27970_9_gram71_left : Option (Grid 12) := box27970_9_gram71_leftRows.map Grid.ofRows
private theorem box27970_9_gram71_left_eq : splitChild? row27970Orientation.signs box27970_9_gram71_run0 0 0 3 11 (-109644673430318) false = box27970_9_gram71_left := by decide +kernel

private def box27970_9_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram71_run0 0 0 3 11 (-109644673430318) true).map Grid.toRows)
private def box27970_9_gram71_right : Option (Grid 12) := box27970_9_gram71_rightRows.map Grid.ofRows
private theorem box27970_9_gram71_right_eq : splitChild? row27970Orientation.signs box27970_9_gram71_run0 0 0 3 11 (-109644673430318) true = box27970_9_gram71_right := by decide +kernel

private def box27970_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram71_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a5a295928182715290219092b752b692a696b395b365b39683918390835273ba53a25350b1534163b997b873b843b852b6a39563b498b395b365b391b380b3b08343b1b031))).map Grid.toRows)
private def box27970_9_gram72_run0 : Option (Grid 12) := box27970_9_gram72_run0Rows.map Grid.ofRows
private theorem box27970_9_gram72_run0_eq : (box27970_9_gram71_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a5a295928182715290219092b752b692a696b395b365b39683918390835273ba53a25350b1534163b997b873b843b852b6a39563b498b395b365b391b380b3b08343b1b031)) = box27970_9_gram72_run0 := by decide +kernel

private def box27970_9_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram72_run0.bind (run row27970Orientation.signs 7 0x321032b92197b2a692a5a2959281))).map Grid.toRows)
private def box27970_9_gram72_run32 : Option (Grid 12) := box27970_9_gram72_run32Rows.map Grid.ofRows
private theorem box27970_9_gram72_run32_eq : (box27970_9_gram72_run0.bind (run row27970Orientation.signs 7 0x321032b92197b2a692a5a2959281)) = box27970_9_gram72_run32 := by decide +kernel

private theorem box27970_9_gram72_run : box27970_9_gram71_left.bind (run row27970Orientation.signs 39 0x321032b92197b2a692a5a295928182715290219092b752b692a696b395b365b39683918390835273ba53a25350b1534163b997b873b843b852b6a39563b498b395b365b391b380b3b08343b1b031) = box27970_9_gram72_run32 :=
  run_from_eq row27970Orientation.signs 32 7 0x321032b92197b2a692a5a295928182715290219092b752b692a696b395b365b39683918390835273ba53a25350b1534163b997b873b843b852b6a39563b498b395b365b391b380b3b08343b1b031 box27970_9_gram72_run0_eq (box27970_9_gram72_run32_eq)

def box27970_9_gram72 : Tree 12 := .close 39 0x321032b92197b2a692a5a295928182715290219092b752b692a696b395b365b39683918390835273ba53a25350b1534163b997b873b843b852b6a39563b498b395b365b391b380b3b08343b1b031
private theorem box27970_9_gram72_checked : box27970_9_gram72.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram71_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram72_run (by decide +kernel)

private def box27970_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram71_right.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a5a29552749281827142b021b0529092b7b2a692a695b3968390835273ba53a25350b140b1b7815341b031803197b873b852b6a39598b395b365b391b381b380b35273b04353b143b1))).map Grid.toRows)
private def box27970_9_gram73_run0 : Option (Grid 12) := box27970_9_gram73_run0Rows.map Grid.ofRows
private theorem box27970_9_gram73_run0_eq : (box27970_9_gram71_right.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a5a29552749281827142b021b0529092b7b2a692a695b3968390835273ba53a25350b140b1b7815341b031803197b873b852b6a39598b395b365b391b381b380b35273b04353b143b1)) = box27970_9_gram73_run0 := by decide +kernel

private def box27970_9_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram73_run0.bind (run row27970Orientation.signs 9 0x321032b92197b2a692a5a295527492818271))).map Grid.toRows)
private def box27970_9_gram73_run32 : Option (Grid 12) := box27970_9_gram73_run32Rows.map Grid.ofRows
private theorem box27970_9_gram73_run32_eq : (box27970_9_gram73_run0.bind (run row27970Orientation.signs 9 0x321032b92197b2a692a5a295527492818271)) = box27970_9_gram73_run32 := by decide +kernel

private theorem box27970_9_gram73_run : box27970_9_gram71_right.bind (run row27970Orientation.signs 41 0x321032b92197b2a692a5a29552749281827142b021b0529092b7b2a692a695b3968390835273ba53a25350b140b1b7815341b031803197b873b852b6a39598b395b365b391b381b380b35273b04353b143b1) = box27970_9_gram73_run32 :=
  run_from_eq row27970Orientation.signs 32 9 0x321032b92197b2a692a5a29552749281827142b021b0529092b7b2a692a695b3968390835273ba53a25350b140b1b7815341b031803197b873b852b6a39598b395b365b391b381b380b35273b04353b143b1 box27970_9_gram73_run0_eq (box27970_9_gram73_run32_eq)

def box27970_9_gram73 : Tree 12 := .close 41 0x321032b92197b2a692a5a29552749281827142b021b0529092b7b2a692a695b3968390835273ba53a25350b140b1b7815341b031803197b873b852b6a39598b395b365b391b381b380b35273b04353b143b1
private theorem box27970_9_gram73_checked : box27970_9_gram73.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram71_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram73_run (by decide +kernel)

def box27970_9_gram71 : Tree 12 := .split 23 0x754171b45273b78163b973b871b49683b781b7417541534163b943b875b463b471b480b484b143b1b781b451b031 3 11 (-109644673430318) box27970_9_gram72 box27970_9_gram73
private theorem box27970_9_gram71_checked : box27970_9_gram71.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram69_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram71_run box27970_9_gram71_left_eq box27970_9_gram71_right_eq box27970_9_gram72_checked box27970_9_gram73_checked

def box27970_9_gram69 : Tree 12 := .split 9 0xa3958593b0838091534143b898b391b343b1 1 11 (79629762084595) box27970_9_gram70 box27970_9_gram71
private theorem box27970_9_gram69_checked : box27970_9_gram69.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram68_left = true :=
  Tree.checkToFrom_split_eq box27970_9_gram69_run box27970_9_gram69_left_eq box27970_9_gram69_right_eq box27970_9_gram70_checked box27970_9_gram71_checked

private def box27970_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram68_right.bind (run row27970Orientation.signs 4 0xb03198b3b04343b1))).map Grid.toRows)
private def box27970_9_gram74_run0 : Option (Grid 12) := box27970_9_gram74_run0Rows.map Grid.ofRows
private theorem box27970_9_gram74_run0_eq : (box27970_9_gram68_right.bind (run row27970Orientation.signs 4 0xb03198b3b04343b1)) = box27970_9_gram74_run0 := by decide +kernel

private theorem box27970_9_gram74_run : box27970_9_gram68_right.bind (run row27970Orientation.signs 4 0xb03198b3b04343b1) = box27970_9_gram74_run0 :=
  box27970_9_gram74_run0_eq

private def box27970_9_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram74_run0 0 0 1 11 (79629762084595) false).map Grid.toRows)
private def box27970_9_gram74_left : Option (Grid 12) := box27970_9_gram74_leftRows.map Grid.ofRows
private theorem box27970_9_gram74_left_eq : splitChild? row27970Orientation.signs box27970_9_gram74_run0 0 0 1 11 (79629762084595) false = box27970_9_gram74_left := by decide +kernel

private def box27970_9_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram74_run0 0 0 1 11 (79629762084595) true).map Grid.toRows)
private def box27970_9_gram74_right : Option (Grid 12) := box27970_9_gram74_rightRows.map Grid.ofRows
private theorem box27970_9_gram74_right_eq : splitChild? row27970Orientation.signs box27970_9_gram74_run0 0 0 1 11 (79629762084595) true = box27970_9_gram74_right := by decide +kernel

private def box27970_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram74_left.bind (run row27970Orientation.signs 30 0xa862a85282b152b1b281a281827121b0a8b9b2a671b4ba53a253ba43a143b78152b052103210a395b27495b381b353b143b150b1b781b451b03121b0))).map Grid.toRows)
private def box27970_9_gram75_run0 : Option (Grid 12) := box27970_9_gram75_run0Rows.map Grid.ofRows
private theorem box27970_9_gram75_run0_eq : (box27970_9_gram74_left.bind (run row27970Orientation.signs 30 0xa862a85282b152b1b281a281827121b0a8b9b2a671b4ba53a253ba43a143b78152b052103210a395b27495b381b353b143b150b1b781b451b03121b0)) = box27970_9_gram75_run0 := by decide +kernel

private theorem box27970_9_gram75_run : box27970_9_gram74_left.bind (run row27970Orientation.signs 30 0xa862a85282b152b1b281a281827121b0a8b9b2a671b4ba53a253ba43a143b78152b052103210a395b27495b381b353b143b150b1b781b451b03121b0) = box27970_9_gram75_run0 :=
  box27970_9_gram75_run0_eq

def box27970_9_gram75 : Tree 12 := .close 30 0xa862a85282b152b1b281a281827121b0a8b9b2a671b4ba53a253ba43a143b78152b052103210a395b27495b381b353b143b150b1b781b451b03121b0
private theorem box27970_9_gram75_checked : box27970_9_gram75.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram74_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram75_run (by decide +kernel)

private def box27970_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram74_right.bind (run row27970Orientation.signs 32 0x21b661b4618282b1b281827121b0b2a68193a25352b152b021b03210b2a691b361b3ba53a25352b1534152b021b063b991b8a39596b4b27495b394b381b353b143b150b1b781b451b031))).map Grid.toRows)
private def box27970_9_gram76_run0 : Option (Grid 12) := box27970_9_gram76_run0Rows.map Grid.ofRows
private theorem box27970_9_gram76_run0_eq : (box27970_9_gram74_right.bind (run row27970Orientation.signs 32 0x21b661b4618282b1b281827121b0b2a68193a25352b152b021b03210b2a691b361b3ba53a25352b1534152b021b063b991b8a39596b4b27495b394b381b353b143b150b1b781b451b031)) = box27970_9_gram76_run0 := by decide +kernel

private def box27970_9_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram76_run0.bind (run row27970Orientation.signs 5 0x21b661b4618282b1b281))).map Grid.toRows)
private def box27970_9_gram76_run32 : Option (Grid 12) := box27970_9_gram76_run32Rows.map Grid.ofRows
private theorem box27970_9_gram76_run32_eq : (box27970_9_gram76_run0.bind (run row27970Orientation.signs 5 0x21b661b4618282b1b281)) = box27970_9_gram76_run32 := by decide +kernel

private theorem box27970_9_gram76_run : box27970_9_gram74_right.bind (run row27970Orientation.signs 37 0x21b661b4618282b1b281827121b0b2a68193a25352b152b021b03210b2a691b361b3ba53a25352b1534152b021b063b991b8a39596b4b27495b394b381b353b143b150b1b781b451b031) = box27970_9_gram76_run32 :=
  run_from_eq row27970Orientation.signs 32 5 0x21b661b4618282b1b281827121b0b2a68193a25352b152b021b03210b2a691b361b3ba53a25352b1534152b021b063b991b8a39596b4b27495b394b381b353b143b150b1b781b451b031 box27970_9_gram76_run0_eq (box27970_9_gram76_run32_eq)

def box27970_9_gram76 : Tree 12 := .close 37 0x21b661b4618282b1b281827121b0b2a68193a25352b152b021b03210b2a691b361b3ba53a25352b1534152b021b063b991b8a39596b4b27495b394b381b353b143b150b1b781b451b031
private theorem box27970_9_gram76_checked : box27970_9_gram76.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram74_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram76_run (by decide +kernel)

def box27970_9_gram74 : Tree 12 := .split 4 0xb03198b3b04343b1 1 11 (79629762084595) box27970_9_gram75 box27970_9_gram76
private theorem box27970_9_gram74_checked : box27970_9_gram74.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram68_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram74_run box27970_9_gram74_left_eq box27970_9_gram74_right_eq box27970_9_gram75_checked box27970_9_gram76_checked

def box27970_9_gram68 : Tree 12 := .split 5 0xb27443b871b4b781b451 3 11 (-103889522325758) box27970_9_gram69 box27970_9_gram74
private theorem box27970_9_gram68_checked : box27970_9_gram68.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram67_left = true :=
  Tree.checkToFrom_split_eq box27970_9_gram68_run box27970_9_gram68_left_eq box27970_9_gram68_right_eq box27970_9_gram69_checked box27970_9_gram74_checked

private def box27970_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram67_right.bind (run row27970Orientation.signs 18 0x71b4b154b45194b873b843b8b154b451b154b451b74185b475b4b15484b143b1b781b451))).map Grid.toRows)
private def box27970_9_gram77_run0 : Option (Grid 12) := box27970_9_gram77_run0Rows.map Grid.ofRows
private theorem box27970_9_gram77_run0_eq : (box27970_9_gram67_right.bind (run row27970Orientation.signs 18 0x71b4b154b45194b873b843b8b154b451b154b451b74185b475b4b15484b143b1b781b451)) = box27970_9_gram77_run0 := by decide +kernel

private theorem box27970_9_gram77_run : box27970_9_gram67_right.bind (run row27970Orientation.signs 18 0x71b4b154b45194b873b843b8b154b451b154b451b74185b475b4b15484b143b1b781b451) = box27970_9_gram77_run0 :=
  box27970_9_gram77_run0_eq

private def box27970_9_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram77_run0 0 0 3 11 (-103889522325758) false).map Grid.toRows)
private def box27970_9_gram77_left : Option (Grid 12) := box27970_9_gram77_leftRows.map Grid.ofRows
private theorem box27970_9_gram77_left_eq : splitChild? row27970Orientation.signs box27970_9_gram77_run0 0 0 3 11 (-103889522325758) false = box27970_9_gram77_left := by decide +kernel

private def box27970_9_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram77_run0 0 0 3 11 (-103889522325758) true).map Grid.toRows)
private def box27970_9_gram77_right : Option (Grid 12) := box27970_9_gram77_rightRows.map Grid.ofRows
private theorem box27970_9_gram77_right_eq : splitChild? row27970Orientation.signs box27970_9_gram77_run0 0 0 3 11 (-103889522325758) true = box27970_9_gram77_right := by decide +kernel

private def box27970_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram77_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a5a2955273ba539281827152902190321097b892a696b3a25392532190327063b973b892b752b692a6a395705495b365b3968390835273a25350b18091b781b74175415341b041b031403163b997b873b843b8a39596b463b481b471b498b395b394b352b391b3527343b1b781b45175415341))).map Grid.toRows)
private def box27970_9_gram78_run0 : Option (Grid 12) := box27970_9_gram78_run0Rows.map Grid.ofRows
private theorem box27970_9_gram78_run0_eq : (box27970_9_gram77_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a5a2955273ba539281827152902190321097b892a696b3a25392532190327063b973b892b752b692a6a395705495b365b3968390835273a25350b18091b781b74175415341b041b031403163b997b873b843b8a39596b463b481b471b498b395b394b352b391b3527343b1b781b45175415341)) = box27970_9_gram78_run0 := by decide +kernel

private def box27970_9_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram78_run0.bind (run row27970Orientation.signs 30 0x321032b92197b2a692a5a2955273ba539281827152902190321097b892a696b3a25392532190327063b973b892b752b692a6a395705495b365b39683))).map Grid.toRows)
private def box27970_9_gram78_run32 : Option (Grid 12) := box27970_9_gram78_run32Rows.map Grid.ofRows
private theorem box27970_9_gram78_run32_eq : (box27970_9_gram78_run0.bind (run row27970Orientation.signs 30 0x321032b92197b2a692a5a2955273ba539281827152902190321097b892a696b3a25392532190327063b973b892b752b692a6a395705495b365b39683)) = box27970_9_gram78_run32 := by decide +kernel

private theorem box27970_9_gram78_run : box27970_9_gram77_left.bind (run row27970Orientation.signs 62 0x321032b92197b2a692a5a2955273ba539281827152902190321097b892a696b3a25392532190327063b973b892b752b692a6a395705495b365b3968390835273a25350b18091b781b74175415341b041b031403163b997b873b843b8a39596b463b481b471b498b395b394b352b391b3527343b1b781b45175415341) = box27970_9_gram78_run32 :=
  run_from_eq row27970Orientation.signs 32 30 0x321032b92197b2a692a5a2955273ba539281827152902190321097b892a696b3a25392532190327063b973b892b752b692a6a395705495b365b3968390835273a25350b18091b781b74175415341b041b031403163b997b873b843b8a39596b463b481b471b498b395b394b352b391b3527343b1b781b45175415341 box27970_9_gram78_run0_eq (box27970_9_gram78_run32_eq)

def box27970_9_gram78 : Tree 12 := .close 62 0x321032b92197b2a692a5a2955273ba539281827152902190321097b892a696b3a25392532190327063b973b892b752b692a6a395705495b365b3968390835273a25350b18091b781b74175415341b041b031403163b997b873b843b8a39596b463b481b471b498b395b394b352b391b3527343b1b781b45175415341
private theorem box27970_9_gram78_checked : box27970_9_gram78.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram77_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram78_run (by decide +kernel)

private def box27970_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram77_right.bind (run row27970Orientation.signs 32 0x85b3a893b05350b1b781534143b871b495b3b05343b150b1b781b4515341b03143b871b4b154b05343b150b1b781b4515341b03171b4b154b05343b150b1b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b451b15464b3a1b3b45163b943b8a39596b471b4b15498b395b391b3b781b4515341b041b0314031))).map Grid.toRows)
private def box27970_9_gram79_run0 : Option (Grid 12) := box27970_9_gram79_run0Rows.map Grid.ofRows
private theorem box27970_9_gram79_run0_eq : (box27970_9_gram77_right.bind (run row27970Orientation.signs 32 0x85b3a893b05350b1b781534143b871b495b3b05343b150b1b781b4515341b03143b871b4b154b05343b150b1b781b4515341b03171b4b154b05343b150b1b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b451b15464b3a1b3b45163b943b8a39596b471b4b15498b395b391b3b781b4515341b041b0314031)) = box27970_9_gram79_run0 := by decide +kernel

private def box27970_9_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram79_run0.bind (run row27970Orientation.signs 32 0x85b3a893b05350b1b781534143b871b495b3b05343b150b1b781b4515341b03143b871b4b154b05343b150b1b781b4515341b03171b4b154b05343b150b1b781b45171b4b154b781))).map Grid.toRows)
private def box27970_9_gram79_run32 : Option (Grid 12) := box27970_9_gram79_run32Rows.map Grid.ofRows
private theorem box27970_9_gram79_run32_eq : (box27970_9_gram79_run0.bind (run row27970Orientation.signs 32 0x85b3a893b05350b1b781534143b871b495b3b05343b150b1b781b4515341b03143b871b4b154b05343b150b1b781b4515341b03171b4b154b05343b150b1b781b45171b4b154b781)) = box27970_9_gram79_run32 := by decide +kernel

private def box27970_9_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram79_run32.bind (run row27970Orientation.signs 4 0x85b3a893b05350b1))).map Grid.toRows)
private def box27970_9_gram79_run64 : Option (Grid 12) := box27970_9_gram79_run64Rows.map Grid.ofRows
private theorem box27970_9_gram79_run64_eq : (box27970_9_gram79_run32.bind (run row27970Orientation.signs 4 0x85b3a893b05350b1)) = box27970_9_gram79_run64 := by decide +kernel

private theorem box27970_9_gram79_run : box27970_9_gram77_right.bind (run row27970Orientation.signs 68 0x85b3a893b05350b1b781534143b871b495b3b05343b150b1b781b4515341b03143b871b4b154b05343b150b1b781b4515341b03171b4b154b05343b150b1b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b451b15464b3a1b3b45163b943b8a39596b471b4b15498b395b391b3b781b4515341b041b0314031) = box27970_9_gram79_run64 :=
  run_from_eq row27970Orientation.signs 32 36 0x85b3a893b05350b1b781534143b871b495b3b05343b150b1b781b4515341b03143b871b4b154b05343b150b1b781b4515341b03171b4b154b05343b150b1b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b451b15464b3a1b3b45163b943b8a39596b471b4b15498b395b391b3b781b4515341b041b0314031 box27970_9_gram79_run0_eq (run_from_eq row27970Orientation.signs 32 4 0x85b3a893b05350b1b781534143b871b495b3b05343b150b1b781b4515341b03143b871b4b154b05343b150b1b781b4515341b03171b4b154b05343b150b1b781b45171b4b154b781 box27970_9_gram79_run32_eq (box27970_9_gram79_run64_eq))

private def box27970_9_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram79_run64 0 0 1 11 (101446696575520) false).map Grid.toRows)
private def box27970_9_gram79_left : Option (Grid 12) := box27970_9_gram79_leftRows.map Grid.ofRows
private theorem box27970_9_gram79_left_eq : splitChild? row27970Orientation.signs box27970_9_gram79_run64 0 0 1 11 (101446696575520) false = box27970_9_gram79_left := by decide +kernel

private def box27970_9_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram79_run64 0 0 1 11 (101446696575520) true).map Grid.toRows)
private def box27970_9_gram79_right : Option (Grid 12) := box27970_9_gram79_rightRows.map Grid.ofRows
private theorem box27970_9_gram79_right_eq : splitChild? row27970Orientation.signs box27970_9_gram79_run64 0 0 1 11 (101446696575520) true = box27970_9_gram79_right := by decide +kernel

private def box27970_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram79_left.bind (run row27970Orientation.signs 32 0xb1626132b2712130321032b92197b2a692a5a29571b461b4ba74527442b1a791b781927142b052902130321097b864a8b2a692a632a571b4a184ba7490835273a2539253b05350b1a891a791b78121b052903270a8b997b873b8b2a692a671b480b470b4a184ba74705461b3ba9390835273a2539253b05350b1a891a791b78163b997b873b892b75287a39596b471b480b4a18495b39183b05350b1b7818271b74175415341403197b894b843b8a89585b481b471b4b05384b143b150b1b451b031))).map Grid.toRows)
private def box27970_9_gram80_run0 : Option (Grid 12) := box27970_9_gram80_run0Rows.map Grid.ofRows
private theorem box27970_9_gram80_run0_eq : (box27970_9_gram79_left.bind (run row27970Orientation.signs 32 0xb1626132b2712130321032b92197b2a692a5a29571b461b4ba74527442b1a791b781927142b052902130321097b864a8b2a692a632a571b4a184ba7490835273a2539253b05350b1a891a791b78121b052903270a8b997b873b8b2a692a671b480b470b4a184ba74705461b3ba9390835273a2539253b05350b1a891a791b78163b997b873b892b75287a39596b471b480b4a18495b39183b05350b1b7818271b74175415341403197b894b843b8a89585b481b471b4b05384b143b150b1b451b031)) = box27970_9_gram80_run0 := by decide +kernel

private def box27970_9_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram80_run0.bind (run row27970Orientation.signs 32 0xb1626132b2712130321032b92197b2a692a5a29571b461b4ba74527442b1a791b781927142b052902130321097b864a8b2a692a632a571b4a184ba7490835273a2539253b05350b1a891a791b78121b052903270a8b997b873b8b2a692a671b480b470b4a184ba74705461b3ba9390835273a2539253b05350b1a891a791b78163b9))).map Grid.toRows)
private def box27970_9_gram80_run32 : Option (Grid 12) := box27970_9_gram80_run32Rows.map Grid.ofRows
private theorem box27970_9_gram80_run32_eq : (box27970_9_gram80_run0.bind (run row27970Orientation.signs 32 0xb1626132b2712130321032b92197b2a692a5a29571b461b4ba74527442b1a791b781927142b052902130321097b864a8b2a692a632a571b4a184ba7490835273a2539253b05350b1a891a791b78121b052903270a8b997b873b8b2a692a671b480b470b4a184ba74705461b3ba9390835273a2539253b05350b1a891a791b78163b9)) = box27970_9_gram80_run32 := by decide +kernel

private def box27970_9_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram80_run32.bind (run row27970Orientation.signs 32 0xb1626132b2712130321032b92197b2a692a5a29571b461b4ba74527442b1a791b781927142b052902130321097b864a8b2a692a632a571b4a184ba7490835273a253))).map Grid.toRows)
private def box27970_9_gram80_run64 : Option (Grid 12) := box27970_9_gram80_run64Rows.map Grid.ofRows
private theorem box27970_9_gram80_run64_eq : (box27970_9_gram80_run32.bind (run row27970Orientation.signs 32 0xb1626132b2712130321032b92197b2a692a5a29571b461b4ba74527442b1a791b781927142b052902130321097b864a8b2a692a632a571b4a184ba7490835273a253)) = box27970_9_gram80_run64 := by decide +kernel

private def box27970_9_gram80_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram80_run64.bind (run row27970Orientation.signs 1 0xb162))).map Grid.toRows)
private def box27970_9_gram80_run96 : Option (Grid 12) := box27970_9_gram80_run96Rows.map Grid.ofRows
private theorem box27970_9_gram80_run96_eq : (box27970_9_gram80_run64.bind (run row27970Orientation.signs 1 0xb162)) = box27970_9_gram80_run96 := by decide +kernel

private theorem box27970_9_gram80_run : box27970_9_gram79_left.bind (run row27970Orientation.signs 97 0xb1626132b2712130321032b92197b2a692a5a29571b461b4ba74527442b1a791b781927142b052902130321097b864a8b2a692a632a571b4a184ba7490835273a2539253b05350b1a891a791b78121b052903270a8b997b873b8b2a692a671b480b470b4a184ba74705461b3ba9390835273a2539253b05350b1a891a791b78163b997b873b892b75287a39596b471b480b4a18495b39183b05350b1b7818271b74175415341403197b894b843b8a89585b481b471b4b05384b143b150b1b451b031) = box27970_9_gram80_run96 :=
  run_from_eq row27970Orientation.signs 32 65 0xb1626132b2712130321032b92197b2a692a5a29571b461b4ba74527442b1a791b781927142b052902130321097b864a8b2a692a632a571b4a184ba7490835273a2539253b05350b1a891a791b78121b052903270a8b997b873b8b2a692a671b480b470b4a184ba74705461b3ba9390835273a2539253b05350b1a891a791b78163b997b873b892b75287a39596b471b480b4a18495b39183b05350b1b7818271b74175415341403197b894b843b8a89585b481b471b4b05384b143b150b1b451b031 box27970_9_gram80_run0_eq (run_from_eq row27970Orientation.signs 32 33 0xb1626132b2712130321032b92197b2a692a5a29571b461b4ba74527442b1a791b781927142b052902130321097b864a8b2a692a632a571b4a184ba7490835273a2539253b05350b1a891a791b78121b052903270a8b997b873b8b2a692a671b480b470b4a184ba74705461b3ba9390835273a2539253b05350b1a891a791b78163b9 box27970_9_gram80_run32_eq (run_from_eq row27970Orientation.signs 32 1 0xb1626132b2712130321032b92197b2a692a5a29571b461b4ba74527442b1a791b781927142b052902130321097b864a8b2a692a632a571b4a184ba7490835273a253 box27970_9_gram80_run64_eq (box27970_9_gram80_run96_eq)))

def box27970_9_gram80 : Tree 12 := .close 97 0xb1626132b2712130321032b92197b2a692a5a29571b461b4ba74527442b1a791b781927142b052902130321097b864a8b2a692a632a571b4a184ba7490835273a2539253b05350b1a891a791b78121b052903270a8b997b873b8b2a692a671b480b470b4a184ba74705461b3ba9390835273a2539253b05350b1a891a791b78163b997b873b892b75287a39596b471b480b4a18495b39183b05350b1b7818271b74175415341403197b894b843b8a89585b481b471b4b05384b143b150b1b451b031
private theorem box27970_9_gram80_checked : box27970_9_gram80.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram79_left = true :=
  Tree.checkToFrom_close_eq box27970_9_gram80_run (by decide +kernel)

private def box27970_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram79_right.bind (run row27970Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27970_9_gram81_run0 : Option (Grid 12) := box27970_9_gram81_run0Rows.map Grid.ofRows
private theorem box27970_9_gram81_run0_eq : (box27970_9_gram79_right.bind (run row27970Orientation.signs 1 0x41b5)) = box27970_9_gram81_run0 := by decide +kernel

private theorem box27970_9_gram81_run : box27970_9_gram79_right.bind (run row27970Orientation.signs 1 0x41b5) = box27970_9_gram81_run0 :=
  box27970_9_gram81_run0_eq

def box27970_9_gram81 : Tree 12 := .close 1 0x41b5
private theorem box27970_9_gram81_checked : box27970_9_gram81.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram79_right = true :=
  Tree.checkToFrom_close_eq box27970_9_gram81_run (by decide +kernel)

def box27970_9_gram79 : Tree 12 := .split 68 0x85b3a893b05350b1b781534143b871b495b3b05343b150b1b781b4515341b03143b871b4b154b05343b150b1b781b4515341b03171b4b154b05343b150b1b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b45171b4b154b781b451b15464b3a1b3b45163b943b8a39596b471b4b15498b395b391b3b781b4515341b041b0314031 1 11 (101446696575520) box27970_9_gram80 box27970_9_gram81
private theorem box27970_9_gram79_checked : box27970_9_gram79.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram77_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram79_run box27970_9_gram79_left_eq box27970_9_gram79_right_eq box27970_9_gram80_checked box27970_9_gram81_checked

def box27970_9_gram77 : Tree 12 := .split 18 0x71b4b154b45194b873b843b8b154b451b154b451b74185b475b4b15484b143b1b781b451 3 11 (-103889522325758) box27970_9_gram78 box27970_9_gram79
private theorem box27970_9_gram77_checked : box27970_9_gram77.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram67_right = true :=
  Tree.checkToFrom_split_eq box27970_9_gram77_run box27970_9_gram77_left_eq box27970_9_gram77_right_eq box27970_9_gram78_checked box27970_9_gram79_checked

def box27970_9_gram67 : Tree 12 := .split 1 0x98b3 1 11 (90892233129131) box27970_9_gram68 box27970_9_gram77
theorem box27970_9_gram67_checked : box27970_9_gram67.checkToFrom row27970Orientation.signs (fun _ => false) box27970_9_gram66_left = true :=
  Tree.checkToFrom_split_eq box27970_9_gram67_run box27970_9_gram67_left_eq box27970_9_gram67_right_eq box27970_9_gram68_checked box27970_9_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

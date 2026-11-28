module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box08.Bounds

/-! # Gram checks for row 27970 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_8_gram67_run : box27970_8_gram66_left.bind (run row27970Orientation.signs 0 0x0) = box27970_8_gram66_left :=
  run_from_zero row27970Orientation.signs 0 box27970_8_gram66_left

private def box27970_8_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram66_left 0 0 1 11 (90536815209986) false).map Grid.toRows)
private def box27970_8_gram67_left : Option (Grid 12) := box27970_8_gram67_leftRows.map Grid.ofRows
private theorem box27970_8_gram67_left_eq : splitChild? row27970Orientation.signs box27970_8_gram66_left 0 0 1 11 (90536815209986) false = box27970_8_gram67_left := by decide +kernel

private def box27970_8_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram66_left 0 0 1 11 (90536815209986) true).map Grid.toRows)
private def box27970_8_gram67_right : Option (Grid 12) := box27970_8_gram67_rightRows.map Grid.ofRows
private theorem box27970_8_gram67_right_eq : splitChild? row27970Orientation.signs box27970_8_gram66_left 0 0 1 11 (90536815209986) true = box27970_8_gram67_right := by decide +kernel

private def box27970_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram67_left.bind (run row27970Orientation.signs 4 0x43b871b4b781b451))).map Grid.toRows)
private def box27970_8_gram68_run0 : Option (Grid 12) := box27970_8_gram68_run0Rows.map Grid.ofRows
private theorem box27970_8_gram68_run0_eq : (box27970_8_gram67_left.bind (run row27970Orientation.signs 4 0x43b871b4b781b451)) = box27970_8_gram68_run0 := by decide +kernel

private theorem box27970_8_gram68_run : box27970_8_gram67_left.bind (run row27970Orientation.signs 4 0x43b871b4b781b451) = box27970_8_gram68_run0 :=
  box27970_8_gram68_run0_eq

private def box27970_8_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram68_run0 0 0 3 11 (-103116809605574) false).map Grid.toRows)
private def box27970_8_gram68_left : Option (Grid 12) := box27970_8_gram68_leftRows.map Grid.ofRows
private theorem box27970_8_gram68_left_eq : splitChild? row27970Orientation.signs box27970_8_gram68_run0 0 0 3 11 (-103116809605574) false = box27970_8_gram68_left := by decide +kernel

private def box27970_8_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram68_run0 0 0 3 11 (-103116809605574) true).map Grid.toRows)
private def box27970_8_gram68_right : Option (Grid 12) := box27970_8_gram68_rightRows.map Grid.ofRows
private theorem box27970_8_gram68_right_eq : splitChild? row27970Orientation.signs box27970_8_gram68_run0 0 0 3 11 (-103116809605574) true = box27970_8_gram68_right := by decide +kernel

private def box27970_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram68_left.bind (run row27970Orientation.signs 8 0xa395b0838091534143b898b391b343b1))).map Grid.toRows)
private def box27970_8_gram69_run0 : Option (Grid 12) := box27970_8_gram69_run0Rows.map Grid.ofRows
private theorem box27970_8_gram69_run0_eq : (box27970_8_gram68_left.bind (run row27970Orientation.signs 8 0xa395b0838091534143b898b391b343b1)) = box27970_8_gram69_run0 := by decide +kernel

private theorem box27970_8_gram69_run : box27970_8_gram68_left.bind (run row27970Orientation.signs 8 0xa395b0838091534143b898b391b343b1) = box27970_8_gram69_run0 :=
  box27970_8_gram69_run0_eq

private def box27970_8_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram69_run0 0 0 1 11 (79152518408003) false).map Grid.toRows)
private def box27970_8_gram69_left : Option (Grid 12) := box27970_8_gram69_leftRows.map Grid.ofRows
private theorem box27970_8_gram69_left_eq : splitChild? row27970Orientation.signs box27970_8_gram69_run0 0 0 1 11 (79152518408003) false = box27970_8_gram69_left := by decide +kernel

private def box27970_8_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram69_run0 0 0 1 11 (79152518408003) true).map Grid.toRows)
private def box27970_8_gram69_right : Option (Grid 12) := box27970_8_gram69_rightRows.map Grid.ofRows
private theorem box27970_8_gram69_right_eq : splitChild? row27970Orientation.signs box27970_8_gram69_run0 0 0 1 11 (79152518408003) true = box27970_8_gram69_right := by decide +kernel

private def box27970_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram69_left.bind (run row27970Orientation.signs 32 0xa862a85282b152b1a891b281a281827121b0a8b9b2a6a895a184ba74ba9385938193a25352b1a791978152b021b0321097b8b2a6a895a39571b4a18495b391b3a8938593a253ba43a14384b153b152b1b781534152b021b0a3b991b871b4b27481b3ba4343b142b150b1b781b451b031))).map Grid.toRows)
private def box27970_8_gram70_run0 : Option (Grid 12) := box27970_8_gram70_run0Rows.map Grid.ofRows
private theorem box27970_8_gram70_run0_eq : (box27970_8_gram69_left.bind (run row27970Orientation.signs 32 0xa862a85282b152b1a891b281a281827121b0a8b9b2a6a895a184ba74ba9385938193a25352b1a791978152b021b0321097b8b2a6a895a39571b4a18495b391b3a8938593a253ba43a14384b153b152b1b781534152b021b0a3b991b871b4b27481b3ba4343b142b150b1b781b451b031)) = box27970_8_gram70_run0 := by decide +kernel

private def box27970_8_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram70_run0.bind (run row27970Orientation.signs 24 0xa862a85282b152b1a891b281a281827121b0a8b9b2a6a895a184ba74ba9385938193a25352b1a791978152b021b03210))).map Grid.toRows)
private def box27970_8_gram70_run32 : Option (Grid 12) := box27970_8_gram70_run32Rows.map Grid.ofRows
private theorem box27970_8_gram70_run32_eq : (box27970_8_gram70_run0.bind (run row27970Orientation.signs 24 0xa862a85282b152b1a891b281a281827121b0a8b9b2a6a895a184ba74ba9385938193a25352b1a791978152b021b03210)) = box27970_8_gram70_run32 := by decide +kernel

private theorem box27970_8_gram70_run : box27970_8_gram69_left.bind (run row27970Orientation.signs 56 0xa862a85282b152b1a891b281a281827121b0a8b9b2a6a895a184ba74ba9385938193a25352b1a791978152b021b0321097b8b2a6a895a39571b4a18495b391b3a8938593a253ba43a14384b153b152b1b781534152b021b0a3b991b871b4b27481b3ba4343b142b150b1b781b451b031) = box27970_8_gram70_run32 :=
  run_from_eq row27970Orientation.signs 32 24 0xa862a85282b152b1a891b281a281827121b0a8b9b2a6a895a184ba74ba9385938193a25352b1a791978152b021b0321097b8b2a6a895a39571b4a18495b391b3a8938593a253ba43a14384b153b152b1b781534152b021b0a3b991b871b4b27481b3ba4343b142b150b1b781b451b031 box27970_8_gram70_run0_eq (box27970_8_gram70_run32_eq)

def box27970_8_gram70 : Tree 12 := .close 56 0xa862a85282b152b1a891b281a281827121b0a8b9b2a6a895a184ba74ba9385938193a25352b1a791978152b021b0321097b8b2a6a895a39571b4a18495b391b3a8938593a253ba43a14384b153b152b1b781534152b021b0a3b991b871b4b27481b3ba4343b142b150b1b781b451b031
private theorem box27970_8_gram70_checked : box27970_8_gram70.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram69_left = true :=
  Tree.checkToFrom_close_eq box27970_8_gram70_run (by decide +kernel)

private def box27970_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram69_right.bind (run row27970Orientation.signs 32 0x5273754173b852b6a89571b465b38593a1939083b05350b1b781a8b963b9a39571b495b385b385939683ba53b781b741534163b943b875b463b471b480b484b143b1b781b451b031))).map Grid.toRows)
private def box27970_8_gram71_run0 : Option (Grid 12) := box27970_8_gram71_run0Rows.map Grid.ofRows
private theorem box27970_8_gram71_run0_eq : (box27970_8_gram69_right.bind (run row27970Orientation.signs 32 0x5273754173b852b6a89571b465b38593a1939083b05350b1b781a8b963b9a39571b495b385b385939683ba53b781b741534163b943b875b463b471b480b484b143b1b781b451b031)) = box27970_8_gram71_run0 := by decide +kernel

private def box27970_8_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram71_run0.bind (run row27970Orientation.signs 4 0x5273754173b852b6))).map Grid.toRows)
private def box27970_8_gram71_run32 : Option (Grid 12) := box27970_8_gram71_run32Rows.map Grid.ofRows
private theorem box27970_8_gram71_run32_eq : (box27970_8_gram71_run0.bind (run row27970Orientation.signs 4 0x5273754173b852b6)) = box27970_8_gram71_run32 := by decide +kernel

private theorem box27970_8_gram71_run : box27970_8_gram69_right.bind (run row27970Orientation.signs 36 0x5273754173b852b6a89571b465b38593a1939083b05350b1b781a8b963b9a39571b495b385b385939683ba53b781b741534163b943b875b463b471b480b484b143b1b781b451b031) = box27970_8_gram71_run32 :=
  run_from_eq row27970Orientation.signs 32 4 0x5273754173b852b6a89571b465b38593a1939083b05350b1b781a8b963b9a39571b495b385b385939683ba53b781b741534163b943b875b463b471b480b484b143b1b781b451b031 box27970_8_gram71_run0_eq (box27970_8_gram71_run32_eq)

private def box27970_8_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram71_run32 0 0 3 11 (-108894364977537) false).map Grid.toRows)
private def box27970_8_gram71_left : Option (Grid 12) := box27970_8_gram71_leftRows.map Grid.ofRows
private theorem box27970_8_gram71_left_eq : splitChild? row27970Orientation.signs box27970_8_gram71_run32 0 0 3 11 (-108894364977537) false = box27970_8_gram71_left := by decide +kernel

private def box27970_8_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram71_run32 0 0 3 11 (-108894364977537) true).map Grid.toRows)
private def box27970_8_gram71_right : Option (Grid 12) := box27970_8_gram71_rightRows.map Grid.ofRows
private theorem box27970_8_gram71_right_eq : splitChild? row27970Orientation.signs box27970_8_gram71_run32 0 0 3 11 (-108894364977537) true = box27970_8_gram71_right := by decide +kernel

private def box27970_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram71_left.bind (run row27970Orientation.signs 32 0x90a4a06294b0a2b094a0ba9060a9b2a6ba53a253b05360b2a06252b6b2a6a395a09595b365b3968390835273ba53a25360535341403163b943b852b6a39565b463b498b395b365b364b380b343b150b1b031))).map Grid.toRows)
private def box27970_8_gram72_run0 : Option (Grid 12) := box27970_8_gram72_run0Rows.map Grid.ofRows
private theorem box27970_8_gram72_run0_eq : (box27970_8_gram71_left.bind (run row27970Orientation.signs 32 0x90a4a06294b0a2b094a0ba9060a9b2a6ba53a253b05360b2a06252b6b2a6a395a09595b365b3968390835273ba53a25360535341403163b943b852b6a39565b463b498b395b365b364b380b343b150b1b031)) = box27970_8_gram72_run0 := by decide +kernel

private def box27970_8_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram72_run0.bind (run row27970Orientation.signs 9 0x90a4a06294b0a2b094a0ba9060a9b2a6ba53))).map Grid.toRows)
private def box27970_8_gram72_run32 : Option (Grid 12) := box27970_8_gram72_run32Rows.map Grid.ofRows
private theorem box27970_8_gram72_run32_eq : (box27970_8_gram72_run0.bind (run row27970Orientation.signs 9 0x90a4a06294b0a2b094a0ba9060a9b2a6ba53)) = box27970_8_gram72_run32 := by decide +kernel

private theorem box27970_8_gram72_run : box27970_8_gram71_left.bind (run row27970Orientation.signs 41 0x90a4a06294b0a2b094a0ba9060a9b2a6ba53a253b05360b2a06252b6b2a6a395a09595b365b3968390835273ba53a25360535341403163b943b852b6a39565b463b498b395b365b364b380b343b150b1b031) = box27970_8_gram72_run32 :=
  run_from_eq row27970Orientation.signs 32 9 0x90a4a06294b0a2b094a0ba9060a9b2a6ba53a253b05360b2a06252b6b2a6a395a09595b365b3968390835273ba53a25360535341403163b943b852b6a39565b463b498b395b365b364b380b343b150b1b031 box27970_8_gram72_run0_eq (box27970_8_gram72_run32_eq)

def box27970_8_gram72 : Tree 12 := .close 41 0x90a4a06294b0a2b094a0ba9060a9b2a6ba53a253b05360b2a06252b6b2a6a395a09595b365b3968390835273ba53a25360535341403163b943b852b6a39565b463b498b395b365b364b380b343b150b1b031
private theorem box27970_8_gram72_checked : box27970_8_gram72.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram71_left = true :=
  Tree.checkToFrom_close_eq box27970_8_gram72_run (by decide +kernel)

private def box27970_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram71_right.bind (run row27970Orientation.signs 32 0xb281827121b0b2a0ba90ba40b2a6a09595b39083a062a2818271534121b0a8b960b9b2a6a895a18498b395b385b381b380b38593ba53a25353b143b150b140b1b031))).map Grid.toRows)
private def box27970_8_gram73_run0 : Option (Grid 12) := box27970_8_gram73_run0Rows.map Grid.ofRows
private theorem box27970_8_gram73_run0_eq : (box27970_8_gram71_right.bind (run row27970Orientation.signs 32 0xb281827121b0b2a0ba90ba40b2a6a09595b39083a062a2818271534121b0a8b960b9b2a6a895a18498b395b385b381b380b38593ba53a25353b143b150b140b1b031)) = box27970_8_gram73_run0 := by decide +kernel

private def box27970_8_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram73_run0.bind (run row27970Orientation.signs 1 0xb281))).map Grid.toRows)
private def box27970_8_gram73_run32 : Option (Grid 12) := box27970_8_gram73_run32Rows.map Grid.ofRows
private theorem box27970_8_gram73_run32_eq : (box27970_8_gram73_run0.bind (run row27970Orientation.signs 1 0xb281)) = box27970_8_gram73_run32 := by decide +kernel

private theorem box27970_8_gram73_run : box27970_8_gram71_right.bind (run row27970Orientation.signs 33 0xb281827121b0b2a0ba90ba40b2a6a09595b39083a062a2818271534121b0a8b960b9b2a6a895a18498b395b385b381b380b38593ba53a25353b143b150b140b1b031) = box27970_8_gram73_run32 :=
  run_from_eq row27970Orientation.signs 32 1 0xb281827121b0b2a0ba90ba40b2a6a09595b39083a062a2818271534121b0a8b960b9b2a6a895a18498b395b385b381b380b38593ba53a25353b143b150b140b1b031 box27970_8_gram73_run0_eq (box27970_8_gram73_run32_eq)

def box27970_8_gram73 : Tree 12 := .close 33 0xb281827121b0b2a0ba90ba40b2a6a09595b39083a062a2818271534121b0a8b960b9b2a6a895a18498b395b385b381b380b38593ba53a25353b143b150b140b1b031
private theorem box27970_8_gram73_checked : box27970_8_gram73.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram71_right = true :=
  Tree.checkToFrom_close_eq box27970_8_gram73_run (by decide +kernel)

def box27970_8_gram71 : Tree 12 := .split 36 0x5273754173b852b6a89571b465b38593a1939083b05350b1b781a8b963b9a39571b495b385b385939683ba53b781b741534163b943b875b463b471b480b484b143b1b781b451b031 3 11 (-108894364977537) box27970_8_gram72 box27970_8_gram73
private theorem box27970_8_gram71_checked : box27970_8_gram71.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram69_right = true :=
  Tree.checkToFrom_split_eq box27970_8_gram71_run box27970_8_gram71_left_eq box27970_8_gram71_right_eq box27970_8_gram72_checked box27970_8_gram73_checked

def box27970_8_gram69 : Tree 12 := .split 8 0xa395b0838091534143b898b391b343b1 1 11 (79152518408003) box27970_8_gram70 box27970_8_gram71
private theorem box27970_8_gram69_checked : box27970_8_gram69.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram68_left = true :=
  Tree.checkToFrom_split_eq box27970_8_gram69_run box27970_8_gram69_left_eq box27970_8_gram69_right_eq box27970_8_gram70_checked box27970_8_gram71_checked

private def box27970_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram68_right.bind (run row27970Orientation.signs 10 0xa39561b495b361b3534163b996b494b3b04343b1))).map Grid.toRows)
private def box27970_8_gram74_run0 : Option (Grid 12) := box27970_8_gram74_run0Rows.map Grid.ofRows
private theorem box27970_8_gram74_run0_eq : (box27970_8_gram68_right.bind (run row27970Orientation.signs 10 0xa39561b495b361b3534163b996b494b3b04343b1)) = box27970_8_gram74_run0 := by decide +kernel

private theorem box27970_8_gram74_run : box27970_8_gram68_right.bind (run row27970Orientation.signs 10 0xa39561b495b361b3534163b996b494b3b04343b1) = box27970_8_gram74_run0 :=
  box27970_8_gram74_run0_eq

private def box27970_8_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram74_run0 0 0 1 11 (79152518408003) false).map Grid.toRows)
private def box27970_8_gram74_left : Option (Grid 12) := box27970_8_gram74_leftRows.map Grid.ofRows
private theorem box27970_8_gram74_left_eq : splitChild? row27970Orientation.signs box27970_8_gram74_run0 0 0 1 11 (79152518408003) false = box27970_8_gram74_left := by decide +kernel

private def box27970_8_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram74_run0 0 0 1 11 (79152518408003) true).map Grid.toRows)
private def box27970_8_gram74_right : Option (Grid 12) := box27970_8_gram74_rightRows.map Grid.ofRows
private theorem box27970_8_gram74_right_eq : splitChild? row27970Orientation.signs box27970_8_gram74_run0 0 0 1 11 (79152518408003) true = box27970_8_gram74_right := by decide +kernel

private def box27970_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram74_left.bind (run row27970Orientation.signs 19 0xb0a6a053ba43607276b170b1b78161b0a3b9a0b671b481b3ba4353b143b160b150b1b451b031))).map Grid.toRows)
private def box27970_8_gram75_run0 : Option (Grid 12) := box27970_8_gram75_run0Rows.map Grid.ofRows
private theorem box27970_8_gram75_run0_eq : (box27970_8_gram74_left.bind (run row27970Orientation.signs 19 0xb0a6a053ba43607276b170b1b78161b0a3b9a0b671b481b3ba4353b143b160b150b1b451b031)) = box27970_8_gram75_run0 := by decide +kernel

private theorem box27970_8_gram75_run : box27970_8_gram74_left.bind (run row27970Orientation.signs 19 0xb0a6a053ba43607276b170b1b78161b0a3b9a0b671b481b3ba4353b143b160b150b1b451b031) = box27970_8_gram75_run0 :=
  box27970_8_gram75_run0_eq

def box27970_8_gram75 : Tree 12 := .close 19 0xb0a6a053ba43607276b170b1b78161b0a3b9a0b671b481b3ba4353b143b160b150b1b451b031
private theorem box27970_8_gram75_checked : box27970_8_gram75.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram74_left = true :=
  Tree.checkToFrom_close_eq box27970_8_gram75_run (by decide +kernel)

private def box27970_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram74_right.bind (run row27970Orientation.signs 32 0x321032b921b6b2a692a561b45274a253618282b152b142b1b2819281827152b021b0b2a692a661b3ba53a25352b1534152b021b063b9a39596b475b492b4b27495b394b391b381b353b143b150b1b781b451b031))).map Grid.toRows)
private def box27970_8_gram76_run0 : Option (Grid 12) := box27970_8_gram76_run0Rows.map Grid.ofRows
private theorem box27970_8_gram76_run0_eq : (box27970_8_gram74_right.bind (run row27970Orientation.signs 32 0x321032b921b6b2a692a561b45274a253618282b152b142b1b2819281827152b021b0b2a692a661b3ba53a25352b1534152b021b063b9a39596b475b492b4b27495b394b391b381b353b143b150b1b781b451b031)) = box27970_8_gram76_run0 := by decide +kernel

private def box27970_8_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram76_run0.bind (run row27970Orientation.signs 10 0x321032b921b6b2a692a561b45274a253618282b1))).map Grid.toRows)
private def box27970_8_gram76_run32 : Option (Grid 12) := box27970_8_gram76_run32Rows.map Grid.ofRows
private theorem box27970_8_gram76_run32_eq : (box27970_8_gram76_run0.bind (run row27970Orientation.signs 10 0x321032b921b6b2a692a561b45274a253618282b1)) = box27970_8_gram76_run32 := by decide +kernel

private theorem box27970_8_gram76_run : box27970_8_gram74_right.bind (run row27970Orientation.signs 42 0x321032b921b6b2a692a561b45274a253618282b152b142b1b2819281827152b021b0b2a692a661b3ba53a25352b1534152b021b063b9a39596b475b492b4b27495b394b391b381b353b143b150b1b781b451b031) = box27970_8_gram76_run32 :=
  run_from_eq row27970Orientation.signs 32 10 0x321032b921b6b2a692a561b45274a253618282b152b142b1b2819281827152b021b0b2a692a661b3ba53a25352b1534152b021b063b9a39596b475b492b4b27495b394b391b381b353b143b150b1b781b451b031 box27970_8_gram76_run0_eq (box27970_8_gram76_run32_eq)

def box27970_8_gram76 : Tree 12 := .close 42 0x321032b921b6b2a692a561b45274a253618282b152b142b1b2819281827152b021b0b2a692a661b3ba53a25352b1534152b021b063b9a39596b475b492b4b27495b394b391b381b353b143b150b1b781b451b031
private theorem box27970_8_gram76_checked : box27970_8_gram76.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram74_right = true :=
  Tree.checkToFrom_close_eq box27970_8_gram76_run (by decide +kernel)

def box27970_8_gram74 : Tree 12 := .split 10 0xa39561b495b361b3534163b996b494b3b04343b1 1 11 (79152518408003) box27970_8_gram75 box27970_8_gram76
private theorem box27970_8_gram74_checked : box27970_8_gram74.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram68_right = true :=
  Tree.checkToFrom_split_eq box27970_8_gram74_run box27970_8_gram74_left_eq box27970_8_gram74_right_eq box27970_8_gram75_checked box27970_8_gram76_checked

def box27970_8_gram68 : Tree 12 := .split 4 0x43b871b4b781b451 3 11 (-103116809605574) box27970_8_gram69 box27970_8_gram74
private theorem box27970_8_gram68_checked : box27970_8_gram68.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram67_left = true :=
  Tree.checkToFrom_split_eq box27970_8_gram68_run box27970_8_gram68_left_eq box27970_8_gram68_right_eq box27970_8_gram69_checked box27970_8_gram74_checked

private def box27970_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram67_right.bind (run row27970Orientation.signs 11 0x71b4b15443b1b781b45143b875b471b4b154b781b451))).map Grid.toRows)
private def box27970_8_gram77_run0 : Option (Grid 12) := box27970_8_gram77_run0Rows.map Grid.ofRows
private theorem box27970_8_gram77_run0_eq : (box27970_8_gram67_right.bind (run row27970Orientation.signs 11 0x71b4b15443b1b781b45143b875b471b4b154b781b451)) = box27970_8_gram77_run0 := by decide +kernel

private theorem box27970_8_gram77_run : box27970_8_gram67_right.bind (run row27970Orientation.signs 11 0x71b4b15443b1b781b45143b875b471b4b154b781b451) = box27970_8_gram77_run0 :=
  box27970_8_gram77_run0_eq

private def box27970_8_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram77_run0 0 0 3 11 (-103116809605574) false).map Grid.toRows)
private def box27970_8_gram77_left : Option (Grid 12) := box27970_8_gram77_leftRows.map Grid.ofRows
private theorem box27970_8_gram77_left_eq : splitChild? row27970Orientation.signs box27970_8_gram77_run0 0 0 3 11 (-103116809605574) false = box27970_8_gram77_left := by decide +kernel

private def box27970_8_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram77_run0 0 0 3 11 (-103116809605574) true).map Grid.toRows)
private def box27970_8_gram77_right : Option (Grid 12) := box27970_8_gram77_rightRows.map Grid.ofRows
private theorem box27970_8_gram77_right_eq : splitChild? row27970Orientation.signs box27970_8_gram77_run0 0 0 3 11 (-103116809605574) true = box27970_8_gram77_right := by decide +kernel

private def box27970_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram77_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a595b35273ba53a25392818271534152902190321097b873b843b852b692a695b365b396835273a25343b150b1b78192818271b451b74175415341b041b0314031219063b973b843b892b752b692a6a39563b481b471b4b15495b365b39683918390835273a25384b143b18091b781b451b7417541534163b997b873b843b8a39596b463b471b45274b15498b395b394b352b391b343b1b781b451b74175415341))).map Grid.toRows)
private def box27970_8_gram78_run0 : Option (Grid 12) := box27970_8_gram78_run0Rows.map Grid.ofRows
private theorem box27970_8_gram78_run0_eq : (box27970_8_gram77_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a595b35273ba53a25392818271534152902190321097b873b843b852b692a695b365b396835273a25343b150b1b78192818271b451b74175415341b041b0314031219063b973b843b892b752b692a6a39563b481b471b4b15495b365b39683918390835273a25384b143b18091b781b451b7417541534163b997b873b843b8a39596b463b471b45274b15498b395b394b352b391b343b1b781b451b74175415341)) = box27970_8_gram78_run0 := by decide +kernel

private def box27970_8_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram78_run0.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a595b35273ba53a25392818271534152902190321097b873b843b852b692a695b365b396835273a25343b150b1b78192818271b451b74175415341b041b0314031219063b973b843b892b752b692a6a39563b481b471b4b15495b365b396839183))).map Grid.toRows)
private def box27970_8_gram78_run32 : Option (Grid 12) := box27970_8_gram78_run32Rows.map Grid.ofRows
private theorem box27970_8_gram78_run32_eq : (box27970_8_gram78_run0.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a595b35273ba53a25392818271534152902190321097b873b843b852b692a695b365b396835273a25343b150b1b78192818271b451b74175415341b041b0314031219063b973b843b892b752b692a6a39563b481b471b4b15495b365b396839183)) = box27970_8_gram78_run32 := by decide +kernel

private def box27970_8_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram78_run32.bind (run row27970Orientation.signs 21 0x321032b92197b2a692a595b35273ba53a25392818271534152902190321097b873b843b852b692a695b3))).map Grid.toRows)
private def box27970_8_gram78_run64 : Option (Grid 12) := box27970_8_gram78_run64Rows.map Grid.ofRows
private theorem box27970_8_gram78_run64_eq : (box27970_8_gram78_run32.bind (run row27970Orientation.signs 21 0x321032b92197b2a692a595b35273ba53a25392818271534152902190321097b873b843b852b692a695b3)) = box27970_8_gram78_run64 := by decide +kernel

private theorem box27970_8_gram78_run : box27970_8_gram77_left.bind (run row27970Orientation.signs 85 0x321032b92197b2a692a595b35273ba53a25392818271534152902190321097b873b843b852b692a695b365b396835273a25343b150b1b78192818271b451b74175415341b041b0314031219063b973b843b892b752b692a6a39563b481b471b4b15495b365b39683918390835273a25384b143b18091b781b451b7417541534163b997b873b843b8a39596b463b471b45274b15498b395b394b352b391b343b1b781b451b74175415341) = box27970_8_gram78_run64 :=
  run_from_eq row27970Orientation.signs 32 53 0x321032b92197b2a692a595b35273ba53a25392818271534152902190321097b873b843b852b692a695b365b396835273a25343b150b1b78192818271b451b74175415341b041b0314031219063b973b843b892b752b692a6a39563b481b471b4b15495b365b39683918390835273a25384b143b18091b781b451b7417541534163b997b873b843b8a39596b463b471b45274b15498b395b394b352b391b343b1b781b451b74175415341 box27970_8_gram78_run0_eq (run_from_eq row27970Orientation.signs 32 21 0x321032b92197b2a692a595b35273ba53a25392818271534152902190321097b873b843b852b692a695b365b396835273a25343b150b1b78192818271b451b74175415341b041b0314031219063b973b843b892b752b692a6a39563b481b471b4b15495b365b396839183 box27970_8_gram78_run32_eq (box27970_8_gram78_run64_eq))

def box27970_8_gram78 : Tree 12 := .close 85 0x321032b92197b2a692a595b35273ba53a25392818271534152902190321097b873b843b852b692a695b365b396835273a25343b150b1b78192818271b451b74175415341b041b0314031219063b973b843b892b752b692a6a39563b481b471b4b15495b365b39683918390835273a25384b143b18091b781b451b7417541534163b997b873b843b8a39596b463b471b45274b15498b395b394b352b391b343b1b781b451b74175415341
private theorem box27970_8_gram78_checked : box27970_8_gram78.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram77_left = true :=
  Tree.checkToFrom_close_eq box27970_8_gram78_run (by decide +kernel)

private def box27970_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram77_right.bind (run row27970Orientation.signs 7 0xb781534143b898b391b3b0414031))).map Grid.toRows)
private def box27970_8_gram79_run0 : Option (Grid 12) := box27970_8_gram79_run0Rows.map Grid.ofRows
private theorem box27970_8_gram79_run0_eq : (box27970_8_gram77_right.bind (run row27970Orientation.signs 7 0xb781534143b898b391b3b0414031)) = box27970_8_gram79_run0 := by decide +kernel

private theorem box27970_8_gram79_run : box27970_8_gram77_right.bind (run row27970Orientation.signs 7 0xb781534143b898b391b3b0414031) = box27970_8_gram79_run0 :=
  box27970_8_gram79_run0_eq

private def box27970_8_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram79_run0 0 0 1 11 (100619319717258) false).map Grid.toRows)
private def box27970_8_gram79_left : Option (Grid 12) := box27970_8_gram79_leftRows.map Grid.ofRows
private theorem box27970_8_gram79_left_eq : splitChild? row27970Orientation.signs box27970_8_gram79_run0 0 0 1 11 (100619319717258) false = box27970_8_gram79_left := by decide +kernel

private def box27970_8_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram79_run0 0 0 1 11 (100619319717258) true).map Grid.toRows)
private def box27970_8_gram79_right : Option (Grid 12) := box27970_8_gram79_rightRows.map Grid.ofRows
private theorem box27970_8_gram79_right_eq : splitChild? row27970Orientation.signs box27970_8_gram79_run0 0 0 1 11 (100619319717258) true = box27970_8_gram79_right := by decide +kernel

private def box27970_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram79_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a5a29592715290213097b892a532a590835273a25352b19281827121b03270b2a692a680b470b45273ba53a25370b150b1b03173b892b75287a39596b495b385b3b05350b1b7818271b74175415341403197b894b843b885b481b471b4b05384b143b150b1b451b031))).map Grid.toRows)
private def box27970_8_gram80_run0 : Option (Grid 12) := box27970_8_gram80_run0Rows.map Grid.ofRows
private theorem box27970_8_gram80_run0_eq : (box27970_8_gram79_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a5a29592715290213097b892a532a590835273a25352b19281827121b03270b2a692a680b470b45273ba53a25370b150b1b03173b892b75287a39596b495b385b3b05350b1b7818271b74175415341403197b894b843b885b481b471b4b05384b143b150b1b451b031)) = box27970_8_gram80_run0 := by decide +kernel

private def box27970_8_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram80_run0.bind (run row27970Orientation.signs 25 0x321032b92197b2a692a5a29592715290213097b892a532a590835273a25352b19281827121b03270b2a692a680b470b45273))).map Grid.toRows)
private def box27970_8_gram80_run32 : Option (Grid 12) := box27970_8_gram80_run32Rows.map Grid.ofRows
private theorem box27970_8_gram80_run32_eq : (box27970_8_gram80_run0.bind (run row27970Orientation.signs 25 0x321032b92197b2a692a5a29592715290213097b892a532a590835273a25352b19281827121b03270b2a692a680b470b45273)) = box27970_8_gram80_run32 := by decide +kernel

private theorem box27970_8_gram80_run : box27970_8_gram79_left.bind (run row27970Orientation.signs 57 0x321032b92197b2a692a5a29592715290213097b892a532a590835273a25352b19281827121b03270b2a692a680b470b45273ba53a25370b150b1b03173b892b75287a39596b495b385b3b05350b1b7818271b74175415341403197b894b843b885b481b471b4b05384b143b150b1b451b031) = box27970_8_gram80_run32 :=
  run_from_eq row27970Orientation.signs 32 25 0x321032b92197b2a692a5a29592715290213097b892a532a590835273a25352b19281827121b03270b2a692a680b470b45273ba53a25370b150b1b03173b892b75287a39596b495b385b3b05350b1b7818271b74175415341403197b894b843b885b481b471b4b05384b143b150b1b451b031 box27970_8_gram80_run0_eq (box27970_8_gram80_run32_eq)

def box27970_8_gram80 : Tree 12 := .close 57 0x321032b92197b2a692a5a29592715290213097b892a532a590835273a25352b19281827121b03270b2a692a680b470b45273ba53a25370b150b1b03173b892b75287a39596b495b385b3b05350b1b7818271b74175415341403197b894b843b885b481b471b4b05384b143b150b1b451b031
private theorem box27970_8_gram80_checked : box27970_8_gram80.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram79_left = true :=
  Tree.checkToFrom_close_eq box27970_8_gram80_run (by decide +kernel)

private def box27970_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram79_right.bind (run row27970Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27970_8_gram81_run0 : Option (Grid 12) := box27970_8_gram81_run0Rows.map Grid.ofRows
private theorem box27970_8_gram81_run0_eq : (box27970_8_gram79_right.bind (run row27970Orientation.signs 1 0x41b5)) = box27970_8_gram81_run0 := by decide +kernel

private theorem box27970_8_gram81_run : box27970_8_gram79_right.bind (run row27970Orientation.signs 1 0x41b5) = box27970_8_gram81_run0 :=
  box27970_8_gram81_run0_eq

def box27970_8_gram81 : Tree 12 := .close 1 0x41b5
private theorem box27970_8_gram81_checked : box27970_8_gram81.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram79_right = true :=
  Tree.checkToFrom_close_eq box27970_8_gram81_run (by decide +kernel)

def box27970_8_gram79 : Tree 12 := .split 7 0xb781534143b898b391b3b0414031 1 11 (100619319717258) box27970_8_gram80 box27970_8_gram81
private theorem box27970_8_gram79_checked : box27970_8_gram79.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram77_right = true :=
  Tree.checkToFrom_split_eq box27970_8_gram79_run box27970_8_gram79_left_eq box27970_8_gram79_right_eq box27970_8_gram80_checked box27970_8_gram81_checked

def box27970_8_gram77 : Tree 12 := .split 11 0x71b4b15443b1b781b45143b875b471b4b154b781b451 3 11 (-103116809605574) box27970_8_gram78 box27970_8_gram79
private theorem box27970_8_gram77_checked : box27970_8_gram77.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram67_right = true :=
  Tree.checkToFrom_split_eq box27970_8_gram77_run box27970_8_gram77_left_eq box27970_8_gram77_right_eq box27970_8_gram78_checked box27970_8_gram79_checked

def box27970_8_gram67 : Tree 12 := .split 0 0x0 1 11 (90536815209986) box27970_8_gram68 box27970_8_gram77
theorem box27970_8_gram67_checked : box27970_8_gram67.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram66_left = true :=
  Tree.checkToFrom_split_eq box27970_8_gram67_run box27970_8_gram67_left_eq box27970_8_gram67_right_eq box27970_8_gram68_checked box27970_8_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

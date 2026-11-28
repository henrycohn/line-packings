module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.Bounds

/-! # Gram checks for row 27970 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram81_right.bind (run row27970Orientation.signs 26 0xa8939183a39571b498b395b3b781b3415341b041403143b871b4b34173b843b8b781b741b34143b881b471b484b143b1b781b451))).map Grid.toRows)
private def box27970_14_gram93_run0 : Option (Grid 12) := box27970_14_gram93_run0Rows.map Grid.ofRows
private theorem box27970_14_gram93_run0_eq : (box27970_14_gram81_right.bind (run row27970Orientation.signs 26 0xa8939183a39571b498b395b3b781b3415341b041403143b871b4b34173b843b8b781b741b34143b881b471b484b143b1b781b451)) = box27970_14_gram93_run0 := by decide +kernel

private theorem box27970_14_gram93_run : box27970_14_gram81_right.bind (run row27970Orientation.signs 26 0xa8939183a39571b498b395b3b781b3415341b041403143b871b4b34173b843b8b781b741b34143b881b471b484b143b1b781b451) = box27970_14_gram93_run0 :=
  box27970_14_gram93_run0_eq

private def box27970_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram93_run0 0 0 1 11 (103251776723324) false).map Grid.toRows)
private def box27970_14_gram93_left : Option (Grid 12) := box27970_14_gram93_leftRows.map Grid.ofRows
private theorem box27970_14_gram93_left_eq : splitChild? row27970Orientation.signs box27970_14_gram93_run0 0 0 1 11 (103251776723324) false = box27970_14_gram93_left := by decide +kernel

private def box27970_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram93_run0 0 0 1 11 (103251776723324) true).map Grid.toRows)
private def box27970_14_gram93_right : Option (Grid 12) := box27970_14_gram93_rightRows.map Grid.ofRows
private theorem box27970_14_gram93_right_eq : splitChild? row27970Orientation.signs box27970_14_gram93_run0 0 0 1 11 (103251776723324) true = box27970_14_gram93_right := by decide +kernel

private def box27970_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram93_left.bind (run row27970Orientation.signs 32 0xb39494a094b843b898b39083a053a062a2818271b3414031219092709250a8b960b997b843b892a671b480b470b4a184ba74705498b391b39683918390835273a25360b250b1a891a791b781b341b0414031327063b997b873b843b892b75287a39596b471b480b470b4a184b274705498b395b391b39183a891b7818271b74185417541b3415341b0418031403142b097b894b843b842b763b481b471b4a18498b391b3a14375b184b143b150b1b781b451b741b341b031))).map Grid.toRows)
private def box27970_14_gram94_run0 : Option (Grid 12) := box27970_14_gram94_run0Rows.map Grid.ofRows
private theorem box27970_14_gram94_run0_eq : (box27970_14_gram93_left.bind (run row27970Orientation.signs 32 0xb39494a094b843b898b39083a053a062a2818271b3414031219092709250a8b960b997b843b892a671b480b470b4a184ba74705498b391b39683918390835273a25360b250b1a891a791b781b341b0414031327063b997b873b843b892b75287a39596b471b480b470b4a184b274705498b395b391b39183a891b7818271b74185417541b3415341b0418031403142b097b894b843b842b763b481b471b4a18498b391b3a14375b184b143b150b1b781b451b741b341b031)) = box27970_14_gram94_run0 := by decide +kernel

private def box27970_14_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram94_run0.bind (run row27970Orientation.signs 32 0xb39494a094b843b898b39083a053a062a2818271b3414031219092709250a8b960b997b843b892a671b480b470b4a184ba74705498b391b39683918390835273a25360b250b1a891a791b781b341b0414031327063b997b873b843b892b75287a39596b471b480b470b4a184b274705498b395b391b39183))).map Grid.toRows)
private def box27970_14_gram94_run32 : Option (Grid 12) := box27970_14_gram94_run32Rows.map Grid.ofRows
private theorem box27970_14_gram94_run32_eq : (box27970_14_gram94_run0.bind (run row27970Orientation.signs 32 0xb39494a094b843b898b39083a053a062a2818271b3414031219092709250a8b960b997b843b892a671b480b470b4a184ba74705498b391b39683918390835273a25360b250b1a891a791b781b341b0414031327063b997b873b843b892b75287a39596b471b480b470b4a184b274705498b395b391b39183)) = box27970_14_gram94_run32 := by decide +kernel

private def box27970_14_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram94_run32.bind (run row27970Orientation.signs 28 0xb39494a094b843b898b39083a053a062a2818271b3414031219092709250a8b960b997b843b892a671b480b470b4a184ba74705498b391b3))).map Grid.toRows)
private def box27970_14_gram94_run64 : Option (Grid 12) := box27970_14_gram94_run64Rows.map Grid.ofRows
private theorem box27970_14_gram94_run64_eq : (box27970_14_gram94_run32.bind (run row27970Orientation.signs 28 0xb39494a094b843b898b39083a053a062a2818271b3414031219092709250a8b960b997b843b892a671b480b470b4a184ba74705498b391b3)) = box27970_14_gram94_run64 := by decide +kernel

private theorem box27970_14_gram94_run : box27970_14_gram93_left.bind (run row27970Orientation.signs 92 0xb39494a094b843b898b39083a053a062a2818271b3414031219092709250a8b960b997b843b892a671b480b470b4a184ba74705498b391b39683918390835273a25360b250b1a891a791b781b341b0414031327063b997b873b843b892b75287a39596b471b480b470b4a184b274705498b395b391b39183a891b7818271b74185417541b3415341b0418031403142b097b894b843b842b763b481b471b4a18498b391b3a14375b184b143b150b1b781b451b741b341b031) = box27970_14_gram94_run64 :=
  run_from_eq row27970Orientation.signs 32 60 0xb39494a094b843b898b39083a053a062a2818271b3414031219092709250a8b960b997b843b892a671b480b470b4a184ba74705498b391b39683918390835273a25360b250b1a891a791b781b341b0414031327063b997b873b843b892b75287a39596b471b480b470b4a184b274705498b395b391b39183a891b7818271b74185417541b3415341b0418031403142b097b894b843b842b763b481b471b4a18498b391b3a14375b184b143b150b1b781b451b741b341b031 box27970_14_gram94_run0_eq (run_from_eq row27970Orientation.signs 32 28 0xb39494a094b843b898b39083a053a062a2818271b3414031219092709250a8b960b997b843b892a671b480b470b4a184ba74705498b391b39683918390835273a25360b250b1a891a791b781b341b0414031327063b997b873b843b892b75287a39596b471b480b470b4a184b274705498b395b391b39183 box27970_14_gram94_run32_eq (box27970_14_gram94_run64_eq))

def box27970_14_gram94 : Tree 12 := .close 92 0xb39494a094b843b898b39083a053a062a2818271b3414031219092709250a8b960b997b843b892a671b480b470b4a184ba74705498b391b39683918390835273a25360b250b1a891a791b781b341b0414031327063b997b873b843b892b75287a39596b471b480b470b4a184b274705498b395b391b39183a891b7818271b74185417541b3415341b0418031403142b097b894b843b842b763b481b471b4a18498b391b3a14375b184b143b150b1b781b451b741b341b031
private theorem box27970_14_gram94_checked : box27970_14_gram94.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram93_left = true :=
  Tree.checkToFrom_close_eq box27970_14_gram94_run (by decide +kernel)

private def box27970_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram93_right.bind (run row27970Orientation.signs 3 0x704343b1b451))).map Grid.toRows)
private def box27970_14_gram95_run0 : Option (Grid 12) := box27970_14_gram95_run0Rows.map Grid.ofRows
private theorem box27970_14_gram95_run0_eq : (box27970_14_gram93_right.bind (run row27970Orientation.signs 3 0x704343b1b451)) = box27970_14_gram95_run0 := by decide +kernel

private theorem box27970_14_gram95_run : box27970_14_gram93_right.bind (run row27970Orientation.signs 3 0x704343b1b451) = box27970_14_gram95_run0 :=
  box27970_14_gram95_run0_eq

def box27970_14_gram95 : Tree 12 := .close 3 0x704343b1b451
private theorem box27970_14_gram95_checked : box27970_14_gram95.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram93_right = true :=
  Tree.checkToFrom_close_eq box27970_14_gram95_run (by decide +kernel)

def box27970_14_gram93 : Tree 12 := .split 26 0xa8939183a39571b498b395b3b781b3415341b041403143b871b4b34173b843b8b781b741b34143b881b471b484b143b1b781b451 1 11 (103251776723324) box27970_14_gram94 box27970_14_gram95
theorem box27970_14_gram93_checked : box27970_14_gram93.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram81_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram93_run box27970_14_gram93_left_eq box27970_14_gram93_right_eq box27970_14_gram94_checked box27970_14_gram95_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

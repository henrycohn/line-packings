module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box15.Bounds

/-! # Gram checks for row 27702 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27702_15_gram33_run : box27702_15_gram32_left.bind (run row27702Orientation.signs 0 0x0) = box27702_15_gram32_left :=
  run_from_zero row27702Orientation.signs 0 box27702_15_gram32_left

private def box27702_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram32_left 0 0 3 11 (-111243979969190) false).map Grid.toRows)
private def box27702_15_gram33_left : Option (Grid 12) := box27702_15_gram33_leftRows.map Grid.ofRows
private theorem box27702_15_gram33_left_eq : splitChild? row27702Orientation.signs box27702_15_gram32_left 0 0 3 11 (-111243979969190) false = box27702_15_gram33_left := by decide +kernel

private def box27702_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram32_left 0 0 3 11 (-111243979969190) true).map Grid.toRows)
private def box27702_15_gram33_right : Option (Grid 12) := box27702_15_gram33_rightRows.map Grid.ofRows
private theorem box27702_15_gram33_right_eq : splitChild? row27702Orientation.signs box27702_15_gram32_left 0 0 3 11 (-111243979969190) true = box27702_15_gram33_right := by decide +kernel

private def box27702_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram33_left.bind (run row27702Orientation.signs 6 0xa6b565b363b9a3b898b3ba53))).map Grid.toRows)
private def box27702_15_gram34_run0 : Option (Grid 12) := box27702_15_gram34_run0Rows.map Grid.ofRows
private theorem box27702_15_gram34_run0_eq : (box27702_15_gram33_left.bind (run row27702Orientation.signs 6 0xa6b565b363b9a3b898b3ba53)) = box27702_15_gram34_run0 := by decide +kernel

private theorem box27702_15_gram34_run : box27702_15_gram33_left.bind (run row27702Orientation.signs 6 0xa6b565b363b9a3b898b3ba53) = box27702_15_gram34_run0 :=
  box27702_15_gram34_run0_eq

private def box27702_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram34_run0 0 0 1 11 (49196646574257) false).map Grid.toRows)
private def box27702_15_gram34_left : Option (Grid 12) := box27702_15_gram34_leftRows.map Grid.ofRows
private theorem box27702_15_gram34_left_eq : splitChild? row27702Orientation.signs box27702_15_gram34_run0 0 0 1 11 (49196646574257) false = box27702_15_gram34_left := by decide +kernel

private def box27702_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram34_run0 0 0 1 11 (49196646574257) true).map Grid.toRows)
private def box27702_15_gram34_right : Option (Grid 12) := box27702_15_gram34_rightRows.map Grid.ofRows
private theorem box27702_15_gram34_right_eq : splitChild? row27702Orientation.signs box27702_15_gram34_run0 0 0 1 11 (49196646574257) true = box27702_15_gram34_right := by decide +kernel

private def box27702_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram34_left.bind (run row27702Orientation.signs 32 0x6132b261326121b032106132b261326121b032106132b26121b032106132b261326121b032106132b26121b032106132b26121b03210b263613221b03210b261326121b0b263b26161b382a36193321091b321b091b881b3b031))).map Grid.toRows)
private def box27702_15_gram35_run0 : Option (Grid 12) := box27702_15_gram35_run0Rows.map Grid.ofRows
private theorem box27702_15_gram35_run0_eq : (box27702_15_gram34_left.bind (run row27702Orientation.signs 32 0x6132b261326121b032106132b261326121b032106132b26121b032106132b261326121b032106132b26121b032106132b26121b03210b263613221b03210b261326121b0b263b26161b382a36193321091b321b091b881b3b031)) = box27702_15_gram35_run0 := by decide +kernel

private def box27702_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram35_run0.bind (run row27702Orientation.signs 13 0x6132b261326121b032106132b261326121b032106132b26121b0))).map Grid.toRows)
private def box27702_15_gram35_run32 : Option (Grid 12) := box27702_15_gram35_run32Rows.map Grid.ofRows
private theorem box27702_15_gram35_run32_eq : (box27702_15_gram35_run0.bind (run row27702Orientation.signs 13 0x6132b261326121b032106132b261326121b032106132b26121b0)) = box27702_15_gram35_run32 := by decide +kernel

private theorem box27702_15_gram35_run : box27702_15_gram34_left.bind (run row27702Orientation.signs 45 0x6132b261326121b032106132b261326121b032106132b26121b032106132b261326121b032106132b26121b032106132b26121b03210b263613221b03210b261326121b0b263b26161b382a36193321091b321b091b881b3b031) = box27702_15_gram35_run32 :=
  run_from_eq row27702Orientation.signs 32 13 0x6132b261326121b032106132b261326121b032106132b26121b032106132b261326121b032106132b26121b032106132b26121b03210b263613221b03210b261326121b0b263b26161b382a36193321091b321b091b881b3b031 box27702_15_gram35_run0_eq (box27702_15_gram35_run32_eq)

private def box27702_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram35_run32 0 0 3 11 (-121089467737215) false).map Grid.toRows)
private def box27702_15_gram35_left : Option (Grid 12) := box27702_15_gram35_leftRows.map Grid.ofRows
private theorem box27702_15_gram35_left_eq : splitChild? row27702Orientation.signs box27702_15_gram35_run32 0 0 3 11 (-121089467737215) false = box27702_15_gram35_left := by decide +kernel

private def box27702_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram35_run32 0 0 3 11 (-121089467737215) true).map Grid.toRows)
private def box27702_15_gram35_right : Option (Grid 12) := box27702_15_gram35_rightRows.map Grid.ofRows
private theorem box27702_15_gram35_right_eq : splitChild? row27702Orientation.signs box27702_15_gram35_run32 0 0 3 11 (-121089467737215) true = box27702_15_gram35_right := by decide +kernel

private def box27702_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram35_left.bind (run row27702Orientation.signs 32 0x21b0a9b8a3b8ba836132b261326121b03210a3b8ba836132b261326121b03210a3b8ba836132b26121b03210a3b865b38193ba836132b261326121b0321063b9a3b898b391b361b3ba536132b03121b03210))).map Grid.toRows)
private def box27702_15_gram36_run0 : Option (Grid 12) := box27702_15_gram36_run0Rows.map Grid.ofRows
private theorem box27702_15_gram36_run0_eq : (box27702_15_gram35_left.bind (run row27702Orientation.signs 32 0x21b0a9b8a3b8ba836132b261326121b03210a3b8ba836132b261326121b03210a3b8ba836132b26121b03210a3b865b38193ba836132b261326121b0321063b9a3b898b391b361b3ba536132b03121b03210)) = box27702_15_gram36_run0 := by decide +kernel

private def box27702_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram36_run0.bind (run row27702Orientation.signs 9 0x21b0a9b8a3b8ba836132b261326121b03210))).map Grid.toRows)
private def box27702_15_gram36_run32 : Option (Grid 12) := box27702_15_gram36_run32Rows.map Grid.ofRows
private theorem box27702_15_gram36_run32_eq : (box27702_15_gram36_run0.bind (run row27702Orientation.signs 9 0x21b0a9b8a3b8ba836132b261326121b03210)) = box27702_15_gram36_run32 := by decide +kernel

private theorem box27702_15_gram36_run : box27702_15_gram35_left.bind (run row27702Orientation.signs 41 0x21b0a9b8a3b8ba836132b261326121b03210a3b8ba836132b261326121b03210a3b8ba836132b26121b03210a3b865b38193ba836132b261326121b0321063b9a3b898b391b361b3ba536132b03121b03210) = box27702_15_gram36_run32 :=
  run_from_eq row27702Orientation.signs 32 9 0x21b0a9b8a3b8ba836132b261326121b03210a3b8ba836132b261326121b03210a3b8ba836132b26121b03210a3b865b38193ba836132b261326121b0321063b9a3b898b391b361b3ba536132b03121b03210 box27702_15_gram36_run0_eq (box27702_15_gram36_run32_eq)

private def box27702_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram36_run32 0 0 1 11 (39536509263929) false).map Grid.toRows)
private def box27702_15_gram36_left : Option (Grid 12) := box27702_15_gram36_leftRows.map Grid.ofRows
private theorem box27702_15_gram36_left_eq : splitChild? row27702Orientation.signs box27702_15_gram36_run32 0 0 1 11 (39536509263929) false = box27702_15_gram36_left := by decide +kernel

private def box27702_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram36_run32 0 0 1 11 (39536509263929) true).map Grid.toRows)
private def box27702_15_gram36_right : Option (Grid 12) := box27702_15_gram36_rightRows.map Grid.ofRows
private theorem box27702_15_gram36_right_eq : splitChild? row27702Orientation.signs box27702_15_gram36_run32 0 0 1 11 (39536509263929) true = box27702_15_gram36_right := by decide +kernel

private def box27702_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram36_left.bind (run row27702Orientation.signs 18 0x42a7a28382b142b132b1b261a4902130a09561b3a083908332b180b150b140b1b261b031))).map Grid.toRows)
private def box27702_15_gram37_run0 : Option (Grid 12) := box27702_15_gram37_run0Rows.map Grid.ofRows
private theorem box27702_15_gram37_run0_eq : (box27702_15_gram36_left.bind (run row27702Orientation.signs 18 0x42a7a28382b142b132b1b261a4902130a09561b3a083908332b180b150b140b1b261b031)) = box27702_15_gram37_run0 := by decide +kernel

private theorem box27702_15_gram37_run : box27702_15_gram36_left.bind (run row27702Orientation.signs 18 0x42a7a28382b142b132b1b261a4902130a09561b3a083908332b180b150b140b1b261b031) = box27702_15_gram37_run0 :=
  box27702_15_gram37_run0_eq

def box27702_15_gram37 : Tree 12 := .close 18 0x42a7a28382b142b132b1b261a4902130a09561b3a083908332b180b150b140b1b261b031
private theorem box27702_15_gram37_checked : box27702_15_gram37.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram37_run (by decide +kernel)

private def box27702_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram36_right.bind (run row27702Orientation.signs 16 0xb24121b0b49042a7a4939083a263a65365b143b180b140b1b2613261b0313210))).map Grid.toRows)
private def box27702_15_gram38_run0 : Option (Grid 12) := box27702_15_gram38_run0Rows.map Grid.ofRows
private theorem box27702_15_gram38_run0_eq : (box27702_15_gram36_right.bind (run row27702Orientation.signs 16 0xb24121b0b49042a7a4939083a263a65365b143b180b140b1b2613261b0313210)) = box27702_15_gram38_run0 := by decide +kernel

private theorem box27702_15_gram38_run : box27702_15_gram36_right.bind (run row27702Orientation.signs 16 0xb24121b0b49042a7a4939083a263a65365b143b180b140b1b2613261b0313210) = box27702_15_gram38_run0 :=
  box27702_15_gram38_run0_eq

def box27702_15_gram38 : Tree 12 := .close 16 0xb24121b0b49042a7a4939083a263a65365b143b180b140b1b2613261b0313210
private theorem box27702_15_gram38_checked : box27702_15_gram38.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram38_run (by decide +kernel)

def box27702_15_gram36 : Tree 12 := .split 41 0x21b0a9b8a3b8ba836132b261326121b03210a3b8ba836132b261326121b03210a3b8ba836132b26121b03210a3b865b38193ba836132b261326121b0321063b9a3b898b391b361b3ba536132b03121b03210 1 11 (39536509263929) box27702_15_gram37 box27702_15_gram38
private theorem box27702_15_gram36_checked : box27702_15_gram36.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram35_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram36_run box27702_15_gram36_left_eq box27702_15_gram36_right_eq box27702_15_gram37_checked box27702_15_gram38_checked

private def box27702_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram35_right.bind (run row27702Orientation.signs 32 0x41a771a6a486a186a16561b365a38493a673a65373b273827162b7427642613286b165b182b132b143916481b261826164314231b321532143212130321042a791b6a2b35263b132613286b165b184b152b142b1b26132615321a4902130b7203210a083908352636132803265b182b152b1a0b1b2618261326121303210a1b886b38493a19381936132326140312130321063b9a9b898b391b361b3613243b132b1b261b03121b03210))).map Grid.toRows)
private def box27702_15_gram39_run0 : Option (Grid 12) := box27702_15_gram39_run0Rows.map Grid.ofRows
private theorem box27702_15_gram39_run0_eq : (box27702_15_gram35_right.bind (run row27702Orientation.signs 32 0x41a771a6a486a186a16561b365a38493a673a65373b273827162b7427642613286b165b182b132b143916481b261826164314231b321532143212130321042a791b6a2b35263b132613286b165b184b152b142b1b26132615321a4902130b7203210a083908352636132803265b182b152b1a0b1b2618261326121303210a1b886b38493a19381936132326140312130321063b9a9b898b391b361b3613243b132b1b261b03121b03210)) = box27702_15_gram39_run0 := by decide +kernel

private def box27702_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram39_run0.bind (run row27702Orientation.signs 32 0x41a771a6a486a186a16561b365a38493a673a65373b273827162b7427642613286b165b182b132b143916481b261826164314231b321532143212130321042a791b6a2b35263b132613286b165b184b152b142b1b26132615321a4902130b7203210a083908352636132))).map Grid.toRows)
private def box27702_15_gram39_run32 : Option (Grid 12) := box27702_15_gram39_run32Rows.map Grid.ofRows
private theorem box27702_15_gram39_run32_eq : (box27702_15_gram39_run0.bind (run row27702Orientation.signs 32 0x41a771a6a486a186a16561b365a38493a673a65373b273827162b7427642613286b165b182b132b143916481b261826164314231b321532143212130321042a791b6a2b35263b132613286b165b184b152b142b1b26132615321a4902130b7203210a083908352636132)) = box27702_15_gram39_run32 := by decide +kernel

private def box27702_15_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram39_run32.bind (run row27702Orientation.signs 21 0x41a771a6a486a186a16561b365a38493a673a65373b273827162b7427642613286b165b182b132b14391))).map Grid.toRows)
private def box27702_15_gram39_run64 : Option (Grid 12) := box27702_15_gram39_run64Rows.map Grid.ofRows
private theorem box27702_15_gram39_run64_eq : (box27702_15_gram39_run32.bind (run row27702Orientation.signs 21 0x41a771a6a486a186a16561b365a38493a673a65373b273827162b7427642613286b165b182b132b14391)) = box27702_15_gram39_run64 := by decide +kernel

private theorem box27702_15_gram39_run : box27702_15_gram35_right.bind (run row27702Orientation.signs 85 0x41a771a6a486a186a16561b365a38493a673a65373b273827162b7427642613286b165b182b132b143916481b261826164314231b321532143212130321042a791b6a2b35263b132613286b165b184b152b142b1b26132615321a4902130b7203210a083908352636132803265b182b152b1a0b1b2618261326121303210a1b886b38493a19381936132326140312130321063b9a9b898b391b361b3613243b132b1b261b03121b03210) = box27702_15_gram39_run64 :=
  run_from_eq row27702Orientation.signs 32 53 0x41a771a6a486a186a16561b365a38493a673a65373b273827162b7427642613286b165b182b132b143916481b261826164314231b321532143212130321042a791b6a2b35263b132613286b165b184b152b142b1b26132615321a4902130b7203210a083908352636132803265b182b152b1a0b1b2618261326121303210a1b886b38493a19381936132326140312130321063b9a9b898b391b361b3613243b132b1b261b03121b03210 box27702_15_gram39_run0_eq (run_from_eq row27702Orientation.signs 32 21 0x41a771a6a486a186a16561b365a38493a673a65373b273827162b7427642613286b165b182b132b143916481b261826164314231b321532143212130321042a791b6a2b35263b132613286b165b184b152b142b1b26132615321a4902130b7203210a083908352636132 box27702_15_gram39_run32_eq (box27702_15_gram39_run64_eq))

def box27702_15_gram39 : Tree 12 := .close 85 0x41a771a6a486a186a16561b365a38493a673a65373b273827162b7427642613286b165b182b132b143916481b261826164314231b321532143212130321042a791b6a2b35263b132613286b165b184b152b142b1b26132615321a4902130b7203210a083908352636132803265b182b152b1a0b1b2618261326121303210a1b886b38493a19381936132326140312130321063b9a9b898b391b361b3613243b132b1b261b03121b03210
private theorem box27702_15_gram39_checked : box27702_15_gram39.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram39_run (by decide +kernel)

def box27702_15_gram35 : Tree 12 := .split 45 0x6132b261326121b032106132b261326121b032106132b26121b032106132b261326121b032106132b26121b032106132b26121b03210b263613221b03210b261326121b0b263b26161b382a36193321091b321b091b881b3b031 3 11 (-121089467737215) box27702_15_gram36 box27702_15_gram39
private theorem box27702_15_gram35_checked : box27702_15_gram35.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram34_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram35_run box27702_15_gram35_left_eq box27702_15_gram35_right_eq box27702_15_gram36_checked box27702_15_gram39_checked

private def box27702_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram34_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27702_15_gram40_run0 : Option (Grid 12) := box27702_15_gram40_run0Rows.map Grid.ofRows
private theorem box27702_15_gram40_run0_eq : (box27702_15_gram34_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_15_gram40_run0 := by decide +kernel

private theorem box27702_15_gram40_run : box27702_15_gram34_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_15_gram40_run0 :=
  box27702_15_gram40_run0_eq

private def box27702_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram40_run0 0 0 3 11 (-121089467737215) false).map Grid.toRows)
private def box27702_15_gram40_left : Option (Grid 12) := box27702_15_gram40_leftRows.map Grid.ofRows
private theorem box27702_15_gram40_left_eq : splitChild? row27702Orientation.signs box27702_15_gram40_run0 0 0 3 11 (-121089467737215) false = box27702_15_gram40_left := by decide +kernel

private def box27702_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram40_run0 0 0 3 11 (-121089467737215) true).map Grid.toRows)
private def box27702_15_gram40_right : Option (Grid 12) := box27702_15_gram40_rightRows.map Grid.ofRows
private theorem box27702_15_gram40_right_eq : splitChild? row27702Orientation.signs box27702_15_gram40_run0 0 0 3 11 (-121089467737215) true = box27702_15_gram40_right := by decide +kernel

private def box27702_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram40_left.bind (run row27702Orientation.signs 10 0xa3b8ba83a3b861b3ba8386b963b9a3b898b3ba53))).map Grid.toRows)
private def box27702_15_gram41_run0 : Option (Grid 12) := box27702_15_gram41_run0Rows.map Grid.ofRows
private theorem box27702_15_gram41_run0_eq : (box27702_15_gram40_left.bind (run row27702Orientation.signs 10 0xa3b8ba83a3b861b3ba8386b963b9a3b898b3ba53)) = box27702_15_gram41_run0 := by decide +kernel

private theorem box27702_15_gram41_run : box27702_15_gram40_left.bind (run row27702Orientation.signs 10 0xa3b8ba83a3b861b3ba8386b963b9a3b898b3ba53) = box27702_15_gram41_run0 :=
  box27702_15_gram41_run0_eq

private def box27702_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram41_run0 0 0 1 11 (58856783884585) false).map Grid.toRows)
private def box27702_15_gram41_left : Option (Grid 12) := box27702_15_gram41_leftRows.map Grid.ofRows
private theorem box27702_15_gram41_left_eq : splitChild? row27702Orientation.signs box27702_15_gram41_run0 0 0 1 11 (58856783884585) false = box27702_15_gram41_left := by decide +kernel

private def box27702_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram41_run0 0 0 1 11 (58856783884585) true).map Grid.toRows)
private def box27702_15_gram41_right : Option (Grid 12) := box27702_15_gram41_rightRows.map Grid.ofRows
private theorem box27702_15_gram41_right_eq : splitChild? row27702Orientation.signs box27702_15_gram41_run0 0 0 1 11 (58856783884585) true = box27702_15_gram41_right := by decide +kernel

private def box27702_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram41_left.bind (run row27702Orientation.signs 32 0xb42142b021b0b490b24042a79083a25352b180b1b2613261403152b021b03210a4b861b38493819343b1b26121b0b49061b991b3908380b1b261403161b021b091b881b3608384b143b180b150b1b031))).map Grid.toRows)
private def box27702_15_gram42_run0 : Option (Grid 12) := box27702_15_gram42_run0Rows.map Grid.ofRows
private theorem box27702_15_gram42_run0_eq : (box27702_15_gram41_left.bind (run row27702Orientation.signs 32 0xb42142b021b0b490b24042a79083a25352b180b1b2613261403152b021b03210a4b861b38493819343b1b26121b0b49061b991b3908380b1b261403161b021b091b881b3608384b143b180b150b1b031)) = box27702_15_gram42_run0 := by decide +kernel

private def box27702_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram42_run0.bind (run row27702Orientation.signs 8 0xb42142b021b0b490b24042a79083a253))).map Grid.toRows)
private def box27702_15_gram42_run32 : Option (Grid 12) := box27702_15_gram42_run32Rows.map Grid.ofRows
private theorem box27702_15_gram42_run32_eq : (box27702_15_gram42_run0.bind (run row27702Orientation.signs 8 0xb42142b021b0b490b24042a79083a253)) = box27702_15_gram42_run32 := by decide +kernel

private theorem box27702_15_gram42_run : box27702_15_gram41_left.bind (run row27702Orientation.signs 40 0xb42142b021b0b490b24042a79083a25352b180b1b2613261403152b021b03210a4b861b38493819343b1b26121b0b49061b991b3908380b1b261403161b021b091b881b3608384b143b180b150b1b031) = box27702_15_gram42_run32 :=
  run_from_eq row27702Orientation.signs 32 8 0xb42142b021b0b490b24042a79083a25352b180b1b2613261403152b021b03210a4b861b38493819343b1b26121b0b49061b991b3908380b1b261403161b021b091b881b3608384b143b180b150b1b031 box27702_15_gram42_run0_eq (box27702_15_gram42_run32_eq)

def box27702_15_gram42 : Tree 12 := .close 40 0xb42142b021b0b490b24042a79083a25352b180b1b2613261403152b021b03210a4b861b38493819343b1b26121b0b49061b991b3908380b1b261403161b021b091b881b3608384b143b180b150b1b031
private theorem box27702_15_gram42_checked : box27702_15_gram42.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram42_run (by decide +kernel)

private def box27702_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram41_right.bind (run row27702Orientation.signs 25 0x534154b1b4905490216090836083b06250b1618480b36083b06280919140908360838091914091b361b3849343b140b1b031))).map Grid.toRows)
private def box27702_15_gram43_run0 : Option (Grid 12) := box27702_15_gram43_run0Rows.map Grid.ofRows
private theorem box27702_15_gram43_run0_eq : (box27702_15_gram41_right.bind (run row27702Orientation.signs 25 0x534154b1b4905490216090836083b06250b1618480b36083b06280919140908360838091914091b361b3849343b140b1b031)) = box27702_15_gram43_run0 := by decide +kernel

private theorem box27702_15_gram43_run : box27702_15_gram41_right.bind (run row27702Orientation.signs 25 0x534154b1b4905490216090836083b06250b1618480b36083b06280919140908360838091914091b361b3849343b140b1b031) = box27702_15_gram43_run0 :=
  box27702_15_gram43_run0_eq

private def box27702_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram43_run0 0 0 3 11 (-126012211621228) false).map Grid.toRows)
private def box27702_15_gram43_left : Option (Grid 12) := box27702_15_gram43_leftRows.map Grid.ofRows
private theorem box27702_15_gram43_left_eq : splitChild? row27702Orientation.signs box27702_15_gram43_run0 0 0 3 11 (-126012211621228) false = box27702_15_gram43_left := by decide +kernel

private def box27702_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram43_run0 0 0 3 11 (-126012211621228) true).map Grid.toRows)
private def box27702_15_gram43_right : Option (Grid 12) := box27702_15_gram43_rightRows.map Grid.ofRows
private theorem box27702_15_gram43_right_eq : splitChild? row27702Orientation.signs box27702_15_gram43_run0 0 0 3 11 (-126012211621228) true = box27702_15_gram43_right := by decide +kernel

private def box27702_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram43_left.bind (run row27702Orientation.signs 27 0xb42042a7b263a263a653b062b2613250a4b852b665b352615041b490216063b9a3b8618465b364b361b38493ba5343b150b140b1b031))).map Grid.toRows)
private def box27702_15_gram44_run0 : Option (Grid 12) := box27702_15_gram44_run0Rows.map Grid.ofRows
private theorem box27702_15_gram44_run0_eq : (box27702_15_gram43_left.bind (run row27702Orientation.signs 27 0xb42042a7b263a263a653b062b2613250a4b852b665b352615041b490216063b9a3b8618465b364b361b38493ba5343b150b140b1b031)) = box27702_15_gram44_run0 := by decide +kernel

private theorem box27702_15_gram44_run : box27702_15_gram43_left.bind (run row27702Orientation.signs 27 0xb42042a7b263a263a653b062b2613250a4b852b665b352615041b490216063b9a3b8618465b364b361b38493ba5343b150b140b1b031) = box27702_15_gram44_run0 :=
  box27702_15_gram44_run0_eq

def box27702_15_gram44 : Tree 12 := .close 27 0xb42042a7b263a263a653b062b2613250a4b852b665b352615041b490216063b9a3b8618465b364b361b38493ba5343b150b140b1b031
private theorem box27702_15_gram44_checked : box27702_15_gram44.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram44_run (by decide +kernel)

private def box27702_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram43_right.bind (run row27702Orientation.signs 22 0xb42042a7a263a653a2b1b26121b0b490b2603250521063b9a4b8a3b852b6a1b561b565b3ba5353b150b1b031))).map Grid.toRows)
private def box27702_15_gram45_run0 : Option (Grid 12) := box27702_15_gram45_run0Rows.map Grid.ofRows
private theorem box27702_15_gram45_run0_eq : (box27702_15_gram43_right.bind (run row27702Orientation.signs 22 0xb42042a7a263a653a2b1b26121b0b490b2603250521063b9a4b8a3b852b6a1b561b565b3ba5353b150b1b031)) = box27702_15_gram45_run0 := by decide +kernel

private theorem box27702_15_gram45_run : box27702_15_gram43_right.bind (run row27702Orientation.signs 22 0xb42042a7a263a653a2b1b26121b0b490b2603250521063b9a4b8a3b852b6a1b561b565b3ba5353b150b1b031) = box27702_15_gram45_run0 :=
  box27702_15_gram45_run0_eq

def box27702_15_gram45 : Tree 12 := .close 22 0xb42042a7a263a653a2b1b26121b0b490b2603250521063b9a4b8a3b852b6a1b561b565b3ba5353b150b1b031
private theorem box27702_15_gram45_checked : box27702_15_gram45.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram45_run (by decide +kernel)

def box27702_15_gram43 : Tree 12 := .split 25 0x534154b1b4905490216090836083b06250b1618480b36083b06280919140908360838091914091b361b3849343b140b1b031 3 11 (-126012211621228) box27702_15_gram44 box27702_15_gram45
private theorem box27702_15_gram43_checked : box27702_15_gram43.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram43_run box27702_15_gram43_left_eq box27702_15_gram43_right_eq box27702_15_gram44_checked box27702_15_gram45_checked

def box27702_15_gram41 : Tree 12 := .split 10 0xa3b8ba83a3b861b3ba8386b963b9a3b898b3ba53 1 11 (58856783884585) box27702_15_gram42 box27702_15_gram43
private theorem box27702_15_gram41_checked : box27702_15_gram41.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram41_run box27702_15_gram41_left_eq box27702_15_gram41_right_eq box27702_15_gram42_checked box27702_15_gram43_checked

private def box27702_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram40_right.bind (run row27702Orientation.signs 23 0xb26121b05263b26121b03210b26152b021b0856365b1b26121b061b38193619391b363b991b898b381b350b1b031))).map Grid.toRows)
private def box27702_15_gram46_run0 : Option (Grid 12) := box27702_15_gram46_run0Rows.map Grid.ofRows
private theorem box27702_15_gram46_run0_eq : (box27702_15_gram40_right.bind (run row27702Orientation.signs 23 0xb26121b05263b26121b03210b26152b021b0856365b1b26121b061b38193619391b363b991b898b381b350b1b031)) = box27702_15_gram46_run0 := by decide +kernel

private theorem box27702_15_gram46_run : box27702_15_gram40_right.bind (run row27702Orientation.signs 23 0xb26121b05263b26121b03210b26152b021b0856365b1b26121b061b38193619391b363b991b898b381b350b1b031) = box27702_15_gram46_run0 :=
  box27702_15_gram46_run0_eq

private def box27702_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram46_run0 0 0 1 11 (58856783884585) false).map Grid.toRows)
private def box27702_15_gram46_left : Option (Grid 12) := box27702_15_gram46_leftRows.map Grid.ofRows
private theorem box27702_15_gram46_left_eq : splitChild? row27702Orientation.signs box27702_15_gram46_run0 0 0 1 11 (58856783884585) false = box27702_15_gram46_left := by decide +kernel

private def box27702_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram46_run0 0 0 1 11 (58856783884585) true).map Grid.toRows)
private def box27702_15_gram46_right : Option (Grid 12) := box27702_15_gram46_rightRows.map Grid.ofRows
private theorem box27702_15_gram46_right_eq : splitChild? row27702Orientation.signs box27702_15_gram46_run0 0 0 1 11 (58856783884585) true = box27702_15_gram46_right := by decide +kernel

private def box27702_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram46_left.bind (run row27702Orientation.signs 15 0x42a7a4b3ba53a25353b152b14231532121b0321043b152b1b261b03121b0))).map Grid.toRows)
private def box27702_15_gram47_run0 : Option (Grid 12) := box27702_15_gram47_run0Rows.map Grid.ofRows
private theorem box27702_15_gram47_run0_eq : (box27702_15_gram46_left.bind (run row27702Orientation.signs 15 0x42a7a4b3ba53a25353b152b14231532121b0321043b152b1b261b03121b0)) = box27702_15_gram47_run0 := by decide +kernel

private theorem box27702_15_gram47_run : box27702_15_gram46_left.bind (run row27702Orientation.signs 15 0x42a7a4b3ba53a25353b152b14231532121b0321043b152b1b261b03121b0) = box27702_15_gram47_run0 :=
  box27702_15_gram47_run0_eq

def box27702_15_gram47 : Tree 12 := .close 15 0x42a7a4b3ba53a25353b152b14231532121b0321043b152b1b261b03121b0
private theorem box27702_15_gram47_checked : box27702_15_gram47.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram46_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram47_run (by decide +kernel)

private def box27702_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram46_right.bind (run row27702Orientation.signs 23 0x42a7a253a47253b1a2b152b142b1b26121b0b4903210a4b853b8a1b5ba8561b38493908385b184b143b180b1b031))).map Grid.toRows)
private def box27702_15_gram48_run0 : Option (Grid 12) := box27702_15_gram48_run0Rows.map Grid.ofRows
private theorem box27702_15_gram48_run0_eq : (box27702_15_gram46_right.bind (run row27702Orientation.signs 23 0x42a7a253a47253b1a2b152b142b1b26121b0b4903210a4b853b8a1b5ba8561b38493908385b184b143b180b1b031)) = box27702_15_gram48_run0 := by decide +kernel

private theorem box27702_15_gram48_run : box27702_15_gram46_right.bind (run row27702Orientation.signs 23 0x42a7a253a47253b1a2b152b142b1b26121b0b4903210a4b853b8a1b5ba8561b38493908385b184b143b180b1b031) = box27702_15_gram48_run0 :=
  box27702_15_gram48_run0_eq

def box27702_15_gram48 : Tree 12 := .close 23 0x42a7a253a47253b1a2b152b142b1b26121b0b4903210a4b853b8a1b5ba8561b38493908385b184b143b180b1b031
private theorem box27702_15_gram48_checked : box27702_15_gram48.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram48_run (by decide +kernel)

def box27702_15_gram46 : Tree 12 := .split 23 0xb26121b05263b26121b03210b26152b021b0856365b1b26121b061b38193619391b363b991b898b381b350b1b031 1 11 (58856783884585) box27702_15_gram47 box27702_15_gram48
private theorem box27702_15_gram46_checked : box27702_15_gram46.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram46_run box27702_15_gram46_left_eq box27702_15_gram46_right_eq box27702_15_gram47_checked box27702_15_gram48_checked

def box27702_15_gram40 : Tree 12 := .split 1 0xb041 3 11 (-121089467737215) box27702_15_gram41 box27702_15_gram46
private theorem box27702_15_gram40_checked : box27702_15_gram40.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram40_run box27702_15_gram40_left_eq box27702_15_gram40_right_eq box27702_15_gram41_checked box27702_15_gram46_checked

def box27702_15_gram34 : Tree 12 := .split 6 0xa6b565b363b9a3b898b3ba53 1 11 (49196646574257) box27702_15_gram35 box27702_15_gram40
private theorem box27702_15_gram34_checked : box27702_15_gram34.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram34_run box27702_15_gram34_left_eq box27702_15_gram34_right_eq box27702_15_gram35_checked box27702_15_gram40_checked

private def box27702_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram33_right.bind (run row27702Orientation.signs 5 0x61b363b998b3b04343b1))).map Grid.toRows)
private def box27702_15_gram49_run0 : Option (Grid 12) := box27702_15_gram49_run0Rows.map Grid.ofRows
private theorem box27702_15_gram49_run0_eq : (box27702_15_gram33_right.bind (run row27702Orientation.signs 5 0x61b363b998b3b04343b1)) = box27702_15_gram49_run0 := by decide +kernel

private theorem box27702_15_gram49_run : box27702_15_gram33_right.bind (run row27702Orientation.signs 5 0x61b363b998b3b04343b1) = box27702_15_gram49_run0 :=
  box27702_15_gram49_run0_eq

private def box27702_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram49_run0 0 0 1 11 (49196646574257) false).map Grid.toRows)
private def box27702_15_gram49_left : Option (Grid 12) := box27702_15_gram49_leftRows.map Grid.ofRows
private theorem box27702_15_gram49_left_eq : splitChild? row27702Orientation.signs box27702_15_gram49_run0 0 0 1 11 (49196646574257) false = box27702_15_gram49_left := by decide +kernel

private def box27702_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram49_run0 0 0 1 11 (49196646574257) true).map Grid.toRows)
private def box27702_15_gram49_right : Option (Grid 12) := box27702_15_gram49_rightRows.map Grid.ofRows
private theorem box27702_15_gram49_right_eq : splitChild? row27702Orientation.signs box27702_15_gram49_run0 0 0 1 11 (49196646574257) true = box27702_15_gram49_right := by decide +kernel

private def box27702_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram49_left.bind (run row27702Orientation.signs 26 0xb261b231321021636132321021633210216332b121303210b263326121b0321061b3b26121b0b210619464b391b3914343b1b031))).map Grid.toRows)
private def box27702_15_gram50_run0 : Option (Grid 12) := box27702_15_gram50_run0Rows.map Grid.ofRows
private theorem box27702_15_gram50_run0_eq : (box27702_15_gram49_left.bind (run row27702Orientation.signs 26 0xb261b231321021636132321021633210216332b121303210b263326121b0321061b3b26121b0b210619464b391b3914343b1b031)) = box27702_15_gram50_run0 := by decide +kernel

private theorem box27702_15_gram50_run : box27702_15_gram49_left.bind (run row27702Orientation.signs 26 0xb261b231321021636132321021633210216332b121303210b263326121b0321061b3b26121b0b210619464b391b3914343b1b031) = box27702_15_gram50_run0 :=
  box27702_15_gram50_run0_eq

def box27702_15_gram50 : Tree 12 := .close 26 0xb261b231321021636132321021633210216332b121303210b263326121b0321061b3b26121b0b210619464b391b3914343b1b031
private theorem box27702_15_gram50_checked : box27702_15_gram50.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram49_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram50_run (by decide +kernel)

private def box27702_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram49_right.bind (run row27702Orientation.signs 5 0x321021b091b881b3b031))).map Grid.toRows)
private def box27702_15_gram51_run0 : Option (Grid 12) := box27702_15_gram51_run0Rows.map Grid.ofRows
private theorem box27702_15_gram51_run0_eq : (box27702_15_gram49_right.bind (run row27702Orientation.signs 5 0x321021b091b881b3b031)) = box27702_15_gram51_run0 := by decide +kernel

private theorem box27702_15_gram51_run : box27702_15_gram49_right.bind (run row27702Orientation.signs 5 0x321021b091b881b3b031) = box27702_15_gram51_run0 :=
  box27702_15_gram51_run0_eq

private def box27702_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram51_run0 0 0 3 11 (-101398492201165) false).map Grid.toRows)
private def box27702_15_gram51_left : Option (Grid 12) := box27702_15_gram51_leftRows.map Grid.ofRows
private theorem box27702_15_gram51_left_eq : splitChild? row27702Orientation.signs box27702_15_gram51_run0 0 0 3 11 (-101398492201165) false = box27702_15_gram51_left := by decide +kernel

private def box27702_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram51_run0 0 0 3 11 (-101398492201165) true).map Grid.toRows)
private def box27702_15_gram51_right : Option (Grid 12) := box27702_15_gram51_rightRows.map Grid.ofRows
private theorem box27702_15_gram51_right_eq : splitChild? row27702Orientation.signs box27702_15_gram51_run0 0 0 3 11 (-101398492201165) true = box27702_15_gram51_right := by decide +kernel

private def box27702_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram51_left.bind (run row27702Orientation.signs 32 0xa29797a5a295a2747592a972a472974242b19241b4212130321042a7a9b8a4b895b392b38493ba53a25343b253b152b142b1b261326153212130321042a7a253613252b1b2613261532121303210a4b8ba858563613265b152b1b261326153212130321065b3613252b1b261326153212130321032612130613252b1326121303210613285b1b2613261213032108563526365b1326152b021b061b384938193b26384b1b26186b963b961b9a3b898b391b361b3ba5343b150b1b031))).map Grid.toRows)
private def box27702_15_gram52_run0 : Option (Grid 12) := box27702_15_gram52_run0Rows.map Grid.ofRows
private theorem box27702_15_gram52_run0_eq : (box27702_15_gram51_left.bind (run row27702Orientation.signs 32 0xa29797a5a295a2747592a972a472974242b19241b4212130321042a7a9b8a4b895b392b38493ba53a25343b253b152b142b1b261326153212130321042a7a253613252b1b2613261532121303210a4b8ba858563613265b152b1b261326153212130321065b3613252b1b261326153212130321032612130613252b1326121303210613285b1b2613261213032108563526365b1326152b021b061b384938193b26384b1b26186b963b961b9a3b898b391b361b3ba5343b150b1b031)) = box27702_15_gram52_run0 := by decide +kernel

private def box27702_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram52_run0.bind (run row27702Orientation.signs 32 0xa29797a5a295a2747592a972a472974242b19241b4212130321042a7a9b8a4b895b392b38493ba53a25343b253b152b142b1b261326153212130321042a7a253613252b1b2613261532121303210a4b8ba858563613265b152b1b261326153212130321065b3613252b1b261326153212130321032612130613252b1))).map Grid.toRows)
private def box27702_15_gram52_run32 : Option (Grid 12) := box27702_15_gram52_run32Rows.map Grid.ofRows
private theorem box27702_15_gram52_run32_eq : (box27702_15_gram52_run0.bind (run row27702Orientation.signs 32 0xa29797a5a295a2747592a972a472974242b19241b4212130321042a7a9b8a4b895b392b38493ba53a25343b253b152b142b1b261326153212130321042a7a253613252b1b2613261532121303210a4b8ba858563613265b152b1b261326153212130321065b3613252b1b261326153212130321032612130613252b1)) = box27702_15_gram52_run32 := by decide +kernel

private def box27702_15_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram52_run32.bind (run row27702Orientation.signs 30 0xa29797a5a295a2747592a972a472974242b19241b4212130321042a7a9b8a4b895b392b38493ba53a25343b253b152b142b1b2613261532121303210))).map Grid.toRows)
private def box27702_15_gram52_run64 : Option (Grid 12) := box27702_15_gram52_run64Rows.map Grid.ofRows
private theorem box27702_15_gram52_run64_eq : (box27702_15_gram52_run32.bind (run row27702Orientation.signs 30 0xa29797a5a295a2747592a972a472974242b19241b4212130321042a7a9b8a4b895b392b38493ba53a25343b253b152b142b1b2613261532121303210)) = box27702_15_gram52_run64 := by decide +kernel

private theorem box27702_15_gram52_run : box27702_15_gram51_left.bind (run row27702Orientation.signs 94 0xa29797a5a295a2747592a972a472974242b19241b4212130321042a7a9b8a4b895b392b38493ba53a25343b253b152b142b1b261326153212130321042a7a253613252b1b2613261532121303210a4b8ba858563613265b152b1b261326153212130321065b3613252b1b261326153212130321032612130613252b1326121303210613285b1b2613261213032108563526365b1326152b021b061b384938193b26384b1b26186b963b961b9a3b898b391b361b3ba5343b150b1b031) = box27702_15_gram52_run64 :=
  run_from_eq row27702Orientation.signs 32 62 0xa29797a5a295a2747592a972a472974242b19241b4212130321042a7a9b8a4b895b392b38493ba53a25343b253b152b142b1b261326153212130321042a7a253613252b1b2613261532121303210a4b8ba858563613265b152b1b261326153212130321065b3613252b1b261326153212130321032612130613252b1326121303210613285b1b2613261213032108563526365b1326152b021b061b384938193b26384b1b26186b963b961b9a3b898b391b361b3ba5343b150b1b031 box27702_15_gram52_run0_eq (run_from_eq row27702Orientation.signs 32 30 0xa29797a5a295a2747592a972a472974242b19241b4212130321042a7a9b8a4b895b392b38493ba53a25343b253b152b142b1b261326153212130321042a7a253613252b1b2613261532121303210a4b8ba858563613265b152b1b261326153212130321065b3613252b1b261326153212130321032612130613252b1 box27702_15_gram52_run32_eq (box27702_15_gram52_run64_eq))

def box27702_15_gram52 : Tree 12 := .close 94 0xa29797a5a295a2747592a972a472974242b19241b4212130321042a7a9b8a4b895b392b38493ba53a25343b253b152b142b1b261326153212130321042a7a253613252b1b2613261532121303210a4b8ba858563613265b152b1b261326153212130321065b3613252b1b261326153212130321032612130613252b1326121303210613285b1b2613261213032108563526365b1326152b021b061b384938193b26384b1b26186b963b961b9a3b898b391b361b3ba5343b150b1b031
private theorem box27702_15_gram52_checked : box27702_15_gram52.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box27702_15_gram52_run (by decide +kernel)

private def box27702_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram51_right.bind (run row27702Orientation.signs 32 0x208682a5a295a27495b392838563a972a472974286b185b182b152b15361b261b231923142314321a49021303210a9b842a7a0b5a295a095ba8595b365b39283b1638163613285b152b142b15361b261826132615021a49021303210a9b8a095ba8552638163613285b13261502121303210a9b8ba85856352638163613285b1326121b0321082b686b365b361b381938563b263b26152619031403121b063b943b9a0b5619498b395b365b364b391b353b143b150b1b031))).map Grid.toRows)
private def box27702_15_gram53_run0 : Option (Grid 12) := box27702_15_gram53_run0Rows.map Grid.ofRows
private theorem box27702_15_gram53_run0_eq : (box27702_15_gram51_right.bind (run row27702Orientation.signs 32 0x208682a5a295a27495b392838563a972a472974286b185b182b152b15361b261b231923142314321a49021303210a9b842a7a0b5a295a095ba8595b365b39283b1638163613285b152b142b15361b261826132615021a49021303210a9b8a095ba8552638163613285b13261502121303210a9b8ba85856352638163613285b1326121b0321082b686b365b361b381938563b263b26152619031403121b063b943b9a0b5619498b395b365b364b391b353b143b150b1b031)) = box27702_15_gram53_run0 := by decide +kernel

private def box27702_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram53_run0.bind (run row27702Orientation.signs 32 0x208682a5a295a27495b392838563a972a472974286b185b182b152b15361b261b231923142314321a49021303210a9b842a7a0b5a295a095ba8595b365b39283b1638163613285b152b142b15361b261826132615021a49021303210a9b8a095ba8552638163613285b13261502121303210a9b8ba858563))).map Grid.toRows)
private def box27702_15_gram53_run32 : Option (Grid 12) := box27702_15_gram53_run32Rows.map Grid.ofRows
private theorem box27702_15_gram53_run32_eq : (box27702_15_gram53_run0.bind (run row27702Orientation.signs 32 0x208682a5a295a27495b392838563a972a472974286b185b182b152b15361b261b231923142314321a49021303210a9b842a7a0b5a295a095ba8595b365b39283b1638163613285b152b142b15361b261826132615021a49021303210a9b8a095ba8552638163613285b13261502121303210a9b8ba858563)) = box27702_15_gram53_run32 := by decide +kernel

private def box27702_15_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram53_run32.bind (run row27702Orientation.signs 28 0x208682a5a295a27495b392838563a972a472974286b185b182b152b15361b261b231923142314321a49021303210a9b842a7a0b5a295a095))).map Grid.toRows)
private def box27702_15_gram53_run64 : Option (Grid 12) := box27702_15_gram53_run64Rows.map Grid.ofRows
private theorem box27702_15_gram53_run64_eq : (box27702_15_gram53_run32.bind (run row27702Orientation.signs 28 0x208682a5a295a27495b392838563a972a472974286b185b182b152b15361b261b231923142314321a49021303210a9b842a7a0b5a295a095)) = box27702_15_gram53_run64 := by decide +kernel

private theorem box27702_15_gram53_run : box27702_15_gram51_right.bind (run row27702Orientation.signs 92 0x208682a5a295a27495b392838563a972a472974286b185b182b152b15361b261b231923142314321a49021303210a9b842a7a0b5a295a095ba8595b365b39283b1638163613285b152b142b15361b261826132615021a49021303210a9b8a095ba8552638163613285b13261502121303210a9b8ba85856352638163613285b1326121b0321082b686b365b361b381938563b263b26152619031403121b063b943b9a0b5619498b395b365b364b391b353b143b150b1b031) = box27702_15_gram53_run64 :=
  run_from_eq row27702Orientation.signs 32 60 0x208682a5a295a27495b392838563a972a472974286b185b182b152b15361b261b231923142314321a49021303210a9b842a7a0b5a295a095ba8595b365b39283b1638163613285b152b142b15361b261826132615021a49021303210a9b8a095ba8552638163613285b13261502121303210a9b8ba85856352638163613285b1326121b0321082b686b365b361b381938563b263b26152619031403121b063b943b9a0b5619498b395b365b364b391b353b143b150b1b031 box27702_15_gram53_run0_eq (run_from_eq row27702Orientation.signs 32 28 0x208682a5a295a27495b392838563a972a472974286b185b182b152b15361b261b231923142314321a49021303210a9b842a7a0b5a295a095ba8595b365b39283b1638163613285b152b142b15361b261826132615021a49021303210a9b8a095ba8552638163613285b13261502121303210a9b8ba858563 box27702_15_gram53_run32_eq (box27702_15_gram53_run64_eq))

def box27702_15_gram53 : Tree 12 := .close 92 0x208682a5a295a27495b392838563a972a472974286b185b182b152b15361b261b231923142314321a49021303210a9b842a7a0b5a295a095ba8595b365b39283b1638163613285b152b142b15361b261826132615021a49021303210a9b8a095ba8552638163613285b13261502121303210a9b8ba85856352638163613285b1326121b0321082b686b365b361b381938563b263b26152619031403121b063b943b9a0b5619498b395b365b364b391b353b143b150b1b031
private theorem box27702_15_gram53_checked : box27702_15_gram53.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram51_right = true :=
  Tree.checkToFrom_close_eq box27702_15_gram53_run (by decide +kernel)

def box27702_15_gram51 : Tree 12 := .split 5 0x321021b091b881b3b031 3 11 (-101398492201165) box27702_15_gram52 box27702_15_gram53
private theorem box27702_15_gram51_checked : box27702_15_gram51.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram49_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram51_run box27702_15_gram51_left_eq box27702_15_gram51_right_eq box27702_15_gram52_checked box27702_15_gram53_checked

def box27702_15_gram49 : Tree 12 := .split 5 0x61b363b998b3b04343b1 1 11 (49196646574257) box27702_15_gram50 box27702_15_gram51
private theorem box27702_15_gram49_checked : box27702_15_gram49.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box27702_15_gram49_run box27702_15_gram49_left_eq box27702_15_gram49_right_eq box27702_15_gram50_checked box27702_15_gram51_checked

def box27702_15_gram33 : Tree 12 := .split 0 0x0 3 11 (-111243979969190) box27702_15_gram34 box27702_15_gram49
theorem box27702_15_gram33_checked : box27702_15_gram33.checkToFrom row27702Orientation.signs (fun _ => false) box27702_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box27702_15_gram33_run box27702_15_gram33_left_eq box27702_15_gram33_right_eq box27702_15_gram34_checked box27702_15_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.Bounds

/-! # Gram checks for row 27970 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram84_right.bind (run row27970Orientation.signs 1 0x43b8))).map Grid.toRows)
private def box27970_12_gram100_run0 : Option (Grid 12) := box27970_12_gram100_run0Rows.map Grid.ofRows
private theorem box27970_12_gram100_run0_eq : (box27970_12_gram84_right.bind (run row27970Orientation.signs 1 0x43b8)) = box27970_12_gram100_run0 := by decide +kernel

private theorem box27970_12_gram100_run : box27970_12_gram84_right.bind (run row27970Orientation.signs 1 0x43b8) = box27970_12_gram100_run0 :=
  box27970_12_gram100_run0_eq

private def box27970_12_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram100_run0 0 0 1 11 (91936278800453) false).map Grid.toRows)
private def box27970_12_gram100_left : Option (Grid 12) := box27970_12_gram100_leftRows.map Grid.ofRows
private theorem box27970_12_gram100_left_eq : splitChild? row27970Orientation.signs box27970_12_gram100_run0 0 0 1 11 (91936278800453) false = box27970_12_gram100_left := by decide +kernel

private def box27970_12_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram100_run0 0 0 1 11 (91936278800453) true).map Grid.toRows)
private def box27970_12_gram100_right : Option (Grid 12) := box27970_12_gram100_rightRows.map Grid.ofRows
private theorem box27970_12_gram100_right_eq : splitChild? row27970Orientation.signs box27970_12_gram100_run0 0 0 1 11 (91936278800453) true = box27970_12_gram100_right := by decide +kernel

private def box27970_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram100_left.bind (run row27970Orientation.signs 8 0x75b4b274b78171b4b04343b1b781b451))).map Grid.toRows)
private def box27970_12_gram101_run0 : Option (Grid 12) := box27970_12_gram101_run0Rows.map Grid.ofRows
private theorem box27970_12_gram101_run0_eq : (box27970_12_gram100_left.bind (run row27970Orientation.signs 8 0x75b4b274b78171b4b04343b1b781b451)) = box27970_12_gram101_run0 := by decide +kernel

private theorem box27970_12_gram101_run : box27970_12_gram100_left.bind (run row27970Orientation.signs 8 0x75b4b274b78171b4b04343b1b781b451) = box27970_12_gram101_run0 :=
  box27970_12_gram101_run0_eq

private def box27970_12_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram101_run0 0 0 3 11 (-83463907873266) false).map Grid.toRows)
private def box27970_12_gram101_left : Option (Grid 12) := box27970_12_gram101_leftRows.map Grid.ofRows
private theorem box27970_12_gram101_left_eq : splitChild? row27970Orientation.signs box27970_12_gram101_run0 0 0 3 11 (-83463907873266) false = box27970_12_gram101_left := by decide +kernel

private def box27970_12_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram101_run0 0 0 3 11 (-83463907873266) true).map Grid.toRows)
private def box27970_12_gram101_right : Option (Grid 12) := box27970_12_gram101_rightRows.map Grid.ofRows
private theorem box27970_12_gram101_right_eq : splitChild? row27970Orientation.signs box27970_12_gram101_run0 0 0 3 11 (-83463907873266) true = box27970_12_gram101_right := by decide +kernel

private def box27970_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram101_left.bind (run row27970Orientation.signs 18 0x527442b03210b27442b142b021b0b27442b142b091b8a39598b395b381b353b140b1b031))).map Grid.toRows)
private def box27970_12_gram102_run0 : Option (Grid 12) := box27970_12_gram102_run0Rows.map Grid.ofRows
private theorem box27970_12_gram102_run0_eq : (box27970_12_gram101_left.bind (run row27970Orientation.signs 18 0x527442b03210b27442b142b021b0b27442b142b091b8a39598b395b381b353b140b1b031)) = box27970_12_gram102_run0 := by decide +kernel

private theorem box27970_12_gram102_run : box27970_12_gram101_left.bind (run row27970Orientation.signs 18 0x527442b03210b27442b142b021b0b27442b142b091b8a39598b395b381b353b140b1b031) = box27970_12_gram102_run0 :=
  box27970_12_gram102_run0_eq

private def box27970_12_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram102_run0 0 0 1 11 (81044925914454) false).map Grid.toRows)
private def box27970_12_gram102_left : Option (Grid 12) := box27970_12_gram102_leftRows.map Grid.ofRows
private theorem box27970_12_gram102_left_eq : splitChild? row27970Orientation.signs box27970_12_gram102_run0 0 0 1 11 (81044925914454) false = box27970_12_gram102_left := by decide +kernel

private def box27970_12_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram102_run0 0 0 1 11 (81044925914454) true).map Grid.toRows)
private def box27970_12_gram102_right : Option (Grid 12) := box27970_12_gram102_rightRows.map Grid.ofRows
private theorem box27970_12_gram102_right_eq : splitChild? row27970Orientation.signs box27970_12_gram102_run0 0 0 1 11 (81044925914454) true = box27970_12_gram102_right := by decide +kernel

private def box27970_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram102_left.bind (run row27970Orientation.signs 23 0xb42042b7b2a6ba53a253ba4352b142b1b78152b021b0a3b9b2a681b3a253ba4353b143b152b150b140b1b451b031))).map Grid.toRows)
private def box27970_12_gram103_run0 : Option (Grid 12) := box27970_12_gram103_run0Rows.map Grid.ofRows
private theorem box27970_12_gram103_run0_eq : (box27970_12_gram102_left.bind (run row27970Orientation.signs 23 0xb42042b7b2a6ba53a253ba4352b142b1b78152b021b0a3b9b2a681b3a253ba4353b143b152b150b140b1b451b031)) = box27970_12_gram103_run0 := by decide +kernel

private theorem box27970_12_gram103_run : box27970_12_gram102_left.bind (run row27970Orientation.signs 23 0xb42042b7b2a6ba53a253ba4352b142b1b78152b021b0a3b9b2a681b3a253ba4353b143b152b150b140b1b451b031) = box27970_12_gram103_run0 :=
  box27970_12_gram103_run0_eq

def box27970_12_gram103 : Tree 12 := .close 23 0xb42042b7b2a6ba53a253ba4352b142b1b78152b021b0a3b9b2a681b3a253ba4353b143b152b150b140b1b451b031
private theorem box27970_12_gram103_checked : box27970_12_gram103.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram102_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram103_run (by decide +kernel)

private def box27970_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram102_right.bind (run row27970Orientation.signs 32 0x42b842a842b7a2b6b2a682a6a893a253ba62a852a35252b1b281a281827121b0ba403210a8b982b95297a2b6b2a692a5a1845274ba53a053a06252b142b160b1b281a2819281827121b0a8b9a3b997b8b2a692a671b461b4a18464b361b3ba53a253ba4352b1b78152b021b0a8b9a3b963b9b2a696b471b495b385b394b391b381b3ba53a253ba4384b153b143b152b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_12_gram104_run0 : Option (Grid 12) := box27970_12_gram104_run0Rows.map Grid.ofRows
private theorem box27970_12_gram104_run0_eq : (box27970_12_gram102_right.bind (run row27970Orientation.signs 32 0x42b842a842b7a2b6b2a682a6a893a253ba62a852a35252b1b281a281827121b0ba403210a8b982b95297a2b6b2a692a5a1845274ba53a053a06252b142b160b1b281a2819281827121b0a8b9a3b997b8b2a692a671b461b4a18464b361b3ba53a253ba4352b1b78152b021b0a8b9a3b963b9b2a696b471b495b385b394b391b381b3ba53a253ba4384b153b143b152b150b140b1b781b451b031)) = box27970_12_gram104_run0 := by decide +kernel

private def box27970_12_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram104_run0.bind (run row27970Orientation.signs 32 0x42b842a842b7a2b6b2a682a6a893a253ba62a852a35252b1b281a281827121b0ba403210a8b982b95297a2b6b2a692a5a1845274ba53a053a06252b142b160b1b281a2819281827121b0a8b9a3b997b8b2a692a671b461b4a184))).map Grid.toRows)
private def box27970_12_gram104_run32 : Option (Grid 12) := box27970_12_gram104_run32Rows.map Grid.ofRows
private theorem box27970_12_gram104_run32_eq : (box27970_12_gram104_run0.bind (run row27970Orientation.signs 32 0x42b842a842b7a2b6b2a682a6a893a253ba62a852a35252b1b281a281827121b0ba403210a8b982b95297a2b6b2a692a5a1845274ba53a053a06252b142b160b1b281a2819281827121b0a8b9a3b997b8b2a692a671b461b4a184)) = box27970_12_gram104_run32 := by decide +kernel

private def box27970_12_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram104_run32.bind (run row27970Orientation.signs 13 0x42b842a842b7a2b6b2a682a6a893a253ba62a852a35252b1b281))).map Grid.toRows)
private def box27970_12_gram104_run64 : Option (Grid 12) := box27970_12_gram104_run64Rows.map Grid.ofRows
private theorem box27970_12_gram104_run64_eq : (box27970_12_gram104_run32.bind (run row27970Orientation.signs 13 0x42b842a842b7a2b6b2a682a6a893a253ba62a852a35252b1b281)) = box27970_12_gram104_run64 := by decide +kernel

private theorem box27970_12_gram104_run : box27970_12_gram102_right.bind (run row27970Orientation.signs 77 0x42b842a842b7a2b6b2a682a6a893a253ba62a852a35252b1b281a281827121b0ba403210a8b982b95297a2b6b2a692a5a1845274ba53a053a06252b142b160b1b281a2819281827121b0a8b9a3b997b8b2a692a671b461b4a18464b361b3ba53a253ba4352b1b78152b021b0a8b9a3b963b9b2a696b471b495b385b394b391b381b3ba53a253ba4384b153b143b152b150b140b1b781b451b031) = box27970_12_gram104_run64 :=
  run_from_eq row27970Orientation.signs 32 45 0x42b842a842b7a2b6b2a682a6a893a253ba62a852a35252b1b281a281827121b0ba403210a8b982b95297a2b6b2a692a5a1845274ba53a053a06252b142b160b1b281a2819281827121b0a8b9a3b997b8b2a692a671b461b4a18464b361b3ba53a253ba4352b1b78152b021b0a8b9a3b963b9b2a696b471b495b385b394b391b381b3ba53a253ba4384b153b143b152b150b140b1b781b451b031 box27970_12_gram104_run0_eq (run_from_eq row27970Orientation.signs 32 13 0x42b842a842b7a2b6b2a682a6a893a253ba62a852a35252b1b281a281827121b0ba403210a8b982b95297a2b6b2a692a5a1845274ba53a053a06252b142b160b1b281a2819281827121b0a8b9a3b997b8b2a692a671b461b4a184 box27970_12_gram104_run32_eq (box27970_12_gram104_run64_eq))

def box27970_12_gram104 : Tree 12 := .close 77 0x42b842a842b7a2b6b2a682a6a893a253ba62a852a35252b1b281a281827121b0ba403210a8b982b95297a2b6b2a692a5a1845274ba53a053a06252b142b160b1b281a2819281827121b0a8b9a3b997b8b2a692a671b461b4a18464b361b3ba53a253ba4352b1b78152b021b0a8b9a3b963b9b2a696b471b495b385b394b391b381b3ba53a253ba4384b153b143b152b150b140b1b781b451b031
private theorem box27970_12_gram104_checked : box27970_12_gram104.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram102_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram104_run (by decide +kernel)

def box27970_12_gram102 : Tree 12 := .split 18 0x527442b03210b27442b142b021b0b27442b142b091b8a39598b395b381b353b140b1b031 1 11 (81044925914454) box27970_12_gram103 box27970_12_gram104
private theorem box27970_12_gram102_checked : box27970_12_gram102.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram101_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram102_run box27970_12_gram102_left_eq box27970_12_gram102_right_eq box27970_12_gram103_checked box27970_12_gram104_checked

private def box27970_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram101_right.bind (run row27970Orientation.signs 32 0xa25352b121303210527442b132b12130b2a6a25352b132b13210b2a65274a25352b142b121b03210b2a6a25352b152b021b0b2a6a25352b03210b2a68193a25321b03210b274527491b3ba4342b021b0521091b8a39598b395b381b3504353b143b150b140b1b031))).map Grid.toRows)
private def box27970_12_gram105_run0 : Option (Grid 12) := box27970_12_gram105_run0Rows.map Grid.ofRows
private theorem box27970_12_gram105_run0_eq : (box27970_12_gram101_right.bind (run row27970Orientation.signs 32 0xa25352b121303210527442b132b12130b2a6a25352b132b13210b2a65274a25352b142b121b03210b2a6a25352b152b021b0b2a6a25352b03210b2a68193a25321b03210b274527491b3ba4342b021b0521091b8a39598b395b381b3504353b143b150b140b1b031)) = box27970_12_gram105_run0 := by decide +kernel

private def box27970_12_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram105_run0.bind (run row27970Orientation.signs 20 0xa25352b121303210527442b132b12130b2a6a25352b132b13210b2a65274a25352b142b121b03210))).map Grid.toRows)
private def box27970_12_gram105_run32 : Option (Grid 12) := box27970_12_gram105_run32Rows.map Grid.ofRows
private theorem box27970_12_gram105_run32_eq : (box27970_12_gram105_run0.bind (run row27970Orientation.signs 20 0xa25352b121303210527442b132b12130b2a6a25352b132b13210b2a65274a25352b142b121b03210)) = box27970_12_gram105_run32 := by decide +kernel

private theorem box27970_12_gram105_run : box27970_12_gram101_right.bind (run row27970Orientation.signs 52 0xa25352b121303210527442b132b12130b2a6a25352b132b13210b2a65274a25352b142b121b03210b2a6a25352b152b021b0b2a6a25352b03210b2a68193a25321b03210b274527491b3ba4342b021b0521091b8a39598b395b381b3504353b143b150b140b1b031) = box27970_12_gram105_run32 :=
  run_from_eq row27970Orientation.signs 32 20 0xa25352b121303210527442b132b12130b2a6a25352b132b13210b2a65274a25352b142b121b03210b2a6a25352b152b021b0b2a6a25352b03210b2a68193a25321b03210b274527491b3ba4342b021b0521091b8a39598b395b381b3504353b143b150b140b1b031 box27970_12_gram105_run0_eq (box27970_12_gram105_run32_eq)

private def box27970_12_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram105_run32 0 0 1 11 (81044925914454) false).map Grid.toRows)
private def box27970_12_gram105_left : Option (Grid 12) := box27970_12_gram105_leftRows.map Grid.ofRows
private theorem box27970_12_gram105_left_eq : splitChild? row27970Orientation.signs box27970_12_gram105_run32 0 0 1 11 (81044925914454) false = box27970_12_gram105_left := by decide +kernel

private def box27970_12_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram105_run32 0 0 1 11 (81044925914454) true).map Grid.toRows)
private def box27970_12_gram105_right : Option (Grid 12) := box27970_12_gram105_rightRows.map Grid.ofRows
private theorem box27970_12_gram105_right_eq : splitChild? row27970Orientation.signs box27970_12_gram105_run32 0 0 1 11 (81044925914454) true = box27970_12_gram105_right := by decide +kernel

private def box27970_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram105_left.bind (run row27970Orientation.signs 21 0x42a942b7a2b692b6b2a696b494b39283a253ba43ba6253b143b152b142b132b1b7818271b451b2313210))).map Grid.toRows)
private def box27970_12_gram106_run0 : Option (Grid 12) := box27970_12_gram106_run0Rows.map Grid.ofRows
private theorem box27970_12_gram106_run0_eq : (box27970_12_gram105_left.bind (run row27970Orientation.signs 21 0x42a942b7a2b692b6b2a696b494b39283a253ba43ba6253b143b152b142b132b1b7818271b451b2313210)) = box27970_12_gram106_run0 := by decide +kernel

private theorem box27970_12_gram106_run : box27970_12_gram105_left.bind (run row27970Orientation.signs 21 0x42a942b7a2b692b6b2a696b494b39283a253ba43ba6253b143b152b142b132b1b7818271b451b2313210) = box27970_12_gram106_run0 :=
  box27970_12_gram106_run0_eq

def box27970_12_gram106 : Tree 12 := .close 21 0x42a942b7a2b692b6b2a696b494b39283a253ba43ba6253b143b152b142b132b1b7818271b451b2313210
private theorem box27970_12_gram106_checked : box27970_12_gram106.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram105_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram106_run (by decide +kernel)

private def box27970_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram105_right.bind (run row27970Orientation.signs 10 0x21b6618282b1b281827161b021b061b881b3b031))).map Grid.toRows)
private def box27970_12_gram107_run0 : Option (Grid 12) := box27970_12_gram107_run0Rows.map Grid.ofRows
private theorem box27970_12_gram107_run0_eq : (box27970_12_gram105_right.bind (run row27970Orientation.signs 10 0x21b6618282b1b281827161b021b061b881b3b031)) = box27970_12_gram107_run0 := by decide +kernel

private theorem box27970_12_gram107_run : box27970_12_gram105_right.bind (run row27970Orientation.signs 10 0x21b6618282b1b281827161b021b061b881b3b031) = box27970_12_gram107_run0 :=
  box27970_12_gram107_run0_eq

def box27970_12_gram107 : Tree 12 := .close 10 0x21b6618282b1b281827161b021b061b881b3b031
private theorem box27970_12_gram107_checked : box27970_12_gram107.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram105_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram107_run (by decide +kernel)

def box27970_12_gram105 : Tree 12 := .split 52 0xa25352b121303210527442b132b12130b2a6a25352b132b13210b2a65274a25352b142b121b03210b2a6a25352b152b021b0b2a6a25352b03210b2a68193a25321b03210b274527491b3ba4342b021b0521091b8a39598b395b381b3504353b143b150b140b1b031 1 11 (81044925914454) box27970_12_gram106 box27970_12_gram107
private theorem box27970_12_gram105_checked : box27970_12_gram105.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram101_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram105_run box27970_12_gram105_left_eq box27970_12_gram105_right_eq box27970_12_gram106_checked box27970_12_gram107_checked

def box27970_12_gram101 : Tree 12 := .split 8 0x75b4b274b78171b4b04343b1b781b451 3 11 (-83463907873266) box27970_12_gram102 box27970_12_gram105
private theorem box27970_12_gram101_checked : box27970_12_gram101.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram100_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram101_run box27970_12_gram101_left_eq box27970_12_gram101_right_eq box27970_12_gram102_checked box27970_12_gram105_checked

private def box27970_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram100_right.bind (run row27970Orientation.signs 13 0x754171b4b781827171b4b78143b885b475b471b443b1b781b451))).map Grid.toRows)
private def box27970_12_gram108_run0 : Option (Grid 12) := box27970_12_gram108_run0Rows.map Grid.ofRows
private theorem box27970_12_gram108_run0_eq : (box27970_12_gram100_right.bind (run row27970Orientation.signs 13 0x754171b4b781827171b4b78143b885b475b471b443b1b781b451)) = box27970_12_gram108_run0 := by decide +kernel

private theorem box27970_12_gram108_run : box27970_12_gram100_right.bind (run row27970Orientation.signs 13 0x754171b4b781827171b4b78143b885b475b471b443b1b781b451) = box27970_12_gram108_run0 :=
  box27970_12_gram108_run0_eq

private def box27970_12_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram108_run0 0 0 3 11 (-83463907873266) false).map Grid.toRows)
private def box27970_12_gram108_left : Option (Grid 12) := box27970_12_gram108_leftRows.map Grid.ofRows
private theorem box27970_12_gram108_left_eq : splitChild? row27970Orientation.signs box27970_12_gram108_run0 0 0 3 11 (-83463907873266) false = box27970_12_gram108_left := by decide +kernel

private def box27970_12_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram108_run0 0 0 3 11 (-83463907873266) true).map Grid.toRows)
private def box27970_12_gram108_right : Option (Grid 12) := box27970_12_gram108_rightRows.map Grid.ofRows
private theorem box27970_12_gram108_right_eq : splitChild? row27970Orientation.signs box27970_12_gram108_run0 0 0 3 11 (-83463907873266) true = box27970_12_gram108_right := by decide +kernel

private def box27970_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram108_left.bind (run row27970Orientation.signs 7 0xa39595b3b043534198b391b343b1))).map Grid.toRows)
private def box27970_12_gram109_run0 : Option (Grid 12) := box27970_12_gram109_run0Rows.map Grid.ofRows
private theorem box27970_12_gram109_run0_eq : (box27970_12_gram108_left.bind (run row27970Orientation.signs 7 0xa39595b3b043534198b391b343b1)) = box27970_12_gram109_run0 := by decide +kernel

private theorem box27970_12_gram109_run : box27970_12_gram108_left.bind (run row27970Orientation.signs 7 0xa39595b3b043534198b391b343b1) = box27970_12_gram109_run0 :=
  box27970_12_gram109_run0_eq

private def box27970_12_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram109_run0 0 0 1 11 (102827631686452) false).map Grid.toRows)
private def box27970_12_gram109_left : Option (Grid 12) := box27970_12_gram109_leftRows.map Grid.ofRows
private theorem box27970_12_gram109_left_eq : splitChild? row27970Orientation.signs box27970_12_gram109_run0 0 0 1 11 (102827631686452) false = box27970_12_gram109_left := by decide +kernel

private def box27970_12_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram109_run0 0 0 1 11 (102827631686452) true).map Grid.toRows)
private def box27970_12_gram109_right : Option (Grid 12) := box27970_12_gram109_rightRows.map Grid.ofRows
private theorem box27970_12_gram109_right_eq : splitChild? row27970Orientation.signs box27970_12_gram109_run0 0 0 1 11 (102827631686452) true = box27970_12_gram109_right := by decide +kernel

private def box27970_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram109_left.bind (run row27970Orientation.signs 32 0x42a942b7a2b6b2a692a5ba6242b1b2719271ba40213032b95297b2a692a571b4a253a06252b1927121b094a0ba903250ba405297b2a692a5a253a06252b1927121b0ba40321097b85297b2a692a5a253a06252b1b781927121b05287b2a692a671b4ba53a2539253a05390536053a062b7818271754121b0327063b997b873b882b75287a39596b492b471b470b4b27495b385b3a253605382b170b1b7818271b7417541534142b021b0327063b994b873b843b8528796b485b465b463b481b471b470b4b274705494b384b143b150b140b1b451b741b031))).map Grid.toRows)
private def box27970_12_gram110_run0 : Option (Grid 12) := box27970_12_gram110_run0Rows.map Grid.ofRows
private theorem box27970_12_gram110_run0_eq : (box27970_12_gram109_left.bind (run row27970Orientation.signs 32 0x42a942b7a2b6b2a692a5ba6242b1b2719271ba40213032b95297b2a692a571b4a253a06252b1927121b094a0ba903250ba405297b2a692a5a253a06252b1927121b0ba40321097b85297b2a692a5a253a06252b1b781927121b05287b2a692a671b4ba53a2539253a05390536053a062b7818271754121b0327063b997b873b882b75287a39596b492b471b470b4b27495b385b3a253605382b170b1b7818271b7417541534142b021b0327063b994b873b843b8528796b485b465b463b481b471b470b4b274705494b384b143b150b140b1b451b741b031)) = box27970_12_gram110_run0 := by decide +kernel

private def box27970_12_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram110_run0.bind (run row27970Orientation.signs 32 0x42a942b7a2b6b2a692a5ba6242b1b2719271ba40213032b95297b2a692a571b4a253a06252b1927121b094a0ba903250ba405297b2a692a5a253a06252b1927121b0ba40321097b85297b2a692a5a253a06252b1b781927121b05287b2a692a671b4ba53a2539253a05390536053a062b7818271754121b0327063b997b873b882b75287a39596b492b471b470b4b27495b385b3a2536053))).map Grid.toRows)
private def box27970_12_gram110_run32 : Option (Grid 12) := box27970_12_gram110_run32Rows.map Grid.ofRows
private theorem box27970_12_gram110_run32_eq : (box27970_12_gram110_run0.bind (run row27970Orientation.signs 32 0x42a942b7a2b6b2a692a5ba6242b1b2719271ba40213032b95297b2a692a571b4a253a06252b1927121b094a0ba903250ba405297b2a692a5a253a06252b1927121b0ba40321097b85297b2a692a5a253a06252b1b781927121b05287b2a692a671b4ba53a2539253a05390536053a062b7818271754121b0327063b997b873b882b75287a39596b492b471b470b4b27495b385b3a2536053)) = box27970_12_gram110_run32 := by decide +kernel

private def box27970_12_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram110_run32.bind (run row27970Orientation.signs 32 0x42a942b7a2b6b2a692a5ba6242b1b2719271ba40213032b95297b2a692a571b4a253a06252b1927121b094a0ba903250ba405297b2a692a5a253a06252b1927121b0ba40321097b85297b2a692a5a253a06252b1b7819271))).map Grid.toRows)
private def box27970_12_gram110_run64 : Option (Grid 12) := box27970_12_gram110_run64Rows.map Grid.ofRows
private theorem box27970_12_gram110_run64_eq : (box27970_12_gram110_run32.bind (run row27970Orientation.signs 32 0x42a942b7a2b6b2a692a5ba6242b1b2719271ba40213032b95297b2a692a571b4a253a06252b1927121b094a0ba903250ba405297b2a692a5a253a06252b1927121b0ba40321097b85297b2a692a5a253a06252b1b7819271)) = box27970_12_gram110_run64 := by decide +kernel

private def box27970_12_gram110_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram110_run64.bind (run row27970Orientation.signs 12 0x42a942b7a2b6b2a692a5ba6242b1b2719271ba40213032b9))).map Grid.toRows)
private def box27970_12_gram110_run96 : Option (Grid 12) := box27970_12_gram110_run96Rows.map Grid.ofRows
private theorem box27970_12_gram110_run96_eq : (box27970_12_gram110_run64.bind (run row27970Orientation.signs 12 0x42a942b7a2b6b2a692a5ba6242b1b2719271ba40213032b9)) = box27970_12_gram110_run96 := by decide +kernel

private theorem box27970_12_gram110_run : box27970_12_gram109_left.bind (run row27970Orientation.signs 108 0x42a942b7a2b6b2a692a5ba6242b1b2719271ba40213032b95297b2a692a571b4a253a06252b1927121b094a0ba903250ba405297b2a692a5a253a06252b1927121b0ba40321097b85297b2a692a5a253a06252b1b781927121b05287b2a692a671b4ba53a2539253a05390536053a062b7818271754121b0327063b997b873b882b75287a39596b492b471b470b4b27495b385b3a253605382b170b1b7818271b7417541534142b021b0327063b994b873b843b8528796b485b465b463b481b471b470b4b274705494b384b143b150b140b1b451b741b031) = box27970_12_gram110_run96 :=
  run_from_eq row27970Orientation.signs 32 76 0x42a942b7a2b6b2a692a5ba6242b1b2719271ba40213032b95297b2a692a571b4a253a06252b1927121b094a0ba903250ba405297b2a692a5a253a06252b1927121b0ba40321097b85297b2a692a5a253a06252b1b781927121b05287b2a692a671b4ba53a2539253a05390536053a062b7818271754121b0327063b997b873b882b75287a39596b492b471b470b4b27495b385b3a253605382b170b1b7818271b7417541534142b021b0327063b994b873b843b8528796b485b465b463b481b471b470b4b274705494b384b143b150b140b1b451b741b031 box27970_12_gram110_run0_eq (run_from_eq row27970Orientation.signs 32 44 0x42a942b7a2b6b2a692a5ba6242b1b2719271ba40213032b95297b2a692a571b4a253a06252b1927121b094a0ba903250ba405297b2a692a5a253a06252b1927121b0ba40321097b85297b2a692a5a253a06252b1b781927121b05287b2a692a671b4ba53a2539253a05390536053a062b7818271754121b0327063b997b873b882b75287a39596b492b471b470b4b27495b385b3a2536053 box27970_12_gram110_run32_eq (run_from_eq row27970Orientation.signs 32 12 0x42a942b7a2b6b2a692a5ba6242b1b2719271ba40213032b95297b2a692a571b4a253a06252b1927121b094a0ba903250ba405297b2a692a5a253a06252b1927121b0ba40321097b85297b2a692a5a253a06252b1b7819271 box27970_12_gram110_run64_eq (box27970_12_gram110_run96_eq)))

def box27970_12_gram110 : Tree 12 := .close 108 0x42a942b7a2b6b2a692a5ba6242b1b2719271ba40213032b95297b2a692a571b4a253a06252b1927121b094a0ba903250ba405297b2a692a5a253a06252b1927121b0ba40321097b85297b2a692a5a253a06252b1b781927121b05287b2a692a671b4ba53a2539253a05390536053a062b7818271754121b0327063b997b873b882b75287a39596b492b471b470b4b27495b385b3a253605382b170b1b7818271b7417541534142b021b0327063b994b873b843b8528796b485b465b463b481b471b470b4b274705494b384b143b150b140b1b451b741b031
private theorem box27970_12_gram110_checked : box27970_12_gram110.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram109_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram110_run (by decide +kernel)

private def box27970_12_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram109_right.bind (run row27970Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27970_12_gram111_run0 : Option (Grid 12) := box27970_12_gram111_run0Rows.map Grid.ofRows
private theorem box27970_12_gram111_run0_eq : (box27970_12_gram109_right.bind (run row27970Orientation.signs 1 0x41b5)) = box27970_12_gram111_run0 := by decide +kernel

private theorem box27970_12_gram111_run : box27970_12_gram109_right.bind (run row27970Orientation.signs 1 0x41b5) = box27970_12_gram111_run0 :=
  box27970_12_gram111_run0_eq

def box27970_12_gram111 : Tree 12 := .close 1 0x41b5
private theorem box27970_12_gram111_checked : box27970_12_gram111.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram109_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram111_run (by decide +kernel)

def box27970_12_gram109 : Tree 12 := .split 7 0xa39595b3b043534198b391b343b1 1 11 (102827631686452) box27970_12_gram110 box27970_12_gram111
private theorem box27970_12_gram109_checked : box27970_12_gram109.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram108_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram109_run box27970_12_gram109_left_eq box27970_12_gram109_right_eq box27970_12_gram110_checked box27970_12_gram111_checked

private def box27970_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram108_right.bind (run row27970Orientation.signs 14 0x3210528721b0a8b9b274ba53a39595b385b35341b03143b898b3b043))).map Grid.toRows)
private def box27970_12_gram112_run0 : Option (Grid 12) := box27970_12_gram112_run0Rows.map Grid.ofRows
private theorem box27970_12_gram112_run0_eq : (box27970_12_gram108_right.bind (run row27970Orientation.signs 14 0x3210528721b0a8b9b274ba53a39595b385b35341b03143b898b3b043)) = box27970_12_gram112_run0 := by decide +kernel

private theorem box27970_12_gram112_run : box27970_12_gram108_right.bind (run row27970Orientation.signs 14 0x3210528721b0a8b9b274ba53a39595b385b35341b03143b898b3b043) = box27970_12_gram112_run0 :=
  box27970_12_gram112_run0_eq

private def box27970_12_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram112_run0 0 0 1 11 (102827631686452) false).map Grid.toRows)
private def box27970_12_gram112_left : Option (Grid 12) := box27970_12_gram112_leftRows.map Grid.ofRows
private theorem box27970_12_gram112_left_eq : splitChild? row27970Orientation.signs box27970_12_gram112_run0 0 0 1 11 (102827631686452) false = box27970_12_gram112_left := by decide +kernel

private def box27970_12_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram112_run0 0 0 1 11 (102827631686452) true).map Grid.toRows)
private def box27970_12_gram112_right : Option (Grid 12) := box27970_12_gram112_rightRows.map Grid.ofRows
private theorem box27970_12_gram112_right_eq : splitChild? row27970Orientation.signs box27970_12_gram112_run0 0 0 1 11 (102827631686452) true = box27970_12_gram112_right := by decide +kernel

private def box27970_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram112_left.bind (run row27970Orientation.signs 32 0xb0a4a053ba62a062a281b271827121b0a8b9a2b6b2a682a6a184ba6260b1a281b271827121b0a8b961a8b2a671b4a184ba53ba43b781a2818271b74161b021b0a8b9b2a6a39571b4a18495b381b3ba53a253ba4384b153b143b150b140b1b451b031))).map Grid.toRows)
private def box27970_12_gram113_run0 : Option (Grid 12) := box27970_12_gram113_run0Rows.map Grid.ofRows
private theorem box27970_12_gram113_run0_eq : (box27970_12_gram112_left.bind (run row27970Orientation.signs 32 0xb0a4a053ba62a062a281b271827121b0a8b9a2b6b2a682a6a184ba6260b1a281b271827121b0a8b961a8b2a671b4a184ba53ba43b781a2818271b74161b021b0a8b9b2a6a39571b4a18495b381b3ba53a253ba4384b153b143b150b140b1b451b031)) = box27970_12_gram113_run0 := by decide +kernel

private def box27970_12_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram113_run0.bind (run row27970Orientation.signs 17 0xb0a4a053ba62a062a281b271827121b0a8b9a2b6b2a682a6a184ba6260b1a281b271))).map Grid.toRows)
private def box27970_12_gram113_run32 : Option (Grid 12) := box27970_12_gram113_run32Rows.map Grid.ofRows
private theorem box27970_12_gram113_run32_eq : (box27970_12_gram113_run0.bind (run row27970Orientation.signs 17 0xb0a4a053ba62a062a281b271827121b0a8b9a2b6b2a682a6a184ba6260b1a281b271)) = box27970_12_gram113_run32 := by decide +kernel

private theorem box27970_12_gram113_run : box27970_12_gram112_left.bind (run row27970Orientation.signs 49 0xb0a4a053ba62a062a281b271827121b0a8b9a2b6b2a682a6a184ba6260b1a281b271827121b0a8b961a8b2a671b4a184ba53ba43b781a2818271b74161b021b0a8b9b2a6a39571b4a18495b381b3ba53a253ba4384b153b143b150b140b1b451b031) = box27970_12_gram113_run32 :=
  run_from_eq row27970Orientation.signs 32 17 0xb0a4a053ba62a062a281b271827121b0a8b9a2b6b2a682a6a184ba6260b1a281b271827121b0a8b961a8b2a671b4a184ba53ba43b781a2818271b74161b021b0a8b9b2a6a39571b4a18495b381b3ba53a253ba4384b153b143b150b140b1b451b031 box27970_12_gram113_run0_eq (box27970_12_gram113_run32_eq)

def box27970_12_gram113 : Tree 12 := .close 49 0xb0a4a053ba62a062a281b271827121b0a8b9a2b6b2a682a6a184ba6260b1a281b271827121b0a8b961a8b2a671b4a184ba53ba43b781a2818271b74161b021b0a8b9b2a6a39571b4a18495b381b3ba53a253ba4384b153b143b150b140b1b451b031
private theorem box27970_12_gram113_checked : box27970_12_gram113.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram112_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram113_run (by decide +kernel)

private def box27970_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram112_right.bind (run row27970Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27970_12_gram114_run0 : Option (Grid 12) := box27970_12_gram114_run0Rows.map Grid.ofRows
private theorem box27970_12_gram114_run0_eq : (box27970_12_gram112_right.bind (run row27970Orientation.signs 1 0x41b5)) = box27970_12_gram114_run0 := by decide +kernel

private theorem box27970_12_gram114_run : box27970_12_gram112_right.bind (run row27970Orientation.signs 1 0x41b5) = box27970_12_gram114_run0 :=
  box27970_12_gram114_run0_eq

def box27970_12_gram114 : Tree 12 := .close 1 0x41b5
private theorem box27970_12_gram114_checked : box27970_12_gram114.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram112_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram114_run (by decide +kernel)

def box27970_12_gram112 : Tree 12 := .split 14 0x3210528721b0a8b9b274ba53a39595b385b35341b03143b898b3b043 1 11 (102827631686452) box27970_12_gram113 box27970_12_gram114
private theorem box27970_12_gram112_checked : box27970_12_gram112.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram108_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram112_run box27970_12_gram112_left_eq box27970_12_gram112_right_eq box27970_12_gram113_checked box27970_12_gram114_checked

def box27970_12_gram108 : Tree 12 := .split 13 0x754171b4b781827171b4b78143b885b475b471b443b1b781b451 3 11 (-83463907873266) box27970_12_gram109 box27970_12_gram112
private theorem box27970_12_gram108_checked : box27970_12_gram108.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram100_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram108_run box27970_12_gram108_left_eq box27970_12_gram108_right_eq box27970_12_gram109_checked box27970_12_gram112_checked

def box27970_12_gram100 : Tree 12 := .split 1 0x43b8 1 11 (91936278800453) box27970_12_gram101 box27970_12_gram108
theorem box27970_12_gram100_checked : box27970_12_gram100.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram84_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram100_run box27970_12_gram100_left_eq box27970_12_gram100_right_eq box27970_12_gram101_checked box27970_12_gram108_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

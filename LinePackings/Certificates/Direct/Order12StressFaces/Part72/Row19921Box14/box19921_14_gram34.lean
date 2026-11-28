module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box14.Bounds

/-! # Gram checks for row 19921 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram14_right.bind (run row19921Orientation.signs 4 0x42b1b48070b8b051))).map Grid.toRows)
private def box19921_14_gram34_run0 : Option (Grid 12) := box19921_14_gram34_run0Rows.map Grid.ofRows
private theorem box19921_14_gram34_run0_eq : (box19921_14_gram14_right.bind (run row19921Orientation.signs 4 0x42b1b48070b8b051)) = box19921_14_gram34_run0 := by decide +kernel

private theorem box19921_14_gram34_run : box19921_14_gram14_right.bind (run row19921Orientation.signs 4 0x42b1b48070b8b051) = box19921_14_gram34_run0 :=
  box19921_14_gram34_run0_eq

private def box19921_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram34_run0 0 0 3 11 (-97803126840255) false).map Grid.toRows)
private def box19921_14_gram34_left : Option (Grid 12) := box19921_14_gram34_leftRows.map Grid.ofRows
private theorem box19921_14_gram34_left_eq : splitChild? row19921Orientation.signs box19921_14_gram34_run0 0 0 3 11 (-97803126840255) false = box19921_14_gram34_left := by decide +kernel

private def box19921_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram34_run0 0 0 3 11 (-97803126840255) true).map Grid.toRows)
private def box19921_14_gram34_right : Option (Grid 12) := box19921_14_gram34_rightRows.map Grid.ofRows
private theorem box19921_14_gram34_right_eq : splitChild? row19921Orientation.signs box19921_14_gram34_run0 0 0 3 11 (-97803126840255) true = box19921_14_gram34_right := by decide +kernel

private def box19921_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram34_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_14_gram35_run0 : Option (Grid 12) := box19921_14_gram35_run0Rows.map Grid.ofRows
private theorem box19921_14_gram35_run0_eq : (box19921_14_gram34_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_14_gram35_run0 := by decide +kernel

private theorem box19921_14_gram35_run : box19921_14_gram34_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_14_gram35_run0 :=
  box19921_14_gram35_run0_eq

def box19921_14_gram35 : Tree 12 := .close 1 0xb031
private theorem box19921_14_gram35_checked : box19921_14_gram35.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram35_run (by decide +kernel)

private def box19921_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram34_right.bind (run row19921Orientation.signs 14 0x61522130321021b5b25365b22130321021b563a8a3b7a5b3b073b253))).map Grid.toRows)
private def box19921_14_gram36_run0 : Option (Grid 12) := box19921_14_gram36_run0Rows.map Grid.ofRows
private theorem box19921_14_gram36_run0_eq : (box19921_14_gram34_right.bind (run row19921Orientation.signs 14 0x61522130321021b5b25365b22130321021b563a8a3b7a5b3b073b253)) = box19921_14_gram36_run0 := by decide +kernel

private theorem box19921_14_gram36_run : box19921_14_gram34_right.bind (run row19921Orientation.signs 14 0x61522130321021b5b25365b22130321021b563a8a3b7a5b3b073b253) = box19921_14_gram36_run0 :=
  box19921_14_gram36_run0_eq

private def box19921_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram36_run0 0 0 1 11 (109873839227541) false).map Grid.toRows)
private def box19921_14_gram36_left : Option (Grid 12) := box19921_14_gram36_leftRows.map Grid.ofRows
private theorem box19921_14_gram36_left_eq : splitChild? row19921Orientation.signs box19921_14_gram36_run0 0 0 1 11 (109873839227541) false = box19921_14_gram36_left := by decide +kernel

private def box19921_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram36_run0 0 0 1 11 (109873839227541) true).map Grid.toRows)
private def box19921_14_gram36_right : Option (Grid 12) := box19921_14_gram36_rightRows.map Grid.ofRows
private theorem box19921_14_gram36_right_eq : splitChild? row19921Orientation.signs box19921_14_gram36_run0 0 0 1 11 (109873839227541) true = box19921_14_gram36_right := by decide +kernel

private def box19921_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram36_left.bind (run row19921Orientation.signs 13 0x60b161a4615264b021303210a1b521b5a1b370b3605250b1b051))).map Grid.toRows)
private def box19921_14_gram37_run0 : Option (Grid 12) := box19921_14_gram37_run0Rows.map Grid.ofRows
private theorem box19921_14_gram37_run0_eq : (box19921_14_gram36_left.bind (run row19921Orientation.signs 13 0x60b161a4615264b021303210a1b521b5a1b370b3605250b1b051)) = box19921_14_gram37_run0 := by decide +kernel

private theorem box19921_14_gram37_run : box19921_14_gram36_left.bind (run row19921Orientation.signs 13 0x60b161a4615264b021303210a1b521b5a1b370b3605250b1b051) = box19921_14_gram37_run0 :=
  box19921_14_gram37_run0_eq

private def box19921_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram37_run0 0 0 3 11 (-93187677485185) false).map Grid.toRows)
private def box19921_14_gram37_left : Option (Grid 12) := box19921_14_gram37_leftRows.map Grid.ofRows
private theorem box19921_14_gram37_left_eq : splitChild? row19921Orientation.signs box19921_14_gram37_run0 0 0 3 11 (-93187677485185) false = box19921_14_gram37_left := by decide +kernel

private def box19921_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram37_run0 0 0 3 11 (-93187677485185) true).map Grid.toRows)
private def box19921_14_gram37_right : Option (Grid 12) := box19921_14_gram37_rightRows.map Grid.ofRows
private theorem box19921_14_gram37_right_eq : splitChild? row19921Orientation.signs box19921_14_gram37_run0 0 0 3 11 (-93187677485185) true = box19921_14_gram37_right := by decide +kernel

private def box19921_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram37_left.bind (run row19921Orientation.signs 32 0xa253a543a24343a25432423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a26343a242312130321042a621b543a5a263b253a25354b163b1b4a163b02130321043a721b561a4a5b3a1b3b25364b1b4a1547161b021303210a3b721b5a1b371b3b253605253b150b1b031))).map Grid.toRows)
private def box19921_14_gram38_run0 : Option (Grid 12) := box19921_14_gram38_run0Rows.map Grid.ofRows
private theorem box19921_14_gram38_run0_eq : (box19921_14_gram37_left.bind (run row19921Orientation.signs 32 0xa253a543a24343a25432423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a26343a242312130321042a621b543a5a263b253a25354b163b1b4a163b02130321043a721b561a4a5b3a1b3b25364b1b4a1547161b021303210a3b721b5a1b371b3b253605253b150b1b031)) = box19921_14_gram38_run0 := by decide +kernel

private def box19921_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram38_run0.bind (run row19921Orientation.signs 32 0xa253a543a24343a25432423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a26343a242312130321042a6))).map Grid.toRows)
private def box19921_14_gram38_run32 : Option (Grid 12) := box19921_14_gram38_run32Rows.map Grid.ofRows
private theorem box19921_14_gram38_run32_eq : (box19921_14_gram38_run0.bind (run row19921Orientation.signs 32 0xa253a543a24343a25432423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a26343a242312130321042a6)) = box19921_14_gram38_run32 := by decide +kernel

private def box19921_14_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram38_run32.bind (run row19921Orientation.signs 9 0xa253a543a24343a254324231432121303210))).map Grid.toRows)
private def box19921_14_gram38_run64 : Option (Grid 12) := box19921_14_gram38_run64Rows.map Grid.ofRows
private theorem box19921_14_gram38_run64_eq : (box19921_14_gram38_run32.bind (run row19921Orientation.signs 9 0xa253a543a24343a254324231432121303210)) = box19921_14_gram38_run64 := by decide +kernel

private theorem box19921_14_gram38_run : box19921_14_gram37_left.bind (run row19921Orientation.signs 73 0xa253a543a24343a25432423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a26343a242312130321042a621b543a5a263b253a25354b163b1b4a163b02130321043a721b561a4a5b3a1b3b25364b1b4a1547161b021303210a3b721b5a1b371b3b253605253b150b1b031) = box19921_14_gram38_run64 :=
  run_from_eq row19921Orientation.signs 32 41 0xa253a543a24343a25432423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a26343a242312130321042a621b543a5a263b253a25354b163b1b4a163b02130321043a721b561a4a5b3a1b3b25364b1b4a1547161b021303210a3b721b5a1b371b3b253605253b150b1b031 box19921_14_gram38_run0_eq (run_from_eq row19921Orientation.signs 32 9 0xa253a543a24343a25432423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a26343a242312130321042a6 box19921_14_gram38_run32_eq (box19921_14_gram38_run64_eq))

def box19921_14_gram38 : Tree 12 := .close 73 0xa253a543a24343a25432423143212130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a263a25343a242312130321042a621a4a26343a242312130321042a621b543a5a263b253a25354b163b1b4a163b02130321043a721b561a4a5b3a1b3b25364b1b4a1547161b021303210a3b721b5a1b371b3b253605253b150b1b031
private theorem box19921_14_gram38_checked : box19921_14_gram38.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram38_run (by decide +kernel)

private def box19921_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram37_right.bind (run row19921Orientation.signs 25 0x61a42130321061b264b1b251b48061a4a1b38073b25361b263b061b021303210a3b7a1b521b587b3a5b370b3b073b25353b1))).map Grid.toRows)
private def box19921_14_gram39_run0 : Option (Grid 12) := box19921_14_gram39_run0Rows.map Grid.ofRows
private theorem box19921_14_gram39_run0_eq : (box19921_14_gram37_right.bind (run row19921Orientation.signs 25 0x61a42130321061b264b1b251b48061a4a1b38073b25361b263b061b021303210a3b7a1b521b587b3a5b370b3b073b25353b1)) = box19921_14_gram39_run0 := by decide +kernel

private theorem box19921_14_gram39_run : box19921_14_gram37_right.bind (run row19921Orientation.signs 25 0x61a42130321061b264b1b251b48061a4a1b38073b25361b263b061b021303210a3b7a1b521b587b3a5b370b3b073b25353b1) = box19921_14_gram39_run0 :=
  box19921_14_gram39_run0_eq

private def box19921_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram39_run0 0 0 1 11 (107170656661913) false).map Grid.toRows)
private def box19921_14_gram39_left : Option (Grid 12) := box19921_14_gram39_leftRows.map Grid.ofRows
private theorem box19921_14_gram39_left_eq : splitChild? row19921Orientation.signs box19921_14_gram39_run0 0 0 1 11 (107170656661913) false = box19921_14_gram39_left := by decide +kernel

private def box19921_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram39_run0 0 0 1 11 (107170656661913) true).map Grid.toRows)
private def box19921_14_gram39_right : Option (Grid 12) := box19921_14_gram39_rightRows.map Grid.ofRows
private theorem box19921_14_gram39_right_eq : splitChild? row19921Orientation.signs box19921_14_gram39_run0 0 0 1 11 (107170656661913) true = box19921_14_gram39_right := by decide +kernel

private def box19921_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram39_left.bind (run row19921Orientation.signs 32 0xb1a4b4a3b42143212130321043ba42a6a263a25343b1b42121306320321042a621b5a263b253a25360b121306320321021b561a4b25364b160b1b48021303210a1b521b561a4a5b3b25361b264b153b1b051))).map Grid.toRows)
private def box19921_14_gram40_run0 : Option (Grid 12) := box19921_14_gram40_run0Rows.map Grid.ofRows
private theorem box19921_14_gram40_run0_eq : (box19921_14_gram39_left.bind (run row19921Orientation.signs 32 0xb1a4b4a3b42143212130321043ba42a6a263a25343b1b42121306320321042a621b5a263b253a25360b121306320321021b561a4b25364b160b1b48021303210a1b521b561a4a5b3b25361b264b153b1b051)) = box19921_14_gram40_run0 := by decide +kernel

private def box19921_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram40_run0.bind (run row19921Orientation.signs 9 0xb1a4b4a3b42143212130321043ba42a6a263))).map Grid.toRows)
private def box19921_14_gram40_run32 : Option (Grid 12) := box19921_14_gram40_run32Rows.map Grid.ofRows
private theorem box19921_14_gram40_run32_eq : (box19921_14_gram40_run0.bind (run row19921Orientation.signs 9 0xb1a4b4a3b42143212130321043ba42a6a263)) = box19921_14_gram40_run32 := by decide +kernel

private theorem box19921_14_gram40_run : box19921_14_gram39_left.bind (run row19921Orientation.signs 41 0xb1a4b4a3b42143212130321043ba42a6a263a25343b1b42121306320321042a621b5a263b253a25360b121306320321021b561a4b25364b160b1b48021303210a1b521b561a4a5b3b25361b264b153b1b051) = box19921_14_gram40_run32 :=
  run_from_eq row19921Orientation.signs 32 9 0xb1a4b4a3b42143212130321043ba42a6a263a25343b1b42121306320321042a621b5a263b253a25360b121306320321021b561a4b25364b160b1b48021303210a1b521b561a4a5b3b25361b264b153b1b051 box19921_14_gram40_run0_eq (box19921_14_gram40_run32_eq)

def box19921_14_gram40 : Tree 12 := .close 41 0xb1a4b4a3b42143212130321043ba42a6a263a25343b1b42121306320321042a621b5a263b253a25360b121306320321021b561a4b25364b160b1b48021303210a1b521b561a4a5b3b25361b264b153b1b051
private theorem box19921_14_gram40_checked : box19921_14_gram40.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram40_run (by decide +kernel)

private def box19921_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram39_right.bind (run row19921Orientation.signs 32 0xa253a543a243543254b1423143212130321043ba42a6a263b42121306320321042a621b5a263b253a25364b160b121306320321021b561a4b25360b1b4a1a1b561a4a5b3a1b364b153b1))).map Grid.toRows)
private def box19921_14_gram41_run0 : Option (Grid 12) := box19921_14_gram41_run0Rows.map Grid.ofRows
private theorem box19921_14_gram41_run0_eq : (box19921_14_gram39_right.bind (run row19921Orientation.signs 32 0xa253a543a243543254b1423143212130321043ba42a6a263b42121306320321042a621b5a263b253a25364b160b121306320321021b561a4b25360b1b4a1a1b561a4a5b3a1b364b153b1)) = box19921_14_gram41_run0 := by decide +kernel

private def box19921_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram41_run0.bind (run row19921Orientation.signs 5 0xa253a543a243543254b1))).map Grid.toRows)
private def box19921_14_gram41_run32 : Option (Grid 12) := box19921_14_gram41_run32Rows.map Grid.ofRows
private theorem box19921_14_gram41_run32_eq : (box19921_14_gram41_run0.bind (run row19921Orientation.signs 5 0xa253a543a243543254b1)) = box19921_14_gram41_run32 := by decide +kernel

private theorem box19921_14_gram41_run : box19921_14_gram39_right.bind (run row19921Orientation.signs 37 0xa253a543a243543254b1423143212130321043ba42a6a263b42121306320321042a621b5a263b253a25364b160b121306320321021b561a4b25360b1b4a1a1b561a4a5b3a1b364b153b1) = box19921_14_gram41_run32 :=
  run_from_eq row19921Orientation.signs 32 5 0xa253a543a243543254b1423143212130321043ba42a6a263b42121306320321042a621b5a263b253a25364b160b121306320321021b561a4b25360b1b4a1a1b561a4a5b3a1b364b153b1 box19921_14_gram41_run0_eq (box19921_14_gram41_run32_eq)

def box19921_14_gram41 : Tree 12 := .close 37 0xa253a543a243543254b1423143212130321043ba42a6a263b42121306320321042a621b5a263b253a25364b160b121306320321021b561a4b25360b1b4a1a1b561a4a5b3a1b364b153b1
private theorem box19921_14_gram41_checked : box19921_14_gram41.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram41_run (by decide +kernel)

def box19921_14_gram39 : Tree 12 := .split 25 0x61a42130321061b264b1b251b48061a4a1b38073b25361b263b061b021303210a3b7a1b521b587b3a5b370b3b073b25353b1 1 11 (107170656661913) box19921_14_gram40 box19921_14_gram41
private theorem box19921_14_gram39_checked : box19921_14_gram39.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram39_run box19921_14_gram39_left_eq box19921_14_gram39_right_eq box19921_14_gram40_checked box19921_14_gram41_checked

def box19921_14_gram37 : Tree 12 := .split 13 0x60b161a4615264b021303210a1b521b5a1b370b3605250b1b051 3 11 (-93187677485185) box19921_14_gram38 box19921_14_gram39
private theorem box19921_14_gram37_checked : box19921_14_gram37.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box19921_14_gram37_run box19921_14_gram37_left_eq box19921_14_gram37_right_eq box19921_14_gram38_checked box19921_14_gram39_checked

private def box19921_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram36_right.bind (run row19921Orientation.signs 19 0xa26364b163b161a464b1b4a163b061b0321021b561a4a5b3a1b3b253605253b150b1b051b031))).map Grid.toRows)
private def box19921_14_gram42_run0 : Option (Grid 12) := box19921_14_gram42_run0Rows.map Grid.ofRows
private theorem box19921_14_gram42_run0_eq : (box19921_14_gram36_right.bind (run row19921Orientation.signs 19 0xa26364b163b161a464b1b4a163b061b0321021b561a4a5b3a1b3b253605253b150b1b051b031)) = box19921_14_gram42_run0 := by decide +kernel

private theorem box19921_14_gram42_run : box19921_14_gram36_right.bind (run row19921Orientation.signs 19 0xa26364b163b161a464b1b4a163b061b0321021b561a4a5b3a1b3b253605253b150b1b051b031) = box19921_14_gram42_run0 :=
  box19921_14_gram42_run0_eq

private def box19921_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram42_run0 0 0 3 11 (-93187677485185) false).map Grid.toRows)
private def box19921_14_gram42_left : Option (Grid 12) := box19921_14_gram42_leftRows.map Grid.ofRows
private theorem box19921_14_gram42_left_eq : splitChild? row19921Orientation.signs box19921_14_gram42_run0 0 0 3 11 (-93187677485185) false = box19921_14_gram42_left := by decide +kernel

private def box19921_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_14_gram42_run0 0 0 3 11 (-93187677485185) true).map Grid.toRows)
private def box19921_14_gram42_right : Option (Grid 12) := box19921_14_gram42_rightRows.map Grid.ofRows
private theorem box19921_14_gram42_right_eq : splitChild? row19921Orientation.signs box19921_14_gram42_run0 0 0 3 11 (-93187677485185) true = box19921_14_gram42_right := by decide +kernel

private def box19921_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram42_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_14_gram43_run0 : Option (Grid 12) := box19921_14_gram43_run0Rows.map Grid.ofRows
private theorem box19921_14_gram43_run0_eq : (box19921_14_gram42_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_14_gram43_run0 := by decide +kernel

private theorem box19921_14_gram43_run : box19921_14_gram42_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_14_gram43_run0 :=
  box19921_14_gram43_run0_eq

def box19921_14_gram43 : Tree 12 := .close 1 0xb031
private theorem box19921_14_gram43_checked : box19921_14_gram43.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box19921_14_gram43_run (by decide +kernel)

private def box19921_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_14_gram42_right.bind (run row19921Orientation.signs 28 0xa24343a242b1b4a143212130321043a742a621a4a1b3a263b253a25363b142b1b4a121303210a3b742a621b561a4a5b3a1b3b253a25353b1))).map Grid.toRows)
private def box19921_14_gram44_run0 : Option (Grid 12) := box19921_14_gram44_run0Rows.map Grid.ofRows
private theorem box19921_14_gram44_run0_eq : (box19921_14_gram42_right.bind (run row19921Orientation.signs 28 0xa24343a242b1b4a143212130321043a742a621a4a1b3a263b253a25363b142b1b4a121303210a3b742a621b561a4a5b3a1b3b253a25353b1)) = box19921_14_gram44_run0 := by decide +kernel

private theorem box19921_14_gram44_run : box19921_14_gram42_right.bind (run row19921Orientation.signs 28 0xa24343a242b1b4a143212130321043a742a621a4a1b3a263b253a25363b142b1b4a121303210a3b742a621b561a4a5b3a1b3b253a25353b1) = box19921_14_gram44_run0 :=
  box19921_14_gram44_run0_eq

def box19921_14_gram44 : Tree 12 := .close 28 0xa24343a242b1b4a143212130321043a742a621a4a1b3a263b253a25363b142b1b4a121303210a3b742a621b561a4a5b3a1b3b253a25353b1
private theorem box19921_14_gram44_checked : box19921_14_gram44.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box19921_14_gram44_run (by decide +kernel)

def box19921_14_gram42 : Tree 12 := .split 19 0xa26364b163b161a464b1b4a163b061b0321021b561a4a5b3a1b3b253605253b150b1b051b031 3 11 (-93187677485185) box19921_14_gram43 box19921_14_gram44
private theorem box19921_14_gram42_checked : box19921_14_gram42.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram42_run box19921_14_gram42_left_eq box19921_14_gram42_right_eq box19921_14_gram43_checked box19921_14_gram44_checked

def box19921_14_gram36 : Tree 12 := .split 14 0x61522130321021b5b25365b22130321021b563a8a3b7a5b3b073b253 1 11 (109873839227541) box19921_14_gram37 box19921_14_gram42
private theorem box19921_14_gram36_checked : box19921_14_gram36.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram36_run box19921_14_gram36_left_eq box19921_14_gram36_right_eq box19921_14_gram37_checked box19921_14_gram42_checked

def box19921_14_gram34 : Tree 12 := .split 4 0x42b1b48070b8b051 3 11 (-97803126840255) box19921_14_gram35 box19921_14_gram36
theorem box19921_14_gram34_checked : box19921_14_gram34.checkToFrom row19921Orientation.signs (fun _ => false) box19921_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box19921_14_gram34_run box19921_14_gram34_left_eq box19921_14_gram34_right_eq box19921_14_gram35_checked box19921_14_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

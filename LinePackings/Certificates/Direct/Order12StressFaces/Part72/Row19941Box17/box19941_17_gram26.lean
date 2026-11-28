module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

/-! # Gram checks for row 19941 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_17_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram12_right.bind (run row19941Orientation.signs 7 0x7183b073708181b3b652b251b731))).map Grid.toRows)
private def box19941_17_gram26_run0 : Option (Grid 12) := box19941_17_gram26_run0Rows.map Grid.ofRows
private theorem box19941_17_gram26_run0_eq : (box19941_17_gram12_right.bind (run row19941Orientation.signs 7 0x7183b073708181b3b652b251b731)) = box19941_17_gram26_run0 := by decide +kernel

private theorem box19941_17_gram26_run : box19941_17_gram12_right.bind (run row19941Orientation.signs 7 0x7183b073708181b3b652b251b731) = box19941_17_gram26_run0 :=
  box19941_17_gram26_run0_eq

private def box19941_17_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram26_run0 0 0 4 11 (45816331701842) false).map Grid.toRows)
private def box19941_17_gram26_left : Option (Grid 12) := box19941_17_gram26_leftRows.map Grid.ofRows
private theorem box19941_17_gram26_left_eq : splitChild? row19941Orientation.signs box19941_17_gram26_run0 0 0 4 11 (45816331701842) false = box19941_17_gram26_left := by decide +kernel

private def box19941_17_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram26_run0 0 0 4 11 (45816331701842) true).map Grid.toRows)
private def box19941_17_gram26_right : Option (Grid 12) := box19941_17_gram26_rightRows.map Grid.ofRows
private theorem box19941_17_gram26_right_eq : splitChild? row19941Orientation.signs box19941_17_gram26_run0 0 0 4 11 (45816331701842) true = box19941_17_gram26_right := by decide +kernel

private theorem box19941_17_gram27_run : box19941_17_gram26_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram26_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram26_left

private def box19941_17_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram26_left 0 0 1 11 (57337508458918) false).map Grid.toRows)
private def box19941_17_gram27_left : Option (Grid 12) := box19941_17_gram27_leftRows.map Grid.ofRows
private theorem box19941_17_gram27_left_eq : splitChild? row19941Orientation.signs box19941_17_gram26_left 0 0 1 11 (57337508458918) false = box19941_17_gram27_left := by decide +kernel

private def box19941_17_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram26_left 0 0 1 11 (57337508458918) true).map Grid.toRows)
private def box19941_17_gram27_right : Option (Grid 12) := box19941_17_gram27_rightRows.map Grid.ofRows
private theorem box19941_17_gram27_right_eq : splitChild? row19941Orientation.signs box19941_17_gram26_left 0 0 1 11 (57337508458918) true = box19941_17_gram27_right := by decide +kernel

private def box19941_17_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram27_left.bind (run row19941Orientation.signs 13 0x65b270b1b671612060b4b073b65270b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_17_gram28_run0 : Option (Grid 12) := box19941_17_gram28_run0Rows.map Grid.ofRows
private theorem box19941_17_gram28_run0_eq : (box19941_17_gram27_left.bind (run row19941Orientation.signs 13 0x65b270b1b671612060b4b073b65270b140b1b671b251b731b031)) = box19941_17_gram28_run0 := by decide +kernel

private theorem box19941_17_gram28_run : box19941_17_gram27_left.bind (run row19941Orientation.signs 13 0x65b270b1b671612060b4b073b65270b140b1b671b251b731b031) = box19941_17_gram28_run0 :=
  box19941_17_gram28_run0_eq

private def box19941_17_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram28_run0 0 0 3 11 (-149506922515528) false).map Grid.toRows)
private def box19941_17_gram28_left : Option (Grid 12) := box19941_17_gram28_leftRows.map Grid.ofRows
private theorem box19941_17_gram28_left_eq : splitChild? row19941Orientation.signs box19941_17_gram28_run0 0 0 3 11 (-149506922515528) false = box19941_17_gram28_left := by decide +kernel

private def box19941_17_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram28_run0 0 0 3 11 (-149506922515528) true).map Grid.toRows)
private def box19941_17_gram28_right : Option (Grid 12) := box19941_17_gram28_rightRows.map Grid.ofRows
private theorem box19941_17_gram28_right_eq : splitChild? row19941Orientation.signs box19941_17_gram28_run0 0 0 3 11 (-149506922515528) true = box19941_17_gram28_right := by decide +kernel

private def box19941_17_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram28_left.bind (run row19941Orientation.signs 14 0x21535362213032106375215353627531213032102153653263b153b1))).map Grid.toRows)
private def box19941_17_gram29_run0 : Option (Grid 12) := box19941_17_gram29_run0Rows.map Grid.ofRows
private theorem box19941_17_gram29_run0_eq : (box19941_17_gram28_left.bind (run row19941Orientation.signs 14 0x21535362213032106375215353627531213032102153653263b153b1)) = box19941_17_gram29_run0 := by decide +kernel

private theorem box19941_17_gram29_run : box19941_17_gram28_left.bind (run row19941Orientation.signs 14 0x21535362213032106375215353627531213032102153653263b153b1) = box19941_17_gram29_run0 :=
  box19941_17_gram29_run0_eq

def box19941_17_gram29 : Tree 12 := .close 14 0x21535362213032106375215353627531213032102153653263b153b1
private theorem box19941_17_gram29_checked : box19941_17_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram28_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram29_run (by decide +kernel)

private def box19941_17_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram28_right.bind (run row19941Orientation.signs 21 0xb671612061b460b464b1b671612060b4b671612060b4718381736052653250b140b163b887b381b3b073))).map Grid.toRows)
private def box19941_17_gram30_run0 : Option (Grid 12) := box19941_17_gram30_run0Rows.map Grid.ofRows
private theorem box19941_17_gram30_run0_eq : (box19941_17_gram28_right.bind (run row19941Orientation.signs 21 0xb671612061b460b464b1b671612060b4b671612060b4718381736052653250b140b163b887b381b3b073)) = box19941_17_gram30_run0 := by decide +kernel

private theorem box19941_17_gram30_run : box19941_17_gram28_right.bind (run row19941Orientation.signs 21 0xb671612061b460b464b1b671612060b4b671612060b4718381736052653250b140b163b887b381b3b073) = box19941_17_gram30_run0 :=
  box19941_17_gram30_run0_eq

private def box19941_17_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram30_run0 0 0 4 11 (34295154944766) false).map Grid.toRows)
private def box19941_17_gram30_left : Option (Grid 12) := box19941_17_gram30_leftRows.map Grid.ofRows
private theorem box19941_17_gram30_left_eq : splitChild? row19941Orientation.signs box19941_17_gram30_run0 0 0 4 11 (34295154944766) false = box19941_17_gram30_left := by decide +kernel

private def box19941_17_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram30_run0 0 0 4 11 (34295154944766) true).map Grid.toRows)
private def box19941_17_gram30_right : Option (Grid 12) := box19941_17_gram30_rightRows.map Grid.ofRows
private theorem box19941_17_gram30_right_eq : splitChild? row19941Orientation.signs box19941_17_gram30_run0 0 0 4 11 (34295154944766) true = box19941_17_gram30_right := by decide +kernel

private def box19941_17_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram30_left.bind (run row19941Orientation.signs 5 0x61b4612060b4918484b0))).map Grid.toRows)
private def box19941_17_gram31_run0 : Option (Grid 12) := box19941_17_gram31_run0Rows.map Grid.ofRows
private theorem box19941_17_gram31_run0_eq : (box19941_17_gram30_left.bind (run row19941Orientation.signs 5 0x61b4612060b4918484b0)) = box19941_17_gram31_run0 := by decide +kernel

private theorem box19941_17_gram31_run : box19941_17_gram30_left.bind (run row19941Orientation.signs 5 0x61b4612060b4918484b0) = box19941_17_gram31_run0 :=
  box19941_17_gram31_run0_eq

private def box19941_17_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram31_run0 0 0 1 11 (51576920080380) false).map Grid.toRows)
private def box19941_17_gram31_left : Option (Grid 12) := box19941_17_gram31_leftRows.map Grid.ofRows
private theorem box19941_17_gram31_left_eq : splitChild? row19941Orientation.signs box19941_17_gram31_run0 0 0 1 11 (51576920080380) false = box19941_17_gram31_left := by decide +kernel

private def box19941_17_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram31_run0 0 0 1 11 (51576920080380) true).map Grid.toRows)
private def box19941_17_gram31_right : Option (Grid 12) := box19941_17_gram31_rightRows.map Grid.ofRows
private theorem box19941_17_gram31_right_eq : splitChild? row19941Orientation.signs box19941_17_gram31_run0 0 0 1 11 (51576920080380) true = box19941_17_gram31_right := by decide +kernel

private def box19941_17_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram31_left.bind (run row19941Orientation.signs 20 0x813080949062923193b860b49184b964904184b064b0b6808694b652605264b150b140b1b251b031))).map Grid.toRows)
private def box19941_17_gram32_run0 : Option (Grid 12) := box19941_17_gram32_run0Rows.map Grid.ofRows
private theorem box19941_17_gram32_run0_eq : (box19941_17_gram31_left.bind (run row19941Orientation.signs 20 0x813080949062923193b860b49184b964904184b064b0b6808694b652605264b150b140b1b251b031)) = box19941_17_gram32_run0 := by decide +kernel

private theorem box19941_17_gram32_run : box19941_17_gram31_left.bind (run row19941Orientation.signs 20 0x813080949062923193b860b49184b964904184b064b0b6808694b652605264b150b140b1b251b031) = box19941_17_gram32_run0 :=
  box19941_17_gram32_run0_eq

def box19941_17_gram32 : Tree 12 := .close 20 0x813080949062923193b860b49184b964904184b064b0b6808694b652605264b150b140b1b251b031
private theorem box19941_17_gram32_checked : box19941_17_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram31_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram32_run (by decide +kernel)

private def box19941_17_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram31_right.bind (run row19941Orientation.signs 32 0x4098809480a39062a0b140b1b051a051923184b084902130321060b491849084b054a8b3215390625062b6526052b671b251a3419231903184b0213061203210a5b4a1b460b4918481b3b0732153b65254b153b143b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_17_gram33_run0 : Option (Grid 12) := box19941_17_gram33_run0Rows.map Grid.ofRows
private theorem box19941_17_gram33_run0_eq : (box19941_17_gram31_right.bind (run row19941Orientation.signs 32 0x4098809480a39062a0b140b1b051a051923184b084902130321060b491849084b054a8b3215390625062b6526052b671b251a3419231903184b0213061203210a5b4a1b460b4918481b3b0732153b65254b153b143b150b140b1b671b251b731b031)) = box19941_17_gram33_run0 := by decide +kernel

private def box19941_17_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram33_run0.bind (run row19941Orientation.signs 17 0x4098809480a39062a0b140b1b051a051923184b084902130321060b491849084b054))).map Grid.toRows)
private def box19941_17_gram33_run32 : Option (Grid 12) := box19941_17_gram33_run32Rows.map Grid.ofRows
private theorem box19941_17_gram33_run32_eq : (box19941_17_gram33_run0.bind (run row19941Orientation.signs 17 0x4098809480a39062a0b140b1b051a051923184b084902130321060b491849084b054)) = box19941_17_gram33_run32 := by decide +kernel

private theorem box19941_17_gram33_run : box19941_17_gram31_right.bind (run row19941Orientation.signs 49 0x4098809480a39062a0b140b1b051a051923184b084902130321060b491849084b054a8b3215390625062b6526052b671b251a3419231903184b0213061203210a5b4a1b460b4918481b3b0732153b65254b153b143b150b140b1b671b251b731b031) = box19941_17_gram33_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x4098809480a39062a0b140b1b051a051923184b084902130321060b491849084b054a8b3215390625062b6526052b671b251a3419231903184b0213061203210a5b4a1b460b4918481b3b0732153b65254b153b143b150b140b1b671b251b731b031 box19941_17_gram33_run0_eq (box19941_17_gram33_run32_eq)

def box19941_17_gram33 : Tree 12 := .close 49 0x4098809480a39062a0b140b1b051a051923184b084902130321060b491849084b054a8b3215390625062b6526052b671b251a3419231903184b0213061203210a5b4a1b460b4918481b3b0732153b65254b153b143b150b140b1b671b251b731b031
private theorem box19941_17_gram33_checked : box19941_17_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram31_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram33_run (by decide +kernel)

def box19941_17_gram31 : Tree 12 := .split 5 0x61b4612060b4918484b0 1 11 (51576920080380) box19941_17_gram32 box19941_17_gram33
private theorem box19941_17_gram31_checked : box19941_17_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram30_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram31_run box19941_17_gram31_left_eq box19941_17_gram31_right_eq box19941_17_gram32_checked box19941_17_gram33_checked

private def box19941_17_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram30_right.bind (run row19941Orientation.signs 32 0xb26560b49184908490625062b051923184b0b680652060b486949184506264b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b48694506264b1b051903184b0b680612061b460b486949184506264b1b05184b0b680612061b460b48694506264b1b051b680612061b460b48694506264b1b680612061b460b4869464b1b680612061b460b4869464b1b680612061b460b4869464b184b0b680612061b460b4869464b140b184b0))).map Grid.toRows)
private def box19941_17_gram34_run0 : Option (Grid 12) := box19941_17_gram34_run0Rows.map Grid.ofRows
private theorem box19941_17_gram34_run0_eq : (box19941_17_gram30_right.bind (run row19941Orientation.signs 32 0xb26560b49184908490625062b051923184b0b680652060b486949184506264b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b48694506264b1b051903184b0b680612061b460b486949184506264b1b05184b0b680612061b460b48694506264b1b051b680612061b460b48694506264b1b680612061b460b4869464b1b680612061b460b4869464b1b680612061b460b4869464b184b0b680612061b460b4869464b140b184b0)) = box19941_17_gram34_run0 := by decide +kernel

private def box19941_17_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram34_run0.bind (run row19941Orientation.signs 32 0xb26560b49184908490625062b051923184b0b680652060b486949184506264b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b48694506264b1b051903184b0b680612061b460b486949184506264b1b05184b0b680612061b460b48694506264b1b051b6806120))).map Grid.toRows)
private def box19941_17_gram34_run32 : Option (Grid 12) := box19941_17_gram34_run32Rows.map Grid.ofRows
private theorem box19941_17_gram34_run32_eq : (box19941_17_gram34_run0.bind (run row19941Orientation.signs 32 0xb26560b49184908490625062b051923184b0b680652060b486949184506264b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b48694506264b1b051903184b0b680612061b460b486949184506264b1b05184b0b680612061b460b48694506264b1b051b6806120)) = box19941_17_gram34_run32 := by decide +kernel

private def box19941_17_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram34_run32.bind (run row19941Orientation.signs 32 0xb26560b49184908490625062b051923184b0b680652060b486949184506264b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b48694506264b1))).map Grid.toRows)
private def box19941_17_gram34_run64 : Option (Grid 12) := box19941_17_gram34_run64Rows.map Grid.ofRows
private theorem box19941_17_gram34_run64_eq : (box19941_17_gram34_run32.bind (run row19941Orientation.signs 32 0xb26560b49184908490625062b051923184b0b680652060b486949184506264b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b48694506264b1)) = box19941_17_gram34_run64 := by decide +kernel

private def box19941_17_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram34_run64.bind (run row19941Orientation.signs 2 0xb26560b4))).map Grid.toRows)
private def box19941_17_gram34_run96 : Option (Grid 12) := box19941_17_gram34_run96Rows.map Grid.ofRows
private theorem box19941_17_gram34_run96_eq : (box19941_17_gram34_run64.bind (run row19941Orientation.signs 2 0xb26560b4)) = box19941_17_gram34_run96 := by decide +kernel

private theorem box19941_17_gram34_run : box19941_17_gram30_right.bind (run row19941Orientation.signs 98 0xb26560b49184908490625062b051923184b0b680652060b486949184506264b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b48694506264b1b051903184b0b680612061b460b486949184506264b1b05184b0b680612061b460b48694506264b1b051b680612061b460b48694506264b1b680612061b460b4869464b1b680612061b460b4869464b1b680612061b460b4869464b184b0b680612061b460b4869464b140b184b0) = box19941_17_gram34_run96 :=
  run_from_eq row19941Orientation.signs 32 66 0xb26560b49184908490625062b051923184b0b680652060b486949184506264b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b48694506264b1b051903184b0b680612061b460b486949184506264b1b05184b0b680612061b460b48694506264b1b051b680612061b460b48694506264b1b680612061b460b4869464b1b680612061b460b4869464b1b680612061b460b4869464b184b0b680612061b460b4869464b140b184b0 box19941_17_gram34_run0_eq (run_from_eq row19941Orientation.signs 32 34 0xb26560b49184908490625062b051923184b0b680652060b486949184506264b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b48694506264b1b051903184b0b680612061b460b486949184506264b1b05184b0b680612061b460b48694506264b1b051b6806120 box19941_17_gram34_run32_eq (run_from_eq row19941Orientation.signs 32 2 0xb26560b49184908490625062b051923184b0b680652060b486949184506264b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b48694506264b1 box19941_17_gram34_run64_eq (box19941_17_gram34_run96_eq)))

private def box19941_17_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram34_run96 0 0 1 11 (51576920080380) false).map Grid.toRows)
private def box19941_17_gram34_left : Option (Grid 12) := box19941_17_gram34_leftRows.map Grid.ofRows
private theorem box19941_17_gram34_left_eq : splitChild? row19941Orientation.signs box19941_17_gram34_run96 0 0 1 11 (51576920080380) false = box19941_17_gram34_left := by decide +kernel

private def box19941_17_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram34_run96 0 0 1 11 (51576920080380) true).map Grid.toRows)
private def box19941_17_gram34_right : Option (Grid 12) := box19941_17_gram34_rightRows.map Grid.ofRows
private theorem box19941_17_gram34_right_eq : splitChild? row19941Orientation.signs box19941_17_gram34_run96 0 0 1 11 (51576920080380) true = box19941_17_gram34_right := by decide +kernel

private def box19941_17_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram34_left.bind (run row19941Orientation.signs 9 0x813080949062605292b150b140b1b251b940))).map Grid.toRows)
private def box19941_17_gram35_run0 : Option (Grid 12) := box19941_17_gram35_run0Rows.map Grid.ofRows
private theorem box19941_17_gram35_run0_eq : (box19941_17_gram34_left.bind (run row19941Orientation.signs 9 0x813080949062605292b150b140b1b251b940)) = box19941_17_gram35_run0 := by decide +kernel

private theorem box19941_17_gram35_run : box19941_17_gram34_left.bind (run row19941Orientation.signs 9 0x813080949062605292b150b140b1b251b940) = box19941_17_gram35_run0 :=
  box19941_17_gram35_run0_eq

def box19941_17_gram35 : Tree 12 := .close 9 0x813080949062605292b150b140b1b251b940
private theorem box19941_17_gram35_checked : box19941_17_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram34_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram35_run (by decide +kernel)

private def box19941_17_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram34_right.bind (run row19941Orientation.signs 16 0xb84184908130809480b3b0739062605292b150b140b1b251b051b73184b0b940))).map Grid.toRows)
private def box19941_17_gram36_run0 : Option (Grid 12) := box19941_17_gram36_run0Rows.map Grid.ofRows
private theorem box19941_17_gram36_run0_eq : (box19941_17_gram34_right.bind (run row19941Orientation.signs 16 0xb84184908130809480b3b0739062605292b150b140b1b251b051b73184b0b940)) = box19941_17_gram36_run0 := by decide +kernel

private theorem box19941_17_gram36_run : box19941_17_gram34_right.bind (run row19941Orientation.signs 16 0xb84184908130809480b3b0739062605292b150b140b1b251b051b73184b0b940) = box19941_17_gram36_run0 :=
  box19941_17_gram36_run0_eq

def box19941_17_gram36 : Tree 12 := .close 16 0xb84184908130809480b3b0739062605292b150b140b1b251b051b73184b0b940
private theorem box19941_17_gram36_checked : box19941_17_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram34_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram36_run (by decide +kernel)

def box19941_17_gram34 : Tree 12 := .split 98 0xb26560b49184908490625062b051923184b0b680652060b486949184506264b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b48694506264b1b051903184b0b680612061b460b486949184506264b1b05184b0b680612061b460b48694506264b1b051b680612061b460b48694506264b1b680612061b460b4869464b1b680612061b460b4869464b1b680612061b460b4869464b184b0b680612061b460b4869464b140b184b0 1 11 (51576920080380) box19941_17_gram35 box19941_17_gram36
private theorem box19941_17_gram34_checked : box19941_17_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram30_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram34_run box19941_17_gram34_left_eq box19941_17_gram34_right_eq box19941_17_gram35_checked box19941_17_gram36_checked

def box19941_17_gram30 : Tree 12 := .split 21 0xb671612061b460b464b1b671612060b4b671612060b4718381736052653250b140b163b887b381b3b073 4 11 (34295154944766) box19941_17_gram31 box19941_17_gram34
private theorem box19941_17_gram30_checked : box19941_17_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram28_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram30_run box19941_17_gram30_left_eq box19941_17_gram30_right_eq box19941_17_gram31_checked box19941_17_gram34_checked

def box19941_17_gram28 : Tree 12 := .split 13 0x65b270b1b671612060b4b073b65270b140b1b671b251b731b031 3 11 (-149506922515528) box19941_17_gram29 box19941_17_gram30
private theorem box19941_17_gram28_checked : box19941_17_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram27_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram28_run box19941_17_gram28_left_eq box19941_17_gram28_right_eq box19941_17_gram29_checked box19941_17_gram30_checked

private def box19941_17_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram27_right.bind (run row19941Orientation.signs 32 0x61b460b4918487b381b371838173b0732153b6526052653250b140b1b251b34184b064b043b0213063203210b073215340b1b34143b03210b0732153b34143b040b187b381b3b07353b170b1b671b341b731b031))).map Grid.toRows)
private def box19941_17_gram37_run0 : Option (Grid 12) := box19941_17_gram37_run0Rows.map Grid.ofRows
private theorem box19941_17_gram37_run0_eq : (box19941_17_gram27_right.bind (run row19941Orientation.signs 32 0x61b460b4918487b381b371838173b0732153b6526052653250b140b1b251b34184b064b043b0213063203210b073215340b1b34143b03210b0732153b34143b040b187b381b3b07353b170b1b671b341b731b031)) = box19941_17_gram37_run0 := by decide +kernel

private def box19941_17_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram37_run0.bind (run row19941Orientation.signs 10 0x61b460b4918487b381b371838173b0732153b652))).map Grid.toRows)
private def box19941_17_gram37_run32 : Option (Grid 12) := box19941_17_gram37_run32Rows.map Grid.ofRows
private theorem box19941_17_gram37_run32_eq : (box19941_17_gram37_run0.bind (run row19941Orientation.signs 10 0x61b460b4918487b381b371838173b0732153b652)) = box19941_17_gram37_run32 := by decide +kernel

private theorem box19941_17_gram37_run : box19941_17_gram27_right.bind (run row19941Orientation.signs 42 0x61b460b4918487b381b371838173b0732153b6526052653250b140b1b251b34184b064b043b0213063203210b073215340b1b34143b03210b0732153b34143b040b187b381b3b07353b170b1b671b341b731b031) = box19941_17_gram37_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x61b460b4918487b381b371838173b0732153b6526052653250b140b1b251b34184b064b043b0213063203210b073215340b1b34143b03210b0732153b34143b040b187b381b3b07353b170b1b671b341b731b031 box19941_17_gram37_run0_eq (box19941_17_gram37_run32_eq)

private def box19941_17_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram37_run32 0 0 4 11 (34295154944766) false).map Grid.toRows)
private def box19941_17_gram37_left : Option (Grid 12) := box19941_17_gram37_leftRows.map Grid.ofRows
private theorem box19941_17_gram37_left_eq : splitChild? row19941Orientation.signs box19941_17_gram37_run32 0 0 4 11 (34295154944766) false = box19941_17_gram37_left := by decide +kernel

private def box19941_17_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram37_run32 0 0 4 11 (34295154944766) true).map Grid.toRows)
private def box19941_17_gram37_right : Option (Grid 12) := box19941_17_gram37_rightRows.map Grid.ofRows
private theorem box19941_17_gram37_right_eq : splitChild? row19941Orientation.signs box19941_17_gram37_run32 0 0 4 11 (34295154944766) true = box19941_17_gram37_right := by decide +kernel

private def box19941_17_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram37_left.bind (run row19941Orientation.signs 23 0x8094906292b18490b980b940b26560b491849084906240b1b671923184b064b09184b07340b1b341903184b043b0))).map Grid.toRows)
private def box19941_17_gram38_run0 : Option (Grid 12) := box19941_17_gram38_run0Rows.map Grid.ofRows
private theorem box19941_17_gram38_run0_eq : (box19941_17_gram37_left.bind (run row19941Orientation.signs 23 0x8094906292b18490b980b940b26560b491849084906240b1b671923184b064b09184b07340b1b341903184b043b0)) = box19941_17_gram38_run0 := by decide +kernel

private theorem box19941_17_gram38_run : box19941_17_gram37_left.bind (run row19941Orientation.signs 23 0x8094906292b18490b980b940b26560b491849084906240b1b671923184b064b09184b07340b1b341903184b043b0) = box19941_17_gram38_run0 :=
  box19941_17_gram38_run0_eq

def box19941_17_gram38 : Tree 12 := .close 23 0x8094906292b18490b980b940b26560b491849084906240b1b671923184b064b09184b07340b1b341903184b043b0
private theorem box19941_17_gram38_checked : box19941_17_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram37_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram38_run (by decide +kernel)

private def box19941_17_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram37_right.bind (run row19941Orientation.signs 32 0x80318130809481739062605250b140b19231803184b02130321060b4918487b381b38173b0732153b65264b140b1b671b251b341903184b043b0213061203210))).map Grid.toRows)
private def box19941_17_gram39_run0 : Option (Grid 12) := box19941_17_gram39_run0Rows.map Grid.ofRows
private theorem box19941_17_gram39_run0_eq : (box19941_17_gram37_right.bind (run row19941Orientation.signs 32 0x80318130809481739062605250b140b19231803184b02130321060b4918487b381b38173b0732153b65264b140b1b671b251b341903184b043b0213061203210)) = box19941_17_gram39_run0 := by decide +kernel

private theorem box19941_17_gram39_run : box19941_17_gram37_right.bind (run row19941Orientation.signs 32 0x80318130809481739062605250b140b19231803184b02130321060b4918487b381b38173b0732153b65264b140b1b671b251b341903184b043b0213061203210) = box19941_17_gram39_run0 :=
  box19941_17_gram39_run0_eq

def box19941_17_gram39 : Tree 12 := .close 32 0x80318130809481739062605250b140b19231803184b02130321060b4918487b381b38173b0732153b65264b140b1b671b251b341903184b043b0213061203210
private theorem box19941_17_gram39_checked : box19941_17_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram37_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram39_run (by decide +kernel)

def box19941_17_gram37 : Tree 12 := .split 42 0x61b460b4918487b381b371838173b0732153b6526052653250b140b1b251b34184b064b043b0213063203210b073215340b1b34143b03210b0732153b34143b040b187b381b3b07353b170b1b671b341b731b031 4 11 (34295154944766) box19941_17_gram38 box19941_17_gram39
private theorem box19941_17_gram37_checked : box19941_17_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram27_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram37_run box19941_17_gram37_left_eq box19941_17_gram37_right_eq box19941_17_gram38_checked box19941_17_gram39_checked

def box19941_17_gram27 : Tree 12 := .split 0 0x0 1 11 (57337508458918) box19941_17_gram28 box19941_17_gram37
private theorem box19941_17_gram27_checked : box19941_17_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram26_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram27_run box19941_17_gram27_left_eq box19941_17_gram27_right_eq box19941_17_gram28_checked box19941_17_gram37_checked

private def box19941_17_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram26_right.bind (run row19941Orientation.signs 7 0x61b4b07364b1b671703171baa1b4))).map Grid.toRows)
private def box19941_17_gram40_run0 : Option (Grid 12) := box19941_17_gram40_run0Rows.map Grid.ofRows
private theorem box19941_17_gram40_run0_eq : (box19941_17_gram26_right.bind (run row19941Orientation.signs 7 0x61b4b07364b1b671703171baa1b4)) = box19941_17_gram40_run0 := by decide +kernel

private theorem box19941_17_gram40_run : box19941_17_gram26_right.bind (run row19941Orientation.signs 7 0x61b4b07364b1b671703171baa1b4) = box19941_17_gram40_run0 :=
  box19941_17_gram40_run0_eq

private def box19941_17_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram40_run0 0 0 1 11 (57337508458918) false).map Grid.toRows)
private def box19941_17_gram40_left : Option (Grid 12) := box19941_17_gram40_leftRows.map Grid.ofRows
private theorem box19941_17_gram40_left_eq : splitChild? row19941Orientation.signs box19941_17_gram40_run0 0 0 1 11 (57337508458918) false = box19941_17_gram40_left := by decide +kernel

private def box19941_17_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram40_run0 0 0 1 11 (57337508458918) true).map Grid.toRows)
private def box19941_17_gram40_right : Option (Grid 12) := box19941_17_gram40_rightRows.map Grid.ofRows
private theorem box19941_17_gram40_right_eq : splitChild? row19941Orientation.signs box19941_17_gram40_run0 0 0 1 11 (57337508458918) true = box19941_17_gram40_right := by decide +kernel

private def box19941_17_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram40_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731))).map Grid.toRows)
private def box19941_17_gram41_run0 : Option (Grid 12) := box19941_17_gram41_run0Rows.map Grid.ofRows
private theorem box19941_17_gram41_run0_eq : (box19941_17_gram40_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731)) = box19941_17_gram41_run0 := by decide +kernel

private theorem box19941_17_gram41_run : box19941_17_gram40_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731) = box19941_17_gram41_run0 :=
  box19941_17_gram41_run0_eq

private def box19941_17_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram41_run0 0 0 3 11 (-149506922515528) false).map Grid.toRows)
private def box19941_17_gram41_left : Option (Grid 12) := box19941_17_gram41_leftRows.map Grid.ofRows
private theorem box19941_17_gram41_left_eq : splitChild? row19941Orientation.signs box19941_17_gram41_run0 0 0 3 11 (-149506922515528) false = box19941_17_gram41_left := by decide +kernel

private def box19941_17_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram41_run0 0 0 3 11 (-149506922515528) true).map Grid.toRows)
private def box19941_17_gram41_right : Option (Grid 12) := box19941_17_gram41_rightRows.map Grid.ofRows
private theorem box19941_17_gram41_right_eq : splitChild? row19941Orientation.signs box19941_17_gram41_run0 0 0 3 11 (-149506922515528) true = box19941_17_gram41_right := by decide +kernel

private def box19941_17_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram41_left.bind (run row19941Orientation.signs 6 0xb1a7a17474ba71ba74b1b731))).map Grid.toRows)
private def box19941_17_gram42_run0 : Option (Grid 12) := box19941_17_gram42_run0Rows.map Grid.ofRows
private theorem box19941_17_gram42_run0_eq : (box19941_17_gram41_left.bind (run row19941Orientation.signs 6 0xb1a7a17474ba71ba74b1b731)) = box19941_17_gram42_run0 := by decide +kernel

private theorem box19941_17_gram42_run : box19941_17_gram41_left.bind (run row19941Orientation.signs 6 0xb1a7a17474ba71ba74b1b731) = box19941_17_gram42_run0 :=
  box19941_17_gram42_run0_eq

def box19941_17_gram42 : Tree 12 := .close 6 0xb1a7a17474ba71ba74b1b731
private theorem box19941_17_gram42_checked : box19941_17_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram41_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram42_run (by decide +kernel)

private theorem box19941_17_gram43_run : box19941_17_gram41_right.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram41_right :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram41_right

private def box19941_17_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram41_right 0 0 4 11 (57337508458918) false).map Grid.toRows)
private def box19941_17_gram43_left : Option (Grid 12) := box19941_17_gram43_leftRows.map Grid.ofRows
private theorem box19941_17_gram43_left_eq : splitChild? row19941Orientation.signs box19941_17_gram41_right 0 0 4 11 (57337508458918) false = box19941_17_gram43_left := by decide +kernel

private def box19941_17_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram41_right 0 0 4 11 (57337508458918) true).map Grid.toRows)
private def box19941_17_gram43_right : Option (Grid 12) := box19941_17_gram43_rightRows.map Grid.ofRows
private theorem box19941_17_gram43_right_eq : splitChild? row19941Orientation.signs box19941_17_gram41_right 0 0 4 11 (57337508458918) true = box19941_17_gram43_right := by decide +kernel

private def box19941_17_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram43_left.bind (run row19941Orientation.signs 11 0xb7a1b741b1a7b7a474b1b74174ba71baa1b4b7a474b1))).map Grid.toRows)
private def box19941_17_gram44_run0 : Option (Grid 12) := box19941_17_gram44_run0Rows.map Grid.ofRows
private theorem box19941_17_gram44_run0_eq : (box19941_17_gram43_left.bind (run row19941Orientation.signs 11 0xb7a1b741b1a7b7a474b1b74174ba71baa1b4b7a474b1)) = box19941_17_gram44_run0 := by decide +kernel

private theorem box19941_17_gram44_run : box19941_17_gram43_left.bind (run row19941Orientation.signs 11 0xb7a1b741b1a7b7a474b1b74174ba71baa1b4b7a474b1) = box19941_17_gram44_run0 :=
  box19941_17_gram44_run0_eq

def box19941_17_gram44 : Tree 12 := .close 11 0xb7a1b741b1a7b7a474b1b74174ba71baa1b4b7a474b1
private theorem box19941_17_gram44_checked : box19941_17_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram43_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram44_run (by decide +kernel)

private def box19941_17_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram43_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_17_gram45_run0 : Option (Grid 12) := box19941_17_gram45_run0Rows.map Grid.ofRows
private theorem box19941_17_gram45_run0_eq : (box19941_17_gram43_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_17_gram45_run0 := by decide +kernel

private theorem box19941_17_gram45_run : box19941_17_gram43_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_17_gram45_run0 :=
  box19941_17_gram45_run0_eq

def box19941_17_gram45 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_17_gram45_checked : box19941_17_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram43_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram45_run (by decide +kernel)

def box19941_17_gram43 : Tree 12 := .split 0 0x0 4 11 (57337508458918) box19941_17_gram44 box19941_17_gram45
private theorem box19941_17_gram43_checked : box19941_17_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram41_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram43_run box19941_17_gram43_left_eq box19941_17_gram43_right_eq box19941_17_gram44_checked box19941_17_gram45_checked

def box19941_17_gram41 : Tree 12 := .split 3 0x74baa1b4b731 3 11 (-149506922515528) box19941_17_gram42 box19941_17_gram43
private theorem box19941_17_gram41_checked : box19941_17_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram40_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram41_run box19941_17_gram41_left_eq box19941_17_gram41_right_eq box19941_17_gram42_checked box19941_17_gram43_checked

private def box19941_17_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram40_right.bind (run row19941Orientation.signs 32 0x409880949062605250b140b192719761726184b02130321061b460b491749764b073215364b140b1b671b34161203210b6a761b460b49184a67481b3b07321536052653264b150b140b1b6714371b34184b0213063206120321074ba71bab6a7a1b461b460b4b0732153b6526052a6b174b164b153b143b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_17_gram46_run0 : Option (Grid 12) := box19941_17_gram46_run0Rows.map Grid.ofRows
private theorem box19941_17_gram46_run0_eq : (box19941_17_gram40_right.bind (run row19941Orientation.signs 32 0x409880949062605250b140b192719761726184b02130321061b460b491749764b073215364b140b1b671b34161203210b6a761b460b49184a67481b3b07321536052653264b150b140b1b6714371b34184b0213063206120321074ba71bab6a7a1b461b460b4b0732153b6526052a6b174b164b153b143b150b140b1b671b251b731b031)) = box19941_17_gram46_run0 := by decide +kernel

private def box19941_17_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram46_run0.bind (run row19941Orientation.signs 32 0x409880949062605250b140b192719761726184b02130321061b460b491749764b073215364b140b1b671b34161203210b6a761b460b49184a67481b3b073215360526532))).map Grid.toRows)
private def box19941_17_gram46_run32 : Option (Grid 12) := box19941_17_gram46_run32Rows.map Grid.ofRows
private theorem box19941_17_gram46_run32_eq : (box19941_17_gram46_run0.bind (run row19941Orientation.signs 32 0x409880949062605250b140b192719761726184b02130321061b460b491749764b073215364b140b1b671b34161203210b6a761b460b49184a67481b3b073215360526532)) = box19941_17_gram46_run32 := by decide +kernel

private def box19941_17_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram46_run32.bind (run row19941Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box19941_17_gram46_run64 : Option (Grid 12) := box19941_17_gram46_run64Rows.map Grid.ofRows
private theorem box19941_17_gram46_run64_eq : (box19941_17_gram46_run32.bind (run row19941Orientation.signs 2 0x40988094)) = box19941_17_gram46_run64 := by decide +kernel

private theorem box19941_17_gram46_run : box19941_17_gram40_right.bind (run row19941Orientation.signs 66 0x409880949062605250b140b192719761726184b02130321061b460b491749764b073215364b140b1b671b34161203210b6a761b460b49184a67481b3b07321536052653264b150b140b1b6714371b34184b0213063206120321074ba71bab6a7a1b461b460b4b0732153b6526052a6b174b164b153b143b150b140b1b671b251b731b031) = box19941_17_gram46_run64 :=
  run_from_eq row19941Orientation.signs 32 34 0x409880949062605250b140b192719761726184b02130321061b460b491749764b073215364b140b1b671b34161203210b6a761b460b49184a67481b3b07321536052653264b150b140b1b6714371b34184b0213063206120321074ba71bab6a7a1b461b460b4b0732153b6526052a6b174b164b153b143b150b140b1b671b251b731b031 box19941_17_gram46_run0_eq (run_from_eq row19941Orientation.signs 32 2 0x409880949062605250b140b192719761726184b02130321061b460b491749764b073215364b140b1b671b34161203210b6a761b460b49184a67481b3b073215360526532 box19941_17_gram46_run32_eq (box19941_17_gram46_run64_eq))

def box19941_17_gram46 : Tree 12 := .close 66 0x409880949062605250b140b192719761726184b02130321061b460b491749764b073215364b140b1b671b34161203210b6a761b460b49184a67481b3b07321536052653264b150b140b1b6714371b34184b0213063206120321074ba71bab6a7a1b461b460b4b0732153b6526052a6b174b164b153b143b150b140b1b671b251b731b031
private theorem box19941_17_gram46_checked : box19941_17_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram40_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram46_run (by decide +kernel)

def box19941_17_gram40 : Tree 12 := .split 7 0x61b4b07364b1b671703171baa1b4 1 11 (57337508458918) box19941_17_gram41 box19941_17_gram46
private theorem box19941_17_gram40_checked : box19941_17_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram26_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram40_run box19941_17_gram40_left_eq box19941_17_gram40_right_eq box19941_17_gram41_checked box19941_17_gram46_checked

def box19941_17_gram26 : Tree 12 := .split 7 0x7183b073708181b3b652b251b731 4 11 (45816331701842) box19941_17_gram27 box19941_17_gram40
theorem box19941_17_gram26_checked : box19941_17_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram12_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram26_run box19941_17_gram26_left_eq box19941_17_gram26_right_eq box19941_17_gram27_checked box19941_17_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

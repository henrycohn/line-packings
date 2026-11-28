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
private theorem box19941_17_gram67_run : box19941_17_gram47_right.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram47_right :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram47_right

private def box19941_17_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram47_right 0 0 4 11 (45816331701842) false).map Grid.toRows)
private def box19941_17_gram67_left : Option (Grid 12) := box19941_17_gram67_leftRows.map Grid.ofRows
private theorem box19941_17_gram67_left_eq : splitChild? row19941Orientation.signs box19941_17_gram47_right 0 0 4 11 (45816331701842) false = box19941_17_gram67_left := by decide +kernel

private def box19941_17_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram47_right 0 0 4 11 (45816331701842) true).map Grid.toRows)
private def box19941_17_gram67_right : Option (Grid 12) := box19941_17_gram67_rightRows.map Grid.ofRows
private theorem box19941_17_gram67_right_eq : splitChild? row19941Orientation.signs box19941_17_gram47_right 0 0 4 11 (45816331701842) true = box19941_17_gram67_right := by decide +kernel

private theorem box19941_17_gram68_run : box19941_17_gram67_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram67_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram67_left

private def box19941_17_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram67_left 0 0 3 11 (-126464569001376) false).map Grid.toRows)
private def box19941_17_gram68_left : Option (Grid 12) := box19941_17_gram68_leftRows.map Grid.ofRows
private theorem box19941_17_gram68_left_eq : splitChild? row19941Orientation.signs box19941_17_gram67_left 0 0 3 11 (-126464569001376) false = box19941_17_gram68_left := by decide +kernel

private def box19941_17_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram67_left 0 0 3 11 (-126464569001376) true).map Grid.toRows)
private def box19941_17_gram68_right : Option (Grid 12) := box19941_17_gram68_rightRows.map Grid.ofRows
private theorem box19941_17_gram68_right_eq : splitChild? row19941Orientation.signs box19941_17_gram67_left 0 0 3 11 (-126464569001376) true = box19941_17_gram68_right := by decide +kernel

private def box19941_17_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram68_left.bind (run row19941Orientation.signs 6 0x8173b073708193b887b381b3))).map Grid.toRows)
private def box19941_17_gram69_run0 : Option (Grid 12) := box19941_17_gram69_run0Rows.map Grid.ofRows
private theorem box19941_17_gram69_run0_eq : (box19941_17_gram68_left.bind (run row19941Orientation.signs 6 0x8173b073708193b887b381b3)) = box19941_17_gram69_run0 := by decide +kernel

private theorem box19941_17_gram69_run : box19941_17_gram68_left.bind (run row19941Orientation.signs 6 0x8173b073708193b887b381b3) = box19941_17_gram69_run0 :=
  box19941_17_gram69_run0_eq

private def box19941_17_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram69_run0 0 0 1 11 (57337508458918) false).map Grid.toRows)
private def box19941_17_gram69_left : Option (Grid 12) := box19941_17_gram69_leftRows.map Grid.ofRows
private theorem box19941_17_gram69_left_eq : splitChild? row19941Orientation.signs box19941_17_gram69_run0 0 0 1 11 (57337508458918) false = box19941_17_gram69_left := by decide +kernel

private def box19941_17_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram69_run0 0 0 1 11 (57337508458918) true).map Grid.toRows)
private def box19941_17_gram69_right : Option (Grid 12) := box19941_17_gram69_rightRows.map Grid.ofRows
private theorem box19941_17_gram69_right_eq : splitChild? row19941Orientation.signs box19941_17_gram69_run0 0 0 1 11 (57337508458918) true = box19941_17_gram69_right := by decide +kernel

private def box19941_17_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram69_left.bind (run row19941Orientation.signs 32 0x506260b1b65161b0b680654061b460b48694b65260526532b6716351b251803164b061b0321081b3215360526532b67184b081b061b063205310b652605254b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_17_gram70_run0 : Option (Grid 12) := box19941_17_gram70_run0Rows.map Grid.ofRows
private theorem box19941_17_gram70_run0_eq : (box19941_17_gram69_left.bind (run row19941Orientation.signs 32 0x506260b1b65161b0b680654061b460b48694b65260526532b6716351b251803164b061b0321081b3215360526532b67184b081b061b063205310b652605254b150b140b1b671b251b051b731b031)) = box19941_17_gram70_run0 := by decide +kernel

private def box19941_17_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram70_run0.bind (run row19941Orientation.signs 7 0x506260b1b65161b0b680654061b4))).map Grid.toRows)
private def box19941_17_gram70_run32 : Option (Grid 12) := box19941_17_gram70_run32Rows.map Grid.ofRows
private theorem box19941_17_gram70_run32_eq : (box19941_17_gram70_run0.bind (run row19941Orientation.signs 7 0x506260b1b65161b0b680654061b4)) = box19941_17_gram70_run32 := by decide +kernel

private theorem box19941_17_gram70_run : box19941_17_gram69_left.bind (run row19941Orientation.signs 39 0x506260b1b65161b0b680654061b460b48694b65260526532b6716351b251803164b061b0321081b3215360526532b67184b081b061b063205310b652605254b150b140b1b671b251b051b731b031) = box19941_17_gram70_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x506260b1b65161b0b680654061b460b48694b65260526532b6716351b251803164b061b0321081b3215360526532b67184b081b061b063205310b652605254b150b140b1b671b251b051b731b031 box19941_17_gram70_run0_eq (box19941_17_gram70_run32_eq)

def box19941_17_gram70 : Tree 12 := .close 39 0x506260b1b65161b0b680654061b460b48694b65260526532b6716351b251803164b061b0321081b3215360526532b67184b081b061b063205310b652605254b150b140b1b671b251b051b731b031
private theorem box19941_17_gram70_checked : box19941_17_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram69_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram70_run (by decide +kernel)

private def box19941_17_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram69_right.bind (run row19941Orientation.signs 17 0x7183b0736052653270b150b140b1632081b3b073b652605270b150b1b251b051b731))).map Grid.toRows)
private def box19941_17_gram71_run0 : Option (Grid 12) := box19941_17_gram71_run0Rows.map Grid.ofRows
private theorem box19941_17_gram71_run0_eq : (box19941_17_gram69_right.bind (run row19941Orientation.signs 17 0x7183b0736052653270b150b140b1632081b3b073b652605270b150b1b251b051b731)) = box19941_17_gram71_run0 := by decide +kernel

private theorem box19941_17_gram71_run : box19941_17_gram69_right.bind (run row19941Orientation.signs 17 0x7183b0736052653270b150b140b1632081b3b073b652605270b150b1b251b051b731) = box19941_17_gram71_run0 :=
  box19941_17_gram71_run0_eq

private def box19941_17_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram71_run0 0 0 4 11 (34295154944766) false).map Grid.toRows)
private def box19941_17_gram71_left : Option (Grid 12) := box19941_17_gram71_leftRows.map Grid.ofRows
private theorem box19941_17_gram71_left_eq : splitChild? row19941Orientation.signs box19941_17_gram71_run0 0 0 4 11 (34295154944766) false = box19941_17_gram71_left := by decide +kernel

private def box19941_17_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram71_run0 0 0 4 11 (34295154944766) true).map Grid.toRows)
private def box19941_17_gram71_right : Option (Grid 12) := box19941_17_gram71_rightRows.map Grid.ofRows
private theorem box19941_17_gram71_right_eq : splitChild? row19941Orientation.signs box19941_17_gram71_run0 0 0 4 11 (34295154944766) true = box19941_17_gram71_right := by decide +kernel

private def box19941_17_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram71_left.bind (run row19941Orientation.signs 11 0xa671612060b4b67164b0612060b4b671a2b5a5b4a1b4))).map Grid.toRows)
private def box19941_17_gram72_run0 : Option (Grid 12) := box19941_17_gram72_run0Rows.map Grid.ofRows
private theorem box19941_17_gram72_run0_eq : (box19941_17_gram71_left.bind (run row19941Orientation.signs 11 0xa671612060b4b67164b0612060b4b671a2b5a5b4a1b4)) = box19941_17_gram72_run0 := by decide +kernel

private theorem box19941_17_gram72_run : box19941_17_gram71_left.bind (run row19941Orientation.signs 11 0xa671612060b4b67164b0612060b4b671a2b5a5b4a1b4) = box19941_17_gram72_run0 :=
  box19941_17_gram72_run0_eq

private def box19941_17_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram72_run0 0 0 1 11 (63098096837456) false).map Grid.toRows)
private def box19941_17_gram72_left : Option (Grid 12) := box19941_17_gram72_leftRows.map Grid.ofRows
private theorem box19941_17_gram72_left_eq : splitChild? row19941Orientation.signs box19941_17_gram72_run0 0 0 1 11 (63098096837456) false = box19941_17_gram72_left := by decide +kernel

private def box19941_17_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram72_run0 0 0 1 11 (63098096837456) true).map Grid.toRows)
private def box19941_17_gram72_right : Option (Grid 12) := box19941_17_gram72_rightRows.map Grid.ofRows
private theorem box19941_17_gram72_right_eq : splitChild? row19941Orientation.signs box19941_17_gram72_run0 0 0 1 11 (63098096837456) true = box19941_17_gram72_right := by decide +kernel

private def box19941_17_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram72_left.bind (run row19941Orientation.signs 16 0x6540652060b4b6545062605264b0652060b4b652605254b150b140b1b251b031))).map Grid.toRows)
private def box19941_17_gram73_run0 : Option (Grid 12) := box19941_17_gram73_run0Rows.map Grid.ofRows
private theorem box19941_17_gram73_run0_eq : (box19941_17_gram72_left.bind (run row19941Orientation.signs 16 0x6540652060b4b6545062605264b0652060b4b652605254b150b140b1b251b031)) = box19941_17_gram73_run0 := by decide +kernel

private theorem box19941_17_gram73_run : box19941_17_gram72_left.bind (run row19941Orientation.signs 16 0x6540652060b4b6545062605264b0652060b4b652605254b150b140b1b251b031) = box19941_17_gram73_run0 :=
  box19941_17_gram73_run0_eq

def box19941_17_gram73 : Tree 12 := .close 16 0x6540652060b4b6545062605264b0652060b4b652605254b150b140b1b251b031
private theorem box19941_17_gram73_checked : box19941_17_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram72_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram73_run (by decide +kernel)

private def box19941_17_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram72_right.bind (run row19941Orientation.signs 32 0x8094906292b1b980b9409084b05480a3906250626052903184b0928660b486949184b654a8b3a0b382a380a3a2536532a0b150b140b1a051a341534184b064b0632043bab6a7a5b4a1b4a8b381b3b073605254b1a3b143b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_17_gram74_run0 : Option (Grid 12) := box19941_17_gram74_run0Rows.map Grid.ofRows
private theorem box19941_17_gram74_run0_eq : (box19941_17_gram72_right.bind (run row19941Orientation.signs 32 0x8094906292b1b980b9409084b05480a3906250626052903184b0928660b486949184b654a8b3a0b382a380a3a2536532a0b150b140b1a051a341534184b064b0632043bab6a7a5b4a1b4a8b381b3b073605254b1a3b143b150b140b1b671b051b731)) = box19941_17_gram74_run0 := by decide +kernel

private def box19941_17_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram74_run0.bind (run row19941Orientation.signs 17 0x8094906292b1b980b9409084b05480a3906250626052903184b0928660b486949184))).map Grid.toRows)
private def box19941_17_gram74_run32 : Option (Grid 12) := box19941_17_gram74_run32Rows.map Grid.ofRows
private theorem box19941_17_gram74_run32_eq : (box19941_17_gram74_run0.bind (run row19941Orientation.signs 17 0x8094906292b1b980b9409084b05480a3906250626052903184b0928660b486949184)) = box19941_17_gram74_run32 := by decide +kernel

private theorem box19941_17_gram74_run : box19941_17_gram72_right.bind (run row19941Orientation.signs 49 0x8094906292b1b980b9409084b05480a3906250626052903184b0928660b486949184b654a8b3a0b382a380a3a2536532a0b150b140b1a051a341534184b064b0632043bab6a7a5b4a1b4a8b381b3b073605254b1a3b143b150b140b1b671b051b731) = box19941_17_gram74_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x8094906292b1b980b9409084b05480a3906250626052903184b0928660b486949184b654a8b3a0b382a380a3a2536532a0b150b140b1a051a341534184b064b0632043bab6a7a5b4a1b4a8b381b3b073605254b1a3b143b150b140b1b671b051b731 box19941_17_gram74_run0_eq (box19941_17_gram74_run32_eq)

def box19941_17_gram74 : Tree 12 := .close 49 0x8094906292b1b980b9409084b05480a3906250626052903184b0928660b486949184b654a8b3a0b382a380a3a2536532a0b150b140b1a051a341534184b064b0632043bab6a7a5b4a1b4a8b381b3b073605254b1a3b143b150b140b1b671b051b731
private theorem box19941_17_gram74_checked : box19941_17_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram72_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram74_run (by decide +kernel)

def box19941_17_gram72 : Tree 12 := .split 11 0xa671612060b4b67164b0612060b4b671a2b5a5b4a1b4 1 11 (63098096837456) box19941_17_gram73 box19941_17_gram74
private theorem box19941_17_gram72_checked : box19941_17_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram71_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram72_run box19941_17_gram72_left_eq box19941_17_gram72_right_eq box19941_17_gram73_checked box19941_17_gram74_checked

private def box19941_17_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram71_right.bind (run row19941Orientation.signs 14 0x612061b460b464b1b671612060b4b671a041a2b5a5b4a1b440b184b0))).map Grid.toRows)
private def box19941_17_gram75_run0 : Option (Grid 12) := box19941_17_gram75_run0Rows.map Grid.ofRows
private theorem box19941_17_gram75_run0_eq : (box19941_17_gram71_right.bind (run row19941Orientation.signs 14 0x612061b460b464b1b671612060b4b671a041a2b5a5b4a1b440b184b0)) = box19941_17_gram75_run0 := by decide +kernel

private theorem box19941_17_gram75_run : box19941_17_gram71_right.bind (run row19941Orientation.signs 14 0x612061b460b464b1b671612060b4b671a041a2b5a5b4a1b440b184b0) = box19941_17_gram75_run0 :=
  box19941_17_gram75_run0_eq

private def box19941_17_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram75_run0 0 0 1 11 (63098096837456) false).map Grid.toRows)
private def box19941_17_gram75_left : Option (Grid 12) := box19941_17_gram75_leftRows.map Grid.ofRows
private theorem box19941_17_gram75_left_eq : splitChild? row19941Orientation.signs box19941_17_gram75_run0 0 0 1 11 (63098096837456) false = box19941_17_gram75_left := by decide +kernel

private def box19941_17_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram75_run0 0 0 1 11 (63098096837456) true).map Grid.toRows)
private def box19941_17_gram75_right : Option (Grid 12) := box19941_17_gram75_rightRows.map Grid.ofRows
private theorem box19941_17_gram75_right_eq : splitChild? row19941Orientation.signs box19941_17_gram75_run0 0 0 1 11 (63098096837456) true = box19941_17_gram75_right := by decide +kernel

private def box19941_17_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram75_left.bind (run row19941Orientation.signs 18 0x6540652060b4b65450626052b680652060b48694b652605264b154b150b140b1b251b031))).map Grid.toRows)
private def box19941_17_gram76_run0 : Option (Grid 12) := box19941_17_gram76_run0Rows.map Grid.ofRows
private theorem box19941_17_gram76_run0_eq : (box19941_17_gram75_left.bind (run row19941Orientation.signs 18 0x6540652060b4b65450626052b680652060b48694b652605264b154b150b140b1b251b031)) = box19941_17_gram76_run0 := by decide +kernel

private theorem box19941_17_gram76_run : box19941_17_gram75_left.bind (run row19941Orientation.signs 18 0x6540652060b4b65450626052b680652060b48694b652605264b154b150b140b1b251b031) = box19941_17_gram76_run0 :=
  box19941_17_gram76_run0_eq

def box19941_17_gram76 : Tree 12 := .close 18 0x6540652060b4b65450626052b680652060b48694b652605264b154b150b140b1b251b031
private theorem box19941_17_gram76_checked : box19941_17_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram75_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram76_run (by decide +kernel)

private def box19941_17_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram75_right.bind (run row19941Orientation.signs 32 0x908480b3b093b98393629062b051923184b093b063b0b980b9402130321093b821b5b26560b491849084b964b654b05480b39062506260526532b05184b064b063b0b680b6a79286637560b48694b05482a35062903184b064b0b680a6306520b6a760b486949184b654a8b3a2536052653264b1a3b150b140b1b67184b0a6306320612075bab6a7a5b4a1b461b4a0b460b481b3b073b6526052a6b164b154b1a3b1a0b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_17_gram77_run0 : Option (Grid 12) := box19941_17_gram77_run0Rows.map Grid.ofRows
private theorem box19941_17_gram77_run0_eq : (box19941_17_gram75_right.bind (run row19941Orientation.signs 32 0x908480b3b093b98393629062b051923184b093b063b0b980b9402130321093b821b5b26560b491849084b964b654b05480b39062506260526532b05184b064b063b0b680b6a79286637560b48694b05482a35062903184b064b0b680a6306520b6a760b486949184b654a8b3a2536052653264b1a3b150b140b1b67184b0a6306320612075bab6a7a5b4a1b461b4a0b460b481b3b073b6526052a6b164b154b1a3b1a0b150b140b1b671b251b051b731)) = box19941_17_gram77_run0 := by decide +kernel

private def box19941_17_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram77_run0.bind (run row19941Orientation.signs 32 0x908480b3b093b98393629062b051923184b093b063b0b980b9402130321093b821b5b26560b491849084b964b654b05480b39062506260526532b05184b064b063b0b680b6a79286637560b48694b05482a35062903184b064b0b680a6306520b6a760b486949184b654a8b3a2536052))).map Grid.toRows)
private def box19941_17_gram77_run32 : Option (Grid 12) := box19941_17_gram77_run32Rows.map Grid.ofRows
private theorem box19941_17_gram77_run32_eq : (box19941_17_gram77_run0.bind (run row19941Orientation.signs 32 0x908480b3b093b98393629062b051923184b093b063b0b980b9402130321093b821b5b26560b491849084b964b654b05480b39062506260526532b05184b064b063b0b680b6a79286637560b48694b05482a35062903184b064b0b680a6306520b6a760b486949184b654a8b3a2536052)) = box19941_17_gram77_run32 := by decide +kernel

private def box19941_17_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram77_run32.bind (run row19941Orientation.signs 24 0x908480b3b093b98393629062b051923184b093b063b0b980b9402130321093b821b5b26560b491849084b964b654b054))).map Grid.toRows)
private def box19941_17_gram77_run64 : Option (Grid 12) := box19941_17_gram77_run64Rows.map Grid.ofRows
private theorem box19941_17_gram77_run64_eq : (box19941_17_gram77_run32.bind (run row19941Orientation.signs 24 0x908480b3b093b98393629062b051923184b093b063b0b980b9402130321093b821b5b26560b491849084b964b654b054)) = box19941_17_gram77_run64 := by decide +kernel

private theorem box19941_17_gram77_run : box19941_17_gram75_right.bind (run row19941Orientation.signs 88 0x908480b3b093b98393629062b051923184b093b063b0b980b9402130321093b821b5b26560b491849084b964b654b05480b39062506260526532b05184b064b063b0b680b6a79286637560b48694b05482a35062903184b064b0b680a6306520b6a760b486949184b654a8b3a2536052653264b1a3b150b140b1b67184b0a6306320612075bab6a7a5b4a1b461b4a0b460b481b3b073b6526052a6b164b154b1a3b1a0b150b140b1b671b251b051b731) = box19941_17_gram77_run64 :=
  run_from_eq row19941Orientation.signs 32 56 0x908480b3b093b98393629062b051923184b093b063b0b980b9402130321093b821b5b26560b491849084b964b654b05480b39062506260526532b05184b064b063b0b680b6a79286637560b48694b05482a35062903184b064b0b680a6306520b6a760b486949184b654a8b3a2536052653264b1a3b150b140b1b67184b0a6306320612075bab6a7a5b4a1b461b4a0b460b481b3b073b6526052a6b164b154b1a3b1a0b150b140b1b671b251b051b731 box19941_17_gram77_run0_eq (run_from_eq row19941Orientation.signs 32 24 0x908480b3b093b98393629062b051923184b093b063b0b980b9402130321093b821b5b26560b491849084b964b654b05480b39062506260526532b05184b064b063b0b680b6a79286637560b48694b05482a35062903184b064b0b680a6306520b6a760b486949184b654a8b3a2536052 box19941_17_gram77_run32_eq (box19941_17_gram77_run64_eq))

def box19941_17_gram77 : Tree 12 := .close 88 0x908480b3b093b98393629062b051923184b093b063b0b980b9402130321093b821b5b26560b491849084b964b654b05480b39062506260526532b05184b064b063b0b680b6a79286637560b48694b05482a35062903184b064b0b680a6306520b6a760b486949184b654a8b3a2536052653264b1a3b150b140b1b67184b0a6306320612075bab6a7a5b4a1b461b4a0b460b481b3b073b6526052a6b164b154b1a3b1a0b150b140b1b671b251b051b731
private theorem box19941_17_gram77_checked : box19941_17_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram75_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram77_run (by decide +kernel)

def box19941_17_gram75 : Tree 12 := .split 14 0x612061b460b464b1b671612060b4b671a041a2b5a5b4a1b440b184b0 1 11 (63098096837456) box19941_17_gram76 box19941_17_gram77
private theorem box19941_17_gram75_checked : box19941_17_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram71_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram75_run box19941_17_gram75_left_eq box19941_17_gram75_right_eq box19941_17_gram76_checked box19941_17_gram77_checked

def box19941_17_gram71 : Tree 12 := .split 17 0x7183b0736052653270b150b140b1632081b3b073b652605270b150b1b251b051b731 4 11 (34295154944766) box19941_17_gram72 box19941_17_gram75
private theorem box19941_17_gram71_checked : box19941_17_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram69_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram71_run box19941_17_gram71_left_eq box19941_17_gram71_right_eq box19941_17_gram72_checked box19941_17_gram75_checked

def box19941_17_gram69 : Tree 12 := .split 6 0x8173b073708193b887b381b3 1 11 (57337508458918) box19941_17_gram70 box19941_17_gram71
private theorem box19941_17_gram69_checked : box19941_17_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram68_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram69_run box19941_17_gram69_left_eq box19941_17_gram69_right_eq box19941_17_gram70_checked box19941_17_gram71_checked

private def box19941_17_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram68_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3))).map Grid.toRows)
private def box19941_17_gram78_run0 : Option (Grid 12) := box19941_17_gram78_run0Rows.map Grid.ofRows
private theorem box19941_17_gram78_run0_eq : (box19941_17_gram68_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3)) = box19941_17_gram78_run0 := by decide +kernel

private theorem box19941_17_gram78_run : box19941_17_gram68_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3) = box19941_17_gram78_run0 :=
  box19941_17_gram78_run0_eq

private def box19941_17_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram78_run0 0 0 1 11 (57337508458918) false).map Grid.toRows)
private def box19941_17_gram78_left : Option (Grid 12) := box19941_17_gram78_leftRows.map Grid.ofRows
private theorem box19941_17_gram78_left_eq : splitChild? row19941Orientation.signs box19941_17_gram78_run0 0 0 1 11 (57337508458918) false = box19941_17_gram78_left := by decide +kernel

private def box19941_17_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram78_run0 0 0 1 11 (57337508458918) true).map Grid.toRows)
private def box19941_17_gram78_right : Option (Grid 12) := box19941_17_gram78_rightRows.map Grid.ofRows
private theorem box19941_17_gram78_right_eq : splitChild? row19941Orientation.signs box19941_17_gram78_run0 0 0 1 11 (57337508458918) true = box19941_17_gram78_right := by decide +kernel

private def box19941_17_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram78_left.bind (run row19941Orientation.signs 6 0xb15353b1531050b1b051b031))).map Grid.toRows)
private def box19941_17_gram79_run0 : Option (Grid 12) := box19941_17_gram79_run0Rows.map Grid.ofRows
private theorem box19941_17_gram79_run0_eq : (box19941_17_gram78_left.bind (run row19941Orientation.signs 6 0xb15353b1531050b1b051b031)) = box19941_17_gram79_run0 := by decide +kernel

private theorem box19941_17_gram79_run : box19941_17_gram78_left.bind (run row19941Orientation.signs 6 0xb15353b1531050b1b051b031) = box19941_17_gram79_run0 :=
  box19941_17_gram79_run0_eq

def box19941_17_gram79 : Tree 12 := .close 6 0xb15353b1531050b1b051b031
private theorem box19941_17_gram79_checked : box19941_17_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram78_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram79_run (by decide +kernel)

private def box19941_17_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram78_right.bind (run row19941Orientation.signs 32 0x906490439062605260b192319031503164b061b0b680652061b460b4869493849184b6526052653253b143b1b67184b064b081b061b053104310b21080b3605250b140b1b031b0737081435181b3b65254b1b671b251b051b731))).map Grid.toRows)
private def box19941_17_gram80_run0 : Option (Grid 12) := box19941_17_gram80_run0Rows.map Grid.ofRows
private theorem box19941_17_gram80_run0_eq : (box19941_17_gram78_right.bind (run row19941Orientation.signs 32 0x906490439062605260b192319031503164b061b0b680652061b460b4869493849184b6526052653253b143b1b67184b064b081b061b053104310b21080b3605250b140b1b031b0737081435181b3b65254b1b671b251b051b731)) = box19941_17_gram80_run0 := by decide +kernel

private def box19941_17_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram80_run0.bind (run row19941Orientation.signs 13 0x906490439062605260b192319031503164b061b0b680652061b4))).map Grid.toRows)
private def box19941_17_gram80_run32 : Option (Grid 12) := box19941_17_gram80_run32Rows.map Grid.ofRows
private theorem box19941_17_gram80_run32_eq : (box19941_17_gram80_run0.bind (run row19941Orientation.signs 13 0x906490439062605260b192319031503164b061b0b680652061b4)) = box19941_17_gram80_run32 := by decide +kernel

private theorem box19941_17_gram80_run : box19941_17_gram78_right.bind (run row19941Orientation.signs 45 0x906490439062605260b192319031503164b061b0b680652061b460b4869493849184b6526052653253b143b1b67184b064b081b061b053104310b21080b3605250b140b1b031b0737081435181b3b65254b1b671b251b051b731) = box19941_17_gram80_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x906490439062605260b192319031503164b061b0b680652061b460b4869493849184b6526052653253b143b1b67184b064b081b061b053104310b21080b3605250b140b1b031b0737081435181b3b65254b1b671b251b051b731 box19941_17_gram80_run0_eq (box19941_17_gram80_run32_eq)

def box19941_17_gram80 : Tree 12 := .close 45 0x906490439062605260b192319031503164b061b0b680652061b460b4869493849184b6526052653253b143b1b67184b064b081b061b053104310b21080b3605250b140b1b031b0737081435181b3b65254b1b671b251b051b731
private theorem box19941_17_gram80_checked : box19941_17_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram78_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram80_run (by decide +kernel)

def box19941_17_gram78 : Tree 12 := .split 4 0xb073708187b381b3 1 11 (57337508458918) box19941_17_gram79 box19941_17_gram80
private theorem box19941_17_gram78_checked : box19941_17_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram68_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram78_run box19941_17_gram78_left_eq box19941_17_gram78_right_eq box19941_17_gram79_checked box19941_17_gram80_checked

def box19941_17_gram68 : Tree 12 := .split 0 0x0 3 11 (-126464569001376) box19941_17_gram69 box19941_17_gram78
private theorem box19941_17_gram68_checked : box19941_17_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram67_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram68_run box19941_17_gram68_left_eq box19941_17_gram68_right_eq box19941_17_gram69_checked box19941_17_gram78_checked

private def box19941_17_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram67_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_17_gram81_run0 : Option (Grid 12) := box19941_17_gram81_run0Rows.map Grid.ofRows
private theorem box19941_17_gram81_run0_eq : (box19941_17_gram67_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_17_gram81_run0 := by decide +kernel

private theorem box19941_17_gram81_run : box19941_17_gram67_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_17_gram81_run0 :=
  box19941_17_gram81_run0_eq

private def box19941_17_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram81_run0 0 0 3 11 (-126464569001376) false).map Grid.toRows)
private def box19941_17_gram81_left : Option (Grid 12) := box19941_17_gram81_leftRows.map Grid.ofRows
private theorem box19941_17_gram81_left_eq : splitChild? row19941Orientation.signs box19941_17_gram81_run0 0 0 3 11 (-126464569001376) false = box19941_17_gram81_left := by decide +kernel

private def box19941_17_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram81_run0 0 0 3 11 (-126464569001376) true).map Grid.toRows)
private def box19941_17_gram81_right : Option (Grid 12) := box19941_17_gram81_rightRows.map Grid.ofRows
private theorem box19941_17_gram81_right_eq : splitChild? row19941Orientation.signs box19941_17_gram81_run0 0 0 3 11 (-126464569001376) true = box19941_17_gram81_right := by decide +kernel

private def box19941_17_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram81_left.bind (run row19941Orientation.signs 7 0x8173b073708171ba87b381b3b731))).map Grid.toRows)
private def box19941_17_gram82_run0 : Option (Grid 12) := box19941_17_gram82_run0Rows.map Grid.ofRows
private theorem box19941_17_gram82_run0_eq : (box19941_17_gram81_left.bind (run row19941Orientation.signs 7 0x8173b073708171ba87b381b3b731)) = box19941_17_gram82_run0 := by decide +kernel

private theorem box19941_17_gram82_run : box19941_17_gram81_left.bind (run row19941Orientation.signs 7 0x8173b073708171ba87b381b3b731) = box19941_17_gram82_run0 :=
  box19941_17_gram82_run0_eq

private def box19941_17_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram82_run0 0 0 1 11 (57337508458918) false).map Grid.toRows)
private def box19941_17_gram82_left : Option (Grid 12) := box19941_17_gram82_leftRows.map Grid.ofRows
private theorem box19941_17_gram82_left_eq : splitChild? row19941Orientation.signs box19941_17_gram82_run0 0 0 1 11 (57337508458918) false = box19941_17_gram82_left := by decide +kernel

private def box19941_17_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram82_run0 0 0 1 11 (57337508458918) true).map Grid.toRows)
private def box19941_17_gram82_right : Option (Grid 12) := box19941_17_gram82_rightRows.map Grid.ofRows
private theorem box19941_17_gram82_right_eq : splitChild? row19941Orientation.signs box19941_17_gram82_run0 0 0 1 11 (57337508458918) true = box19941_17_gram82_right := by decide +kernel

private def box19941_17_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram82_left.bind (run row19941Orientation.signs 32 0xb640b630631061b460b46052653264b1b6a1635161b0b68061b4869460526532b671a6716351803164b061b081b360526532b67184b081b061b06320b652605250b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_17_gram83_run0 : Option (Grid 12) := box19941_17_gram83_run0Rows.map Grid.ofRows
private theorem box19941_17_gram83_run0_eq : (box19941_17_gram82_left.bind (run row19941Orientation.signs 32 0xb640b630631061b460b46052653264b1b6a1635161b0b68061b4869460526532b671a6716351803164b061b081b360526532b67184b081b061b06320b652605250b140b1b671b251b051b731b031)) = box19941_17_gram83_run0 := by decide +kernel

private def box19941_17_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram83_run0.bind (run row19941Orientation.signs 7 0xb640b630631061b460b460526532))).map Grid.toRows)
private def box19941_17_gram83_run32 : Option (Grid 12) := box19941_17_gram83_run32Rows.map Grid.ofRows
private theorem box19941_17_gram83_run32_eq : (box19941_17_gram83_run0.bind (run row19941Orientation.signs 7 0xb640b630631061b460b460526532)) = box19941_17_gram83_run32 := by decide +kernel

private theorem box19941_17_gram83_run : box19941_17_gram82_left.bind (run row19941Orientation.signs 39 0xb640b630631061b460b46052653264b1b6a1635161b0b68061b4869460526532b671a6716351803164b061b081b360526532b67184b081b061b06320b652605250b140b1b671b251b051b731b031) = box19941_17_gram83_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0xb640b630631061b460b46052653264b1b6a1635161b0b68061b4869460526532b671a6716351803164b061b081b360526532b67184b081b061b06320b652605250b140b1b671b251b051b731b031 box19941_17_gram83_run0_eq (box19941_17_gram83_run32_eq)

def box19941_17_gram83 : Tree 12 := .close 39 0xb640b630631061b460b46052653264b1b6a1635161b0b68061b4869460526532b671a6716351803164b061b081b360526532b67184b081b061b06320b652605250b140b1b671b251b051b731b031
private theorem box19941_17_gram83_checked : box19941_17_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram82_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram83_run (by decide +kernel)

private def box19941_17_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram82_right.bind (run row19941Orientation.signs 14 0x6052653250b1b671657174ba71ba81b3b073b65270b1b251b051b731))).map Grid.toRows)
private def box19941_17_gram84_run0 : Option (Grid 12) := box19941_17_gram84_run0Rows.map Grid.ofRows
private theorem box19941_17_gram84_run0_eq : (box19941_17_gram82_right.bind (run row19941Orientation.signs 14 0x6052653250b1b671657174ba71ba81b3b073b65270b1b251b051b731)) = box19941_17_gram84_run0 := by decide +kernel

private theorem box19941_17_gram84_run : box19941_17_gram82_right.bind (run row19941Orientation.signs 14 0x6052653250b1b671657174ba71ba81b3b073b65270b1b251b051b731) = box19941_17_gram84_run0 :=
  box19941_17_gram84_run0_eq

private def box19941_17_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram84_run0 0 0 4 11 (57337508458918) false).map Grid.toRows)
private def box19941_17_gram84_left : Option (Grid 12) := box19941_17_gram84_leftRows.map Grid.ofRows
private theorem box19941_17_gram84_left_eq : splitChild? row19941Orientation.signs box19941_17_gram84_run0 0 0 4 11 (57337508458918) false = box19941_17_gram84_left := by decide +kernel

private def box19941_17_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram84_run0 0 0 4 11 (57337508458918) true).map Grid.toRows)
private def box19941_17_gram84_right : Option (Grid 12) := box19941_17_gram84_rightRows.map Grid.ofRows
private theorem box19941_17_gram84_right_eq : splitChild? row19941Orientation.signs box19941_17_gram84_run0 0 0 4 11 (57337508458918) true = box19941_17_gram84_right := by decide +kernel

private def box19941_17_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram84_left.bind (run row19941Orientation.signs 32 0x918490849764b6a1b051904184b064b0b654b054506261526532b6a1637061b460b4b654653264b1b6a1b680637061b460b486946152653264b1b6806370b6a761b460b4869461526532a6b164b1b680637061b460b486946152653264b1b6806370b6a760b48694a6536152653264b1b6806370b6a761b460b48694a6536152653264b1b6806370b6a760b48694a6536152653264b1b6716370b6a761b460b4a6536152653264b1b6716370612060b49184a3b1b671703184b0612071baa5b4a1b460b474b154b140b1))).map Grid.toRows)
private def box19941_17_gram85_run0 : Option (Grid 12) := box19941_17_gram85_run0Rows.map Grid.ofRows
private theorem box19941_17_gram85_run0_eq : (box19941_17_gram84_left.bind (run row19941Orientation.signs 32 0x918490849764b6a1b051904184b064b0b654b054506261526532b6a1637061b460b4b654653264b1b6a1b680637061b460b486946152653264b1b6806370b6a761b460b4869461526532a6b164b1b680637061b460b486946152653264b1b6806370b6a760b48694a6536152653264b1b6806370b6a761b460b48694a6536152653264b1b6806370b6a760b48694a6536152653264b1b6716370b6a761b460b4a6536152653264b1b6716370612060b49184a3b1b671703184b0612071baa5b4a1b460b474b154b140b1)) = box19941_17_gram85_run0 := by decide +kernel

private def box19941_17_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram85_run0.bind (run row19941Orientation.signs 32 0x918490849764b6a1b051904184b064b0b654b054506261526532b6a1637061b460b4b654653264b1b6a1b680637061b460b486946152653264b1b6806370b6a761b460b4869461526532a6b164b1b680637061b460b486946152653264b1b6806370b6a760b48694a6536152653264b1b6806370b6a761b460b48694a6536152653264b1b6806370b6a7))).map Grid.toRows)
private def box19941_17_gram85_run32 : Option (Grid 12) := box19941_17_gram85_run32Rows.map Grid.ofRows
private theorem box19941_17_gram85_run32_eq : (box19941_17_gram85_run0.bind (run row19941Orientation.signs 32 0x918490849764b6a1b051904184b064b0b654b054506261526532b6a1637061b460b4b654653264b1b6a1b680637061b460b486946152653264b1b6806370b6a761b460b4869461526532a6b164b1b680637061b460b486946152653264b1b6806370b6a760b48694a6536152653264b1b6806370b6a761b460b48694a6536152653264b1b6806370b6a7)) = box19941_17_gram85_run32 := by decide +kernel

private def box19941_17_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram85_run32.bind (run row19941Orientation.signs 32 0x918490849764b6a1b051904184b064b0b654b054506261526532b6a1637061b460b4b654653264b1b6a1b680637061b460b486946152653264b1b6806370b6a761b460b4869461526532))).map Grid.toRows)
private def box19941_17_gram85_run64 : Option (Grid 12) := box19941_17_gram85_run64Rows.map Grid.ofRows
private theorem box19941_17_gram85_run64_eq : (box19941_17_gram85_run32.bind (run row19941Orientation.signs 32 0x918490849764b6a1b051904184b064b0b654b054506261526532b6a1637061b460b4b654653264b1b6a1b680637061b460b486946152653264b1b6806370b6a761b460b4869461526532)) = box19941_17_gram85_run64 := by decide +kernel

private def box19941_17_gram85_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram85_run64.bind (run row19941Orientation.signs 5 0x918490849764b6a1b051))).map Grid.toRows)
private def box19941_17_gram85_run96 : Option (Grid 12) := box19941_17_gram85_run96Rows.map Grid.ofRows
private theorem box19941_17_gram85_run96_eq : (box19941_17_gram85_run64.bind (run row19941Orientation.signs 5 0x918490849764b6a1b051)) = box19941_17_gram85_run96 := by decide +kernel

private theorem box19941_17_gram85_run : box19941_17_gram84_left.bind (run row19941Orientation.signs 101 0x918490849764b6a1b051904184b064b0b654b054506261526532b6a1637061b460b4b654653264b1b6a1b680637061b460b486946152653264b1b6806370b6a761b460b4869461526532a6b164b1b680637061b460b486946152653264b1b6806370b6a760b48694a6536152653264b1b6806370b6a761b460b48694a6536152653264b1b6806370b6a760b48694a6536152653264b1b6716370b6a761b460b4a6536152653264b1b6716370612060b49184a3b1b671703184b0612071baa5b4a1b460b474b154b140b1) = box19941_17_gram85_run96 :=
  run_from_eq row19941Orientation.signs 32 69 0x918490849764b6a1b051904184b064b0b654b054506261526532b6a1637061b460b4b654653264b1b6a1b680637061b460b486946152653264b1b6806370b6a761b460b4869461526532a6b164b1b680637061b460b486946152653264b1b6806370b6a760b48694a6536152653264b1b6806370b6a761b460b48694a6536152653264b1b6806370b6a760b48694a6536152653264b1b6716370b6a761b460b4a6536152653264b1b6716370612060b49184a3b1b671703184b0612071baa5b4a1b460b474b154b140b1 box19941_17_gram85_run0_eq (run_from_eq row19941Orientation.signs 32 37 0x918490849764b6a1b051904184b064b0b654b054506261526532b6a1637061b460b4b654653264b1b6a1b680637061b460b486946152653264b1b6806370b6a761b460b4869461526532a6b164b1b680637061b460b486946152653264b1b6806370b6a760b48694a6536152653264b1b6806370b6a761b460b48694a6536152653264b1b6806370b6a7 box19941_17_gram85_run32_eq (run_from_eq row19941Orientation.signs 32 5 0x918490849764b6a1b051904184b064b0b654b054506261526532b6a1637061b460b4b654653264b1b6a1b680637061b460b486946152653264b1b6806370b6a761b460b4869461526532 box19941_17_gram85_run64_eq (box19941_17_gram85_run96_eq)))

private def box19941_17_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram85_run96 0 0 1 11 (63098096837456) false).map Grid.toRows)
private def box19941_17_gram85_left : Option (Grid 12) := box19941_17_gram85_leftRows.map Grid.ofRows
private theorem box19941_17_gram85_left_eq : splitChild? row19941Orientation.signs box19941_17_gram85_run96 0 0 1 11 (63098096837456) false = box19941_17_gram85_left := by decide +kernel

private def box19941_17_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram85_run96 0 0 1 11 (63098096837456) true).map Grid.toRows)
private def box19941_17_gram85_right : Option (Grid 12) := box19941_17_gram85_rightRows.map Grid.ofRows
private theorem box19941_17_gram85_right_eq : splitChild? row19941Orientation.signs box19941_17_gram85_run96 0 0 1 11 (63098096837456) true = box19941_17_gram85_right := by decide +kernel

private def box19941_17_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram85_left.bind (run row19941Orientation.signs 14 0x906490626052653264b150b140b1b6a192719761b03163b061b0b630))).map Grid.toRows)
private def box19941_17_gram86_run0 : Option (Grid 12) := box19941_17_gram86_run0Rows.map Grid.ofRows
private theorem box19941_17_gram86_run0_eq : (box19941_17_gram85_left.bind (run row19941Orientation.signs 14 0x906490626052653264b150b140b1b6a192719761b03163b061b0b630)) = box19941_17_gram86_run0 := by decide +kernel

private theorem box19941_17_gram86_run : box19941_17_gram85_left.bind (run row19941Orientation.signs 14 0x906490626052653264b150b140b1b6a192719761b03163b061b0b630) = box19941_17_gram86_run0 :=
  box19941_17_gram86_run0_eq

def box19941_17_gram86 : Tree 12 := .close 14 0x906490626052653264b150b140b1b6a192719761b03163b061b0b630
private theorem box19941_17_gram86_checked : box19941_17_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram85_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram86_run (by decide +kernel)

private def box19941_17_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram85_right.bind (run row19941Orientation.signs 5 0x80949062927197617261))).map Grid.toRows)
private def box19941_17_gram87_run0 : Option (Grid 12) := box19941_17_gram87_run0Rows.map Grid.ofRows
private theorem box19941_17_gram87_run0_eq : (box19941_17_gram85_right.bind (run row19941Orientation.signs 5 0x80949062927197617261)) = box19941_17_gram87_run0 := by decide +kernel

private theorem box19941_17_gram87_run : box19941_17_gram85_right.bind (run row19941Orientation.signs 5 0x80949062927197617261) = box19941_17_gram87_run0 :=
  box19941_17_gram87_run0_eq

def box19941_17_gram87 : Tree 12 := .close 5 0x80949062927197617261
private theorem box19941_17_gram87_checked : box19941_17_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram85_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram87_run (by decide +kernel)

def box19941_17_gram85 : Tree 12 := .split 101 0x918490849764b6a1b051904184b064b0b654b054506261526532b6a1637061b460b4b654653264b1b6a1b680637061b460b486946152653264b1b6806370b6a761b460b4869461526532a6b164b1b680637061b460b486946152653264b1b6806370b6a760b48694a6536152653264b1b6806370b6a761b460b48694a6536152653264b1b6806370b6a760b48694a6536152653264b1b6716370b6a761b460b4a6536152653264b1b6716370612060b49184a3b1b671703184b0612071baa5b4a1b460b474b154b140b1 1 11 (63098096837456) box19941_17_gram86 box19941_17_gram87
private theorem box19941_17_gram85_checked : box19941_17_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram84_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram85_run box19941_17_gram85_left_eq box19941_17_gram85_right_eq box19941_17_gram86_checked box19941_17_gram87_checked

private def box19941_17_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram84_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_17_gram88_run0 : Option (Grid 12) := box19941_17_gram88_run0Rows.map Grid.ofRows
private theorem box19941_17_gram88_run0_eq : (box19941_17_gram84_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_17_gram88_run0 := by decide +kernel

private theorem box19941_17_gram88_run : box19941_17_gram84_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_17_gram88_run0 :=
  box19941_17_gram88_run0_eq

def box19941_17_gram88 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_17_gram88_checked : box19941_17_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram84_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram88_run (by decide +kernel)

def box19941_17_gram84 : Tree 12 := .split 14 0x6052653250b1b671657174ba71ba81b3b073b65270b1b251b051b731 4 11 (57337508458918) box19941_17_gram85 box19941_17_gram88
private theorem box19941_17_gram84_checked : box19941_17_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram82_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram84_run box19941_17_gram84_left_eq box19941_17_gram84_right_eq box19941_17_gram85_checked box19941_17_gram88_checked

def box19941_17_gram82 : Tree 12 := .split 7 0x8173b073708171ba87b381b3b731 1 11 (57337508458918) box19941_17_gram83 box19941_17_gram84
private theorem box19941_17_gram82_checked : box19941_17_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram81_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram82_run box19941_17_gram82_left_eq box19941_17_gram82_right_eq box19941_17_gram83_checked box19941_17_gram84_checked

private def box19941_17_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram81_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3))).map Grid.toRows)
private def box19941_17_gram89_run0 : Option (Grid 12) := box19941_17_gram89_run0Rows.map Grid.ofRows
private theorem box19941_17_gram89_run0_eq : (box19941_17_gram81_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3)) = box19941_17_gram89_run0 := by decide +kernel

private theorem box19941_17_gram89_run : box19941_17_gram81_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3) = box19941_17_gram89_run0 :=
  box19941_17_gram89_run0_eq

private def box19941_17_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram89_run0 0 0 1 11 (57337508458918) false).map Grid.toRows)
private def box19941_17_gram89_left : Option (Grid 12) := box19941_17_gram89_leftRows.map Grid.ofRows
private theorem box19941_17_gram89_left_eq : splitChild? row19941Orientation.signs box19941_17_gram89_run0 0 0 1 11 (57337508458918) false = box19941_17_gram89_left := by decide +kernel

private def box19941_17_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram89_run0 0 0 1 11 (57337508458918) true).map Grid.toRows)
private def box19941_17_gram89_right : Option (Grid 12) := box19941_17_gram89_rightRows.map Grid.ofRows
private theorem box19941_17_gram89_right_eq : splitChild? row19941Orientation.signs box19941_17_gram89_run0 0 0 1 11 (57337508458918) true = box19941_17_gram89_right := by decide +kernel

private def box19941_17_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram89_left.bind (run row19941Orientation.signs 6 0xb15353b1531050b1b051b031))).map Grid.toRows)
private def box19941_17_gram90_run0 : Option (Grid 12) := box19941_17_gram90_run0Rows.map Grid.ofRows
private theorem box19941_17_gram90_run0_eq : (box19941_17_gram89_left.bind (run row19941Orientation.signs 6 0xb15353b1531050b1b051b031)) = box19941_17_gram90_run0 := by decide +kernel

private theorem box19941_17_gram90_run : box19941_17_gram89_left.bind (run row19941Orientation.signs 6 0xb15353b1531050b1b051b031) = box19941_17_gram90_run0 :=
  box19941_17_gram90_run0_eq

def box19941_17_gram90 : Tree 12 := .close 6 0xb15353b1531050b1b051b031
private theorem box19941_17_gram90_checked : box19941_17_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram89_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram90_run (by decide +kernel)

private def box19941_17_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram89_right.bind (run row19941Orientation.signs 32 0x90646053904390626052653260b192319031503164b061b0b680632032108694938491842153b6526052653253b143b184b064b02150632053104310b21080b3605250b140b1b0318173b0737081b67181b3b652b251b051b731))).map Grid.toRows)
private def box19941_17_gram91_run0 : Option (Grid 12) := box19941_17_gram91_run0Rows.map Grid.ofRows
private theorem box19941_17_gram91_run0_eq : (box19941_17_gram89_right.bind (run row19941Orientation.signs 32 0x90646053904390626052653260b192319031503164b061b0b680632032108694938491842153b6526052653253b143b184b064b02150632053104310b21080b3605250b140b1b0318173b0737081b67181b3b652b251b051b731)) = box19941_17_gram91_run0 := by decide +kernel

private def box19941_17_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram91_run0.bind (run row19941Orientation.signs 13 0x90646053904390626052653260b192319031503164b061b0b680))).map Grid.toRows)
private def box19941_17_gram91_run32 : Option (Grid 12) := box19941_17_gram91_run32Rows.map Grid.ofRows
private theorem box19941_17_gram91_run32_eq : (box19941_17_gram91_run0.bind (run row19941Orientation.signs 13 0x90646053904390626052653260b192319031503164b061b0b680)) = box19941_17_gram91_run32 := by decide +kernel

private theorem box19941_17_gram91_run : box19941_17_gram89_right.bind (run row19941Orientation.signs 45 0x90646053904390626052653260b192319031503164b061b0b680632032108694938491842153b6526052653253b143b184b064b02150632053104310b21080b3605250b140b1b0318173b0737081b67181b3b652b251b051b731) = box19941_17_gram91_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x90646053904390626052653260b192319031503164b061b0b680632032108694938491842153b6526052653253b143b184b064b02150632053104310b21080b3605250b140b1b0318173b0737081b67181b3b652b251b051b731 box19941_17_gram91_run0_eq (box19941_17_gram91_run32_eq)

def box19941_17_gram91 : Tree 12 := .close 45 0x90646053904390626052653260b192319031503164b061b0b680632032108694938491842153b6526052653253b143b184b064b02150632053104310b21080b3605250b140b1b0318173b0737081b67181b3b652b251b051b731
private theorem box19941_17_gram91_checked : box19941_17_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram89_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram91_run (by decide +kernel)

def box19941_17_gram89 : Tree 12 := .split 4 0xb073708187b381b3 1 11 (57337508458918) box19941_17_gram90 box19941_17_gram91
private theorem box19941_17_gram89_checked : box19941_17_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram81_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram89_run box19941_17_gram89_left_eq box19941_17_gram89_right_eq box19941_17_gram90_checked box19941_17_gram91_checked

def box19941_17_gram81 : Tree 12 := .split 1 0xa1b4 3 11 (-126464569001376) box19941_17_gram82 box19941_17_gram89
private theorem box19941_17_gram81_checked : box19941_17_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram67_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram81_run box19941_17_gram81_left_eq box19941_17_gram81_right_eq box19941_17_gram82_checked box19941_17_gram89_checked

def box19941_17_gram67 : Tree 12 := .split 0 0x0 4 11 (45816331701842) box19941_17_gram68 box19941_17_gram81
theorem box19941_17_gram67_checked : box19941_17_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram47_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram67_run box19941_17_gram67_left_eq box19941_17_gram67_right_eq box19941_17_gram68_checked box19941_17_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

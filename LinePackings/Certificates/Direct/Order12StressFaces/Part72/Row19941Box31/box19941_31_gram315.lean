module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_31_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram314_left.bind (run row19941Orientation.signs 5 0xa25143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_31_gram315_run0 : Option (Grid 12) := box19941_31_gram315_run0Rows.map Grid.ofRows
private theorem box19941_31_gram315_run0_eq : (box19941_31_gram314_left.bind (run row19941Orientation.signs 5 0xa25143baa5b4a1b454b1)) = box19941_31_gram315_run0 := by decide +kernel

private theorem box19941_31_gram315_run : box19941_31_gram314_left.bind (run row19941Orientation.signs 5 0xa25143baa5b4a1b454b1) = box19941_31_gram315_run0 :=
  box19941_31_gram315_run0_eq

private def box19941_31_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram315_run0 0 0 1 11 (80846566055897) false).map Grid.toRows)
private def box19941_31_gram315_left : Option (Grid 12) := box19941_31_gram315_leftRows.map Grid.ofRows
private theorem box19941_31_gram315_left_eq : splitChild? row19941Orientation.signs box19941_31_gram315_run0 0 0 1 11 (80846566055897) false = box19941_31_gram315_left := by decide +kernel

private def box19941_31_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram315_run0 0 0 1 11 (80846566055897) true).map Grid.toRows)
private def box19941_31_gram315_right : Option (Grid 12) := box19941_31_gram315_rightRows.map Grid.ofRows
private theorem box19941_31_gram315_right_eq : splitChild? row19941Orientation.signs box19941_31_gram315_run0 0 0 1 11 (80846566055897) true = box19941_31_gram315_right := by decide +kernel

private def box19941_31_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram315_left.bind (run row19941Orientation.signs 32 0xb6a761b421536152a632653264b1b671213063203210b6a761b4a25321536152a632653284b0213063203210a2532153605264b150b140b121303210b0732153a051a3412130321070b3a65321536532a5b17081b67143515341632071baa1b4b652605254b1a3b150b1b251b051b731))).map Grid.toRows)
private def box19941_31_gram316_run0 : Option (Grid 12) := box19941_31_gram316_run0Rows.map Grid.ofRows
private theorem box19941_31_gram316_run0_eq : (box19941_31_gram315_left.bind (run row19941Orientation.signs 32 0xb6a761b421536152a632653264b1b671213063203210b6a761b4a25321536152a632653284b0213063203210a2532153605264b150b140b121303210b0732153a051a3412130321070b3a65321536532a5b17081b67143515341632071baa1b4b652605254b1a3b150b1b251b051b731)) = box19941_31_gram316_run0 := by decide +kernel

private def box19941_31_gram316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram316_run0.bind (run row19941Orientation.signs 24 0xb6a761b421536152a632653264b1b671213063203210b6a761b4a25321536152a632653284b0213063203210a2532153))).map Grid.toRows)
private def box19941_31_gram316_run32 : Option (Grid 12) := box19941_31_gram316_run32Rows.map Grid.ofRows
private theorem box19941_31_gram316_run32_eq : (box19941_31_gram316_run0.bind (run row19941Orientation.signs 24 0xb6a761b421536152a632653264b1b671213063203210b6a761b4a25321536152a632653284b0213063203210a2532153)) = box19941_31_gram316_run32 := by decide +kernel

private theorem box19941_31_gram316_run : box19941_31_gram315_left.bind (run row19941Orientation.signs 56 0xb6a761b421536152a632653264b1b671213063203210b6a761b4a25321536152a632653284b0213063203210a2532153605264b150b140b121303210b0732153a051a3412130321070b3a65321536532a5b17081b67143515341632071baa1b4b652605254b1a3b150b1b251b051b731) = box19941_31_gram316_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0xb6a761b421536152a632653264b1b671213063203210b6a761b4a25321536152a632653284b0213063203210a2532153605264b150b140b121303210b0732153a051a3412130321070b3a65321536532a5b17081b67143515341632071baa1b4b652605254b1a3b150b1b251b051b731 box19941_31_gram316_run0_eq (box19941_31_gram316_run32_eq)

private def box19941_31_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram316_run32 0 0 3 11 (-114460207341170) false).map Grid.toRows)
private def box19941_31_gram316_left : Option (Grid 12) := box19941_31_gram316_leftRows.map Grid.ofRows
private theorem box19941_31_gram316_left_eq : splitChild? row19941Orientation.signs box19941_31_gram316_run32 0 0 3 11 (-114460207341170) false = box19941_31_gram316_left := by decide +kernel

private def box19941_31_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram316_run32 0 0 3 11 (-114460207341170) true).map Grid.toRows)
private def box19941_31_gram316_right : Option (Grid 12) := box19941_31_gram316_rightRows.map Grid.ofRows
private theorem box19941_31_gram316_right_eq : splitChild? row19941Orientation.signs box19941_31_gram316_run32 0 0 3 11 (-114460207341170) true = box19941_31_gram316_right := by decide +kernel

private def box19941_31_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram316_left.bind (run row19941Orientation.signs 7 0x8073605250b187b381b3b073b731))).map Grid.toRows)
private def box19941_31_gram317_run0 : Option (Grid 12) := box19941_31_gram317_run0Rows.map Grid.ofRows
private theorem box19941_31_gram317_run0_eq : (box19941_31_gram316_left.bind (run row19941Orientation.signs 7 0x8073605250b187b381b3b073b731)) = box19941_31_gram317_run0 := by decide +kernel

private theorem box19941_31_gram317_run : box19941_31_gram316_left.bind (run row19941Orientation.signs 7 0x8073605250b187b381b3b073b731) = box19941_31_gram317_run0 :=
  box19941_31_gram317_run0_eq

private def box19941_31_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram317_run0 0 0 4 11 (58437471865716) false).map Grid.toRows)
private def box19941_31_gram317_left : Option (Grid 12) := box19941_31_gram317_leftRows.map Grid.ofRows
private theorem box19941_31_gram317_left_eq : splitChild? row19941Orientation.signs box19941_31_gram317_run0 0 0 4 11 (58437471865716) false = box19941_31_gram317_left := by decide +kernel

private def box19941_31_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram317_run0 0 0 4 11 (58437471865716) true).map Grid.toRows)
private def box19941_31_gram317_right : Option (Grid 12) := box19941_31_gram317_rightRows.map Grid.ofRows
private theorem box19941_31_gram317_right_eq : splitChild? row19941Orientation.signs box19941_31_gram317_run0 0 0 4 11 (58437471865716) true = box19941_31_gram317_right := by decide +kernel

private def box19941_31_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram317_left.bind (run row19941Orientation.signs 32 0xb94021303210b6a7907691849781904184b0a63061b460b4918480a3215364b140b1b67184b063206120321061b460b4a8b3b0a381732153a3b1b671a051534143ba71baa5b4a1b454b140b1))).map Grid.toRows)
private def box19941_31_gram318_run0 : Option (Grid 12) := box19941_31_gram318_run0Rows.map Grid.ofRows
private theorem box19941_31_gram318_run0_eq : (box19941_31_gram317_left.bind (run row19941Orientation.signs 32 0xb94021303210b6a7907691849781904184b0a63061b460b4918480a3215364b140b1b67184b063206120321061b460b4a8b3b0a381732153a3b1b671a051534143ba71baa5b4a1b454b140b1)) = box19941_31_gram318_run0 := by decide +kernel

private def box19941_31_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram318_run0.bind (run row19941Orientation.signs 6 0xb94021303210b6a790769184))).map Grid.toRows)
private def box19941_31_gram318_run32 : Option (Grid 12) := box19941_31_gram318_run32Rows.map Grid.ofRows
private theorem box19941_31_gram318_run32_eq : (box19941_31_gram318_run0.bind (run row19941Orientation.signs 6 0xb94021303210b6a790769184)) = box19941_31_gram318_run32 := by decide +kernel

private theorem box19941_31_gram318_run : box19941_31_gram317_left.bind (run row19941Orientation.signs 38 0xb94021303210b6a7907691849781904184b0a63061b460b4918480a3215364b140b1b67184b063206120321061b460b4a8b3b0a381732153a3b1b671a051534143ba71baa5b4a1b454b140b1) = box19941_31_gram318_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0xb94021303210b6a7907691849781904184b0a63061b460b4918480a3215364b140b1b67184b063206120321061b460b4a8b3b0a381732153a3b1b671a051534143ba71baa5b4a1b454b140b1 box19941_31_gram318_run0_eq (box19941_31_gram318_run32_eq)

private def box19941_31_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram318_run32 0 0 1 11 (78045429282124) false).map Grid.toRows)
private def box19941_31_gram318_left : Option (Grid 12) := box19941_31_gram318_leftRows.map Grid.ofRows
private theorem box19941_31_gram318_left_eq : splitChild? row19941Orientation.signs box19941_31_gram318_run32 0 0 1 11 (78045429282124) false = box19941_31_gram318_left := by decide +kernel

private def box19941_31_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram318_run32 0 0 1 11 (78045429282124) true).map Grid.toRows)
private def box19941_31_gram318_right : Option (Grid 12) := box19941_31_gram318_rightRows.map Grid.ofRows
private theorem box19941_31_gram318_right_eq : splitChild? row19941Orientation.signs box19941_31_gram318_run32 0 0 1 11 (78045429282124) true = box19941_31_gram318_right := by decide +kernel

private def box19941_31_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram318_left.bind (run row19941Orientation.signs 15 0x54606540652060b46052653264b154b150b140b1b051b031632061203210))).map Grid.toRows)
private def box19941_31_gram319_run0 : Option (Grid 12) := box19941_31_gram319_run0Rows.map Grid.ofRows
private theorem box19941_31_gram319_run0_eq : (box19941_31_gram318_left.bind (run row19941Orientation.signs 15 0x54606540652060b46052653264b154b150b140b1b051b031632061203210)) = box19941_31_gram319_run0 := by decide +kernel

private theorem box19941_31_gram319_run : box19941_31_gram318_left.bind (run row19941Orientation.signs 15 0x54606540652060b46052653264b154b150b140b1b051b031632061203210) = box19941_31_gram319_run0 :=
  box19941_31_gram319_run0_eq

def box19941_31_gram319 : Tree 12 := .close 15 0x54606540652060b46052653264b154b150b140b1b051b031632061203210
private theorem box19941_31_gram319_checked : box19941_31_gram319.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram318_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram319_run (by decide +kernel)

private def box19941_31_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram318_right.bind (run row19941Orientation.signs 32 0x809480a39062605292a0a9409084a8b380a3a2539062a3b192b150b140b1b251a051534184b0b9809076b265a5b4a1b460b470b3b0a380a3605254b1a3b150b140b19781b031))).map Grid.toRows)
private def box19941_31_gram320_run0 : Option (Grid 12) := box19941_31_gram320_run0Rows.map Grid.ofRows
private theorem box19941_31_gram320_run0_eq : (box19941_31_gram318_right.bind (run row19941Orientation.signs 32 0x809480a39062605292a0a9409084a8b380a3a2539062a3b192b150b140b1b251a051534184b0b9809076b265a5b4a1b460b470b3b0a380a3605254b1a3b150b140b19781b031)) = box19941_31_gram320_run0 := by decide +kernel

private def box19941_31_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram320_run0.bind (run row19941Orientation.signs 3 0x809480a39062))).map Grid.toRows)
private def box19941_31_gram320_run32 : Option (Grid 12) := box19941_31_gram320_run32Rows.map Grid.ofRows
private theorem box19941_31_gram320_run32_eq : (box19941_31_gram320_run0.bind (run row19941Orientation.signs 3 0x809480a39062)) = box19941_31_gram320_run32 := by decide +kernel

private theorem box19941_31_gram320_run : box19941_31_gram318_right.bind (run row19941Orientation.signs 35 0x809480a39062605292a0a9409084a8b380a3a2539062a3b192b150b140b1b251a051534184b0b9809076b265a5b4a1b460b470b3b0a380a3605254b1a3b150b140b19781b031) = box19941_31_gram320_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x809480a39062605292a0a9409084a8b380a3a2539062a3b192b150b140b1b251a051534184b0b9809076b265a5b4a1b460b470b3b0a380a3605254b1a3b150b140b19781b031 box19941_31_gram320_run0_eq (box19941_31_gram320_run32_eq)

def box19941_31_gram320 : Tree 12 := .close 35 0x809480a39062605292a0a9409084a8b380a3a2539062a3b192b150b140b1b251a051534184b0b9809076b265a5b4a1b460b470b3b0a380a3605254b1a3b150b140b19781b031
private theorem box19941_31_gram320_checked : box19941_31_gram320.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram318_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram320_run (by decide +kernel)

def box19941_31_gram318 : Tree 12 := .split 38 0xb94021303210b6a7907691849781904184b0a63061b460b4918480a3215364b140b1b67184b063206120321061b460b4a8b3b0a381732153a3b1b671a051534143ba71baa5b4a1b454b140b1 1 11 (78045429282124) box19941_31_gram319 box19941_31_gram320
private theorem box19941_31_gram318_checked : box19941_31_gram318.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram317_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram318_run box19941_31_gram318_left_eq box19941_31_gram318_right_eq box19941_31_gram319_checked box19941_31_gram320_checked

private def box19941_31_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram317_right.bind (run row19941Orientation.signs 32 0x6120b6a761b460b4215364b197819184b671904184b0b940a63021306120321061b460b49184817380732153b671a0515341703184b0612043ba71baa1b460b454b140b1b671))).map Grid.toRows)
private def box19941_31_gram321_run0 : Option (Grid 12) := box19941_31_gram321_run0Rows.map Grid.ofRows
private theorem box19941_31_gram321_run0_eq : (box19941_31_gram317_right.bind (run row19941Orientation.signs 32 0x6120b6a761b460b4215364b197819184b671904184b0b940a63021306120321061b460b49184817380732153b671a0515341703184b0612043ba71baa1b460b454b140b1b671)) = box19941_31_gram321_run0 := by decide +kernel

private def box19941_31_gram321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram321_run0.bind (run row19941Orientation.signs 3 0x6120b6a761b4))).map Grid.toRows)
private def box19941_31_gram321_run32 : Option (Grid 12) := box19941_31_gram321_run32Rows.map Grid.ofRows
private theorem box19941_31_gram321_run32_eq : (box19941_31_gram321_run0.bind (run row19941Orientation.signs 3 0x6120b6a761b4)) = box19941_31_gram321_run32 := by decide +kernel

private theorem box19941_31_gram321_run : box19941_31_gram317_right.bind (run row19941Orientation.signs 35 0x6120b6a761b460b4215364b197819184b671904184b0b940a63021306120321061b460b49184817380732153b671a0515341703184b0612043ba71baa1b460b454b140b1b671) = box19941_31_gram321_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x6120b6a761b460b4215364b197819184b671904184b0b940a63021306120321061b460b49184817380732153b671a0515341703184b0612043ba71baa1b460b454b140b1b671 box19941_31_gram321_run0_eq (box19941_31_gram321_run32_eq)

private def box19941_31_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram321_run32 0 0 1 11 (78045429282124) false).map Grid.toRows)
private def box19941_31_gram321_left : Option (Grid 12) := box19941_31_gram321_leftRows.map Grid.ofRows
private theorem box19941_31_gram321_left_eq : splitChild? row19941Orientation.signs box19941_31_gram321_run32 0 0 1 11 (78045429282124) false = box19941_31_gram321_left := by decide +kernel

private def box19941_31_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram321_run32 0 0 1 11 (78045429282124) true).map Grid.toRows)
private def box19941_31_gram321_right : Option (Grid 12) := box19941_31_gram321_rightRows.map Grid.ofRows
private theorem box19941_31_gram321_right_eq : splitChild? row19941Orientation.signs box19941_31_gram321_run32 0 0 1 11 (78045429282124) true = box19941_31_gram321_right := by decide +kernel

private def box19941_31_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram321_left.bind (run row19941Orientation.signs 16 0xb6a0b640b630a630a0b460b46052653264b1a3b150b140b1b051b03163703210))).map Grid.toRows)
private def box19941_31_gram322_run0 : Option (Grid 12) := box19941_31_gram322_run0Rows.map Grid.ofRows
private theorem box19941_31_gram322_run0_eq : (box19941_31_gram321_left.bind (run row19941Orientation.signs 16 0xb6a0b640b630a630a0b460b46052653264b1a3b150b140b1b051b03163703210)) = box19941_31_gram322_run0 := by decide +kernel

private theorem box19941_31_gram322_run : box19941_31_gram321_left.bind (run row19941Orientation.signs 16 0xb6a0b640b630a630a0b460b46052653264b1a3b150b140b1b051b03163703210) = box19941_31_gram322_run0 :=
  box19941_31_gram322_run0_eq

def box19941_31_gram322 : Tree 12 := .close 16 0xb6a0b640b630a630a0b460b46052653264b1a3b150b140b1b051b03163703210
private theorem box19941_31_gram322_checked : box19941_31_gram322.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram321_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram322_run (by decide +kernel)

private def box19941_31_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram321_right.bind (run row19941Orientation.signs 32 0x40988094906284b092a0a980a94060b49084a8b38073a2539062a5b1a3b192b1b671b251a051534184b0b9806180321043ba71ba9076b265a5b4a1b460b486949184908487b381b360526532a5b164b154b1a3b150b140b1b671b731b031637021303210))).map Grid.toRows)
private def box19941_31_gram323_run0 : Option (Grid 12) := box19941_31_gram323_run0Rows.map Grid.ofRows
private theorem box19941_31_gram323_run0_eq : (box19941_31_gram321_right.bind (run row19941Orientation.signs 32 0x40988094906284b092a0a980a94060b49084a8b38073a2539062a5b1a3b192b1b671b251a051534184b0b9806180321043ba71ba9076b265a5b4a1b460b486949184908487b381b360526532a5b164b154b1a3b150b140b1b671b731b031637021303210)) = box19941_31_gram323_run0 := by decide +kernel

private def box19941_31_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram323_run0.bind (run row19941Orientation.signs 18 0x40988094906284b092a0a980a94060b49084a8b38073a2539062a5b1a3b192b1b671b251))).map Grid.toRows)
private def box19941_31_gram323_run32 : Option (Grid 12) := box19941_31_gram323_run32Rows.map Grid.ofRows
private theorem box19941_31_gram323_run32_eq : (box19941_31_gram323_run0.bind (run row19941Orientation.signs 18 0x40988094906284b092a0a980a94060b49084a8b38073a2539062a5b1a3b192b1b671b251)) = box19941_31_gram323_run32 := by decide +kernel

private theorem box19941_31_gram323_run : box19941_31_gram321_right.bind (run row19941Orientation.signs 50 0x40988094906284b092a0a980a94060b49084a8b38073a2539062a5b1a3b192b1b671b251a051534184b0b9806180321043ba71ba9076b265a5b4a1b460b486949184908487b381b360526532a5b164b154b1a3b150b140b1b671b731b031637021303210) = box19941_31_gram323_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x40988094906284b092a0a980a94060b49084a8b38073a2539062a5b1a3b192b1b671b251a051534184b0b9806180321043ba71ba9076b265a5b4a1b460b486949184908487b381b360526532a5b164b154b1a3b150b140b1b671b731b031637021303210 box19941_31_gram323_run0_eq (box19941_31_gram323_run32_eq)

def box19941_31_gram323 : Tree 12 := .close 50 0x40988094906284b092a0a980a94060b49084a8b38073a2539062a5b1a3b192b1b671b251a051534184b0b9806180321043ba71ba9076b265a5b4a1b460b486949184908487b381b360526532a5b164b154b1a3b150b140b1b671b731b031637021303210
private theorem box19941_31_gram323_checked : box19941_31_gram323.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram321_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram323_run (by decide +kernel)

def box19941_31_gram321 : Tree 12 := .split 35 0x6120b6a761b460b4215364b197819184b671904184b0b940a63021306120321061b460b49184817380732153b671a0515341703184b0612043ba71baa1b460b454b140b1b671 1 11 (78045429282124) box19941_31_gram322 box19941_31_gram323
private theorem box19941_31_gram321_checked : box19941_31_gram321.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram317_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram321_run box19941_31_gram321_left_eq box19941_31_gram321_right_eq box19941_31_gram322_checked box19941_31_gram323_checked

def box19941_31_gram317 : Tree 12 := .split 7 0x8073605250b187b381b3b073b731 4 11 (58437471865716) box19941_31_gram318 box19941_31_gram321
private theorem box19941_31_gram317_checked : box19941_31_gram317.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram316_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram317_run box19941_31_gram317_left_eq box19941_31_gram317_right_eq box19941_31_gram318_checked box19941_31_gram321_checked

private def box19941_31_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram316_right.bind (run row19941Orientation.signs 32 0x90646053904390626052653253b160b1b67163519231903164b061b0b6a0b68032502150b730a63063205310a3b461b4a0b460b486949384918484b381b380b381436052653264b143b150b140b1b671b03163203210))).map Grid.toRows)
private def box19941_31_gram324_run0 : Option (Grid 12) := box19941_31_gram324_run0Rows.map Grid.ofRows
private theorem box19941_31_gram324_run0_eq : (box19941_31_gram316_right.bind (run row19941Orientation.signs 32 0x90646053904390626052653253b160b1b67163519231903164b061b0b6a0b68032502150b730a63063205310a3b461b4a0b460b486949384918484b381b380b381436052653264b143b150b140b1b671b03163203210)) = box19941_31_gram324_run0 := by decide +kernel

private def box19941_31_gram324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram324_run0.bind (run row19941Orientation.signs 11 0x90646053904390626052653253b160b1b67163519231))).map Grid.toRows)
private def box19941_31_gram324_run32 : Option (Grid 12) := box19941_31_gram324_run32Rows.map Grid.ofRows
private theorem box19941_31_gram324_run32_eq : (box19941_31_gram324_run0.bind (run row19941Orientation.signs 11 0x90646053904390626052653253b160b1b67163519231)) = box19941_31_gram324_run32 := by decide +kernel

private theorem box19941_31_gram324_run : box19941_31_gram316_right.bind (run row19941Orientation.signs 43 0x90646053904390626052653253b160b1b67163519231903164b061b0b6a0b68032502150b730a63063205310a3b461b4a0b460b486949384918484b381b380b381436052653264b143b150b140b1b671b03163203210) = box19941_31_gram324_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x90646053904390626052653253b160b1b67163519231903164b061b0b6a0b68032502150b730a63063205310a3b461b4a0b460b486949384918484b381b380b381436052653264b143b150b140b1b671b03163203210 box19941_31_gram324_run0_eq (box19941_31_gram324_run32_eq)

def box19941_31_gram324 : Tree 12 := .close 43 0x90646053904390626052653253b160b1b67163519231903164b061b0b6a0b68032502150b730a63063205310a3b461b4a0b460b486949384918484b381b380b381436052653264b143b150b140b1b671b03163203210
private theorem box19941_31_gram324_checked : box19941_31_gram324.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram316_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram324_run (by decide +kernel)

def box19941_31_gram316 : Tree 12 := .split 56 0xb6a761b421536152a632653264b1b671213063203210b6a761b4a25321536152a632653284b0213063203210a2532153605264b150b140b121303210b0732153a051a3412130321070b3a65321536532a5b17081b67143515341632071baa1b4b652605254b1a3b150b1b251b051b731 3 11 (-114460207341170) box19941_31_gram317 box19941_31_gram324
private theorem box19941_31_gram316_checked : box19941_31_gram316.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram315_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram316_run box19941_31_gram316_left_eq box19941_31_gram316_right_eq box19941_31_gram317_checked box19941_31_gram324_checked

private def box19941_31_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram315_right.bind (run row19941Orientation.signs 32 0xb6a760b421536052a63250b1b671a341403184b064b0a6302130632061203210b0738073a25321534351a051a34153414031a1b487b370b3b6526052a5b154b143b150b1b671b251b051b731))).map Grid.toRows)
private def box19941_31_gram325_run0 : Option (Grid 12) := box19941_31_gram325_run0Rows.map Grid.ofRows
private theorem box19941_31_gram325_run0_eq : (box19941_31_gram315_right.bind (run row19941Orientation.signs 32 0xb6a760b421536052a63250b1b671a341403184b064b0a6302130632061203210b0738073a25321534351a051a34153414031a1b487b370b3b6526052a5b154b143b150b1b671b251b051b731)) = box19941_31_gram325_run0 := by decide +kernel

private def box19941_31_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram325_run0.bind (run row19941Orientation.signs 6 0xb6a760b421536052a63250b1))).map Grid.toRows)
private def box19941_31_gram325_run32 : Option (Grid 12) := box19941_31_gram325_run32Rows.map Grid.ofRows
private theorem box19941_31_gram325_run32_eq : (box19941_31_gram325_run0.bind (run row19941Orientation.signs 6 0xb6a760b421536052a63250b1)) = box19941_31_gram325_run32 := by decide +kernel

private theorem box19941_31_gram325_run : box19941_31_gram315_right.bind (run row19941Orientation.signs 38 0xb6a760b421536052a63250b1b671a341403184b064b0a6302130632061203210b0738073a25321534351a051a34153414031a1b487b370b3b6526052a5b154b143b150b1b671b251b051b731) = box19941_31_gram325_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0xb6a760b421536052a63250b1b671a341403184b064b0a6302130632061203210b0738073a25321534351a051a34153414031a1b487b370b3b6526052a5b154b143b150b1b671b251b051b731 box19941_31_gram325_run0_eq (box19941_31_gram325_run32_eq)

private def box19941_31_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram325_run32 0 0 3 11 (-114460207341170) false).map Grid.toRows)
private def box19941_31_gram325_left : Option (Grid 12) := box19941_31_gram325_leftRows.map Grid.ofRows
private theorem box19941_31_gram325_left_eq : splitChild? row19941Orientation.signs box19941_31_gram325_run32 0 0 3 11 (-114460207341170) false = box19941_31_gram325_left := by decide +kernel

private def box19941_31_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram325_run32 0 0 3 11 (-114460207341170) true).map Grid.toRows)
private def box19941_31_gram325_right : Option (Grid 12) := box19941_31_gram325_rightRows.map Grid.ofRows
private theorem box19941_31_gram325_right_eq : splitChild? row19941Orientation.signs box19941_31_gram325_run32 0 0 3 11 (-114460207341170) true = box19941_31_gram325_right := by decide +kernel

private def box19941_31_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram325_left.bind (run row19941Orientation.signs 32 0x84908410409880948173906292b1b251b980b94021303210b26560b49184908421539062653263b192b190b1b671b25184b0b980618021303210b6a79076b26560b49184b97471838173807321536052653263b150b19781b67153419041403184b064b0a63021306120321074ba43ba71bab6a786a760b49184a8b387b381b370b3b0732153a63264b1a3b153b143b1b671b731b0312130632061203210))).map Grid.toRows)
private def box19941_31_gram326_run0 : Option (Grid 12) := box19941_31_gram326_run0Rows.map Grid.ofRows
private theorem box19941_31_gram326_run0_eq : (box19941_31_gram325_left.bind (run row19941Orientation.signs 32 0x84908410409880948173906292b1b251b980b94021303210b26560b49184908421539062653263b192b190b1b671b25184b0b980618021303210b6a79076b26560b49184b97471838173807321536052653263b150b19781b67153419041403184b064b0a63021306120321074ba43ba71bab6a786a760b49184a8b387b381b370b3b0732153a63264b1a3b153b143b1b671b731b0312130632061203210)) = box19941_31_gram326_run0 := by decide +kernel

private def box19941_31_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram326_run0.bind (run row19941Orientation.signs 32 0x84908410409880948173906292b1b251b980b94021303210b26560b49184908421539062653263b192b190b1b671b25184b0b980618021303210b6a79076b26560b49184b97471838173807321536052653263b150b19781b67153419041))).map Grid.toRows)
private def box19941_31_gram326_run32 : Option (Grid 12) := box19941_31_gram326_run32Rows.map Grid.ofRows
private theorem box19941_31_gram326_run32_eq : (box19941_31_gram326_run0.bind (run row19941Orientation.signs 32 0x84908410409880948173906292b1b251b980b94021303210b26560b49184908421539062653263b192b190b1b671b25184b0b980618021303210b6a79076b26560b49184b97471838173807321536052653263b150b19781b67153419041)) = box19941_31_gram326_run32 := by decide +kernel

private def box19941_31_gram326_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram326_run32.bind (run row19941Orientation.signs 15 0x84908410409880948173906292b1b251b980b94021303210b26560b49184))).map Grid.toRows)
private def box19941_31_gram326_run64 : Option (Grid 12) := box19941_31_gram326_run64Rows.map Grid.ofRows
private theorem box19941_31_gram326_run64_eq : (box19941_31_gram326_run32.bind (run row19941Orientation.signs 15 0x84908410409880948173906292b1b251b980b94021303210b26560b49184)) = box19941_31_gram326_run64 := by decide +kernel

private theorem box19941_31_gram326_run : box19941_31_gram325_left.bind (run row19941Orientation.signs 79 0x84908410409880948173906292b1b251b980b94021303210b26560b49184908421539062653263b192b190b1b671b25184b0b980618021303210b6a79076b26560b49184b97471838173807321536052653263b150b19781b67153419041403184b064b0a63021306120321074ba43ba71bab6a786a760b49184a8b387b381b370b3b0732153a63264b1a3b153b143b1b671b731b0312130632061203210) = box19941_31_gram326_run64 :=
  run_from_eq row19941Orientation.signs 32 47 0x84908410409880948173906292b1b251b980b94021303210b26560b49184908421539062653263b192b190b1b671b25184b0b980618021303210b6a79076b26560b49184b97471838173807321536052653263b150b19781b67153419041403184b064b0a63021306120321074ba43ba71bab6a786a760b49184a8b387b381b370b3b0732153a63264b1a3b153b143b1b671b731b0312130632061203210 box19941_31_gram326_run0_eq (run_from_eq row19941Orientation.signs 32 15 0x84908410409880948173906292b1b251b980b94021303210b26560b49184908421539062653263b192b190b1b671b25184b0b980618021303210b6a79076b26560b49184b97471838173807321536052653263b150b19781b67153419041 box19941_31_gram326_run32_eq (box19941_31_gram326_run64_eq))

def box19941_31_gram326 : Tree 12 := .close 79 0x84908410409880948173906292b1b251b980b94021303210b26560b49184908421539062653263b192b190b1b671b25184b0b980618021303210b6a79076b26560b49184b97471838173807321536052653263b150b19781b67153419041403184b064b0a63021306120321074ba43ba71bab6a786a760b49184a8b387b381b370b3b0732153a63264b1a3b153b143b1b671b731b0312130632061203210
private theorem box19941_31_gram326_checked : box19941_31_gram326.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram325_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram326_run (by decide +kernel)

private def box19941_31_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram325_right.bind (run row19941Orientation.signs 4 0x807387b381b370b3))).map Grid.toRows)
private def box19941_31_gram327_run0 : Option (Grid 12) := box19941_31_gram327_run0Rows.map Grid.ofRows
private theorem box19941_31_gram327_run0_eq : (box19941_31_gram325_right.bind (run row19941Orientation.signs 4 0x807387b381b370b3)) = box19941_31_gram327_run0 := by decide +kernel

private theorem box19941_31_gram327_run : box19941_31_gram325_right.bind (run row19941Orientation.signs 4 0x807387b381b370b3) = box19941_31_gram327_run0 :=
  box19941_31_gram327_run0_eq

private def box19941_31_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram327_run0 0 0 4 11 (58437471865716) false).map Grid.toRows)
private def box19941_31_gram327_left : Option (Grid 12) := box19941_31_gram327_leftRows.map Grid.ofRows
private theorem box19941_31_gram327_left_eq : splitChild? row19941Orientation.signs box19941_31_gram327_run0 0 0 4 11 (58437471865716) false = box19941_31_gram327_left := by decide +kernel

private def box19941_31_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram327_run0 0 0 4 11 (58437471865716) true).map Grid.toRows)
private def box19941_31_gram327_right : Option (Grid 12) := box19941_31_gram327_rightRows.map Grid.ofRows
private theorem box19941_31_gram327_right_eq : splitChild? row19941Orientation.signs box19941_31_gram327_run0 0 0 4 11 (58437471865716) true = box19941_31_gram327_right := by decide +kernel

private def box19941_31_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram327_left.bind (run row19941Orientation.signs 32 0x809480a39062a05184b092a0a940908480a3a25390626052653292b150b1b25184b0b980b940213063203210907660b49184a8b3b0a380a32153605265329781b671a051a34153415031403184b06120321043baa8b3b0a381734351a051a3415341904143ba71baa5b4a3b4a1b460b4918454b184b0))).map Grid.toRows)
private def box19941_31_gram328_run0 : Option (Grid 12) := box19941_31_gram328_run0Rows.map Grid.ofRows
private theorem box19941_31_gram328_run0_eq : (box19941_31_gram327_left.bind (run row19941Orientation.signs 32 0x809480a39062a05184b092a0a940908480a3a25390626052653292b150b1b25184b0b980b940213063203210907660b49184a8b3b0a380a32153605265329781b671a051a34153415031403184b06120321043baa8b3b0a381734351a051a3415341904143ba71baa5b4a3b4a1b460b4918454b184b0)) = box19941_31_gram328_run0 := by decide +kernel

private def box19941_31_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram328_run0.bind (run row19941Orientation.signs 27 0x809480a39062a05184b092a0a940908480a3a25390626052653292b150b1b25184b0b980b940213063203210907660b49184a8b3b0a3))).map Grid.toRows)
private def box19941_31_gram328_run32 : Option (Grid 12) := box19941_31_gram328_run32Rows.map Grid.ofRows
private theorem box19941_31_gram328_run32_eq : (box19941_31_gram328_run0.bind (run row19941Orientation.signs 27 0x809480a39062a05184b092a0a940908480a3a25390626052653292b150b1b25184b0b980b940213063203210907660b49184a8b3b0a3)) = box19941_31_gram328_run32 := by decide +kernel

private theorem box19941_31_gram328_run : box19941_31_gram327_left.bind (run row19941Orientation.signs 59 0x809480a39062a05184b092a0a940908480a3a25390626052653292b150b1b25184b0b980b940213063203210907660b49184a8b3b0a380a32153605265329781b671a051a34153415031403184b06120321043baa8b3b0a381734351a051a3415341904143ba71baa5b4a3b4a1b460b4918454b184b0) = box19941_31_gram328_run32 :=
  run_from_eq row19941Orientation.signs 32 27 0x809480a39062a05184b092a0a940908480a3a25390626052653292b150b1b25184b0b980b940213063203210907660b49184a8b3b0a380a32153605265329781b671a051a34153415031403184b06120321043baa8b3b0a381734351a051a3415341904143ba71baa5b4a3b4a1b460b4918454b184b0 box19941_31_gram328_run0_eq (box19941_31_gram328_run32_eq)

def box19941_31_gram328 : Tree 12 := .close 59 0x809480a39062a05184b092a0a940908480a3a25390626052653292b150b1b25184b0b980b940213063203210907660b49184a8b3b0a380a32153605265329781b671a051a34153415031403184b06120321043baa8b3b0a381734351a051a3415341904143ba71baa5b4a3b4a1b460b4918454b184b0
private theorem box19941_31_gram328_checked : box19941_31_gram328.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram327_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram328_run (by decide +kernel)

private def box19941_31_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram327_right.bind (run row19941Orientation.signs 32 0x42b5637560b4918421536052653250b121303210b6a76375b0a321536532a05184b0a6302130637560b46052653250b13210b6a76375b0a321536532a051a63021303210637560b421536052653250b13210b6a76375b0a321536532a051a63021303210637560b421536052653250b1b671a341534190414031b940213063206120321043ba907660b49184b0a3817321539781b6714351a051a341534190417031403184b0321075ba43ba71baa5b4a1b4918454b1))).map Grid.toRows)
private def box19941_31_gram329_run0 : Option (Grid 12) := box19941_31_gram329_run0Rows.map Grid.ofRows
private theorem box19941_31_gram329_run0_eq : (box19941_31_gram327_right.bind (run row19941Orientation.signs 32 0x42b5637560b4918421536052653250b121303210b6a76375b0a321536532a05184b0a6302130637560b46052653250b13210b6a76375b0a321536532a051a63021303210637560b421536052653250b13210b6a76375b0a321536532a051a63021303210637560b421536052653250b1b671a341534190414031b940213063206120321043ba907660b49184b0a3817321539781b6714351a051a341534190417031403184b0321075ba43ba71baa5b4a1b4918454b1)) = box19941_31_gram329_run0 := by decide +kernel

private def box19941_31_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram329_run0.bind (run row19941Orientation.signs 32 0x42b5637560b4918421536052653250b121303210b6a76375b0a321536532a05184b0a6302130637560b46052653250b13210b6a76375b0a321536532a051a63021303210637560b421536052653250b13210b6a76375b0a321536532a051a63021303210637560b421536052653250b1b671a3415341))).map Grid.toRows)
private def box19941_31_gram329_run32 : Option (Grid 12) := box19941_31_gram329_run32Rows.map Grid.ofRows
private theorem box19941_31_gram329_run32_eq : (box19941_31_gram329_run0.bind (run row19941Orientation.signs 32 0x42b5637560b4918421536052653250b121303210b6a76375b0a321536532a05184b0a6302130637560b46052653250b13210b6a76375b0a321536532a051a63021303210637560b421536052653250b13210b6a76375b0a321536532a051a63021303210637560b421536052653250b1b671a3415341)) = box19941_31_gram329_run32 := by decide +kernel

private def box19941_31_gram329_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram329_run32.bind (run row19941Orientation.signs 27 0x42b5637560b4918421536052653250b121303210b6a76375b0a321536532a05184b0a6302130637560b46052653250b13210b6a76375))).map Grid.toRows)
private def box19941_31_gram329_run64 : Option (Grid 12) := box19941_31_gram329_run64Rows.map Grid.ofRows
private theorem box19941_31_gram329_run64_eq : (box19941_31_gram329_run32.bind (run row19941Orientation.signs 27 0x42b5637560b4918421536052653250b121303210b6a76375b0a321536532a05184b0a6302130637560b46052653250b13210b6a76375)) = box19941_31_gram329_run64 := by decide +kernel

private theorem box19941_31_gram329_run : box19941_31_gram327_right.bind (run row19941Orientation.signs 91 0x42b5637560b4918421536052653250b121303210b6a76375b0a321536532a05184b0a6302130637560b46052653250b13210b6a76375b0a321536532a051a63021303210637560b421536052653250b13210b6a76375b0a321536532a051a63021303210637560b421536052653250b1b671a341534190414031b940213063206120321043ba907660b49184b0a3817321539781b6714351a051a341534190417031403184b0321075ba43ba71baa5b4a1b4918454b1) = box19941_31_gram329_run64 :=
  run_from_eq row19941Orientation.signs 32 59 0x42b5637560b4918421536052653250b121303210b6a76375b0a321536532a05184b0a6302130637560b46052653250b13210b6a76375b0a321536532a051a63021303210637560b421536052653250b13210b6a76375b0a321536532a051a63021303210637560b421536052653250b1b671a341534190414031b940213063206120321043ba907660b49184b0a3817321539781b6714351a051a341534190417031403184b0321075ba43ba71baa5b4a1b4918454b1 box19941_31_gram329_run0_eq (run_from_eq row19941Orientation.signs 32 27 0x42b5637560b4918421536052653250b121303210b6a76375b0a321536532a05184b0a6302130637560b46052653250b13210b6a76375b0a321536532a051a63021303210637560b421536052653250b13210b6a76375b0a321536532a051a63021303210637560b421536052653250b1b671a3415341 box19941_31_gram329_run32_eq (box19941_31_gram329_run64_eq))

private def box19941_31_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram329_run64 0 0 1 11 (83647702829669) false).map Grid.toRows)
private def box19941_31_gram329_left : Option (Grid 12) := box19941_31_gram329_leftRows.map Grid.ofRows
private theorem box19941_31_gram329_left_eq : splitChild? row19941Orientation.signs box19941_31_gram329_run64 0 0 1 11 (83647702829669) false = box19941_31_gram329_left := by decide +kernel

private def box19941_31_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram329_run64 0 0 1 11 (83647702829669) true).map Grid.toRows)
private def box19941_31_gram329_right : Option (Grid 12) := box19941_31_gram329_rightRows.map Grid.ofRows
private theorem box19941_31_gram329_right_eq : splitChild? row19941Orientation.signs box19941_31_gram329_run64 0 0 1 11 (83647702829669) true = box19941_31_gram329_right := by decide +kernel

private def box19941_31_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram329_left.bind (run row19941Orientation.signs 12 0x65406520642042b560b44253605254b143b150b140b1b031))).map Grid.toRows)
private def box19941_31_gram330_run0 : Option (Grid 12) := box19941_31_gram330_run0Rows.map Grid.ofRows
private theorem box19941_31_gram330_run0_eq : (box19941_31_gram329_left.bind (run row19941Orientation.signs 12 0x65406520642042b560b44253605254b143b150b140b1b031)) = box19941_31_gram330_run0 := by decide +kernel

private theorem box19941_31_gram330_run : box19941_31_gram329_left.bind (run row19941Orientation.signs 12 0x65406520642042b560b44253605254b143b150b140b1b031) = box19941_31_gram330_run0 :=
  box19941_31_gram330_run0_eq

def box19941_31_gram330 : Tree 12 := .close 12 0x65406520642042b560b44253605254b143b150b140b1b031
private theorem box19941_31_gram330_checked : box19941_31_gram330.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram329_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram330_run (by decide +kernel)

private def box19941_31_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram329_right.bind (run row19941Orientation.signs 32 0x9740743043104098809480a3a063a65390626052653250b140b1976184b063b061b092a0a940b630321060b49084a8b3b0a38073a2532153906260526532a5b1a3b163b192b150b1b251a05153417031403184b0b98021306120321043ba71bab6a79076b265a5b4a1b461b460b4918487b381b3b0a321536052653254b1a3b143b150b19781b671b051a051b73184b0a630213061203210))).map Grid.toRows)
private def box19941_31_gram331_run0 : Option (Grid 12) := box19941_31_gram331_run0Rows.map Grid.ofRows
private theorem box19941_31_gram331_run0_eq : (box19941_31_gram329_right.bind (run row19941Orientation.signs 32 0x9740743043104098809480a3a063a65390626052653250b140b1976184b063b061b092a0a940b630321060b49084a8b3b0a38073a2532153906260526532a5b1a3b163b192b150b1b251a05153417031403184b0b98021306120321043ba71bab6a79076b265a5b4a1b461b460b4918487b381b3b0a321536052653254b1a3b143b150b19781b671b051a051b73184b0a630213061203210)) = box19941_31_gram331_run0 := by decide +kernel

private def box19941_31_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram331_run0.bind (run row19941Orientation.signs 32 0x9740743043104098809480a3a063a65390626052653250b140b1976184b063b061b092a0a940b630321060b49084a8b3b0a38073a2532153906260526532a5b1a3b163b192b150b1b251a05153417031403184b0b9802130))).map Grid.toRows)
private def box19941_31_gram331_run32 : Option (Grid 12) := box19941_31_gram331_run32Rows.map Grid.ofRows
private theorem box19941_31_gram331_run32_eq : (box19941_31_gram331_run0.bind (run row19941Orientation.signs 32 0x9740743043104098809480a3a063a65390626052653250b140b1976184b063b061b092a0a940b630321060b49084a8b3b0a38073a2532153906260526532a5b1a3b163b192b150b1b251a05153417031403184b0b9802130)) = box19941_31_gram331_run32 := by decide +kernel

private def box19941_31_gram331_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram331_run32.bind (run row19941Orientation.signs 12 0x9740743043104098809480a3a063a65390626052653250b1))).map Grid.toRows)
private def box19941_31_gram331_run64 : Option (Grid 12) := box19941_31_gram331_run64Rows.map Grid.ofRows
private theorem box19941_31_gram331_run64_eq : (box19941_31_gram331_run32.bind (run row19941Orientation.signs 12 0x9740743043104098809480a3a063a65390626052653250b1)) = box19941_31_gram331_run64 := by decide +kernel

private theorem box19941_31_gram331_run : box19941_31_gram329_right.bind (run row19941Orientation.signs 76 0x9740743043104098809480a3a063a65390626052653250b140b1976184b063b061b092a0a940b630321060b49084a8b3b0a38073a2532153906260526532a5b1a3b163b192b150b1b251a05153417031403184b0b98021306120321043ba71bab6a79076b265a5b4a1b461b460b4918487b381b3b0a321536052653254b1a3b143b150b19781b671b051a051b73184b0a630213061203210) = box19941_31_gram331_run64 :=
  run_from_eq row19941Orientation.signs 32 44 0x9740743043104098809480a3a063a65390626052653250b140b1976184b063b061b092a0a940b630321060b49084a8b3b0a38073a2532153906260526532a5b1a3b163b192b150b1b251a05153417031403184b0b98021306120321043ba71bab6a79076b265a5b4a1b461b460b4918487b381b3b0a321536052653254b1a3b143b150b19781b671b051a051b73184b0a630213061203210 box19941_31_gram331_run0_eq (run_from_eq row19941Orientation.signs 32 12 0x9740743043104098809480a3a063a65390626052653250b140b1976184b063b061b092a0a940b630321060b49084a8b3b0a38073a2532153906260526532a5b1a3b163b192b150b1b251a05153417031403184b0b9802130 box19941_31_gram331_run32_eq (box19941_31_gram331_run64_eq))

def box19941_31_gram331 : Tree 12 := .close 76 0x9740743043104098809480a3a063a65390626052653250b140b1976184b063b061b092a0a940b630321060b49084a8b3b0a38073a2532153906260526532a5b1a3b163b192b150b1b251a05153417031403184b0b98021306120321043ba71bab6a79076b265a5b4a1b461b460b4918487b381b3b0a321536052653254b1a3b143b150b19781b671b051a051b73184b0a630213061203210
private theorem box19941_31_gram331_checked : box19941_31_gram331.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram329_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram331_run (by decide +kernel)

def box19941_31_gram329 : Tree 12 := .split 91 0x42b5637560b4918421536052653250b121303210b6a76375b0a321536532a05184b0a6302130637560b46052653250b13210b6a76375b0a321536532a051a63021303210637560b421536052653250b13210b6a76375b0a321536532a051a63021303210637560b421536052653250b1b671a341534190414031b940213063206120321043ba907660b49184b0a3817321539781b6714351a051a341534190417031403184b0321075ba43ba71baa5b4a1b4918454b1 1 11 (83647702829669) box19941_31_gram330 box19941_31_gram331
private theorem box19941_31_gram329_checked : box19941_31_gram329.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram327_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram329_run box19941_31_gram329_left_eq box19941_31_gram329_right_eq box19941_31_gram330_checked box19941_31_gram331_checked

def box19941_31_gram327 : Tree 12 := .split 4 0x807387b381b370b3 4 11 (58437471865716) box19941_31_gram328 box19941_31_gram329
private theorem box19941_31_gram327_checked : box19941_31_gram327.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram325_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram327_run box19941_31_gram327_left_eq box19941_31_gram327_right_eq box19941_31_gram328_checked box19941_31_gram329_checked

def box19941_31_gram325 : Tree 12 := .split 38 0xb6a760b421536052a63250b1b671a341403184b064b0a6302130632061203210b0738073a25321534351a051a34153414031a1b487b370b3b6526052a5b154b143b150b1b671b251b051b731 3 11 (-114460207341170) box19941_31_gram326 box19941_31_gram327
private theorem box19941_31_gram325_checked : box19941_31_gram325.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram315_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram325_run box19941_31_gram325_left_eq box19941_31_gram325_right_eq box19941_31_gram326_checked box19941_31_gram327_checked

def box19941_31_gram315 : Tree 12 := .split 5 0xa25143baa5b4a1b454b1 1 11 (80846566055897) box19941_31_gram316 box19941_31_gram325
theorem box19941_31_gram315_checked : box19941_31_gram315.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram314_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram315_run box19941_31_gram315_left_eq box19941_31_gram315_right_eq box19941_31_gram316_checked box19941_31_gram325_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

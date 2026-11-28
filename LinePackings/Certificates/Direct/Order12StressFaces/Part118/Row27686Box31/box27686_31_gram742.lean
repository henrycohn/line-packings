module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_31_gram742_run : box27686_31_gram718_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram718_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram718_right

private def box27686_31_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram718_right 0 0 1 7 (-108857933793625) false).map Grid.toRows)
private def box27686_31_gram742_left : Option (Grid 12) := box27686_31_gram742_leftRows.map Grid.ofRows
private theorem box27686_31_gram742_left_eq : splitChild? row27686Orientation.signs box27686_31_gram718_right 0 0 1 7 (-108857933793625) false = box27686_31_gram742_left := by decide +kernel

private def box27686_31_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram718_right 0 0 1 7 (-108857933793625) true).map Grid.toRows)
private def box27686_31_gram742_right : Option (Grid 12) := box27686_31_gram742_rightRows.map Grid.ofRows
private theorem box27686_31_gram742_right_eq : splitChild? row27686Orientation.signs box27686_31_gram718_right 0 0 1 7 (-108857933793625) true = box27686_31_gram742_right := by decide +kernel

private def box27686_31_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram742_left.bind (run row27686Orientation.signs 9 0x9740914040319143a471a371437197417031))).map Grid.toRows)
private def box27686_31_gram743_run0 : Option (Grid 12) := box27686_31_gram743_run0Rows.map Grid.ofRows
private theorem box27686_31_gram743_run0_eq : (box27686_31_gram742_left.bind (run row27686Orientation.signs 9 0x9740914040319143a471a371437197417031)) = box27686_31_gram743_run0 := by decide +kernel

private theorem box27686_31_gram743_run : box27686_31_gram742_left.bind (run row27686Orientation.signs 9 0x9740914040319143a471a371437197417031) = box27686_31_gram743_run0 :=
  box27686_31_gram743_run0_eq

private def box27686_31_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram743_run0 0 0 1 10 (130764448847996) false).map Grid.toRows)
private def box27686_31_gram743_left : Option (Grid 12) := box27686_31_gram743_leftRows.map Grid.ofRows
private theorem box27686_31_gram743_left_eq : splitChild? row27686Orientation.signs box27686_31_gram743_run0 0 0 1 10 (130764448847996) false = box27686_31_gram743_left := by decide +kernel

private def box27686_31_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram743_run0 0 0 1 10 (130764448847996) true).map Grid.toRows)
private def box27686_31_gram743_right : Option (Grid 12) := box27686_31_gram743_rightRows.map Grid.ofRows
private theorem box27686_31_gram743_right_eq : splitChild? row27686Orientation.signs box27686_31_gram743_run0 0 0 1 10 (130764448847996) true = box27686_31_gram743_right := by decide +kernel

private def box27686_31_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram743_left.bind (run row27686Orientation.signs 20 0xba81b19881738793b1939873a9409740b3989873917390739871a04187a3a07375a1a471a371a341))).map Grid.toRows)
private def box27686_31_gram744_run0 : Option (Grid 12) := box27686_31_gram744_run0Rows.map Grid.ofRows
private theorem box27686_31_gram744_run0_eq : (box27686_31_gram743_left.bind (run row27686Orientation.signs 20 0xba81b19881738793b1939873a9409740b3989873917390739871a04187a3a07375a1a471a371a341)) = box27686_31_gram744_run0 := by decide +kernel

private theorem box27686_31_gram744_run : box27686_31_gram743_left.bind (run row27686Orientation.signs 20 0xba81b19881738793b1939873a9409740b3989873917390739871a04187a3a07375a1a471a371a341) = box27686_31_gram744_run0 :=
  box27686_31_gram744_run0_eq

private def box27686_31_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram744_run0 0 0 3 7 (-7054349415458) false).map Grid.toRows)
private def box27686_31_gram744_left : Option (Grid 12) := box27686_31_gram744_leftRows.map Grid.ofRows
private theorem box27686_31_gram744_left_eq : splitChild? row27686Orientation.signs box27686_31_gram744_run0 0 0 3 7 (-7054349415458) false = box27686_31_gram744_left := by decide +kernel

private def box27686_31_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram744_run0 0 0 3 7 (-7054349415458) true).map Grid.toRows)
private def box27686_31_gram744_right : Option (Grid 12) := box27686_31_gram744_rightRows.map Grid.ofRows
private theorem box27686_31_gram744_right_eq : splitChild? row27686Orientation.signs box27686_31_gram744_run0 0 0 3 7 (-7054349415458) true = box27686_31_gram744_right := by decide +kernel

private def box27686_31_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram744_left.bind (run row27686Orientation.signs 32 0x85a454818451a490a94085b995b885a787a390a38793a9839873b57385738173a07354a1b7819571a341a4909740b7a8b398b198a094917498a397a387a390a387938493a98398738173a371537143717031))).map Grid.toRows)
private def box27686_31_gram745_run0 : Option (Grid 12) := box27686_31_gram745_run0Rows.map Grid.ofRows
private theorem box27686_31_gram745_run0_eq : (box27686_31_gram744_left.bind (run row27686Orientation.signs 32 0x85a454818451a490a94085b995b885a787a390a38793a9839873b57385738173a07354a1b7819571a341a4909740b7a8b398b198a094917498a397a387a390a387938493a98398738173a371537143717031)) = box27686_31_gram745_run0 := by decide +kernel

private def box27686_31_gram745_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram745_run0.bind (run row27686Orientation.signs 9 0x85a454818451a490a94085b995b885a787a3))).map Grid.toRows)
private def box27686_31_gram745_run32 : Option (Grid 12) := box27686_31_gram745_run32Rows.map Grid.ofRows
private theorem box27686_31_gram745_run32_eq : (box27686_31_gram745_run0.bind (run row27686Orientation.signs 9 0x85a454818451a490a94085b995b885a787a3)) = box27686_31_gram745_run32 := by decide +kernel

private theorem box27686_31_gram745_run : box27686_31_gram744_left.bind (run row27686Orientation.signs 41 0x85a454818451a490a94085b995b885a787a390a38793a9839873b57385738173a07354a1b7819571a341a4909740b7a8b398b198a094917498a397a387a390a387938493a98398738173a371537143717031) = box27686_31_gram745_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x85a454818451a490a94085b995b885a787a390a38793a9839873b57385738173a07354a1b7819571a341a4909740b7a8b398b198a094917498a397a387a390a387938493a98398738173a371537143717031 box27686_31_gram745_run0_eq (box27686_31_gram745_run32_eq)

def box27686_31_gram745 : Tree 12 := .close 41 0x85a454818451a490a94085b995b885a787a390a38793a9839873b57385738173a07354a1b7819571a341a4909740b7a8b398b198a094917498a397a387a390a387938493a98398738173a371537143717031
private theorem box27686_31_gram745_checked : box27686_31_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram744_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram745_run (by decide +kernel)

private def box27686_31_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram744_right.bind (run row27686Orientation.signs 14 0x40a880a4a094a9838073a3414031a490a09487a38493a983a3714371))).map Grid.toRows)
private def box27686_31_gram746_run0 : Option (Grid 12) := box27686_31_gram746_run0Rows.map Grid.ofRows
private theorem box27686_31_gram746_run0_eq : (box27686_31_gram744_right.bind (run row27686Orientation.signs 14 0x40a880a4a094a9838073a3414031a490a09487a38493a983a3714371)) = box27686_31_gram746_run0 := by decide +kernel

private theorem box27686_31_gram746_run : box27686_31_gram744_right.bind (run row27686Orientation.signs 14 0x40a880a4a094a9838073a3414031a490a09487a38493a983a3714371) = box27686_31_gram746_run0 :=
  box27686_31_gram746_run0_eq

def box27686_31_gram746 : Tree 12 := .close 14 0x40a880a4a094a9838073a3414031a490a09487a38493a983a3714371
private theorem box27686_31_gram746_checked : box27686_31_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram744_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram746_run (by decide +kernel)

def box27686_31_gram744 : Tree 12 := .split 20 0xba81b19881738793b1939873a9409740b3989873917390739871a04187a3a07375a1a471a371a341 3 7 (-7054349415458) box27686_31_gram745 box27686_31_gram746
private theorem box27686_31_gram744_checked : box27686_31_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram743_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram744_run box27686_31_gram744_left_eq box27686_31_gram744_right_eq box27686_31_gram745_checked box27686_31_gram746_checked

private def box27686_31_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram743_right.bind (run row27686Orientation.signs 9 0x98408073847187938493987187a3a471a341))).map Grid.toRows)
private def box27686_31_gram747_run0 : Option (Grid 12) := box27686_31_gram747_run0Rows.map Grid.ofRows
private theorem box27686_31_gram747_run0_eq : (box27686_31_gram743_right.bind (run row27686Orientation.signs 9 0x98408073847187938493987187a3a471a341)) = box27686_31_gram747_run0 := by decide +kernel

private theorem box27686_31_gram747_run : box27686_31_gram743_right.bind (run row27686Orientation.signs 9 0x98408073847187938493987187a3a471a341) = box27686_31_gram747_run0 :=
  box27686_31_gram747_run0_eq

private def box27686_31_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram747_run0 0 0 3 7 (-7054349415458) false).map Grid.toRows)
private def box27686_31_gram747_left : Option (Grid 12) := box27686_31_gram747_leftRows.map Grid.ofRows
private theorem box27686_31_gram747_left_eq : splitChild? row27686Orientation.signs box27686_31_gram747_run0 0 0 3 7 (-7054349415458) false = box27686_31_gram747_left := by decide +kernel

private def box27686_31_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram747_run0 0 0 3 7 (-7054349415458) true).map Grid.toRows)
private def box27686_31_gram747_right : Option (Grid 12) := box27686_31_gram747_rightRows.map Grid.ofRows
private theorem box27686_31_gram747_right_eq : splitChild? row27686Orientation.signs box27686_31_gram747_run0 0 0 3 7 (-7054349415458) true = box27686_31_gram747_right := by decide +kernel

private def box27686_31_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram747_left.bind (run row27686Orientation.signs 8 0xb783b39887939873974087a39073a341))).map Grid.toRows)
private def box27686_31_gram748_run0 : Option (Grid 12) := box27686_31_gram748_run0Rows.map Grid.ofRows
private theorem box27686_31_gram748_run0_eq : (box27686_31_gram747_left.bind (run row27686Orientation.signs 8 0xb783b39887939873974087a39073a341)) = box27686_31_gram748_run0 := by decide +kernel

private theorem box27686_31_gram748_run : box27686_31_gram747_left.bind (run row27686Orientation.signs 8 0xb783b39887939873974087a39073a341) = box27686_31_gram748_run0 :=
  box27686_31_gram748_run0_eq

private def box27686_31_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram748_run0 0 0 1 7 (-114460207341170) false).map Grid.toRows)
private def box27686_31_gram748_left : Option (Grid 12) := box27686_31_gram748_leftRows.map Grid.ofRows
private theorem box27686_31_gram748_left_eq : splitChild? row27686Orientation.signs box27686_31_gram748_run0 0 0 1 7 (-114460207341170) false = box27686_31_gram748_left := by decide +kernel

private def box27686_31_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram748_run0 0 0 1 7 (-114460207341170) true).map Grid.toRows)
private def box27686_31_gram748_right : Option (Grid 12) := box27686_31_gram748_rightRows.map Grid.ofRows
private theorem box27686_31_gram748_right_eq : splitChild? row27686Orientation.signs box27686_31_gram748_run0 0 0 1 7 (-114460207341170) true = box27686_31_gram748_right := by decide +kernel

private def box27686_31_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram748_left.bind (run row27686Orientation.signs 19 0xa094a084a98380738471a3414031a490a370a940a09487a38493a983a073a471a37143717031))).map Grid.toRows)
private def box27686_31_gram749_run0 : Option (Grid 12) := box27686_31_gram749_run0Rows.map Grid.ofRows
private theorem box27686_31_gram749_run0_eq : (box27686_31_gram748_left.bind (run row27686Orientation.signs 19 0xa094a084a98380738471a3414031a490a370a940a09487a38493a983a073a471a37143717031)) = box27686_31_gram749_run0 := by decide +kernel

private theorem box27686_31_gram749_run : box27686_31_gram748_left.bind (run row27686Orientation.signs 19 0xa094a084a98380738471a3414031a490a370a940a09487a38493a983a073a471a37143717031) = box27686_31_gram749_run0 :=
  box27686_31_gram749_run0_eq

def box27686_31_gram749 : Tree 12 := .close 19 0xa094a084a98380738471a3414031a490a370a940a09487a38493a983a073a471a37143717031
private theorem box27686_31_gram749_checked : box27686_31_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram748_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram749_run (by decide +kernel)

private def box27686_31_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram748_right.bind (run row27686Orientation.signs 23 0x85b995b8b59885a49873b573957385738471547153719740b79497a387a38493a983817375a1a471a37143717031))).map Grid.toRows)
private def box27686_31_gram750_run0 : Option (Grid 12) := box27686_31_gram750_run0Rows.map Grid.ofRows
private theorem box27686_31_gram750_run0_eq : (box27686_31_gram748_right.bind (run row27686Orientation.signs 23 0x85b995b8b59885a49873b573957385738471547153719740b79497a387a38493a983817375a1a471a37143717031)) = box27686_31_gram750_run0 := by decide +kernel

private theorem box27686_31_gram750_run : box27686_31_gram748_right.bind (run row27686Orientation.signs 23 0x85b995b8b59885a49873b573957385738471547153719740b79497a387a38493a983817375a1a471a37143717031) = box27686_31_gram750_run0 :=
  box27686_31_gram750_run0_eq

def box27686_31_gram750 : Tree 12 := .close 23 0x85b995b8b59885a49873b573957385738471547153719740b79497a387a38493a983817375a1a471a37143717031
private theorem box27686_31_gram750_checked : box27686_31_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram748_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram750_run (by decide +kernel)

def box27686_31_gram748 : Tree 12 := .split 8 0xb783b39887939873974087a39073a341 1 7 (-114460207341170) box27686_31_gram749 box27686_31_gram750
private theorem box27686_31_gram748_checked : box27686_31_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram747_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram748_run box27686_31_gram748_left_eq box27686_31_gram748_right_eq box27686_31_gram749_checked box27686_31_gram750_checked

private def box27686_31_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram747_right.bind (run row27686Orientation.signs 21 0xba81b198b193987391738173a9409740b398879398739073974087a3a0739073a3414031a37143717031))).map Grid.toRows)
private def box27686_31_gram751_run0 : Option (Grid 12) := box27686_31_gram751_run0Rows.map Grid.ofRows
private theorem box27686_31_gram751_run0_eq : (box27686_31_gram747_right.bind (run row27686Orientation.signs 21 0xba81b198b193987391738173a9409740b398879398739073974087a3a0739073a3414031a37143717031)) = box27686_31_gram751_run0 := by decide +kernel

private theorem box27686_31_gram751_run : box27686_31_gram747_right.bind (run row27686Orientation.signs 21 0xba81b198b193987391738173a9409740b398879398739073974087a3a0739073a3414031a37143717031) = box27686_31_gram751_run0 :=
  box27686_31_gram751_run0_eq

private def box27686_31_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram751_run0 0 0 1 7 (-114460207341170) false).map Grid.toRows)
private def box27686_31_gram751_left : Option (Grid 12) := box27686_31_gram751_leftRows.map Grid.ofRows
private theorem box27686_31_gram751_left_eq : splitChild? row27686Orientation.signs box27686_31_gram751_run0 0 0 1 7 (-114460207341170) false = box27686_31_gram751_left := by decide +kernel

private def box27686_31_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram751_run0 0 0 1 7 (-114460207341170) true).map Grid.toRows)
private def box27686_31_gram751_right : Option (Grid 12) := box27686_31_gram751_rightRows.map Grid.ofRows
private theorem box27686_31_gram751_right_eq : splitChild? row27686Orientation.signs box27686_31_gram751_run0 0 0 1 7 (-114460207341170) true = box27686_31_gram751_right := by decide +kernel

private def box27686_31_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram751_left.bind (run row27686Orientation.signs 10 0x40a8a09480a38493a983a073a471a37143717031))).map Grid.toRows)
private def box27686_31_gram752_run0 : Option (Grid 12) := box27686_31_gram752_run0Rows.map Grid.ofRows
private theorem box27686_31_gram752_run0_eq : (box27686_31_gram751_left.bind (run row27686Orientation.signs 10 0x40a8a09480a38493a983a073a471a37143717031)) = box27686_31_gram752_run0 := by decide +kernel

private theorem box27686_31_gram752_run : box27686_31_gram751_left.bind (run row27686Orientation.signs 10 0x40a8a09480a38493a983a073a471a37143717031) = box27686_31_gram752_run0 :=
  box27686_31_gram752_run0_eq

def box27686_31_gram752 : Tree 12 := .close 10 0x40a8a09480a38493a983a073a471a37143717031
private theorem box27686_31_gram752_checked : box27686_31_gram752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram751_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram752_run (by decide +kernel)

private def box27686_31_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram751_right.bind (run row27686Orientation.signs 15 0x52b6b265b573b2735273b78153713270b3a9b7a887a3a98375a1a3717031))).map Grid.toRows)
private def box27686_31_gram753_run0 : Option (Grid 12) := box27686_31_gram753_run0Rows.map Grid.ofRows
private theorem box27686_31_gram753_run0_eq : (box27686_31_gram751_right.bind (run row27686Orientation.signs 15 0x52b6b265b573b2735273b78153713270b3a9b7a887a3a98375a1a3717031)) = box27686_31_gram753_run0 := by decide +kernel

private theorem box27686_31_gram753_run : box27686_31_gram751_right.bind (run row27686Orientation.signs 15 0x52b6b265b573b2735273b78153713270b3a9b7a887a3a98375a1a3717031) = box27686_31_gram753_run0 :=
  box27686_31_gram753_run0_eq

def box27686_31_gram753 : Tree 12 := .close 15 0x52b6b265b573b2735273b78153713270b3a9b7a887a3a98375a1a3717031
private theorem box27686_31_gram753_checked : box27686_31_gram753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram751_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram753_run (by decide +kernel)

def box27686_31_gram751 : Tree 12 := .split 21 0xba81b198b193987391738173a9409740b398879398739073974087a3a0739073a3414031a37143717031 1 7 (-114460207341170) box27686_31_gram752 box27686_31_gram753
private theorem box27686_31_gram751_checked : box27686_31_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram747_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram751_run box27686_31_gram751_left_eq box27686_31_gram751_right_eq box27686_31_gram752_checked box27686_31_gram753_checked

def box27686_31_gram747 : Tree 12 := .split 9 0x98408073847187938493987187a3a471a341 3 7 (-7054349415458) box27686_31_gram748 box27686_31_gram751
private theorem box27686_31_gram747_checked : box27686_31_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram743_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram747_run box27686_31_gram747_left_eq box27686_31_gram747_right_eq box27686_31_gram748_checked box27686_31_gram751_checked

def box27686_31_gram743 : Tree 12 := .split 9 0x9740914040319143a471a371437197417031 1 10 (130764448847996) box27686_31_gram744 box27686_31_gram747
private theorem box27686_31_gram743_checked : box27686_31_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram742_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram743_run box27686_31_gram743_left_eq box27686_31_gram743_right_eq box27686_31_gram744_checked box27686_31_gram747_checked

private def box27686_31_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram742_right.bind (run row27686Orientation.signs 5 0x4031a073a47143717031))).map Grid.toRows)
private def box27686_31_gram754_run0 : Option (Grid 12) := box27686_31_gram754_run0Rows.map Grid.ofRows
private theorem box27686_31_gram754_run0_eq : (box27686_31_gram742_right.bind (run row27686Orientation.signs 5 0x4031a073a47143717031)) = box27686_31_gram754_run0 := by decide +kernel

private theorem box27686_31_gram754_run : box27686_31_gram742_right.bind (run row27686Orientation.signs 5 0x4031a073a47143717031) = box27686_31_gram754_run0 :=
  box27686_31_gram754_run0_eq

private def box27686_31_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram754_run0 0 0 1 10 (130764448847996) false).map Grid.toRows)
private def box27686_31_gram754_left : Option (Grid 12) := box27686_31_gram754_leftRows.map Grid.ofRows
private theorem box27686_31_gram754_left_eq : splitChild? row27686Orientation.signs box27686_31_gram754_run0 0 0 1 10 (130764448847996) false = box27686_31_gram754_left := by decide +kernel

private def box27686_31_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram754_run0 0 0 1 10 (130764448847996) true).map Grid.toRows)
private def box27686_31_gram754_right : Option (Grid 12) := box27686_31_gram754_rightRows.map Grid.ofRows
private theorem box27686_31_gram754_right_eq : splitChild? row27686Orientation.signs box27686_31_gram754_run0 0 0 1 10 (130764448847996) true = box27686_31_gram754_right := by decide +kernel

private def box27686_31_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram754_left.bind (run row27686Orientation.signs 25 0x974097a38793a9837051503198409740981097a387a38073507384715371a341a94084a787a387a175a1a471a371a341a041))).map Grid.toRows)
private def box27686_31_gram755_run0 : Option (Grid 12) := box27686_31_gram755_run0Rows.map Grid.ofRows
private theorem box27686_31_gram755_run0_eq : (box27686_31_gram754_left.bind (run row27686Orientation.signs 25 0x974097a38793a9837051503198409740981097a387a38073507384715371a341a94084a787a387a175a1a471a371a341a041)) = box27686_31_gram755_run0 := by decide +kernel

private theorem box27686_31_gram755_run : box27686_31_gram754_left.bind (run row27686Orientation.signs 25 0x974097a38793a9837051503198409740981097a387a38073507384715371a341a94084a787a387a175a1a471a371a341a041) = box27686_31_gram755_run0 :=
  box27686_31_gram755_run0_eq

private def box27686_31_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram755_run0 0 0 3 7 (-7054349415458) false).map Grid.toRows)
private def box27686_31_gram755_left : Option (Grid 12) := box27686_31_gram755_leftRows.map Grid.ofRows
private theorem box27686_31_gram755_left_eq : splitChild? row27686Orientation.signs box27686_31_gram755_run0 0 0 3 7 (-7054349415458) false = box27686_31_gram755_left := by decide +kernel

private def box27686_31_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram755_run0 0 0 3 7 (-7054349415458) true).map Grid.toRows)
private def box27686_31_gram755_right : Option (Grid 12) := box27686_31_gram755_rightRows.map Grid.ofRows
private theorem box27686_31_gram755_right_eq : splitChild? row27686Orientation.signs box27686_31_gram755_run0 0 0 3 7 (-7054349415458) true = box27686_31_gram755_right := by decide +kernel

private def box27686_31_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram755_left.bind (run row27686Orientation.signs 32 0xb753b382b562b73282b1b281b375b175b265b573b352b732b7a8b1a5b265b573b792ba81b398b198b265917492a38793b1939873b57392a0a9409740b398b794b78397839873a27382735273917381732173a073403132709740b39887a390a38793a9839873a371537143717031))).map Grid.toRows)
private def box27686_31_gram756_run0 : Option (Grid 12) := box27686_31_gram756_run0Rows.map Grid.ofRows
private theorem box27686_31_gram756_run0_eq : (box27686_31_gram755_left.bind (run row27686Orientation.signs 32 0xb753b382b562b73282b1b281b375b175b265b573b352b732b7a8b1a5b265b573b792ba81b398b198b265917492a38793b1939873b57392a0a9409740b398b794b78397839873a27382735273917381732173a073403132709740b39887a390a38793a9839873a371537143717031)) = box27686_31_gram756_run0 := by decide +kernel

private def box27686_31_gram756_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram756_run0.bind (run row27686Orientation.signs 23 0xb753b382b562b73282b1b281b375b175b265b573b352b732b7a8b1a5b265b573b792ba81b398b198b265917492a3))).map Grid.toRows)
private def box27686_31_gram756_run32 : Option (Grid 12) := box27686_31_gram756_run32Rows.map Grid.ofRows
private theorem box27686_31_gram756_run32_eq : (box27686_31_gram756_run0.bind (run row27686Orientation.signs 23 0xb753b382b562b73282b1b281b375b175b265b573b352b732b7a8b1a5b265b573b792ba81b398b198b265917492a3)) = box27686_31_gram756_run32 := by decide +kernel

private theorem box27686_31_gram756_run : box27686_31_gram755_left.bind (run row27686Orientation.signs 55 0xb753b382b562b73282b1b281b375b175b265b573b352b732b7a8b1a5b265b573b792ba81b398b198b265917492a38793b1939873b57392a0a9409740b398b794b78397839873a27382735273917381732173a073403132709740b39887a390a38793a9839873a371537143717031) = box27686_31_gram756_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xb753b382b562b73282b1b281b375b175b265b573b352b732b7a8b1a5b265b573b792ba81b398b198b265917492a38793b1939873b57392a0a9409740b398b794b78397839873a27382735273917381732173a073403132709740b39887a390a38793a9839873a371537143717031 box27686_31_gram756_run0_eq (box27686_31_gram756_run32_eq)

def box27686_31_gram756 : Tree 12 := .close 55 0xb753b382b562b73282b1b281b375b175b265b573b352b732b7a8b1a5b265b573b792ba81b398b198b265917492a38793b1939873b57392a0a9409740b398b794b78397839873a27382735273917381732173a073403132709740b39887a390a38793a9839873a371537143717031
private theorem box27686_31_gram756_checked : box27686_31_gram756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram755_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram756_run (by decide +kernel)

private def box27686_31_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram755_right.bind (run row27686Orientation.signs 32 0x7320321021b8b1a5b265ba73b5738173b352b732b7a8b398b26587939873b5738273ba81b78187419740b398b198b794917498a387a3b19397839873527391738173a34140313270a940b398917497a387a390a387938493a98398732173a073a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram757_run0 : Option (Grid 12) := box27686_31_gram757_run0Rows.map Grid.ofRows
private theorem box27686_31_gram757_run0_eq : (box27686_31_gram755_right.bind (run row27686Orientation.signs 32 0x7320321021b8b1a5b265ba73b5738173b352b732b7a8b398b26587939873b5738273ba81b78187419740b398b198b794917498a387a3b19397839873527391738173a34140313270a940b398917497a387a390a387938493a98398732173a073a3715371437170313270)) = box27686_31_gram757_run0 := by decide +kernel

private def box27686_31_gram757_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram757_run0.bind (run row27686Orientation.signs 21 0x7320321021b8b1a5b265ba73b5738173b352b732b7a8b398b26587939873b5738273ba81b78187419740))).map Grid.toRows)
private def box27686_31_gram757_run32 : Option (Grid 12) := box27686_31_gram757_run32Rows.map Grid.ofRows
private theorem box27686_31_gram757_run32_eq : (box27686_31_gram757_run0.bind (run row27686Orientation.signs 21 0x7320321021b8b1a5b265ba73b5738173b352b732b7a8b398b26587939873b5738273ba81b78187419740)) = box27686_31_gram757_run32 := by decide +kernel

private theorem box27686_31_gram757_run : box27686_31_gram755_right.bind (run row27686Orientation.signs 53 0x7320321021b8b1a5b265ba73b5738173b352b732b7a8b398b26587939873b5738273ba81b78187419740b398b198b794917498a387a3b19397839873527391738173a34140313270a940b398917497a387a390a387938493a98398732173a073a3715371437170313270) = box27686_31_gram757_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x7320321021b8b1a5b265ba73b5738173b352b732b7a8b398b26587939873b5738273ba81b78187419740b398b198b794917498a387a3b19397839873527391738173a34140313270a940b398917497a387a390a387938493a98398732173a073a3715371437170313270 box27686_31_gram757_run0_eq (box27686_31_gram757_run32_eq)

def box27686_31_gram757 : Tree 12 := .close 53 0x7320321021b8b1a5b265ba73b5738173b352b732b7a8b398b26587939873b5738273ba81b78187419740b398b198b794917498a387a3b19397839873527391738173a34140313270a940b398917497a387a390a387938493a98398732173a073a3715371437170313270
private theorem box27686_31_gram757_checked : box27686_31_gram757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram755_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram757_run (by decide +kernel)

def box27686_31_gram755 : Tree 12 := .split 25 0x974097a38793a9837051503198409740981097a387a38073507384715371a341a94084a787a387a175a1a471a371a341a041 3 7 (-7054349415458) box27686_31_gram756 box27686_31_gram757
private theorem box27686_31_gram755_checked : box27686_31_gram755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram754_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram755_run box27686_31_gram755_left_eq box27686_31_gram755_right_eq box27686_31_gram756_checked box27686_31_gram757_checked

private def box27686_31_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram754_right.bind (run row27686Orientation.signs 12 0x8471503198a35371a94084a787a387a175a1a471a371a041))).map Grid.toRows)
private def box27686_31_gram758_run0 : Option (Grid 12) := box27686_31_gram758_run0Rows.map Grid.ofRows
private theorem box27686_31_gram758_run0_eq : (box27686_31_gram754_right.bind (run row27686Orientation.signs 12 0x8471503198a35371a94084a787a387a175a1a471a371a041)) = box27686_31_gram758_run0 := by decide +kernel

private theorem box27686_31_gram758_run : box27686_31_gram754_right.bind (run row27686Orientation.signs 12 0x8471503198a35371a94084a787a387a175a1a471a371a041) = box27686_31_gram758_run0 :=
  box27686_31_gram758_run0_eq

private def box27686_31_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram758_run0 0 0 3 7 (-7054349415458) false).map Grid.toRows)
private def box27686_31_gram758_left : Option (Grid 12) := box27686_31_gram758_leftRows.map Grid.ofRows
private theorem box27686_31_gram758_left_eq : splitChild? row27686Orientation.signs box27686_31_gram758_run0 0 0 3 7 (-7054349415458) false = box27686_31_gram758_left := by decide +kernel

private def box27686_31_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram758_run0 0 0 3 7 (-7054349415458) true).map Grid.toRows)
private def box27686_31_gram758_right : Option (Grid 12) := box27686_31_gram758_rightRows.map Grid.ofRows
private theorem box27686_31_gram758_right_eq : splitChild? row27686Orientation.signs box27686_31_gram758_run0 0 0 3 7 (-7054349415458) true = box27686_31_gram758_right := by decide +kernel

private def box27686_31_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram758_left.bind (run row27686Orientation.signs 11 0x63206052503132709840849352738073537170313270))).map Grid.toRows)
private def box27686_31_gram759_run0 : Option (Grid 12) := box27686_31_gram759_run0Rows.map Grid.ofRows
private theorem box27686_31_gram759_run0_eq : (box27686_31_gram758_left.bind (run row27686Orientation.signs 11 0x63206052503132709840849352738073537170313270)) = box27686_31_gram759_run0 := by decide +kernel

private theorem box27686_31_gram759_run : box27686_31_gram758_left.bind (run row27686Orientation.signs 11 0x63206052503132709840849352738073537170313270) = box27686_31_gram759_run0 :=
  box27686_31_gram759_run0_eq

private def box27686_31_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram759_run0 0 0 1 7 (-103255660246080) false).map Grid.toRows)
private def box27686_31_gram759_left : Option (Grid 12) := box27686_31_gram759_leftRows.map Grid.ofRows
private theorem box27686_31_gram759_left_eq : splitChild? row27686Orientation.signs box27686_31_gram759_run0 0 0 1 7 (-103255660246080) false = box27686_31_gram759_left := by decide +kernel

private def box27686_31_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram759_run0 0 0 1 7 (-103255660246080) true).map Grid.toRows)
private def box27686_31_gram759_right : Option (Grid 12) := box27686_31_gram759_rightRows.map Grid.ofRows
private theorem box27686_31_gram759_right_eq : splitChild? row27686Orientation.signs box27686_31_gram759_run0 0 0 1 7 (-103255660246080) true = box27686_31_gram759_right := by decide +kernel

private def box27686_31_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram759_left.bind (run row27686Orientation.signs 22 0x85b995b8b5989873b5739573857385719740b3988793b783987353714031974097a387a375a1a37143717031))).map Grid.toRows)
private def box27686_31_gram760_run0 : Option (Grid 12) := box27686_31_gram760_run0Rows.map Grid.ofRows
private theorem box27686_31_gram760_run0_eq : (box27686_31_gram759_left.bind (run row27686Orientation.signs 22 0x85b995b8b5989873b5739573857385719740b3988793b783987353714031974097a387a375a1a37143717031)) = box27686_31_gram760_run0 := by decide +kernel

private theorem box27686_31_gram760_run : box27686_31_gram759_left.bind (run row27686Orientation.signs 22 0x85b995b8b5989873b5739573857385719740b3988793b783987353714031974097a387a375a1a37143717031) = box27686_31_gram760_run0 :=
  box27686_31_gram760_run0_eq

def box27686_31_gram760 : Tree 12 := .close 22 0x85b995b8b5989873b5739573857385719740b3988793b783987353714031974097a387a375a1a37143717031
private theorem box27686_31_gram760_checked : box27686_31_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram759_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram760_run (by decide +kernel)

private def box27686_31_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram759_right.bind (run row27686Orientation.signs 32 0x9562965296b895b6529698739673b5739573b792769263528621632192a09670a9409740b39861a592a39873a2738273527381732173a65376536352605253718741403132709740b79497a387a390a38493a983527375a1a371537143717031))).map Grid.toRows)
private def box27686_31_gram761_run0 : Option (Grid 12) := box27686_31_gram761_run0Rows.map Grid.ofRows
private theorem box27686_31_gram761_run0_eq : (box27686_31_gram759_right.bind (run row27686Orientation.signs 32 0x9562965296b895b6529698739673b5739573b792769263528621632192a09670a9409740b39861a592a39873a2738273527381732173a65376536352605253718741403132709740b79497a387a390a38493a983527375a1a371537143717031)) = box27686_31_gram761_run0 := by decide +kernel

private def box27686_31_gram761_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram761_run0.bind (run row27686Orientation.signs 16 0x9562965296b895b6529698739673b5739573b792769263528621632192a09670))).map Grid.toRows)
private def box27686_31_gram761_run32 : Option (Grid 12) := box27686_31_gram761_run32Rows.map Grid.ofRows
private theorem box27686_31_gram761_run32_eq : (box27686_31_gram761_run0.bind (run row27686Orientation.signs 16 0x9562965296b895b6529698739673b5739573b792769263528621632192a09670)) = box27686_31_gram761_run32 := by decide +kernel

private theorem box27686_31_gram761_run : box27686_31_gram759_right.bind (run row27686Orientation.signs 48 0x9562965296b895b6529698739673b5739573b792769263528621632192a09670a9409740b39861a592a39873a2738273527381732173a65376536352605253718741403132709740b79497a387a390a38493a983527375a1a371537143717031) = box27686_31_gram761_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x9562965296b895b6529698739673b5739573b792769263528621632192a09670a9409740b39861a592a39873a2738273527381732173a65376536352605253718741403132709740b79497a387a390a38493a983527375a1a371537143717031 box27686_31_gram761_run0_eq (box27686_31_gram761_run32_eq)

def box27686_31_gram761 : Tree 12 := .close 48 0x9562965296b895b6529698739673b5739573b792769263528621632192a09670a9409740b39861a592a39873a2738273527381732173a65376536352605253718741403132709740b79497a387a390a38493a983527375a1a371537143717031
private theorem box27686_31_gram761_checked : box27686_31_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram759_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram761_run (by decide +kernel)

def box27686_31_gram759 : Tree 12 := .split 11 0x63206052503132709840849352738073537170313270 1 7 (-103255660246080) box27686_31_gram760 box27686_31_gram761
private theorem box27686_31_gram759_checked : box27686_31_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram758_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram759_run box27686_31_gram759_left_eq box27686_31_gram759_right_eq box27686_31_gram760_checked box27686_31_gram761_checked

private def box27686_31_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram758_right.bind (run row27686Orientation.signs 22 0xb7836320b398879398736052974087a390a3a9835273a073a34140313270984097a384938073a37143717031))).map Grid.toRows)
private def box27686_31_gram762_run0 : Option (Grid 12) := box27686_31_gram762_run0Rows.map Grid.ofRows
private theorem box27686_31_gram762_run0_eq : (box27686_31_gram758_right.bind (run row27686Orientation.signs 22 0xb7836320b398879398736052974087a390a3a9835273a073a34140313270984097a384938073a37143717031)) = box27686_31_gram762_run0 := by decide +kernel

private theorem box27686_31_gram762_run : box27686_31_gram758_right.bind (run row27686Orientation.signs 22 0xb7836320b398879398736052974087a390a3a9835273a073a34140313270984097a384938073a37143717031) = box27686_31_gram762_run0 :=
  box27686_31_gram762_run0_eq

private def box27686_31_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram762_run0 0 0 1 7 (-103255660246080) false).map Grid.toRows)
private def box27686_31_gram762_left : Option (Grid 12) := box27686_31_gram762_leftRows.map Grid.ofRows
private theorem box27686_31_gram762_left_eq : splitChild? row27686Orientation.signs box27686_31_gram762_run0 0 0 1 7 (-103255660246080) false = box27686_31_gram762_left := by decide +kernel

private def box27686_31_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram762_run0 0 0 1 7 (-103255660246080) true).map Grid.toRows)
private def box27686_31_gram762_right : Option (Grid 12) := box27686_31_gram762_rightRows.map Grid.ofRows
private theorem box27686_31_gram762_right_eq : splitChild? row27686Orientation.signs box27686_31_gram762_run0 0 0 1 7 (-103255660246080) true = box27686_31_gram762_right := by decide +kernel

private def box27686_31_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram762_left.bind (run row27686Orientation.signs 32 0x5296528686b582b5b265b2a3ba739673b57395738573b76376926352b7a1ba81b781857187418621632192a09670a9409740b398b198b794b184917487a392a397839873a2738273527381732173a073769261526052847153718741a341403192a03270974087a392a390a38493b193a983a273527381732173914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram763_run0 : Option (Grid 12) := box27686_31_gram763_run0Rows.map Grid.ofRows
private theorem box27686_31_gram763_run0_eq : (box27686_31_gram762_left.bind (run row27686Orientation.signs 32 0x5296528686b582b5b265b2a3ba739673b57395738573b76376926352b7a1ba81b781857187418621632192a09670a9409740b398b198b794b184917487a392a397839873a2738273527381732173a073769261526052847153718741a341403192a03270974087a392a390a38493b193a983a273527381732173914375a1a471a371537143717031)) = box27686_31_gram763_run0 := by decide +kernel

private def box27686_31_gram763_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram763_run0.bind (run row27686Orientation.signs 32 0x5296528686b582b5b265b2a3ba739673b57395738573b76376926352b7a1ba81b781857187418621632192a09670a9409740b398b198b794b184917487a392a397839873a2738273))).map Grid.toRows)
private def box27686_31_gram763_run32 : Option (Grid 12) := box27686_31_gram763_run32Rows.map Grid.ofRows
private theorem box27686_31_gram763_run32_eq : (box27686_31_gram763_run0.bind (run row27686Orientation.signs 32 0x5296528686b582b5b265b2a3ba739673b57395738573b76376926352b7a1ba81b781857187418621632192a09670a9409740b398b198b794b184917487a392a397839873a2738273)) = box27686_31_gram763_run32 := by decide +kernel

private def box27686_31_gram763_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram763_run32.bind (run row27686Orientation.signs 4 0x5296528686b582b5))).map Grid.toRows)
private def box27686_31_gram763_run64 : Option (Grid 12) := box27686_31_gram763_run64Rows.map Grid.ofRows
private theorem box27686_31_gram763_run64_eq : (box27686_31_gram763_run32.bind (run row27686Orientation.signs 4 0x5296528686b582b5)) = box27686_31_gram763_run64 := by decide +kernel

private theorem box27686_31_gram763_run : box27686_31_gram762_left.bind (run row27686Orientation.signs 68 0x5296528686b582b5b265b2a3ba739673b57395738573b76376926352b7a1ba81b781857187418621632192a09670a9409740b398b198b794b184917487a392a397839873a2738273527381732173a073769261526052847153718741a341403192a03270974087a392a390a38493b193a983a273527381732173914375a1a471a371537143717031) = box27686_31_gram763_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x5296528686b582b5b265b2a3ba739673b57395738573b76376926352b7a1ba81b781857187418621632192a09670a9409740b398b198b794b184917487a392a397839873a2738273527381732173a073769261526052847153718741a341403192a03270974087a392a390a38493b193a983a273527381732173914375a1a471a371537143717031 box27686_31_gram763_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x5296528686b582b5b265b2a3ba739673b57395738573b76376926352b7a1ba81b781857187418621632192a09670a9409740b398b198b794b184917487a392a397839873a2738273 box27686_31_gram763_run32_eq (box27686_31_gram763_run64_eq))

def box27686_31_gram763 : Tree 12 := .close 68 0x5296528686b582b5b265b2a3ba739673b57395738573b76376926352b7a1ba81b781857187418621632192a09670a9409740b398b198b794b184917487a392a397839873a2738273527381732173a073769261526052847153718741a341403192a03270974087a392a390a38493b193a983a273527381732173914375a1a471a371537143717031
private theorem box27686_31_gram763_checked : box27686_31_gram763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram762_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram763_run (by decide +kernel)

private def box27686_31_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram762_right.bind (run row27686Orientation.signs 32 0x95a898b695b685b686b598739673b57395738573b792769263527632857187418621632192a0a94097409610b39861a5b26592a390a39873b573a27382735273917381732173a073a65363526052537187415031403132709740b79497a387a390a38493a9835273817375a1a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram764_run0 : Option (Grid 12) := box27686_31_gram764_run0Rows.map Grid.ofRows
private theorem box27686_31_gram764_run0_eq : (box27686_31_gram762_right.bind (run row27686Orientation.signs 32 0x95a898b695b685b686b598739673b57395738573b792769263527632857187418621632192a0a94097409610b39861a5b26592a390a39873b573a27382735273917381732173a073a65363526052537187415031403132709740b79497a387a390a38493a9835273817375a1a471a371537143717031)) = box27686_31_gram764_run0 := by decide +kernel

private def box27686_31_gram764_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram764_run0.bind (run row27686Orientation.signs 27 0x95a898b695b685b686b598739673b57395738573b792769263527632857187418621632192a0a94097409610b39861a5b26592a390a3))).map Grid.toRows)
private def box27686_31_gram764_run32 : Option (Grid 12) := box27686_31_gram764_run32Rows.map Grid.ofRows
private theorem box27686_31_gram764_run32_eq : (box27686_31_gram764_run0.bind (run row27686Orientation.signs 27 0x95a898b695b685b686b598739673b57395738573b792769263527632857187418621632192a0a94097409610b39861a5b26592a390a3)) = box27686_31_gram764_run32 := by decide +kernel

private theorem box27686_31_gram764_run : box27686_31_gram762_right.bind (run row27686Orientation.signs 59 0x95a898b695b685b686b598739673b57395738573b792769263527632857187418621632192a0a94097409610b39861a5b26592a390a39873b573a27382735273917381732173a073a65363526052537187415031403132709740b79497a387a390a38493a9835273817375a1a471a371537143717031) = box27686_31_gram764_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x95a898b695b685b686b598739673b57395738573b792769263527632857187418621632192a0a94097409610b39861a5b26592a390a39873b573a27382735273917381732173a073a65363526052537187415031403132709740b79497a387a390a38493a9835273817375a1a471a371537143717031 box27686_31_gram764_run0_eq (box27686_31_gram764_run32_eq)

def box27686_31_gram764 : Tree 12 := .close 59 0x95a898b695b685b686b598739673b57395738573b792769263527632857187418621632192a0a94097409610b39861a5b26592a390a39873b573a27382735273917381732173a073a65363526052537187415031403132709740b79497a387a390a38493a9835273817375a1a471a371537143717031
private theorem box27686_31_gram764_checked : box27686_31_gram764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram762_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram764_run (by decide +kernel)

def box27686_31_gram762 : Tree 12 := .split 22 0xb7836320b398879398736052974087a390a3a9835273a073a34140313270984097a384938073a37143717031 1 7 (-103255660246080) box27686_31_gram763 box27686_31_gram764
private theorem box27686_31_gram762_checked : box27686_31_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram758_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram762_run box27686_31_gram762_left_eq box27686_31_gram762_right_eq box27686_31_gram763_checked box27686_31_gram764_checked

def box27686_31_gram758 : Tree 12 := .split 12 0x8471503198a35371a94084a787a387a175a1a471a371a041 3 7 (-7054349415458) box27686_31_gram759 box27686_31_gram762
private theorem box27686_31_gram758_checked : box27686_31_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram754_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram758_run box27686_31_gram758_left_eq box27686_31_gram758_right_eq box27686_31_gram759_checked box27686_31_gram762_checked

def box27686_31_gram754 : Tree 12 := .split 5 0x4031a073a47143717031 1 10 (130764448847996) box27686_31_gram755 box27686_31_gram758
private theorem box27686_31_gram754_checked : box27686_31_gram754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram742_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram754_run box27686_31_gram754_left_eq box27686_31_gram754_right_eq box27686_31_gram755_checked box27686_31_gram758_checked

def box27686_31_gram742 : Tree 12 := .split 0 0x0 1 7 (-108857933793625) box27686_31_gram743 box27686_31_gram754
theorem box27686_31_gram742_checked : box27686_31_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram718_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram742_run box27686_31_gram742_left_eq box27686_31_gram742_right_eq box27686_31_gram743_checked box27686_31_gram754_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

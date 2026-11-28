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
private def box27686_31_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram992_left.bind (run row27686Orientation.signs 6 0x973140319143a47143717031))).map Grid.toRows)
private def box27686_31_gram993_run0 : Option (Grid 12) := box27686_31_gram993_run0Rows.map Grid.ofRows
private theorem box27686_31_gram993_run0_eq : (box27686_31_gram992_left.bind (run row27686Orientation.signs 6 0x973140319143a47143717031)) = box27686_31_gram993_run0 := by decide +kernel

private theorem box27686_31_gram993_run : box27686_31_gram992_left.bind (run row27686Orientation.signs 6 0x973140319143a47143717031) = box27686_31_gram993_run0 :=
  box27686_31_gram993_run0_eq

private def box27686_31_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram993_run0 0 0 1 10 (130764448847996) false).map Grid.toRows)
private def box27686_31_gram993_left : Option (Grid 12) := box27686_31_gram993_leftRows.map Grid.ofRows
private theorem box27686_31_gram993_left_eq : splitChild? row27686Orientation.signs box27686_31_gram993_run0 0 0 1 10 (130764448847996) false = box27686_31_gram993_left := by decide +kernel

private def box27686_31_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram993_run0 0 0 1 10 (130764448847996) true).map Grid.toRows)
private def box27686_31_gram993_right : Option (Grid 12) := box27686_31_gram993_rightRows.map Grid.ofRows
private theorem box27686_31_gram993_right_eq : splitChild? row27686Orientation.signs box27686_31_gram993_run0 0 0 1 10 (130764448847996) true = box27686_31_gram993_right := by decide +kernel

private def box27686_31_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram993_left.bind (run row27686Orientation.signs 32 0x8741b398987381738741a940974090a38173a0738471a051705187415031a94087a390a384938193a9839873507398715371a341a9409740914087a3a07375a1a471a371a341))).map Grid.toRows)
private def box27686_31_gram994_run0 : Option (Grid 12) := box27686_31_gram994_run0Rows.map Grid.ofRows
private theorem box27686_31_gram994_run0_eq : (box27686_31_gram993_left.bind (run row27686Orientation.signs 32 0x8741b398987381738741a940974090a38173a0738471a051705187415031a94087a390a384938193a9839873507398715371a341a9409740914087a3a07375a1a471a371a341)) = box27686_31_gram994_run0 := by decide +kernel

private def box27686_31_gram994_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram994_run0.bind (run row27686Orientation.signs 3 0x8741b3989873))).map Grid.toRows)
private def box27686_31_gram994_run32 : Option (Grid 12) := box27686_31_gram994_run32Rows.map Grid.ofRows
private theorem box27686_31_gram994_run32_eq : (box27686_31_gram994_run0.bind (run row27686Orientation.signs 3 0x8741b3989873)) = box27686_31_gram994_run32 := by decide +kernel

private theorem box27686_31_gram994_run : box27686_31_gram993_left.bind (run row27686Orientation.signs 35 0x8741b398987381738741a940974090a38173a0738471a051705187415031a94087a390a384938193a9839873507398715371a341a9409740914087a3a07375a1a471a371a341) = box27686_31_gram994_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x8741b398987381738741a940974090a38173a0738471a051705187415031a94087a390a384938193a9839873507398715371a341a9409740914087a3a07375a1a471a371a341 box27686_31_gram994_run0_eq (box27686_31_gram994_run32_eq)

private def box27686_31_gram994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram994_run32 0 0 3 7 (16378429726693) false).map Grid.toRows)
private def box27686_31_gram994_left : Option (Grid 12) := box27686_31_gram994_leftRows.map Grid.ofRows
private theorem box27686_31_gram994_left_eq : splitChild? row27686Orientation.signs box27686_31_gram994_run32 0 0 3 7 (16378429726693) false = box27686_31_gram994_left := by decide +kernel

private def box27686_31_gram994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram994_run32 0 0 3 7 (16378429726693) true).map Grid.toRows)
private def box27686_31_gram994_right : Option (Grid 12) := box27686_31_gram994_rightRows.map Grid.ofRows
private theorem box27686_31_gram994_right_eq : splitChild? row27686Orientation.signs box27686_31_gram994_run32 0 0 3 7 (16378429726693) true = box27686_31_gram994_right := by decide +kernel

private def box27686_31_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram994_left.bind (run row27686Orientation.signs 32 0xb753b382b562b73282b1b281b398b19852b6b1a5b26598a3b2a3b573827381732173b792ba81874192a0a9409740b398b198b265b794917487a392a390a3b193a98397839873b573a27352738173a073a341403132709740b398b79498a387a390a387938493a983b783a371537143717031))).map Grid.toRows)
private def box27686_31_gram995_run0 : Option (Grid 12) := box27686_31_gram995_run0Rows.map Grid.ofRows
private theorem box27686_31_gram995_run0_eq : (box27686_31_gram994_left.bind (run row27686Orientation.signs 32 0xb753b382b562b73282b1b281b398b19852b6b1a5b26598a3b2a3b573827381732173b792ba81874192a0a9409740b398b198b265b794917487a392a390a3b193a98397839873b573a27352738173a073a341403132709740b398b79498a387a390a387938493a983b783a371537143717031)) = box27686_31_gram995_run0 := by decide +kernel

private def box27686_31_gram995_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram995_run0.bind (run row27686Orientation.signs 25 0xb753b382b562b73282b1b281b398b19852b6b1a5b26598a3b2a3b573827381732173b792ba81874192a0a9409740b398b198))).map Grid.toRows)
private def box27686_31_gram995_run32 : Option (Grid 12) := box27686_31_gram995_run32Rows.map Grid.ofRows
private theorem box27686_31_gram995_run32_eq : (box27686_31_gram995_run0.bind (run row27686Orientation.signs 25 0xb753b382b562b73282b1b281b398b19852b6b1a5b26598a3b2a3b573827381732173b792ba81874192a0a9409740b398b198)) = box27686_31_gram995_run32 := by decide +kernel

private theorem box27686_31_gram995_run : box27686_31_gram994_left.bind (run row27686Orientation.signs 57 0xb753b382b562b73282b1b281b398b19852b6b1a5b26598a3b2a3b573827381732173b792ba81874192a0a9409740b398b198b265b794917487a392a390a3b193a98397839873b573a27352738173a073a341403132709740b398b79498a387a390a387938493a983b783a371537143717031) = box27686_31_gram995_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xb753b382b562b73282b1b281b398b19852b6b1a5b26598a3b2a3b573827381732173b792ba81874192a0a9409740b398b198b265b794917487a392a390a3b193a98397839873b573a27352738173a073a341403132709740b398b79498a387a390a387938493a983b783a371537143717031 box27686_31_gram995_run0_eq (box27686_31_gram995_run32_eq)

def box27686_31_gram995 : Tree 12 := .close 57 0xb753b382b562b73282b1b281b398b19852b6b1a5b26598a3b2a3b573827381732173b792ba81874192a0a9409740b398b198b265b794917487a392a390a3b193a98397839873b573a27352738173a073a341403132709740b398b79498a387a390a387938493a983b783a371537143717031
private theorem box27686_31_gram995_checked : box27686_31_gram995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram994_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram995_run (by decide +kernel)

private def box27686_31_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram994_right.bind (run row27686Orientation.signs 32 0xb753b382b562b73282b9b2a8b39852b6b26598a3b2a3b573a2738273b792ba818741a34192a0a490a9409740b398b198b265b794917498a392a390a3b1939783b573a273527381738741a3414031a4903270a940b398b79498a387a390a38493a983b7838173a073a371537143717031))).map Grid.toRows)
private def box27686_31_gram996_run0 : Option (Grid 12) := box27686_31_gram996_run0Rows.map Grid.ofRows
private theorem box27686_31_gram996_run0_eq : (box27686_31_gram994_right.bind (run row27686Orientation.signs 32 0xb753b382b562b73282b9b2a8b39852b6b26598a3b2a3b573a2738273b792ba818741a34192a0a490a9409740b398b198b265b794917498a392a390a3b1939783b573a273527381738741a3414031a4903270a940b398b79498a387a390a38493a983b7838173a073a371537143717031)) = box27686_31_gram996_run0 := by decide +kernel

private def box27686_31_gram996_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram996_run0.bind (run row27686Orientation.signs 24 0xb753b382b562b73282b9b2a8b39852b6b26598a3b2a3b573a2738273b792ba818741a34192a0a490a9409740b398b198))).map Grid.toRows)
private def box27686_31_gram996_run32 : Option (Grid 12) := box27686_31_gram996_run32Rows.map Grid.ofRows
private theorem box27686_31_gram996_run32_eq : (box27686_31_gram996_run0.bind (run row27686Orientation.signs 24 0xb753b382b562b73282b9b2a8b39852b6b26598a3b2a3b573a2738273b792ba818741a34192a0a490a9409740b398b198)) = box27686_31_gram996_run32 := by decide +kernel

private theorem box27686_31_gram996_run : box27686_31_gram994_right.bind (run row27686Orientation.signs 56 0xb753b382b562b73282b9b2a8b39852b6b26598a3b2a3b573a2738273b792ba818741a34192a0a490a9409740b398b198b265b794917498a392a390a3b1939783b573a273527381738741a3414031a4903270a940b398b79498a387a390a38493a983b7838173a073a371537143717031) = box27686_31_gram996_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb753b382b562b73282b9b2a8b39852b6b26598a3b2a3b573a2738273b792ba818741a34192a0a490a9409740b398b198b265b794917498a392a390a3b1939783b573a273527381738741a3414031a4903270a940b398b79498a387a390a38493a983b7838173a073a371537143717031 box27686_31_gram996_run0_eq (box27686_31_gram996_run32_eq)

def box27686_31_gram996 : Tree 12 := .close 56 0xb753b382b562b73282b9b2a8b39852b6b26598a3b2a3b573a2738273b792ba818741a34192a0a490a9409740b398b198b265b794917498a392a390a3b1939783b573a273527381738741a3414031a4903270a940b398b79498a387a390a38493a983b7838173a073a371537143717031
private theorem box27686_31_gram996_checked : box27686_31_gram996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram994_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram996_run (by decide +kernel)

def box27686_31_gram994 : Tree 12 := .split 35 0x8741b398987381738741a940974090a38173a0738471a051705187415031a94087a390a384938193a9839873507398715371a341a9409740914087a3a07375a1a471a371a341 3 7 (16378429726693) box27686_31_gram995 box27686_31_gram996
private theorem box27686_31_gram994_checked : box27686_31_gram994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram993_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram994_run box27686_31_gram994_left_eq box27686_31_gram994_right_eq box27686_31_gram995_checked box27686_31_gram996_checked

private def box27686_31_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram993_right.bind (run row27686Orientation.signs 13 0x984084939840847187a38073a34184a787a387a175a1a471a341))).map Grid.toRows)
private def box27686_31_gram997_run0 : Option (Grid 12) := box27686_31_gram997_run0Rows.map Grid.ofRows
private theorem box27686_31_gram997_run0_eq : (box27686_31_gram993_right.bind (run row27686Orientation.signs 13 0x984084939840847187a38073a34184a787a387a175a1a471a341)) = box27686_31_gram997_run0 := by decide +kernel

private theorem box27686_31_gram997_run : box27686_31_gram993_right.bind (run row27686Orientation.signs 13 0x984084939840847187a38073a34184a787a387a175a1a471a341) = box27686_31_gram997_run0 :=
  box27686_31_gram997_run0_eq

private def box27686_31_gram997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram997_run0 0 0 3 7 (16378429726693) false).map Grid.toRows)
private def box27686_31_gram997_left : Option (Grid 12) := box27686_31_gram997_leftRows.map Grid.ofRows
private theorem box27686_31_gram997_left_eq : splitChild? row27686Orientation.signs box27686_31_gram997_run0 0 0 3 7 (16378429726693) false = box27686_31_gram997_left := by decide +kernel

private def box27686_31_gram997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram997_run0 0 0 3 7 (16378429726693) true).map Grid.toRows)
private def box27686_31_gram997_right : Option (Grid 12) := box27686_31_gram997_rightRows.map Grid.ofRows
private theorem box27686_31_gram997_right_eq : splitChild? row27686Orientation.signs box27686_31_gram997_run0 0 0 3 7 (16378429726693) true = box27686_31_gram997_right := by decide +kernel

private def box27686_31_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram997_left.bind (run row27686Orientation.signs 12 0x9873a9408793a0736372a3413270974087a3a37143717031))).map Grid.toRows)
private def box27686_31_gram998_run0 : Option (Grid 12) := box27686_31_gram998_run0Rows.map Grid.ofRows
private theorem box27686_31_gram998_run0_eq : (box27686_31_gram997_left.bind (run row27686Orientation.signs 12 0x9873a9408793a0736372a3413270974087a3a37143717031)) = box27686_31_gram998_run0 := by decide +kernel

private theorem box27686_31_gram998_run : box27686_31_gram997_left.bind (run row27686Orientation.signs 12 0x9873a9408793a0736372a3413270974087a3a37143717031) = box27686_31_gram998_run0 :=
  box27686_31_gram998_run0_eq

private def box27686_31_gram998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram998_run0 0 0 1 7 (-92051113150989) false).map Grid.toRows)
private def box27686_31_gram998_left : Option (Grid 12) := box27686_31_gram998_leftRows.map Grid.ofRows
private theorem box27686_31_gram998_left_eq : splitChild? row27686Orientation.signs box27686_31_gram998_run0 0 0 1 7 (-92051113150989) false = box27686_31_gram998_left := by decide +kernel

private def box27686_31_gram998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram998_run0 0 0 1 7 (-92051113150989) true).map Grid.toRows)
private def box27686_31_gram998_right : Option (Grid 12) := box27686_31_gram998_rightRows.map Grid.ofRows
private theorem box27686_31_gram998_right_eq : splitChild? row27686Orientation.signs box27686_31_gram998_run0 0 0 1 7 (-92051113150989) true = box27686_31_gram998_right := by decide +kernel

private def box27686_31_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram998_left.bind (run row27686Orientation.signs 32 0x21656182826186b996b861a598a396a3987386738273527381732173a65376929672635253718741a34192a03270a940974084a7a67597a387a392a390a38493a983a2735273a07375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram999_run0 : Option (Grid 12) := box27686_31_gram999_run0Rows.map Grid.ofRows
private theorem box27686_31_gram999_run0_eq : (box27686_31_gram998_left.bind (run row27686Orientation.signs 32 0x21656182826186b996b861a598a396a3987386738273527381732173a65376929672635253718741a34192a03270a940974084a7a67597a387a392a390a38493a983a2735273a07375a1a471a3716371537143717031)) = box27686_31_gram999_run0 := by decide +kernel

private def box27686_31_gram999_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram999_run0.bind (run row27686Orientation.signs 11 0x21656182826186b996b861a598a396a3987386738273))).map Grid.toRows)
private def box27686_31_gram999_run32 : Option (Grid 12) := box27686_31_gram999_run32Rows.map Grid.ofRows
private theorem box27686_31_gram999_run32_eq : (box27686_31_gram999_run0.bind (run row27686Orientation.signs 11 0x21656182826186b996b861a598a396a3987386738273)) = box27686_31_gram999_run32 := by decide +kernel

private theorem box27686_31_gram999_run : box27686_31_gram998_left.bind (run row27686Orientation.signs 43 0x21656182826186b996b861a598a396a3987386738273527381732173a65376929672635253718741a34192a03270a940974084a7a67597a387a392a390a38493a983a2735273a07375a1a471a3716371537143717031) = box27686_31_gram999_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x21656182826186b996b861a598a396a3987386738273527381732173a65376929672635253718741a34192a03270a940974084a7a67597a387a392a390a38493a983a2735273a07375a1a471a3716371537143717031 box27686_31_gram999_run0_eq (box27686_31_gram999_run32_eq)

def box27686_31_gram999 : Tree 12 := .close 43 0x21656182826186b996b861a598a396a3987386738273527381732173a65376929672635253718741a34192a03270a940974084a7a67597a387a392a390a38493a983a2735273a07375a1a471a3716371537143717031
private theorem box27686_31_gram999_checked : box27686_31_gram999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram998_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram999_run (by decide +kernel)

private def box27686_31_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram998_right.bind (run row27686Orientation.signs 32 0xb5a8ba9898b685b6ba659873b573b79296529671957185718741a6218621762192a0a94097409140b39861a5b79487a392a382a390a39873a2738273527381732173a073a6537692635253718741a34140313270974097a387a392a390a38493a983a27352738173914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram1000_run0 : Option (Grid 12) := box27686_31_gram1000_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1000_run0_eq : (box27686_31_gram998_right.bind (run row27686Orientation.signs 32 0xb5a8ba9898b685b6ba659873b573b79296529671957185718741a6218621762192a0a94097409140b39861a5b79487a392a382a390a39873a2738273527381732173a073a6537692635253718741a34140313270974097a387a392a390a38493a983a27352738173914375a1a471a371537143717031)) = box27686_31_gram1000_run0 := by decide +kernel

private def box27686_31_gram1000_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1000_run0.bind (run row27686Orientation.signs 27 0xb5a8ba9898b685b6ba659873b573b79296529671957185718741a6218621762192a0a94097409140b39861a5b79487a392a382a390a3))).map Grid.toRows)
private def box27686_31_gram1000_run32 : Option (Grid 12) := box27686_31_gram1000_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1000_run32_eq : (box27686_31_gram1000_run0.bind (run row27686Orientation.signs 27 0xb5a8ba9898b685b6ba659873b573b79296529671957185718741a6218621762192a0a94097409140b39861a5b79487a392a382a390a3)) = box27686_31_gram1000_run32 := by decide +kernel

private theorem box27686_31_gram1000_run : box27686_31_gram998_right.bind (run row27686Orientation.signs 59 0xb5a8ba9898b685b6ba659873b573b79296529671957185718741a6218621762192a0a94097409140b39861a5b79487a392a382a390a39873a2738273527381732173a073a6537692635253718741a34140313270974097a387a392a390a38493a983a27352738173914375a1a471a371537143717031) = box27686_31_gram1000_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xb5a8ba9898b685b6ba659873b573b79296529671957185718741a6218621762192a0a94097409140b39861a5b79487a392a382a390a39873a2738273527381732173a073a6537692635253718741a34140313270974097a387a392a390a38493a983a27352738173914375a1a471a371537143717031 box27686_31_gram1000_run0_eq (box27686_31_gram1000_run32_eq)

def box27686_31_gram1000 : Tree 12 := .close 59 0xb5a8ba9898b685b6ba659873b573b79296529671957185718741a6218621762192a0a94097409140b39861a5b79487a392a382a390a39873a2738273527381732173a073a6537692635253718741a34140313270974097a387a392a390a38493a983a27352738173914375a1a471a371537143717031
private theorem box27686_31_gram1000_checked : box27686_31_gram1000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram998_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1000_run (by decide +kernel)

def box27686_31_gram998 : Tree 12 := .split 12 0x9873a9408793a0736372a3413270974087a3a37143717031 1 7 (-92051113150989) box27686_31_gram999 box27686_31_gram1000
private theorem box27686_31_gram998_checked : box27686_31_gram998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram997_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram998_run box27686_31_gram998_left_eq box27686_31_gram998_right_eq box27686_31_gram999_checked box27686_31_gram1000_checked

private def box27686_31_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram997_right.bind (run row27686Orientation.signs 18 0x879381939873a9409740914090a340313270a94087a3a983a0736372a371437170313270))).map Grid.toRows)
private def box27686_31_gram1001_run0 : Option (Grid 12) := box27686_31_gram1001_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1001_run0_eq : (box27686_31_gram997_right.bind (run row27686Orientation.signs 18 0x879381939873a9409740914090a340313270a94087a3a983a0736372a371437170313270)) = box27686_31_gram1001_run0 := by decide +kernel

private theorem box27686_31_gram1001_run : box27686_31_gram997_right.bind (run row27686Orientation.signs 18 0x879381939873a9409740914090a340313270a94087a3a983a0736372a371437170313270) = box27686_31_gram1001_run0 :=
  box27686_31_gram1001_run0_eq

private def box27686_31_gram1001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1001_run0 0 0 1 7 (-92051113150989) false).map Grid.toRows)
private def box27686_31_gram1001_left : Option (Grid 12) := box27686_31_gram1001_leftRows.map Grid.ofRows
private theorem box27686_31_gram1001_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1001_run0 0 0 1 7 (-92051113150989) false = box27686_31_gram1001_left := by decide +kernel

private def box27686_31_gram1001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1001_run0 0 0 1 7 (-92051113150989) true).map Grid.toRows)
private def box27686_31_gram1001_right : Option (Grid 12) := box27686_31_gram1001_rightRows.map Grid.ofRows
private theorem box27686_31_gram1001_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1001_run0 0 0 1 7 (-92051113150989) true = box27686_31_gram1001_right := by decide +kernel

private def box27686_31_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1001_left.bind (run row27686Orientation.signs 32 0x8562857182618741862186b996b861a598a396a3987386738273527381732173a65376929672635253718741a34192a032a03270a940974084a7a67597a387a392a390a38493a983a2735273a07375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram1002_run0 : Option (Grid 12) := box27686_31_gram1002_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1002_run0_eq : (box27686_31_gram1001_left.bind (run row27686Orientation.signs 32 0x8562857182618741862186b996b861a598a396a3987386738273527381732173a65376929672635253718741a34192a032a03270a940974084a7a67597a387a392a390a38493a983a2735273a07375a1a471a3716371537143717031)) = box27686_31_gram1002_run0 := by decide +kernel

private def box27686_31_gram1002_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1002_run0.bind (run row27686Orientation.signs 14 0x8562857182618741862186b996b861a598a396a39873867382735273))).map Grid.toRows)
private def box27686_31_gram1002_run32 : Option (Grid 12) := box27686_31_gram1002_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1002_run32_eq : (box27686_31_gram1002_run0.bind (run row27686Orientation.signs 14 0x8562857182618741862186b996b861a598a396a39873867382735273)) = box27686_31_gram1002_run32 := by decide +kernel

private theorem box27686_31_gram1002_run : box27686_31_gram1001_left.bind (run row27686Orientation.signs 46 0x8562857182618741862186b996b861a598a396a3987386738273527381732173a65376929672635253718741a34192a032a03270a940974084a7a67597a387a392a390a38493a983a2735273a07375a1a471a3716371537143717031) = box27686_31_gram1002_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x8562857182618741862186b996b861a598a396a3987386738273527381732173a65376929672635253718741a34192a032a03270a940974084a7a67597a387a392a390a38493a983a2735273a07375a1a471a3716371537143717031 box27686_31_gram1002_run0_eq (box27686_31_gram1002_run32_eq)

def box27686_31_gram1002 : Tree 12 := .close 46 0x8562857182618741862186b996b861a598a396a3987386738273527381732173a65376929672635253718741a34192a032a03270a940974084a7a67597a387a392a390a38493a983a2735273a07375a1a471a3716371537143717031
private theorem box27686_31_gram1002_checked : box27686_31_gram1002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1001_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1002_run (by decide +kernel)

private def box27686_31_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1001_right.bind (run row27686Orientation.signs 32 0x218661a5216582a3a2738173a382618287328261a62186b961a598a387a396a3a9839873a2738273527381732173a6536352a3413270a940a67587a35273a07375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram1003_run0 : Option (Grid 12) := box27686_31_gram1003_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1003_run0_eq : (box27686_31_gram1001_right.bind (run row27686Orientation.signs 32 0x218661a5216582a3a2738173a382618287328261a62186b961a598a387a396a3a9839873a2738273527381732173a6536352a3413270a940a67587a35273a07375a1a471a3716371537143717031)) = box27686_31_gram1003_run0 := by decide +kernel

private def box27686_31_gram1003_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1003_run0.bind (run row27686Orientation.signs 7 0x218661a5216582a3a2738173a382))).map Grid.toRows)
private def box27686_31_gram1003_run32 : Option (Grid 12) := box27686_31_gram1003_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1003_run32_eq : (box27686_31_gram1003_run0.bind (run row27686Orientation.signs 7 0x218661a5216582a3a2738173a382)) = box27686_31_gram1003_run32 := by decide +kernel

private theorem box27686_31_gram1003_run : box27686_31_gram1001_right.bind (run row27686Orientation.signs 39 0x218661a5216582a3a2738173a382618287328261a62186b961a598a387a396a3a9839873a2738273527381732173a6536352a3413270a940a67587a35273a07375a1a471a3716371537143717031) = box27686_31_gram1003_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x218661a5216582a3a2738173a382618287328261a62186b961a598a387a396a3a9839873a2738273527381732173a6536352a3413270a940a67587a35273a07375a1a471a3716371537143717031 box27686_31_gram1003_run0_eq (box27686_31_gram1003_run32_eq)

def box27686_31_gram1003 : Tree 12 := .close 39 0x218661a5216582a3a2738173a382618287328261a62186b961a598a387a396a3a9839873a2738273527381732173a6536352a3413270a940a67587a35273a07375a1a471a3716371537143717031
private theorem box27686_31_gram1003_checked : box27686_31_gram1003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1001_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1003_run (by decide +kernel)

def box27686_31_gram1001 : Tree 12 := .split 18 0x879381939873a9409740914090a340313270a94087a3a983a0736372a371437170313270 1 7 (-92051113150989) box27686_31_gram1002 box27686_31_gram1003
private theorem box27686_31_gram1001_checked : box27686_31_gram1001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram997_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1001_run box27686_31_gram1001_left_eq box27686_31_gram1001_right_eq box27686_31_gram1002_checked box27686_31_gram1003_checked

def box27686_31_gram997 : Tree 12 := .split 13 0x984084939840847187a38073a34184a787a387a175a1a471a341 3 7 (16378429726693) box27686_31_gram998 box27686_31_gram1001
private theorem box27686_31_gram997_checked : box27686_31_gram997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram993_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram997_run box27686_31_gram997_left_eq box27686_31_gram997_right_eq box27686_31_gram998_checked box27686_31_gram1001_checked

def box27686_31_gram993 : Tree 12 := .split 6 0x973140319143a47143717031 1 10 (130764448847996) box27686_31_gram994 box27686_31_gram997
theorem box27686_31_gram993_checked : box27686_31_gram993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram992_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram993_run box27686_31_gram993_left_eq box27686_31_gram993_right_eq box27686_31_gram994_checked box27686_31_gram997_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

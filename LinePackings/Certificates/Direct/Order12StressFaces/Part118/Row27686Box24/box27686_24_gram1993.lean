module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1977_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_24_gram1993_run0 : Option (Grid 12) := box27686_24_gram1993_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1993_run0_eq : (box27686_24_gram1977_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_24_gram1993_run0 := by decide +kernel

private theorem box27686_24_gram1993_run : box27686_24_gram1977_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_24_gram1993_run0 :=
  box27686_24_gram1993_run0_eq

private def box27686_24_gram1993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1993_run0 0 0 1 7 (-60678974701468) false).map Grid.toRows)
private def box27686_24_gram1993_left : Option (Grid 12) := box27686_24_gram1993_leftRows.map Grid.ofRows
private theorem box27686_24_gram1993_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1993_run0 0 0 1 7 (-60678974701468) false = box27686_24_gram1993_left := by decide +kernel

private def box27686_24_gram1993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1993_run0 0 0 1 7 (-60678974701468) true).map Grid.toRows)
private def box27686_24_gram1993_right : Option (Grid 12) := box27686_24_gram1993_rightRows.map Grid.ofRows
private theorem box27686_24_gram1993_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1993_run0 0 0 1 7 (-60678974701468) true = box27686_24_gram1993_right := by decide +kernel

private def box27686_24_gram1994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1993_left.bind (run row27686Orientation.signs 6 0x40315073914375a163714371))).map Grid.toRows)
private def box27686_24_gram1994_run0 : Option (Grid 12) := box27686_24_gram1994_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1994_run0_eq : (box27686_24_gram1993_left.bind (run row27686Orientation.signs 6 0x40315073914375a163714371)) = box27686_24_gram1994_run0 := by decide +kernel

private theorem box27686_24_gram1994_run : box27686_24_gram1993_left.bind (run row27686Orientation.signs 6 0x40315073914375a163714371) = box27686_24_gram1994_run0 :=
  box27686_24_gram1994_run0_eq

private def box27686_24_gram1994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1994_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram1994_left : Option (Grid 12) := box27686_24_gram1994_leftRows.map Grid.ofRows
private theorem box27686_24_gram1994_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1994_run0 0 0 1 10 (128860601135484) false = box27686_24_gram1994_left := by decide +kernel

private def box27686_24_gram1994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1994_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram1994_right : Option (Grid 12) := box27686_24_gram1994_rightRows.map Grid.ofRows
private theorem box27686_24_gram1994_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1994_run0 0 0 1 10 (128860601135484) true = box27686_24_gram1994_right := by decide +kernel

private def box27686_24_gram1995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1994_left.bind (run row27686Orientation.signs 15 0x87a19840819384a09840807384a084a787a380a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_24_gram1995_run0 : Option (Grid 12) := box27686_24_gram1995_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1995_run0_eq : (box27686_24_gram1994_left.bind (run row27686Orientation.signs 15 0x87a19840819384a09840807384a084a787a380a3a07375a1a471a371a051)) = box27686_24_gram1995_run0 := by decide +kernel

private theorem box27686_24_gram1995_run : box27686_24_gram1994_left.bind (run row27686Orientation.signs 15 0x87a19840819384a09840807384a084a787a380a3a07375a1a471a371a051) = box27686_24_gram1995_run0 :=
  box27686_24_gram1995_run0_eq

private def box27686_24_gram1995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1995_run0 0 0 3 7 (84280726046032) false).map Grid.toRows)
private def box27686_24_gram1995_left : Option (Grid 12) := box27686_24_gram1995_leftRows.map Grid.ofRows
private theorem box27686_24_gram1995_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1995_run0 0 0 3 7 (84280726046032) false = box27686_24_gram1995_left := by decide +kernel

private def box27686_24_gram1995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1995_run0 0 0 3 7 (84280726046032) true).map Grid.toRows)
private def box27686_24_gram1995_right : Option (Grid 12) := box27686_24_gram1995_rightRows.map Grid.ofRows
private theorem box27686_24_gram1995_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1995_run0 0 0 3 7 (84280726046032) true = box27686_24_gram1995_right := by decide +kernel

private def box27686_24_gram1996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1995_left.bind (run row27686Orientation.signs 32 0x7152753252b6b28182718731b198b597b197b18481939173b781957184718741973184909840b1849174b7939783b1838273807387a1903184a0b3988193917398409174978352732173807387a1403184a0327084938193a0738073914343717031))).map Grid.toRows)
private def box27686_24_gram1996_run0 : Option (Grid 12) := box27686_24_gram1996_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1996_run0_eq : (box27686_24_gram1995_left.bind (run row27686Orientation.signs 32 0x7152753252b6b28182718731b198b597b197b18481939173b781957184718741973184909840b1849174b7939783b1838273807387a1903184a0b3988193917398409174978352732173807387a1403184a0327084938193a0738073914343717031)) = box27686_24_gram1996_run0 := by decide +kernel

private def box27686_24_gram1996_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1996_run0.bind (run row27686Orientation.signs 17 0x7152753252b6b28182718731b198b597b197b18481939173b7819571847187419731))).map Grid.toRows)
private def box27686_24_gram1996_run32 : Option (Grid 12) := box27686_24_gram1996_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1996_run32_eq : (box27686_24_gram1996_run0.bind (run row27686Orientation.signs 17 0x7152753252b6b28182718731b198b597b197b18481939173b7819571847187419731)) = box27686_24_gram1996_run32 := by decide +kernel

private theorem box27686_24_gram1996_run : box27686_24_gram1995_left.bind (run row27686Orientation.signs 49 0x7152753252b6b28182718731b198b597b197b18481939173b781957184718741973184909840b1849174b7939783b1838273807387a1903184a0b3988193917398409174978352732173807387a1403184a0327084938193a0738073914343717031) = box27686_24_gram1996_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x7152753252b6b28182718731b198b597b197b18481939173b781957184718741973184909840b1849174b7939783b1838273807387a1903184a0b3988193917398409174978352732173807387a1403184a0327084938193a0738073914343717031 box27686_24_gram1996_run0_eq (box27686_24_gram1996_run32_eq)

def box27686_24_gram1996 : Tree 12 := .close 49 0x7152753252b6b28182718731b198b597b197b18481939173b781957184718741973184909840b1849174b7939783b1838273807387a1903184a0b3988193917398409174978352732173807387a1403184a0327084938193a0738073914343717031
private theorem box27686_24_gram1996_checked : box27686_24_gram1996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1995_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1996_run (by decide +kernel)

private def box27686_24_gram1997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1995_right.bind (run row27686Orientation.signs 32 0x52b6b281b571b19882a7b184917497838273817387a1b781873184909840b19881939173903184a0984091749783b183807387a1b39881939174b793978387a19840b398819384a0984091749783807387a184a084938193527321739143327043a7a073a37153717031))).map Grid.toRows)
private def box27686_24_gram1997_run0 : Option (Grid 12) := box27686_24_gram1997_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1997_run0_eq : (box27686_24_gram1995_right.bind (run row27686Orientation.signs 32 0x52b6b281b571b19882a7b184917497838273817387a1b781873184909840b19881939173903184a0984091749783b183807387a1b39881939174b793978387a19840b398819384a0984091749783807387a184a084938193527321739143327043a7a073a37153717031)) = box27686_24_gram1997_run0 := by decide +kernel

private def box27686_24_gram1997_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1997_run0.bind (run row27686Orientation.signs 21 0x52b6b281b571b19882a7b184917497838273817387a1b781873184909840b19881939173903184a09840))).map Grid.toRows)
private def box27686_24_gram1997_run32 : Option (Grid 12) := box27686_24_gram1997_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1997_run32_eq : (box27686_24_gram1997_run0.bind (run row27686Orientation.signs 21 0x52b6b281b571b19882a7b184917497838273817387a1b781873184909840b19881939173903184a09840)) = box27686_24_gram1997_run32 := by decide +kernel

private theorem box27686_24_gram1997_run : box27686_24_gram1995_right.bind (run row27686Orientation.signs 53 0x52b6b281b571b19882a7b184917497838273817387a1b781873184909840b19881939173903184a0984091749783b183807387a1b39881939174b793978387a19840b398819384a0984091749783807387a184a084938193527321739143327043a7a073a37153717031) = box27686_24_gram1997_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x52b6b281b571b19882a7b184917497838273817387a1b781873184909840b19881939173903184a0984091749783b183807387a1b39881939174b793978387a19840b398819384a0984091749783807387a184a084938193527321739143327043a7a073a37153717031 box27686_24_gram1997_run0_eq (box27686_24_gram1997_run32_eq)

def box27686_24_gram1997 : Tree 12 := .close 53 0x52b6b281b571b19882a7b184917497838273817387a1b781873184909840b19881939173903184a0984091749783b183807387a1b39881939174b793978387a19840b398819384a0984091749783807387a184a084938193527321739143327043a7a073a37153717031
private theorem box27686_24_gram1997_checked : box27686_24_gram1997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1995_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1997_run (by decide +kernel)

def box27686_24_gram1995 : Tree 12 := .split 15 0x87a19840819384a09840807384a084a787a380a3a07375a1a471a371a051 3 7 (84280726046032) box27686_24_gram1996 box27686_24_gram1997
private theorem box27686_24_gram1995_checked : box27686_24_gram1995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1994_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1995_run box27686_24_gram1995_left_eq box27686_24_gram1995_right_eq box27686_24_gram1996_checked box27686_24_gram1997_checked

private def box27686_24_gram1998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1994_right.bind (run row27686Orientation.signs 8 0x984084a787a380a375a1a471a371a051))).map Grid.toRows)
private def box27686_24_gram1998_run0 : Option (Grid 12) := box27686_24_gram1998_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1998_run0_eq : (box27686_24_gram1994_right.bind (run row27686Orientation.signs 8 0x984084a787a380a375a1a471a371a051)) = box27686_24_gram1998_run0 := by decide +kernel

private theorem box27686_24_gram1998_run : box27686_24_gram1994_right.bind (run row27686Orientation.signs 8 0x984084a787a380a375a1a471a371a051) = box27686_24_gram1998_run0 :=
  box27686_24_gram1998_run0_eq

private def box27686_24_gram1998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1998_run0 0 0 3 7 (84280726046032) false).map Grid.toRows)
private def box27686_24_gram1998_left : Option (Grid 12) := box27686_24_gram1998_leftRows.map Grid.ofRows
private theorem box27686_24_gram1998_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1998_run0 0 0 3 7 (84280726046032) false = box27686_24_gram1998_left := by decide +kernel

private def box27686_24_gram1998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1998_run0 0 0 3 7 (84280726046032) true).map Grid.toRows)
private def box27686_24_gram1998_right : Option (Grid 12) := box27686_24_gram1998_rightRows.map Grid.ofRows
private theorem box27686_24_gram1998_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1998_run0 0 0 3 7 (84280726046032) true = box27686_24_gram1998_right := by decide +kernel

private def box27686_24_gram1999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1998_left.bind (run row27686Orientation.signs 23 0x637284a0849381932173807376539143904340313270984084a743a787a38493a07380736372a371537143717031))).map Grid.toRows)
private def box27686_24_gram1999_run0 : Option (Grid 12) := box27686_24_gram1999_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1999_run0_eq : (box27686_24_gram1998_left.bind (run row27686Orientation.signs 23 0x637284a0849381932173807376539143904340313270984084a743a787a38493a07380736372a371537143717031)) = box27686_24_gram1999_run0 := by decide +kernel

private theorem box27686_24_gram1999_run : box27686_24_gram1998_left.bind (run row27686Orientation.signs 23 0x637284a0849381932173807376539143904340313270984084a743a787a38493a07380736372a371537143717031) = box27686_24_gram1999_run0 :=
  box27686_24_gram1999_run0_eq

private def box27686_24_gram1999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1999_run0 0 0 1 10 (134542403338319) false).map Grid.toRows)
private def box27686_24_gram1999_left : Option (Grid 12) := box27686_24_gram1999_leftRows.map Grid.ofRows
private theorem box27686_24_gram1999_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1999_run0 0 0 1 10 (134542403338319) false = box27686_24_gram1999_left := by decide +kernel

private def box27686_24_gram1999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1999_run0 0 0 1 10 (134542403338319) true).map Grid.toRows)
private def box27686_24_gram1999_right : Option (Grid 12) := box27686_24_gram1999_rightRows.map Grid.ofRows
private theorem box27686_24_gram1999_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1999_run0 0 0 1 10 (134542403338319) true = box27686_24_gram1999_right := by decide +kernel

private def box27686_24_gram2000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1999_left.bind (run row27686Orientation.signs 30 0x21b66175b162b2817621b19861a5b18484938193b1838273a653765391436352537132a09840b39843a752738073984387a175a184a182a1a471a371))).map Grid.toRows)
private def box27686_24_gram2000_run0 : Option (Grid 12) := box27686_24_gram2000_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2000_run0_eq : (box27686_24_gram1999_left.bind (run row27686Orientation.signs 30 0x21b66175b162b2817621b19861a5b18484938193b1838273a653765391436352537132a09840b39843a752738073984387a175a184a182a1a471a371)) = box27686_24_gram2000_run0 := by decide +kernel

private theorem box27686_24_gram2000_run : box27686_24_gram1999_left.bind (run row27686Orientation.signs 30 0x21b66175b162b2817621b19861a5b18484938193b1838273a653765391436352537132a09840b39843a752738073984387a175a184a182a1a471a371) = box27686_24_gram2000_run0 :=
  box27686_24_gram2000_run0_eq

def box27686_24_gram2000 : Tree 12 := .close 30 0x21b66175b162b2817621b19861a5b18484938193b1838273a653765391436352537132a09840b39843a752738073984387a175a184a182a1a471a371
private theorem box27686_24_gram2000_checked : box27686_24_gram2000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1999_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2000_run (by decide +kernel)

private def box27686_24_gram2001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1999_right.bind (run row27686Orientation.signs 32 0x409898b6967597838073984387a184a1957197418621762121a086b961a596a38193a2738273a65376539843914363525371a94043a732a7a6755273a07387a175a184a182a1a471a371a051))).map Grid.toRows)
private def box27686_24_gram2001_run0 : Option (Grid 12) := box27686_24_gram2001_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2001_run0_eq : (box27686_24_gram1999_right.bind (run row27686Orientation.signs 32 0x409898b6967597838073984387a184a1957197418621762121a086b961a596a38193a2738273a65376539843914363525371a94043a732a7a6755273a07387a175a184a182a1a471a371a051)) = box27686_24_gram2001_run0 := by decide +kernel

private def box27686_24_gram2001_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2001_run0.bind (run row27686Orientation.signs 6 0x409898b69675978380739843))).map Grid.toRows)
private def box27686_24_gram2001_run32 : Option (Grid 12) := box27686_24_gram2001_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2001_run32_eq : (box27686_24_gram2001_run0.bind (run row27686Orientation.signs 6 0x409898b69675978380739843)) = box27686_24_gram2001_run32 := by decide +kernel

private theorem box27686_24_gram2001_run : box27686_24_gram1999_right.bind (run row27686Orientation.signs 38 0x409898b6967597838073984387a184a1957197418621762121a086b961a596a38193a2738273a65376539843914363525371a94043a732a7a6755273a07387a175a184a182a1a471a371a051) = box27686_24_gram2001_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x409898b6967597838073984387a184a1957197418621762121a086b961a596a38193a2738273a65376539843914363525371a94043a732a7a6755273a07387a175a184a182a1a471a371a051 box27686_24_gram2001_run0_eq (box27686_24_gram2001_run32_eq)

def box27686_24_gram2001 : Tree 12 := .close 38 0x409898b6967597838073984387a184a1957197418621762121a086b961a596a38193a2738273a65376539843914363525371a94043a732a7a6755273a07387a175a184a182a1a471a371a051
private theorem box27686_24_gram2001_checked : box27686_24_gram2001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1999_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2001_run (by decide +kernel)

def box27686_24_gram1999 : Tree 12 := .split 23 0x637284a0849381932173807376539143904340313270984084a743a787a38493a07380736372a371537143717031 1 10 (134542403338319) box27686_24_gram2000 box27686_24_gram2001
private theorem box27686_24_gram1999_checked : box27686_24_gram1999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1998_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1999_run box27686_24_gram1999_left_eq box27686_24_gram1999_right_eq box27686_24_gram2000_checked box27686_24_gram2001_checked

private def box27686_24_gram2002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1998_right.bind (run row27686Orientation.signs 18 0x63728193217376539143904363723270984084a743a787a3a0738073a371537132717031))).map Grid.toRows)
private def box27686_24_gram2002_run0 : Option (Grid 12) := box27686_24_gram2002_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2002_run0_eq : (box27686_24_gram1998_right.bind (run row27686Orientation.signs 18 0x63728193217376539143904363723270984084a743a787a3a0738073a371537132717031)) = box27686_24_gram2002_run0 := by decide +kernel

private theorem box27686_24_gram2002_run : box27686_24_gram1998_right.bind (run row27686Orientation.signs 18 0x63728193217376539143904363723270984084a743a787a3a0738073a371537132717031) = box27686_24_gram2002_run0 :=
  box27686_24_gram2002_run0_eq

private def box27686_24_gram2002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2002_run0 0 0 1 10 (134542403338319) false).map Grid.toRows)
private def box27686_24_gram2002_left : Option (Grid 12) := box27686_24_gram2002_leftRows.map Grid.ofRows
private theorem box27686_24_gram2002_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2002_run0 0 0 1 10 (134542403338319) false = box27686_24_gram2002_left := by decide +kernel

private def box27686_24_gram2002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2002_run0 0 0 1 10 (134542403338319) true).map Grid.toRows)
private def box27686_24_gram2002_right : Option (Grid 12) := box27686_24_gram2002_rightRows.map Grid.ofRows
private theorem box27686_24_gram2002_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2002_run0 0 0 1 10 (134542403338319) true = box27686_24_gram2002_right := by decide +kernel

private def box27686_24_gram2003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2002_left.bind (run row27686Orientation.signs 32 0x98b6967586217621974086b961a596a38193a653765398439543914363529571537184a082a021a0a94043a7a6759783a27382735273807387a175a154a1a471a371a051))).map Grid.toRows)
private def box27686_24_gram2003_run0 : Option (Grid 12) := box27686_24_gram2003_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2003_run0_eq : (box27686_24_gram2002_left.bind (run row27686Orientation.signs 32 0x98b6967586217621974086b961a596a38193a653765398439543914363529571537184a082a021a0a94043a7a6759783a27382735273807387a175a154a1a471a371a051)) = box27686_24_gram2003_run0 := by decide +kernel

private def box27686_24_gram2003_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2003_run0.bind (run row27686Orientation.signs 2 0x98b69675))).map Grid.toRows)
private def box27686_24_gram2003_run32 : Option (Grid 12) := box27686_24_gram2003_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2003_run32_eq : (box27686_24_gram2003_run0.bind (run row27686Orientation.signs 2 0x98b69675)) = box27686_24_gram2003_run32 := by decide +kernel

private theorem box27686_24_gram2003_run : box27686_24_gram2002_left.bind (run row27686Orientation.signs 34 0x98b6967586217621974086b961a596a38193a653765398439543914363529571537184a082a021a0a94043a7a6759783a27382735273807387a175a154a1a471a371a051) = box27686_24_gram2003_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x98b6967586217621974086b961a596a38193a653765398439543914363529571537184a082a021a0a94043a7a6759783a27382735273807387a175a154a1a471a371a051 box27686_24_gram2003_run0_eq (box27686_24_gram2003_run32_eq)

def box27686_24_gram2003 : Tree 12 := .close 34 0x98b6967586217621974086b961a596a38193a653765398439543914363529571537184a082a021a0a94043a7a6759783a27382735273807387a175a154a1a471a371a051
private theorem box27686_24_gram2003_checked : box27686_24_gram2003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2002_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2003_run (by decide +kernel)

private def box27686_24_gram2004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2002_right.bind (run row27686Orientation.signs 32 0x409898b69675978380739543904387a19571974140318621762182a021a086b961a596a38193a273a6537653984391436352537184a0a94043a732a7a6755273a073807387a175a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_24_gram2004_run0 : Option (Grid 12) := box27686_24_gram2004_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2004_run0_eq : (box27686_24_gram2002_right.bind (run row27686Orientation.signs 32 0x409898b69675978380739543904387a19571974140318621762182a021a086b961a596a38193a273a6537653984391436352537184a0a94043a732a7a6755273a073807387a175a154a182a1a471a371a051)) = box27686_24_gram2004_run0 := by decide +kernel

private def box27686_24_gram2004_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2004_run0.bind (run row27686Orientation.signs 9 0x409898b69675978380739543904387a19571))).map Grid.toRows)
private def box27686_24_gram2004_run32 : Option (Grid 12) := box27686_24_gram2004_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2004_run32_eq : (box27686_24_gram2004_run0.bind (run row27686Orientation.signs 9 0x409898b69675978380739543904387a19571)) = box27686_24_gram2004_run32 := by decide +kernel

private theorem box27686_24_gram2004_run : box27686_24_gram2002_right.bind (run row27686Orientation.signs 41 0x409898b69675978380739543904387a19571974140318621762182a021a086b961a596a38193a273a6537653984391436352537184a0a94043a732a7a6755273a073807387a175a154a182a1a471a371a051) = box27686_24_gram2004_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x409898b69675978380739543904387a19571974140318621762182a021a086b961a596a38193a273a6537653984391436352537184a0a94043a732a7a6755273a073807387a175a154a182a1a471a371a051 box27686_24_gram2004_run0_eq (box27686_24_gram2004_run32_eq)

def box27686_24_gram2004 : Tree 12 := .close 41 0x409898b69675978380739543904387a19571974140318621762182a021a086b961a596a38193a273a6537653984391436352537184a0a94043a732a7a6755273a073807387a175a154a182a1a471a371a051
private theorem box27686_24_gram2004_checked : box27686_24_gram2004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2002_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2004_run (by decide +kernel)

def box27686_24_gram2002 : Tree 12 := .split 18 0x63728193217376539143904363723270984084a743a787a3a0738073a371537132717031 1 10 (134542403338319) box27686_24_gram2003 box27686_24_gram2004
private theorem box27686_24_gram2002_checked : box27686_24_gram2002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1998_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2002_run box27686_24_gram2002_left_eq box27686_24_gram2002_right_eq box27686_24_gram2003_checked box27686_24_gram2004_checked

def box27686_24_gram1998 : Tree 12 := .split 8 0x984084a787a380a375a1a471a371a051 3 7 (84280726046032) box27686_24_gram1999 box27686_24_gram2002
private theorem box27686_24_gram1998_checked : box27686_24_gram1998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1994_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1998_run box27686_24_gram1998_left_eq box27686_24_gram1998_right_eq box27686_24_gram1999_checked box27686_24_gram2002_checked

def box27686_24_gram1994 : Tree 12 := .split 6 0x40315073914375a163714371 1 10 (128860601135484) box27686_24_gram1995 box27686_24_gram1998
private theorem box27686_24_gram1994_checked : box27686_24_gram1994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1993_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1994_run box27686_24_gram1994_left_eq box27686_24_gram1994_right_eq box27686_24_gram1995_checked box27686_24_gram1998_checked

private theorem box27686_24_gram2005_run : box27686_24_gram1993_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1993_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1993_right

private def box27686_24_gram2005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1993_right 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram2005_left : Option (Grid 12) := box27686_24_gram2005_leftRows.map Grid.ofRows
private theorem box27686_24_gram2005_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1993_right 0 0 1 10 (128860601135484) false = box27686_24_gram2005_left := by decide +kernel

private def box27686_24_gram2005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1993_right 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram2005_right : Option (Grid 12) := box27686_24_gram2005_rightRows.map Grid.ofRows
private theorem box27686_24_gram2005_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1993_right 0 0 1 10 (128860601135484) true = box27686_24_gram2005_right := by decide +kernel

private def box27686_24_gram2006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2005_left.bind (run row27686Orientation.signs 19 0x9840807387a1819398408493807391434031984084a743a787a380a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_24_gram2006_run0 : Option (Grid 12) := box27686_24_gram2006_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2006_run0_eq : (box27686_24_gram2005_left.bind (run row27686Orientation.signs 19 0x9840807387a1819398408493807391434031984084a743a787a380a3a07387a175a1a471a371)) = box27686_24_gram2006_run0 := by decide +kernel

private theorem box27686_24_gram2006_run : box27686_24_gram2005_left.bind (run row27686Orientation.signs 19 0x9840807387a1819398408493807391434031984084a743a787a380a3a07387a175a1a471a371) = box27686_24_gram2006_run0 :=
  box27686_24_gram2006_run0_eq

private def box27686_24_gram2006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2006_run0 0 0 3 7 (84280726046032) false).map Grid.toRows)
private def box27686_24_gram2006_left : Option (Grid 12) := box27686_24_gram2006_leftRows.map Grid.ofRows
private theorem box27686_24_gram2006_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2006_run0 0 0 3 7 (84280726046032) false = box27686_24_gram2006_left := by decide +kernel

private def box27686_24_gram2006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2006_run0 0 0 3 7 (84280726046032) true).map Grid.toRows)
private def box27686_24_gram2006_right : Option (Grid 12) := box27686_24_gram2006_rightRows.map Grid.ofRows
private theorem box27686_24_gram2006_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2006_run0 0 0 3 7 (84280726046032) true = box27686_24_gram2006_right := by decide +kernel

private def box27686_24_gram2007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2006_left.bind (run row27686Orientation.signs 12 0x6372403184a03270a94043a78193a0739143a37143717031))).map Grid.toRows)
private def box27686_24_gram2007_run0 : Option (Grid 12) := box27686_24_gram2007_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2007_run0_eq : (box27686_24_gram2006_left.bind (run row27686Orientation.signs 12 0x6372403184a03270a94043a78193a0739143a37143717031)) = box27686_24_gram2007_run0 := by decide +kernel

private theorem box27686_24_gram2007_run : box27686_24_gram2006_left.bind (run row27686Orientation.signs 12 0x6372403184a03270a94043a78193a0739143a37143717031) = box27686_24_gram2007_run0 :=
  box27686_24_gram2007_run0_eq

private def box27686_24_gram2007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2007_run0 0 0 1 7 (-54997172498633) false).map Grid.toRows)
private def box27686_24_gram2007_left : Option (Grid 12) := box27686_24_gram2007_leftRows.map Grid.ofRows
private theorem box27686_24_gram2007_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2007_run0 0 0 1 7 (-54997172498633) false = box27686_24_gram2007_left := by decide +kernel

private def box27686_24_gram2007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2007_run0 0 0 1 7 (-54997172498633) true).map Grid.toRows)
private def box27686_24_gram2007_right : Option (Grid 12) := box27686_24_gram2007_rightRows.map Grid.ofRows
private theorem box27686_24_gram2007_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2007_run0 0 0 1 7 (-54997172498633) true = box27686_24_gram2007_right := by decide +kernel

private def box27686_24_gram2008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2007_left.bind (run row27686Orientation.signs 32 0x8053856285718261862182a086b996b861a596a3819386738273527321738073a6539843914376929672635287a15371973184a092a032a03270a94043a7a6758193a9839783a2735273a07380737653984391439043a07287a175a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_24_gram2008_run0 : Option (Grid 12) := box27686_24_gram2008_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2008_run0_eq : (box27686_24_gram2007_left.bind (run row27686Orientation.signs 32 0x8053856285718261862182a086b996b861a596a3819386738273527321738073a6539843914376929672635287a15371973184a092a032a03270a94043a7a6758193a9839783a2735273a07380737653984391439043a07287a175a1a4718471a3716371537143717031)) = box27686_24_gram2008_run0 := by decide +kernel

private def box27686_24_gram2008_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2008_run0.bind (run row27686Orientation.signs 21 0x8053856285718261862182a086b996b861a596a3819386738273527321738073a6539843914376929672))).map Grid.toRows)
private def box27686_24_gram2008_run32 : Option (Grid 12) := box27686_24_gram2008_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2008_run32_eq : (box27686_24_gram2008_run0.bind (run row27686Orientation.signs 21 0x8053856285718261862182a086b996b861a596a3819386738273527321738073a6539843914376929672)) = box27686_24_gram2008_run32 := by decide +kernel

private theorem box27686_24_gram2008_run : box27686_24_gram2007_left.bind (run row27686Orientation.signs 53 0x8053856285718261862182a086b996b861a596a3819386738273527321738073a6539843914376929672635287a15371973184a092a032a03270a94043a7a6758193a9839783a2735273a07380737653984391439043a07287a175a1a4718471a3716371537143717031) = box27686_24_gram2008_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x8053856285718261862182a086b996b861a596a3819386738273527321738073a6539843914376929672635287a15371973184a092a032a03270a94043a7a6758193a9839783a2735273a07380737653984391439043a07287a175a1a4718471a3716371537143717031 box27686_24_gram2008_run0_eq (box27686_24_gram2008_run32_eq)

def box27686_24_gram2008 : Tree 12 := .close 53 0x8053856285718261862182a086b996b861a596a3819386738273527321738073a6539843914376929672635287a15371973184a092a032a03270a94043a7a6758193a9839783a2735273a07380737653984391439043a07287a175a1a4718471a3716371537143717031
private theorem box27686_24_gram2008_checked : box27686_24_gram2008.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2007_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2008_run (by decide +kernel)

private def box27686_24_gram2009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2007_right.bind (run row27686Orientation.signs 32 0x81b6b17686756175b183b16287a1b781b28185718621762182a086b9b39861a5b18496a3b793849381939783b183a2732173a65398439143635287a184a03270a940b39843a7a67598a381935273a07380737653984391439043a07287a175a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_24_gram2009_run0 : Option (Grid 12) := box27686_24_gram2009_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2009_run0_eq : (box27686_24_gram2007_right.bind (run row27686Orientation.signs 32 0x81b6b17686756175b183b16287a1b781b28185718621762182a086b9b39861a5b18496a3b793849381939783b183a2732173a65398439143635287a184a03270a940b39843a7a67598a381935273a07380737653984391439043a07287a175a1a4718471a3716371537143717031)) = box27686_24_gram2009_run0 := by decide +kernel

private def box27686_24_gram2009_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2009_run0.bind (run row27686Orientation.signs 23 0x81b6b17686756175b183b16287a1b781b28185718621762182a086b9b39861a5b18496a3b793849381939783b183))).map Grid.toRows)
private def box27686_24_gram2009_run32 : Option (Grid 12) := box27686_24_gram2009_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2009_run32_eq : (box27686_24_gram2009_run0.bind (run row27686Orientation.signs 23 0x81b6b17686756175b183b16287a1b781b28185718621762182a086b9b39861a5b18496a3b793849381939783b183)) = box27686_24_gram2009_run32 := by decide +kernel

private theorem box27686_24_gram2009_run : box27686_24_gram2007_right.bind (run row27686Orientation.signs 55 0x81b6b17686756175b183b16287a1b781b28185718621762182a086b9b39861a5b18496a3b793849381939783b183a2732173a65398439143635287a184a03270a940b39843a7a67598a381935273a07380737653984391439043a07287a175a1a4718471a3716371537143717031) = box27686_24_gram2009_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x81b6b17686756175b183b16287a1b781b28185718621762182a086b9b39861a5b18496a3b793849381939783b183a2732173a65398439143635287a184a03270a940b39843a7a67598a381935273a07380737653984391439043a07287a175a1a4718471a3716371537143717031 box27686_24_gram2009_run0_eq (box27686_24_gram2009_run32_eq)

def box27686_24_gram2009 : Tree 12 := .close 55 0x81b6b17686756175b183b16287a1b781b28185718621762182a086b9b39861a5b18496a3b793849381939783b183a2732173a65398439143635287a184a03270a940b39843a7a67598a381935273a07380737653984391439043a07287a175a1a4718471a3716371537143717031
private theorem box27686_24_gram2009_checked : box27686_24_gram2009.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2007_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2009_run (by decide +kernel)

def box27686_24_gram2007 : Tree 12 := .split 12 0x6372403184a03270a94043a78193a0739143a37143717031 1 7 (-54997172498633) box27686_24_gram2008 box27686_24_gram2009
private theorem box27686_24_gram2007_checked : box27686_24_gram2007.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2006_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2007_run box27686_24_gram2007_left_eq box27686_24_gram2007_right_eq box27686_24_gram2008_checked box27686_24_gram2009_checked

private def box27686_24_gram2010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2006_right.bind (run row27686Orientation.signs 19 0x6372b183b398984084a080737653637287a18493819391434031327043a7a073a072a3717031))).map Grid.toRows)
private def box27686_24_gram2010_run0 : Option (Grid 12) := box27686_24_gram2010_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2010_run0_eq : (box27686_24_gram2006_right.bind (run row27686Orientation.signs 19 0x6372b183b398984084a080737653637287a18493819391434031327043a7a073a072a3717031)) = box27686_24_gram2010_run0 := by decide +kernel

private theorem box27686_24_gram2010_run : box27686_24_gram2006_right.bind (run row27686Orientation.signs 19 0x6372b183b398984084a080737653637287a18493819391434031327043a7a073a072a3717031) = box27686_24_gram2010_run0 :=
  box27686_24_gram2010_run0_eq

private def box27686_24_gram2010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2010_run0 0 0 1 7 (-54997172498633) false).map Grid.toRows)
private def box27686_24_gram2010_left : Option (Grid 12) := box27686_24_gram2010_leftRows.map Grid.ofRows
private theorem box27686_24_gram2010_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2010_run0 0 0 1 7 (-54997172498633) false = box27686_24_gram2010_left := by decide +kernel

private def box27686_24_gram2010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2010_run0 0 0 1 7 (-54997172498633) true).map Grid.toRows)
private def box27686_24_gram2010_right : Option (Grid 12) := box27686_24_gram2010_rightRows.map Grid.ofRows
private theorem box27686_24_gram2010_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2010_run0 0 0 1 7 (-54997172498633) true = box27686_24_gram2010_right := by decide +kernel

private def box27686_24_gram2011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2010_left.bind (run row27686Orientation.signs 32 0xb1766175b753b792b562b28197417621b398b198b19761a5b18492a384939783b183a273827352732173a65398439143635287a1b781873184a092a03270a940b740b398b09843a7b18487a38193a983b0835273a0738073765398439143904387a175a1a4718471a37153714371327197417031))).map Grid.toRows)
private def box27686_24_gram2011_run0 : Option (Grid 12) := box27686_24_gram2011_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2011_run0_eq : (box27686_24_gram2010_left.bind (run row27686Orientation.signs 32 0xb1766175b753b792b562b28197417621b398b198b19761a5b18492a384939783b183a273827352732173a65398439143635287a1b781873184a092a03270a940b740b398b09843a7b18487a38193a983b0835273a0738073765398439143904387a175a1a4718471a37153714371327197417031)) = box27686_24_gram2011_run0 := by decide +kernel

private def box27686_24_gram2011_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2011_run0.bind (run row27686Orientation.signs 26 0xb1766175b753b792b562b28197417621b398b198b19761a5b18492a384939783b183a273827352732173a65398439143635287a1))).map Grid.toRows)
private def box27686_24_gram2011_run32 : Option (Grid 12) := box27686_24_gram2011_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2011_run32_eq : (box27686_24_gram2011_run0.bind (run row27686Orientation.signs 26 0xb1766175b753b792b562b28197417621b398b198b19761a5b18492a384939783b183a273827352732173a65398439143635287a1)) = box27686_24_gram2011_run32 := by decide +kernel

private theorem box27686_24_gram2011_run : box27686_24_gram2010_left.bind (run row27686Orientation.signs 58 0xb1766175b753b792b562b28197417621b398b198b19761a5b18492a384939783b183a273827352732173a65398439143635287a1b781873184a092a03270a940b740b398b09843a7b18487a38193a983b0835273a0738073765398439143904387a175a1a4718471a37153714371327197417031) = box27686_24_gram2011_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xb1766175b753b792b562b28197417621b398b198b19761a5b18492a384939783b183a273827352732173a65398439143635287a1b781873184a092a03270a940b740b398b09843a7b18487a38193a983b0835273a0738073765398439143904387a175a1a4718471a37153714371327197417031 box27686_24_gram2011_run0_eq (box27686_24_gram2011_run32_eq)

def box27686_24_gram2011 : Tree 12 := .close 58 0xb1766175b753b792b562b28197417621b398b198b19761a5b18492a384939783b183a273827352732173a65398439143635287a1b781873184a092a03270a940b740b398b09843a7b18487a38193a983b0835273a0738073765398439143904387a175a1a4718471a37153714371327197417031
private theorem box27686_24_gram2011_checked : box27686_24_gram2011.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2010_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2011_run (by decide +kernel)

private def box27686_24_gram2012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2010_right.bind (run row27686Orientation.signs 32 0x98b6967586759783984387a19571857197418621762184a061a5819321738073a653914376926352537192a082a03270a94043a732a7a2735273a073a07275a1a471a3715371437197317031))).map Grid.toRows)
private def box27686_24_gram2012_run0 : Option (Grid 12) := box27686_24_gram2012_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2012_run0_eq : (box27686_24_gram2010_right.bind (run row27686Orientation.signs 32 0x98b6967586759783984387a19571857197418621762184a061a5819321738073a653914376926352537192a082a03270a94043a732a7a2735273a073a07275a1a471a3715371437197317031)) = box27686_24_gram2012_run0 := by decide +kernel

private def box27686_24_gram2012_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2012_run0.bind (run row27686Orientation.signs 6 0x98b6967586759783984387a1))).map Grid.toRows)
private def box27686_24_gram2012_run32 : Option (Grid 12) := box27686_24_gram2012_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2012_run32_eq : (box27686_24_gram2012_run0.bind (run row27686Orientation.signs 6 0x98b6967586759783984387a1)) = box27686_24_gram2012_run32 := by decide +kernel

private theorem box27686_24_gram2012_run : box27686_24_gram2010_right.bind (run row27686Orientation.signs 38 0x98b6967586759783984387a19571857197418621762184a061a5819321738073a653914376926352537192a082a03270a94043a732a7a2735273a073a07275a1a471a3715371437197317031) = box27686_24_gram2012_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98b6967586759783984387a19571857197418621762184a061a5819321738073a653914376926352537192a082a03270a94043a732a7a2735273a073a07275a1a471a3715371437197317031 box27686_24_gram2012_run0_eq (box27686_24_gram2012_run32_eq)

def box27686_24_gram2012 : Tree 12 := .close 38 0x98b6967586759783984387a19571857197418621762184a061a5819321738073a653914376926352537192a082a03270a94043a732a7a2735273a073a07275a1a471a3715371437197317031
private theorem box27686_24_gram2012_checked : box27686_24_gram2012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2010_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2012_run (by decide +kernel)

def box27686_24_gram2010 : Tree 12 := .split 19 0x6372b183b398984084a080737653637287a18493819391434031327043a7a073a072a3717031 1 7 (-54997172498633) box27686_24_gram2011 box27686_24_gram2012
private theorem box27686_24_gram2010_checked : box27686_24_gram2010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2006_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2010_run box27686_24_gram2010_left_eq box27686_24_gram2010_right_eq box27686_24_gram2011_checked box27686_24_gram2012_checked

def box27686_24_gram2006 : Tree 12 := .split 19 0x9840807387a1819398408493807391434031984084a743a787a380a3a07387a175a1a471a371 3 7 (84280726046032) box27686_24_gram2007 box27686_24_gram2010
private theorem box27686_24_gram2006_checked : box27686_24_gram2006.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2005_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2006_run box27686_24_gram2006_left_eq box27686_24_gram2006_right_eq box27686_24_gram2007_checked box27686_24_gram2010_checked

private def box27686_24_gram2013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2005_right.bind (run row27686Orientation.signs 6 0x507343a775a182a1a471a371))).map Grid.toRows)
private def box27686_24_gram2013_run0 : Option (Grid 12) := box27686_24_gram2013_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2013_run0_eq : (box27686_24_gram2005_right.bind (run row27686Orientation.signs 6 0x507343a775a182a1a471a371)) = box27686_24_gram2013_run0 := by decide +kernel

private theorem box27686_24_gram2013_run : box27686_24_gram2005_right.bind (run row27686Orientation.signs 6 0x507343a775a182a1a471a371) = box27686_24_gram2013_run0 :=
  box27686_24_gram2013_run0_eq

private def box27686_24_gram2013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2013_run0 0 0 3 7 (84280726046032) false).map Grid.toRows)
private def box27686_24_gram2013_left : Option (Grid 12) := box27686_24_gram2013_leftRows.map Grid.ofRows
private theorem box27686_24_gram2013_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2013_run0 0 0 3 7 (84280726046032) false = box27686_24_gram2013_left := by decide +kernel

private def box27686_24_gram2013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2013_run0 0 0 3 7 (84280726046032) true).map Grid.toRows)
private def box27686_24_gram2013_right : Option (Grid 12) := box27686_24_gram2013_rightRows.map Grid.ofRows
private theorem box27686_24_gram2013_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2013_run0 0 0 3 7 (84280726046032) true = box27686_24_gram2013_right := by decide +kernel

private def box27686_24_gram2014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2013_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b896756175967186217621984061a5a62184a061a584938193a653765363529571973198a0a940a2738273527321738073914390436372a05150314031327043a732a787a376536372a072a371537143717031))).map Grid.toRows)
private def box27686_24_gram2014_run0 : Option (Grid 12) := box27686_24_gram2014_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2014_run0_eq : (box27686_24_gram2013_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b996b896756175967186217621984061a5a62184a061a584938193a653765363529571973198a0a940a2738273527321738073914390436372a05150314031327043a732a787a376536372a072a371537143717031)) = box27686_24_gram2014_run0 := by decide +kernel

private def box27686_24_gram2014_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2014_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6637596718621762186b996b896756175967186217621984061a5a62184a0))).map Grid.toRows)
private def box27686_24_gram2014_run32 : Option (Grid 12) := box27686_24_gram2014_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2014_run32_eq : (box27686_24_gram2014_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6637596718621762186b996b896756175967186217621984061a5a62184a0)) = box27686_24_gram2014_run32 := by decide +kernel

private theorem box27686_24_gram2014_run : box27686_24_gram2013_left.bind (run row27686Orientation.signs 51 0x63b996b8b39898b6637596718621762186b996b896756175967186217621984061a5a62184a061a584938193a653765363529571973198a0a940a2738273527321738073914390436372a05150314031327043a732a787a376536372a072a371537143717031) = box27686_24_gram2014_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63b996b8b39898b6637596718621762186b996b896756175967186217621984061a5a62184a061a584938193a653765363529571973198a0a940a2738273527321738073914390436372a05150314031327043a732a787a376536372a072a371537143717031 box27686_24_gram2014_run0_eq (box27686_24_gram2014_run32_eq)

def box27686_24_gram2014 : Tree 12 := .close 51 0x63b996b8b39898b6637596718621762186b996b896756175967186217621984061a5a62184a061a584938193a653765363529571973198a0a940a2738273527321738073914390436372a05150314031327043a732a787a376536372a072a371537143717031
private theorem box27686_24_gram2014_checked : box27686_24_gram2014.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2013_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2014_run (by decide +kernel)

private def box27686_24_gram2015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2013_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762198406175762184a061a584938193a65376536352984097402130827352738073914390436372a051973150314031327084a743a732a787a376536372a072a37153717031))).map Grid.toRows)
private def box27686_24_gram2015_run0 : Option (Grid 12) := box27686_24_gram2015_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2015_run0_eq : (box27686_24_gram2013_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762198406175762184a061a584938193a65376536352984097402130827352738073914390436372a051973150314031327084a743a732a787a376536372a072a37153717031)) = box27686_24_gram2015_run0 := by decide +kernel

private def box27686_24_gram2015_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2015_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696718621762198406175))).map Grid.toRows)
private def box27686_24_gram2015_run32 : Option (Grid 12) := box27686_24_gram2015_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2015_run32_eq : (box27686_24_gram2015_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696718621762198406175)) = box27686_24_gram2015_run32 := by decide +kernel

private theorem box27686_24_gram2015_run : box27686_24_gram2013_right.bind (run row27686Orientation.signs 40 0x86b996b898b696718621762198406175762184a061a584938193a65376536352984097402130827352738073914390436372a051973150314031327084a743a732a787a376536372a072a37153717031) = box27686_24_gram2015_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b696718621762198406175762184a061a584938193a65376536352984097402130827352738073914390436372a051973150314031327084a743a732a787a376536372a072a37153717031 box27686_24_gram2015_run0_eq (box27686_24_gram2015_run32_eq)

def box27686_24_gram2015 : Tree 12 := .close 40 0x86b996b898b696718621762198406175762184a061a584938193a65376536352984097402130827352738073914390436372a051973150314031327084a743a732a787a376536372a072a37153717031
private theorem box27686_24_gram2015_checked : box27686_24_gram2015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2013_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2015_run (by decide +kernel)

def box27686_24_gram2013 : Tree 12 := .split 6 0x507343a775a182a1a471a371 3 7 (84280726046032) box27686_24_gram2014 box27686_24_gram2015
private theorem box27686_24_gram2013_checked : box27686_24_gram2013.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2005_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2013_run box27686_24_gram2013_left_eq box27686_24_gram2013_right_eq box27686_24_gram2014_checked box27686_24_gram2015_checked

def box27686_24_gram2005 : Tree 12 := .split 0 0x0 1 10 (128860601135484) box27686_24_gram2006 box27686_24_gram2013
private theorem box27686_24_gram2005_checked : box27686_24_gram2005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1993_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2005_run box27686_24_gram2005_left_eq box27686_24_gram2005_right_eq box27686_24_gram2006_checked box27686_24_gram2013_checked

def box27686_24_gram1993 : Tree 12 := .split 3 0x923032707031 1 7 (-60678974701468) box27686_24_gram1994 box27686_24_gram2005
theorem box27686_24_gram1993_checked : box27686_24_gram1993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1977_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1993_run box27686_24_gram1993_left_eq box27686_24_gram1993_right_eq box27686_24_gram1994_checked box27686_24_gram2005_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

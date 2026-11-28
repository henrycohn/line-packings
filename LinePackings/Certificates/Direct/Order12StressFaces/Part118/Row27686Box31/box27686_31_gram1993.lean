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
private def box27686_31_gram1993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1992_left.bind (run row27686Orientation.signs 6 0x4031437143a75073a3717031))).map Grid.toRows)
private def box27686_31_gram1993_run0 : Option (Grid 12) := box27686_31_gram1993_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1993_run0_eq : (box27686_31_gram1992_left.bind (run row27686Orientation.signs 6 0x4031437143a75073a3717031)) = box27686_31_gram1993_run0 := by decide +kernel

private theorem box27686_31_gram1993_run : box27686_31_gram1992_left.bind (run row27686Orientation.signs 6 0x4031437143a75073a3717031) = box27686_31_gram1993_run0 :=
  box27686_31_gram1993_run0_eq

private def box27686_31_gram1993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1993_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram1993_left : Option (Grid 12) := box27686_31_gram1993_leftRows.map Grid.ofRows
private theorem box27686_31_gram1993_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1993_run0 0 0 1 10 (108857933793623) false = box27686_31_gram1993_left := by decide +kernel

private def box27686_31_gram1993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1993_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram1993_right : Option (Grid 12) := box27686_31_gram1993_rightRows.map Grid.ofRows
private theorem box27686_31_gram1993_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1993_run0 0 0 1 10 (108857933793623) true = box27686_31_gram1993_right := by decide +kernel

private def box27686_31_gram1994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1993_left.bind (run row27686Orientation.signs 14 0x984084a08490983084a7807387a1847187a3a07387a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram1994_run0 : Option (Grid 12) := box27686_31_gram1994_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1994_run0_eq : (box27686_31_gram1993_left.bind (run row27686Orientation.signs 14 0x984084a08490983084a7807387a1847187a3a07387a1a471a371a051)) = box27686_31_gram1994_run0 := by decide +kernel

private theorem box27686_31_gram1994_run : box27686_31_gram1993_left.bind (run row27686Orientation.signs 14 0x984084a08490983084a7807387a1847187a3a07387a1a471a371a051) = box27686_31_gram1994_run0 :=
  box27686_31_gram1994_run0_eq

private def box27686_31_gram1994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1994_run0 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram1994_left : Option (Grid 12) := box27686_31_gram1994_leftRows.map Grid.ofRows
private theorem box27686_31_gram1994_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1994_run0 0 0 1 7 (-63048999460579) false = box27686_31_gram1994_left := by decide +kernel

private def box27686_31_gram1994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1994_run0 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram1994_right : Option (Grid 12) := box27686_31_gram1994_rightRows.map Grid.ofRows
private theorem box27686_31_gram1994_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1994_run0 0 0 1 7 (-63048999460579) true = box27686_31_gram1994_right := by decide +kernel

private def box27686_31_gram1995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1994_left.bind (run row27686Orientation.signs 32 0x819791749783817387a197318731917481939783917387a19174819397839173984387a1847191748193978387a184a0984081938473a0738073914387a143717031))).map Grid.toRows)
private def box27686_31_gram1995_run0 : Option (Grid 12) := box27686_31_gram1995_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1995_run0_eq : (box27686_31_gram1994_left.bind (run row27686Orientation.signs 32 0x819791749783817387a197318731917481939783917387a19174819397839173984387a1847191748193978387a184a0984081938473a0738073914387a143717031)) = box27686_31_gram1995_run0 := by decide +kernel

private def box27686_31_gram1995_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1995_run0.bind (run row27686Orientation.signs 1 0x8197))).map Grid.toRows)
private def box27686_31_gram1995_run32 : Option (Grid 12) := box27686_31_gram1995_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1995_run32_eq : (box27686_31_gram1995_run0.bind (run row27686Orientation.signs 1 0x8197)) = box27686_31_gram1995_run32 := by decide +kernel

private theorem box27686_31_gram1995_run : box27686_31_gram1994_left.bind (run row27686Orientation.signs 33 0x819791749783817387a197318731917481939783917387a19174819397839173984387a1847191748193978387a184a0984081938473a0738073914387a143717031) = box27686_31_gram1995_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x819791749783817387a197318731917481939783917387a19174819397839173984387a1847191748193978387a184a0984081938473a0738073914387a143717031 box27686_31_gram1995_run0_eq (box27686_31_gram1995_run32_eq)

def box27686_31_gram1995 : Tree 12 := .close 33 0x819791749783817387a197318731917481939783917387a19174819397839173984387a1847191748193978387a184a0984081938473a0738073914387a143717031
private theorem box27686_31_gram1995_checked : box27686_31_gram1995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1994_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1995_run (by decide +kernel)

private def box27686_31_gram1996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1994_right.bind (run row27686Orientation.signs 32 0x819391739174978387a18193b1839173b3989174978387a1984081939173847191749783807387a1819391739174978387a18193b79491749783984387a184a184a084938193807387a14031984084a78193914387a175a1a47143717031))).map Grid.toRows)
private def box27686_31_gram1996_run0 : Option (Grid 12) := box27686_31_gram1996_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1996_run0_eq : (box27686_31_gram1994_right.bind (run row27686Orientation.signs 32 0x819391739174978387a18193b1839173b3989174978387a1984081939173847191749783807387a1819391739174978387a18193b79491749783984387a184a184a084938193807387a14031984084a78193914387a175a1a47143717031)) = box27686_31_gram1996_run0 := by decide +kernel

private def box27686_31_gram1996_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1996_run0.bind (run row27686Orientation.signs 15 0x819391739174978387a18193b1839173b3989174978387a1984081939173))).map Grid.toRows)
private def box27686_31_gram1996_run32 : Option (Grid 12) := box27686_31_gram1996_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1996_run32_eq : (box27686_31_gram1996_run0.bind (run row27686Orientation.signs 15 0x819391739174978387a18193b1839173b3989174978387a1984081939173)) = box27686_31_gram1996_run32 := by decide +kernel

private theorem box27686_31_gram1996_run : box27686_31_gram1994_right.bind (run row27686Orientation.signs 47 0x819391739174978387a18193b1839173b3989174978387a1984081939173847191749783807387a1819391739174978387a18193b79491749783984387a184a184a084938193807387a14031984084a78193914387a175a1a47143717031) = box27686_31_gram1996_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x819391739174978387a18193b1839173b3989174978387a1984081939173847191749783807387a1819391739174978387a18193b79491749783984387a184a184a084938193807387a14031984084a78193914387a175a1a47143717031 box27686_31_gram1996_run0_eq (box27686_31_gram1996_run32_eq)

private def box27686_31_gram1996_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1996_run32 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram1996_left : Option (Grid 12) := box27686_31_gram1996_leftRows.map Grid.ofRows
private theorem box27686_31_gram1996_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1996_run32 0 0 3 7 (74960377582070) false = box27686_31_gram1996_left := by decide +kernel

private def box27686_31_gram1996_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1996_run32 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram1996_right : Option (Grid 12) := box27686_31_gram1996_rightRows.map Grid.ofRows
private theorem box27686_31_gram1996_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1996_run32 0 0 3 7 (74960377582070) true = box27686_31_gram1996_right := by decide +kernel

private def box27686_31_gram1997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1996_left.bind (run row27686Orientation.signs 32 0x52b6b265b281b198b59781939783b27382739173817387a1b781957197318731b398b198b18491748193978352739173217387a13270984091748493819397839173807387a18471437190317031))).map Grid.toRows)
private def box27686_31_gram1997_run0 : Option (Grid 12) := box27686_31_gram1997_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1997_run0_eq : (box27686_31_gram1996_left.bind (run row27686Orientation.signs 32 0x52b6b265b281b198b59781939783b27382739173817387a1b781957197318731b398b198b18491748193978352739173217387a13270984091748493819397839173807387a18471437190317031)) = box27686_31_gram1997_run0 := by decide +kernel

private def box27686_31_gram1997_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1997_run0.bind (run row27686Orientation.signs 7 0x52b6b265b281b198b59781939783))).map Grid.toRows)
private def box27686_31_gram1997_run32 : Option (Grid 12) := box27686_31_gram1997_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1997_run32_eq : (box27686_31_gram1997_run0.bind (run row27686Orientation.signs 7 0x52b6b265b281b198b59781939783)) = box27686_31_gram1997_run32 := by decide +kernel

private theorem box27686_31_gram1997_run : box27686_31_gram1996_left.bind (run row27686Orientation.signs 39 0x52b6b265b281b198b59781939783b27382739173817387a1b781957197318731b398b198b18491748193978352739173217387a13270984091748493819397839173807387a18471437190317031) = box27686_31_gram1997_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x52b6b265b281b198b59781939783b27382739173817387a1b781957197318731b398b198b18491748193978352739173217387a13270984091748493819397839173807387a18471437190317031 box27686_31_gram1997_run0_eq (box27686_31_gram1997_run32_eq)

def box27686_31_gram1997 : Tree 12 := .close 39 0x52b6b265b281b198b59781939783b27382739173817387a1b781957197318731b398b198b18491748193978352739173217387a13270984091748493819397839173807387a18471437190317031
private theorem box27686_31_gram1997_checked : box27686_31_gram1997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1996_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1997_run (by decide +kernel)

private def box27686_31_gram1998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1996_right.bind (run row27686Orientation.signs 29 0x52b6b265b281b198b597b197819397839873827352739173217387a1b7819571973187313270b18491748493819397839173817387a153714371))).map Grid.toRows)
private def box27686_31_gram1998_run0 : Option (Grid 12) := box27686_31_gram1998_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1998_run0_eq : (box27686_31_gram1996_right.bind (run row27686Orientation.signs 29 0x52b6b265b281b198b597b197819397839873827352739173217387a1b7819571973187313270b18491748493819397839173817387a153714371)) = box27686_31_gram1998_run0 := by decide +kernel

private theorem box27686_31_gram1998_run : box27686_31_gram1996_right.bind (run row27686Orientation.signs 29 0x52b6b265b281b198b597b197819397839873827352739173217387a1b7819571973187313270b18491748493819397839173817387a153714371) = box27686_31_gram1998_run0 :=
  box27686_31_gram1998_run0_eq

def box27686_31_gram1998 : Tree 12 := .close 29 0x52b6b265b281b198b597b197819397839873827352739173217387a1b7819571973187313270b18491748493819397839173817387a153714371
private theorem box27686_31_gram1998_checked : box27686_31_gram1998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1996_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1998_run (by decide +kernel)

def box27686_31_gram1996 : Tree 12 := .split 47 0x819391739174978387a18193b1839173b3989174978387a1984081939173847191749783807387a1819391739174978387a18193b79491749783984387a184a184a084938193807387a14031984084a78193914387a175a1a47143717031 3 7 (74960377582070) box27686_31_gram1997 box27686_31_gram1998
private theorem box27686_31_gram1996_checked : box27686_31_gram1996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1994_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1996_run box27686_31_gram1996_left_eq box27686_31_gram1996_right_eq box27686_31_gram1997_checked box27686_31_gram1998_checked

def box27686_31_gram1994 : Tree 12 := .split 14 0x984084a08490983084a7807387a1847187a3a07387a1a471a371a051 1 7 (-63048999460579) box27686_31_gram1995 box27686_31_gram1996
private theorem box27686_31_gram1994_checked : box27686_31_gram1994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1993_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1994_run box27686_31_gram1994_left_eq box27686_31_gram1994_right_eq box27686_31_gram1995_checked box27686_31_gram1996_checked

private def box27686_31_gram1999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1993_right.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_31_gram1999_run0 : Option (Grid 12) := box27686_31_gram1999_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1999_run0_eq : (box27686_31_gram1993_right.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_31_gram1999_run0 := by decide +kernel

private theorem box27686_31_gram1999_run : box27686_31_gram1993_right.bind (run row27686Orientation.signs 1 0x87a1) = box27686_31_gram1999_run0 :=
  box27686_31_gram1999_run0_eq

private def box27686_31_gram1999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1999_run0 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram1999_left : Option (Grid 12) := box27686_31_gram1999_leftRows.map Grid.ofRows
private theorem box27686_31_gram1999_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1999_run0 0 0 1 7 (-63048999460579) false = box27686_31_gram1999_left := by decide +kernel

private def box27686_31_gram1999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1999_run0 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram1999_right : Option (Grid 12) := box27686_31_gram1999_rightRows.map Grid.ofRows
private theorem box27686_31_gram1999_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1999_run0 0 0 1 7 (-63048999460579) true = box27686_31_gram1999_right := by decide +kernel

private def box27686_31_gram2000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1999_left.bind (run row27686Orientation.signs 32 0xb1849174b79381939783b183917387a18471b398917481939783917387a198409174819397839173807387a18471917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a1874191748193978391738471874198409174978387a184a1847184a0849381939840849380734031984084a787a380a3a073914375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_31_gram2000_run0 : Option (Grid 12) := box27686_31_gram2000_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2000_run0_eq : (box27686_31_gram1999_left.bind (run row27686Orientation.signs 32 0xb1849174b79381939783b183917387a18471b398917481939783917387a198409174819397839173807387a18471917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a1874191748193978391738471874198409174978387a184a1847184a0849381939840849380734031984084a787a380a3a073914375a1a4718471a37143717031)) = box27686_31_gram2000_run0 := by decide +kernel

private def box27686_31_gram2000_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2000_run0.bind (run row27686Orientation.signs 32 0xb1849174b79381939783b183917387a18471b398917481939783917387a198409174819397839173807387a18471917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a1))).map Grid.toRows)
private def box27686_31_gram2000_run32 : Option (Grid 12) := box27686_31_gram2000_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2000_run32_eq : (box27686_31_gram2000_run0.bind (run row27686Orientation.signs 32 0xb1849174b79381939783b183917387a18471b398917481939783917387a198409174819397839173807387a18471917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a1)) = box27686_31_gram2000_run32 := by decide +kernel

private def box27686_31_gram2000_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2000_run32.bind (run row27686Orientation.signs 11 0xb1849174b79381939783b183917387a18471b3989174))).map Grid.toRows)
private def box27686_31_gram2000_run64 : Option (Grid 12) := box27686_31_gram2000_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2000_run64_eq : (box27686_31_gram2000_run32.bind (run row27686Orientation.signs 11 0xb1849174b79381939783b183917387a18471b3989174)) = box27686_31_gram2000_run64 := by decide +kernel

private theorem box27686_31_gram2000_run : box27686_31_gram1999_left.bind (run row27686Orientation.signs 75 0xb1849174b79381939783b183917387a18471b398917481939783917387a198409174819397839173807387a18471917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a1874191748193978391738471874198409174978387a184a1847184a0849381939840849380734031984084a787a380a3a073914375a1a4718471a37143717031) = box27686_31_gram2000_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0xb1849174b79381939783b183917387a18471b398917481939783917387a198409174819397839173807387a18471917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a1874191748193978391738471874198409174978387a184a1847184a0849381939840849380734031984084a787a380a3a073914375a1a4718471a37143717031 box27686_31_gram2000_run0_eq (run_from_eq row27686Orientation.signs 32 11 0xb1849174b79381939783b183917387a18471b398917481939783917387a198409174819397839173807387a18471917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a1 box27686_31_gram2000_run32_eq (box27686_31_gram2000_run64_eq))

private def box27686_31_gram2000_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2000_run64 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram2000_left : Option (Grid 12) := box27686_31_gram2000_leftRows.map Grid.ofRows
private theorem box27686_31_gram2000_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2000_run64 0 0 3 7 (74960377582070) false = box27686_31_gram2000_left := by decide +kernel

private def box27686_31_gram2000_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2000_run64 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram2000_right : Option (Grid 12) := box27686_31_gram2000_rightRows.map Grid.ofRows
private theorem box27686_31_gram2000_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2000_run64 0 0 3 7 (74960377582070) true = box27686_31_gram2000_right := by decide +kernel

private def box27686_31_gram2001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2000_left.bind (run row27686Orientation.signs 29 0x52b6b281b57182718731b198b1849174819397839873827352739173217387a1b781973187313270b1989174849381939783917387a153714371))).map Grid.toRows)
private def box27686_31_gram2001_run0 : Option (Grid 12) := box27686_31_gram2001_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2001_run0_eq : (box27686_31_gram2000_left.bind (run row27686Orientation.signs 29 0x52b6b281b57182718731b198b1849174819397839873827352739173217387a1b781973187313270b1989174849381939783917387a153714371)) = box27686_31_gram2001_run0 := by decide +kernel

private theorem box27686_31_gram2001_run : box27686_31_gram2000_left.bind (run row27686Orientation.signs 29 0x52b6b281b57182718731b198b1849174819397839873827352739173217387a1b781973187313270b1989174849381939783917387a153714371) = box27686_31_gram2001_run0 :=
  box27686_31_gram2001_run0_eq

def box27686_31_gram2001 : Tree 12 := .close 29 0x52b6b281b57182718731b198b1849174819397839873827352739173217387a1b781973187313270b1989174849381939783917387a153714371
private theorem box27686_31_gram2001_checked : box27686_31_gram2001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2000_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2001_run (by decide +kernel)

private def box27686_31_gram2002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2000_right.bind (run row27686Orientation.signs 32 0xb754b753b453b56275a154a1b481a481b28154718271873184902180b398b198b19752b6b78571949174819397839873857382735273917381738073b56287a185a1b781b28140818571827197318731903184903270b198b597b1849174849381939783987395738273527391732173807387a1b7819571847153714371327197318731903170313270))).map Grid.toRows)
private def box27686_31_gram2002_run0 : Option (Grid 12) := box27686_31_gram2002_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2002_run0_eq : (box27686_31_gram2000_right.bind (run row27686Orientation.signs 32 0xb754b753b453b56275a154a1b481a481b28154718271873184902180b398b198b19752b6b78571949174819397839873857382735273917381738073b56287a185a1b781b28140818571827197318731903184903270b198b597b1849174849381939783987395738273527391732173807387a1b7819571847153714371327197318731903170313270)) = box27686_31_gram2002_run0 := by decide +kernel

private def box27686_31_gram2002_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2002_run0.bind (run row27686Orientation.signs 32 0xb754b753b453b56275a154a1b481a481b28154718271873184902180b398b198b19752b6b78571949174819397839873857382735273917381738073b56287a185a1b781b28140818571))).map Grid.toRows)
private def box27686_31_gram2002_run32 : Option (Grid 12) := box27686_31_gram2002_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2002_run32_eq : (box27686_31_gram2002_run0.bind (run row27686Orientation.signs 32 0xb754b753b453b56275a154a1b481a481b28154718271873184902180b398b198b19752b6b78571949174819397839873857382735273917381738073b56287a185a1b781b28140818571)) = box27686_31_gram2002_run32 := by decide +kernel

private def box27686_31_gram2002_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2002_run32.bind (run row27686Orientation.signs 5 0xb754b753b453b56275a1))).map Grid.toRows)
private def box27686_31_gram2002_run64 : Option (Grid 12) := box27686_31_gram2002_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2002_run64_eq : (box27686_31_gram2002_run32.bind (run row27686Orientation.signs 5 0xb754b753b453b56275a1)) = box27686_31_gram2002_run64 := by decide +kernel

private theorem box27686_31_gram2002_run : box27686_31_gram2000_right.bind (run row27686Orientation.signs 69 0xb754b753b453b56275a154a1b481a481b28154718271873184902180b398b198b19752b6b78571949174819397839873857382735273917381738073b56287a185a1b781b28140818571827197318731903184903270b198b597b1849174849381939783987395738273527391732173807387a1b7819571847153714371327197318731903170313270) = box27686_31_gram2002_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0xb754b753b453b56275a154a1b481a481b28154718271873184902180b398b198b19752b6b78571949174819397839873857382735273917381738073b56287a185a1b781b28140818571827197318731903184903270b198b597b1849174849381939783987395738273527391732173807387a1b7819571847153714371327197318731903170313270 box27686_31_gram2002_run0_eq (run_from_eq row27686Orientation.signs 32 5 0xb754b753b453b56275a154a1b481a481b28154718271873184902180b398b198b19752b6b78571949174819397839873857382735273917381738073b56287a185a1b781b28140818571 box27686_31_gram2002_run32_eq (box27686_31_gram2002_run64_eq))

def box27686_31_gram2002 : Tree 12 := .close 69 0xb754b753b453b56275a154a1b481a481b28154718271873184902180b398b198b19752b6b78571949174819397839873857382735273917381738073b56287a185a1b781b28140818571827197318731903184903270b198b597b1849174849381939783987395738273527391732173807387a1b7819571847153714371327197318731903170313270
private theorem box27686_31_gram2002_checked : box27686_31_gram2002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2000_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2002_run (by decide +kernel)

def box27686_31_gram2000 : Tree 12 := .split 75 0xb1849174b79381939783b183917387a18471b398917481939783917387a198409174819397839173807387a18471917481939783917387a1917481939783917387a1917481939783917387a1917481939783917387a1874191748193978391738471874198409174978387a184a1847184a0849381939840849380734031984084a787a380a3a073914375a1a4718471a37143717031 3 7 (74960377582070) box27686_31_gram2001 box27686_31_gram2002
private theorem box27686_31_gram2000_checked : box27686_31_gram2000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1999_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2000_run box27686_31_gram2000_left_eq box27686_31_gram2000_right_eq box27686_31_gram2001_checked box27686_31_gram2002_checked

private def box27686_31_gram2003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1999_right.bind (run row27686Orientation.signs 20 0x84a0807387a181939840849380734031984084a787a380a3a073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_31_gram2003_run0 : Option (Grid 12) := box27686_31_gram2003_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2003_run0_eq : (box27686_31_gram1999_right.bind (run row27686Orientation.signs 20 0x84a0807387a181939840849380734031984084a787a380a3a073914387a175a1a471a37143717031)) = box27686_31_gram2003_run0 := by decide +kernel

private theorem box27686_31_gram2003_run : box27686_31_gram1999_right.bind (run row27686Orientation.signs 20 0x84a0807387a181939840849380734031984084a787a380a3a073914387a175a1a471a37143717031) = box27686_31_gram2003_run0 :=
  box27686_31_gram2003_run0_eq

private def box27686_31_gram2003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2003_run0 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram2003_left : Option (Grid 12) := box27686_31_gram2003_leftRows.map Grid.ofRows
private theorem box27686_31_gram2003_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2003_run0 0 0 3 7 (74960377582070) false = box27686_31_gram2003_left := by decide +kernel

private def box27686_31_gram2003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2003_run0 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram2003_right : Option (Grid 12) := box27686_31_gram2003_rightRows.map Grid.ofRows
private theorem box27686_31_gram2003_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2003_run0 0 0 3 7 (74960377582070) true = box27686_31_gram2003_right := by decide +kernel

private def box27686_31_gram2004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2003_left.bind (run row27686Orientation.signs 11 0x98408471819321739143637232709840537143717031))).map Grid.toRows)
private def box27686_31_gram2004_run0 : Option (Grid 12) := box27686_31_gram2004_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2004_run0_eq : (box27686_31_gram2003_left.bind (run row27686Orientation.signs 11 0x98408471819321739143637232709840537143717031)) = box27686_31_gram2004_run0 := by decide +kernel

private theorem box27686_31_gram2004_run : box27686_31_gram2003_left.bind (run row27686Orientation.signs 11 0x98408471819321739143637232709840537143717031) = box27686_31_gram2004_run0 :=
  box27686_31_gram2004_run0_eq

private def box27686_31_gram2004_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2004_run0 0 0 1 10 (114460207341168) false).map Grid.toRows)
private def box27686_31_gram2004_left : Option (Grid 12) := box27686_31_gram2004_leftRows.map Grid.ofRows
private theorem box27686_31_gram2004_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2004_run0 0 0 1 10 (114460207341168) false = box27686_31_gram2004_left := by decide +kernel

private def box27686_31_gram2004_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2004_run0 0 0 1 10 (114460207341168) true).map Grid.toRows)
private def box27686_31_gram2004_right : Option (Grid 12) := box27686_31_gram2004_rightRows.map Grid.ofRows
private theorem box27686_31_gram2004_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2004_run0 0 0 1 10 (114460207341168) true = box27686_31_gram2004_right := by decide +kernel

private def box27686_31_gram2005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2004_left.bind (run row27686Orientation.signs 32 0x98b6967197318621762186b996b861759174978387a1967186217621984061a5849381939173a65376536352537197319174978382735273807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_31_gram2005_run0 : Option (Grid 12) := box27686_31_gram2005_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2005_run0_eq : (box27686_31_gram2004_left.bind (run row27686Orientation.signs 32 0x98b6967197318621762186b996b861759174978387a1967186217621984061a5849381939173a65376536352537197319174978382735273807387a175a184a1a471a371)) = box27686_31_gram2005_run0 := by decide +kernel

private def box27686_31_gram2005_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2005_run0.bind (run row27686Orientation.signs 2 0x98b69671))).map Grid.toRows)
private def box27686_31_gram2005_run32 : Option (Grid 12) := box27686_31_gram2005_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2005_run32_eq : (box27686_31_gram2005_run0.bind (run row27686Orientation.signs 2 0x98b69671)) = box27686_31_gram2005_run32 := by decide +kernel

private theorem box27686_31_gram2005_run : box27686_31_gram2004_left.bind (run row27686Orientation.signs 34 0x98b6967197318621762186b996b861759174978387a1967186217621984061a5849381939173a65376536352537197319174978382735273807387a175a184a1a471a371) = box27686_31_gram2005_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x98b6967197318621762186b996b861759174978387a1967186217621984061a5849381939173a65376536352537197319174978382735273807387a175a184a1a471a371 box27686_31_gram2005_run0_eq (box27686_31_gram2005_run32_eq)

def box27686_31_gram2005 : Tree 12 := .close 34 0x98b6967197318621762186b996b861759174978387a1967186217621984061a5849381939173a65376536352537197319174978382735273807387a175a184a1a471a371
private theorem box27686_31_gram2005_checked : box27686_31_gram2005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2004_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2005_run (by decide +kernel)

private def box27686_31_gram2006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2004_right.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b8617598a397838273807387a184a1967170519731503186217621a94061a584938193a6537653914390436352537143a7978382735273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_31_gram2006_run0 : Option (Grid 12) := box27686_31_gram2006_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2006_run0_eq : (box27686_31_gram2004_right.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b8617598a397838273807387a184a1967170519731503186217621a94061a584938193a6537653914390436352537143a7978382735273a07387a175a1a471a371)) = box27686_31_gram2006_run0 := by decide +kernel

private def box27686_31_gram2006_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2006_run0.bind (run row27686Orientation.signs 7 0x98b6967186217621984086b996b8))).map Grid.toRows)
private def box27686_31_gram2006_run32 : Option (Grid 12) := box27686_31_gram2006_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2006_run32_eq : (box27686_31_gram2006_run0.bind (run row27686Orientation.signs 7 0x98b6967186217621984086b996b8)) = box27686_31_gram2006_run32 := by decide +kernel

private theorem box27686_31_gram2006_run : box27686_31_gram2004_right.bind (run row27686Orientation.signs 39 0x98b6967186217621984086b996b8617598a397838273807387a184a1967170519731503186217621a94061a584938193a6537653914390436352537143a7978382735273a07387a175a1a471a371) = box27686_31_gram2006_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b6967186217621984086b996b8617598a397838273807387a184a1967170519731503186217621a94061a584938193a6537653914390436352537143a7978382735273a07387a175a1a471a371 box27686_31_gram2006_run0_eq (box27686_31_gram2006_run32_eq)

def box27686_31_gram2006 : Tree 12 := .close 39 0x98b6967186217621984086b996b8617598a397838273807387a184a1967170519731503186217621a94061a584938193a6537653914390436352537143a7978382735273a07387a175a1a471a371
private theorem box27686_31_gram2006_checked : box27686_31_gram2006.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2004_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2006_run (by decide +kernel)

def box27686_31_gram2004 : Tree 12 := .split 11 0x98408471819321739143637232709840537143717031 1 10 (114460207341168) box27686_31_gram2005 box27686_31_gram2006
private theorem box27686_31_gram2004_checked : box27686_31_gram2004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2003_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2004_run box27686_31_gram2004_left_eq box27686_31_gram2004_right_eq box27686_31_gram2005_checked box27686_31_gram2006_checked

private def box27686_31_gram2007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2003_right.bind (run row27686Orientation.signs 11 0x637281932173765391436372327043a7a37153717031))).map Grid.toRows)
private def box27686_31_gram2007_run0 : Option (Grid 12) := box27686_31_gram2007_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2007_run0_eq : (box27686_31_gram2003_right.bind (run row27686Orientation.signs 11 0x637281932173765391436372327043a7a37153717031)) = box27686_31_gram2007_run0 := by decide +kernel

private theorem box27686_31_gram2007_run : box27686_31_gram2003_right.bind (run row27686Orientation.signs 11 0x637281932173765391436372327043a7a37153717031) = box27686_31_gram2007_run0 :=
  box27686_31_gram2007_run0_eq

private def box27686_31_gram2007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2007_run0 0 0 1 10 (114460207341168) false).map Grid.toRows)
private def box27686_31_gram2007_left : Option (Grid 12) := box27686_31_gram2007_leftRows.map Grid.ofRows
private theorem box27686_31_gram2007_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2007_run0 0 0 1 10 (114460207341168) false = box27686_31_gram2007_left := by decide +kernel

private def box27686_31_gram2007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2007_run0 0 0 1 10 (114460207341168) true).map Grid.toRows)
private def box27686_31_gram2007_right : Option (Grid 12) := box27686_31_gram2007_rightRows.map Grid.ofRows
private theorem box27686_31_gram2007_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2007_run0 0 0 1 10 (114460207341168) true = box27686_31_gram2007_right := by decide +kernel

private def box27686_31_gram2008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2007_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375967195719541973186217621984096b8617591749783827387a184a186217621984061a5849381939173a65376536352537140319174978382735273807387a175a184a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2008_run0 : Option (Grid 12) := box27686_31_gram2008_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2008_run0_eq : (box27686_31_gram2007_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375967195719541973186217621984096b8617591749783827387a184a186217621984061a5849381939173a65376536352537140319174978382735273807387a175a184a154a182a1a471a371)) = box27686_31_gram2008_run0 := by decide +kernel

private def box27686_31_gram2008_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2008_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696756375967195719541973186217621))).map Grid.toRows)
private def box27686_31_gram2008_run32 : Option (Grid 12) := box27686_31_gram2008_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2008_run32_eq : (box27686_31_gram2008_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696756375967195719541973186217621)) = box27686_31_gram2008_run32 := by decide +kernel

private theorem box27686_31_gram2008_run : box27686_31_gram2007_left.bind (run row27686Orientation.signs 44 0x63b996b8b39898b696756375967195719541973186217621984096b8617591749783827387a184a186217621984061a5849381939173a65376536352537140319174978382735273807387a175a184a154a182a1a471a371) = box27686_31_gram2008_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b696756375967195719541973186217621984096b8617591749783827387a184a186217621984061a5849381939173a65376536352537140319174978382735273807387a175a184a154a182a1a471a371 box27686_31_gram2008_run0_eq (box27686_31_gram2008_run32_eq)

def box27686_31_gram2008 : Tree 12 := .close 44 0x63b996b8b39898b696756375967195719541973186217621984096b8617591749783827387a184a186217621984061a5849381939173a65376536352537140319174978382735273807387a175a184a154a182a1a471a371
private theorem box27686_31_gram2008_checked : box27686_31_gram2008.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2007_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2008_run (by decide +kernel)

private def box27686_31_gram2009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2007_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984096b8617598a397838273807387a184a1973186217621a940984061a584938193a65376539143904363525371403143a782735273a07387a175a184a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2009_run0 : Option (Grid 12) := box27686_31_gram2009_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2009_run0_eq : (box27686_31_gram2007_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984096b8617598a397838273807387a184a1973186217621a940984061a584938193a65376539143904363525371403143a782735273a07387a175a184a182a1a471a371)) = box27686_31_gram2009_run0 := by decide +kernel

private def box27686_31_gram2009_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2009_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b66375967186217621984096b8))).map Grid.toRows)
private def box27686_31_gram2009_run32 : Option (Grid 12) := box27686_31_gram2009_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2009_run32_eq : (box27686_31_gram2009_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b66375967186217621984096b8)) = box27686_31_gram2009_run32 := by decide +kernel

private theorem box27686_31_gram2009_run : box27686_31_gram2007_right.bind (run row27686Orientation.signs 42 0x63b996b8b39898b66375967186217621984096b8617598a397838273807387a184a1973186217621a940984061a584938193a65376539143904363525371403143a782735273a07387a175a184a182a1a471a371) = box27686_31_gram2009_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x63b996b8b39898b66375967186217621984096b8617598a397838273807387a184a1973186217621a940984061a584938193a65376539143904363525371403143a782735273a07387a175a184a182a1a471a371 box27686_31_gram2009_run0_eq (box27686_31_gram2009_run32_eq)

def box27686_31_gram2009 : Tree 12 := .close 42 0x63b996b8b39898b66375967186217621984096b8617598a397838273807387a184a1973186217621a940984061a584938193a65376539143904363525371403143a782735273a07387a175a184a182a1a471a371
private theorem box27686_31_gram2009_checked : box27686_31_gram2009.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2007_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2009_run (by decide +kernel)

def box27686_31_gram2007 : Tree 12 := .split 11 0x637281932173765391436372327043a7a37153717031 1 10 (114460207341168) box27686_31_gram2008 box27686_31_gram2009
private theorem box27686_31_gram2007_checked : box27686_31_gram2007.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2003_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2007_run box27686_31_gram2007_left_eq box27686_31_gram2007_right_eq box27686_31_gram2008_checked box27686_31_gram2009_checked

def box27686_31_gram2003 : Tree 12 := .split 20 0x84a0807387a181939840849380734031984084a787a380a3a073914387a175a1a471a37143717031 3 7 (74960377582070) box27686_31_gram2004 box27686_31_gram2007
private theorem box27686_31_gram2003_checked : box27686_31_gram2003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1999_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2003_run box27686_31_gram2003_left_eq box27686_31_gram2003_right_eq box27686_31_gram2004_checked box27686_31_gram2007_checked

def box27686_31_gram1999 : Tree 12 := .split 1 0x87a1 1 7 (-63048999460579) box27686_31_gram2000 box27686_31_gram2003
private theorem box27686_31_gram1999_checked : box27686_31_gram1999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1993_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1999_run box27686_31_gram1999_left_eq box27686_31_gram1999_right_eq box27686_31_gram2000_checked box27686_31_gram2003_checked

def box27686_31_gram1993 : Tree 12 := .split 6 0x4031437143a75073a3717031 1 10 (108857933793623) box27686_31_gram1994 box27686_31_gram1999
theorem box27686_31_gram1993_checked : box27686_31_gram1993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1992_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1993_run box27686_31_gram1993_left_eq box27686_31_gram1993_right_eq box27686_31_gram1994_checked box27686_31_gram1999_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

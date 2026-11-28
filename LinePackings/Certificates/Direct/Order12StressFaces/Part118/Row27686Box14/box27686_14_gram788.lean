module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram787_left.bind (run row27686Orientation.signs 4 0x9783983080737031))).map Grid.toRows)
private def box27686_14_gram788_run0 : Option (Grid 12) := box27686_14_gram788_run0Rows.map Grid.ofRows
private theorem box27686_14_gram788_run0_eq : (box27686_14_gram787_left.bind (run row27686Orientation.signs 4 0x9783983080737031)) = box27686_14_gram788_run0 := by decide +kernel

private theorem box27686_14_gram788_run : box27686_14_gram787_left.bind (run row27686Orientation.signs 4 0x9783983080737031) = box27686_14_gram788_run0 :=
  box27686_14_gram788_run0_eq

private def box27686_14_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram788_run0 0 0 1 7 (-32734854658264) false).map Grid.toRows)
private def box27686_14_gram788_left : Option (Grid 12) := box27686_14_gram788_leftRows.map Grid.ofRows
private theorem box27686_14_gram788_left_eq : splitChild? row27686Orientation.signs box27686_14_gram788_run0 0 0 1 7 (-32734854658264) false = box27686_14_gram788_left := by decide +kernel

private def box27686_14_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram788_run0 0 0 1 7 (-32734854658264) true).map Grid.toRows)
private def box27686_14_gram788_right : Option (Grid 12) := box27686_14_gram788_rightRows.map Grid.ofRows
private theorem box27686_14_gram788_right_eq : splitChild? row27686Orientation.signs box27686_14_gram788_run0 0 0 1 7 (-32734854658264) true = box27686_14_gram788_right := by decide +kernel

private def box27686_14_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram788_left.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b2a1ba81b78187419031803184909840b198b19791748193978391838173807387a1b781408184718741973190318490b1809840b098b18491748193b78397839183b08381738073984387a14081847187319031b3989174819397839173817387a198409174849381939783a273817321739843914387a184a14371403184a084903270983084a743a79174a0738073a471a3717031))).map Grid.toRows)
private def box27686_14_gram789_run0 : Option (Grid 12) := box27686_14_gram789_run0Rows.map Grid.ofRows
private theorem box27686_14_gram789_run0_eq : (box27686_14_gram788_left.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b2a1ba81b78187419031803184909840b198b19791748193978391838173807387a1b781408184718741973190318490b1809840b098b18491748193b78397839183b08381738073984387a14081847187319031b3989174819397839173817387a198409174849381939783a273817321739843914387a184a14371403184a084903270983084a743a79174a0738073a471a3717031)) = box27686_14_gram789_run0 := by decide +kernel

private def box27686_14_gram789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram789_run0.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b2a1ba81b78187419031803184909840b198b19791748193978391838173807387a1b781408184718741973190318490b1809840b098b18491748193b78397839183b08381738073984387a14081847187319031b398))).map Grid.toRows)
private def box27686_14_gram789_run32 : Option (Grid 12) := box27686_14_gram789_run32Rows.map Grid.ofRows
private theorem box27686_14_gram789_run32_eq : (box27686_14_gram789_run0.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b2a1ba81b78187419031803184909840b198b19791748193978391838173807387a1b781408184718741973190318490b1809840b098b18491748193b78397839183b08381738073984387a14081847187319031b398)) = box27686_14_gram789_run32 := by decide +kernel

private def box27686_14_gram789_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram789_run32.bind (run row27686Orientation.signs 15 0x90b88073b07287a1b2a1ba81b78187419031803184909840b198b1979174))).map Grid.toRows)
private def box27686_14_gram789_run64 : Option (Grid 12) := box27686_14_gram789_run64Rows.map Grid.ofRows
private theorem box27686_14_gram789_run64_eq : (box27686_14_gram789_run32.bind (run row27686Orientation.signs 15 0x90b88073b07287a1b2a1ba81b78187419031803184909840b198b1979174)) = box27686_14_gram789_run64 := by decide +kernel

private theorem box27686_14_gram789_run : box27686_14_gram788_left.bind (run row27686Orientation.signs 79 0x90b88073b07287a1b2a1ba81b78187419031803184909840b198b19791748193978391838173807387a1b781408184718741973190318490b1809840b098b18491748193b78397839183b08381738073984387a14081847187319031b3989174819397839173817387a198409174849381939783a273817321739843914387a184a14371403184a084903270983084a743a79174a0738073a471a3717031) = box27686_14_gram789_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x90b88073b07287a1b2a1ba81b78187419031803184909840b198b19791748193978391838173807387a1b781408184718741973190318490b1809840b098b18491748193b78397839183b08381738073984387a14081847187319031b3989174819397839173817387a198409174849381939783a273817321739843914387a184a14371403184a084903270983084a743a79174a0738073a471a3717031 box27686_14_gram789_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x90b88073b07287a1b2a1ba81b78187419031803184909840b198b19791748193978391838173807387a1b781408184718741973190318490b1809840b098b18491748193b78397839183b08381738073984387a14081847187319031b398 box27686_14_gram789_run32_eq (box27686_14_gram789_run64_eq))

def box27686_14_gram789 : Tree 12 := .close 79 0x90b88073b07287a1b2a1ba81b78187419031803184909840b198b19791748193978391838173807387a1b781408184718741973190318490b1809840b098b18491748193b78397839183b08381738073984387a14081847187319031b3989174819397839173817387a198409174849381939783a273817321739843914387a184a14371403184a084903270983084a743a79174a0738073a471a3717031
private theorem box27686_14_gram789_checked : box27686_14_gram789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram788_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram789_run (by decide +kernel)

private def box27686_14_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram788_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_14_gram790_run0 : Option (Grid 12) := box27686_14_gram790_run0Rows.map Grid.ofRows
private theorem box27686_14_gram790_run0_eq : (box27686_14_gram788_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_14_gram790_run0 := by decide +kernel

private theorem box27686_14_gram790_run : box27686_14_gram788_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_14_gram790_run0 :=
  box27686_14_gram790_run0_eq

private def box27686_14_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram790_run0 0 0 1 10 (79087867400195) false).map Grid.toRows)
private def box27686_14_gram790_left : Option (Grid 12) := box27686_14_gram790_leftRows.map Grid.ofRows
private theorem box27686_14_gram790_left_eq : splitChild? row27686Orientation.signs box27686_14_gram790_run0 0 0 1 10 (79087867400195) false = box27686_14_gram790_left := by decide +kernel

private def box27686_14_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram790_run0 0 0 1 10 (79087867400195) true).map Grid.toRows)
private def box27686_14_gram790_right : Option (Grid 12) := box27686_14_gram790_rightRows.map Grid.ofRows
private theorem box27686_14_gram790_right_eq : splitChild? row27686Orientation.signs box27686_14_gram790_run0 0 0 1 10 (79087867400195) true = box27686_14_gram790_right := by decide +kernel

private def box27686_14_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram790_left.bind (run row27686Orientation.signs 13 0x765387a14051632084a781735073607287a15471537175a1a471))).map Grid.toRows)
private def box27686_14_gram791_run0 : Option (Grid 12) := box27686_14_gram791_run0Rows.map Grid.ofRows
private theorem box27686_14_gram791_run0_eq : (box27686_14_gram790_left.bind (run row27686Orientation.signs 13 0x765387a14051632084a781735073607287a15471537175a1a471)) = box27686_14_gram791_run0 := by decide +kernel

private theorem box27686_14_gram791_run : box27686_14_gram790_left.bind (run row27686Orientation.signs 13 0x765387a14051632084a781735073607287a15471537175a1a471) = box27686_14_gram791_run0 :=
  box27686_14_gram791_run0_eq

private def box27686_14_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram791_run0 0 0 3 7 (92883545602738) false).map Grid.toRows)
private def box27686_14_gram791_left : Option (Grid 12) := box27686_14_gram791_leftRows.map Grid.ofRows
private theorem box27686_14_gram791_left_eq : splitChild? row27686Orientation.signs box27686_14_gram791_run0 0 0 3 7 (92883545602738) false = box27686_14_gram791_left := by decide +kernel

private def box27686_14_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram791_run0 0 0 3 7 (92883545602738) true).map Grid.toRows)
private def box27686_14_gram791_right : Option (Grid 12) := box27686_14_gram791_rightRows.map Grid.ofRows
private theorem box27686_14_gram791_right_eq : splitChild? row27686Orientation.signs box27686_14_gram791_run0 0 0 3 7 (92883545602738) true = box27686_14_gram791_right := by decide +kernel

private def box27686_14_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram791_left.bind (run row27686Orientation.signs 32 0x409898b6967597838073763287a184a18671637195417621984096b863a861a5a6856175857391738173a653635287a185a184a1867185717621984061a597835273817321738073a6537653635287a184a14051503184a0849032709830632052738173a07380735073a371537170313270))).map Grid.toRows)
private def box27686_14_gram792_run0 : Option (Grid 12) := box27686_14_gram792_run0Rows.map Grid.ofRows
private theorem box27686_14_gram792_run0_eq : (box27686_14_gram791_left.bind (run row27686Orientation.signs 32 0x409898b6967597838073763287a184a18671637195417621984096b863a861a5a6856175857391738173a653635287a185a184a1867185717621984061a597835273817321738073a6537653635287a184a14051503184a0849032709830632052738173a07380735073a371537170313270)) = box27686_14_gram792_run0 := by decide +kernel

private def box27686_14_gram792_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram792_run0.bind (run row27686Orientation.signs 25 0x409898b6967597838073763287a184a18671637195417621984096b863a861a5a6856175857391738173a653635287a185a1))).map Grid.toRows)
private def box27686_14_gram792_run32 : Option (Grid 12) := box27686_14_gram792_run32Rows.map Grid.ofRows
private theorem box27686_14_gram792_run32_eq : (box27686_14_gram792_run0.bind (run row27686Orientation.signs 25 0x409898b6967597838073763287a184a18671637195417621984096b863a861a5a6856175857391738173a653635287a185a1)) = box27686_14_gram792_run32 := by decide +kernel

private theorem box27686_14_gram792_run : box27686_14_gram791_left.bind (run row27686Orientation.signs 57 0x409898b6967597838073763287a184a18671637195417621984096b863a861a5a6856175857391738173a653635287a185a184a1867185717621984061a597835273817321738073a6537653635287a184a14051503184a0849032709830632052738173a07380735073a371537170313270) = box27686_14_gram792_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x409898b6967597838073763287a184a18671637195417621984096b863a861a5a6856175857391738173a653635287a185a184a1867185717621984061a597835273817321738073a6537653635287a184a14051503184a0849032709830632052738173a07380735073a371537170313270 box27686_14_gram792_run0_eq (box27686_14_gram792_run32_eq)

def box27686_14_gram792 : Tree 12 := .close 57 0x409898b6967597838073763287a184a18671637195417621984096b863a861a5a6856175857391738173a653635287a185a184a1867185717621984061a597835273817321738073a6537653635287a184a14051503184a0849032709830632052738173a07380735073a371537170313270
private theorem box27686_14_gram792_checked : box27686_14_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram791_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram792_run (by decide +kernel)

private def box27686_14_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram791_right.bind (run row27686Orientation.signs 32 0x968086b996b8608798b6967597838073607287a1967186719541762196b88675617591838573817387a185a1867185717621983061a5817321738073a65376539143635287a13270632043a7527381736072a371537143717031))).map Grid.toRows)
private def box27686_14_gram793_run0 : Option (Grid 12) := box27686_14_gram793_run0Rows.map Grid.ofRows
private theorem box27686_14_gram793_run0_eq : (box27686_14_gram791_right.bind (run row27686Orientation.signs 32 0x968086b996b8608798b6967597838073607287a1967186719541762196b88675617591838573817387a185a1867185717621983061a5817321738073a65376539143635287a13270632043a7527381736072a371537143717031)) = box27686_14_gram793_run0 := by decide +kernel

private def box27686_14_gram793_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram793_run0.bind (run row27686Orientation.signs 13 0x968086b996b8608798b6967597838073607287a1967186719541))).map Grid.toRows)
private def box27686_14_gram793_run32 : Option (Grid 12) := box27686_14_gram793_run32Rows.map Grid.ofRows
private theorem box27686_14_gram793_run32_eq : (box27686_14_gram793_run0.bind (run row27686Orientation.signs 13 0x968086b996b8608798b6967597838073607287a1967186719541)) = box27686_14_gram793_run32 := by decide +kernel

private theorem box27686_14_gram793_run : box27686_14_gram791_right.bind (run row27686Orientation.signs 45 0x968086b996b8608798b6967597838073607287a1967186719541762196b88675617591838573817387a185a1867185717621983061a5817321738073a65376539143635287a13270632043a7527381736072a371537143717031) = box27686_14_gram793_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x968086b996b8608798b6967597838073607287a1967186719541762196b88675617591838573817387a185a1867185717621983061a5817321738073a65376539143635287a13270632043a7527381736072a371537143717031 box27686_14_gram793_run0_eq (box27686_14_gram793_run32_eq)

def box27686_14_gram793 : Tree 12 := .close 45 0x968086b996b8608798b6967597838073607287a1967186719541762196b88675617591838573817387a185a1867185717621983061a5817321738073a65376539143635287a13270632043a7527381736072a371537143717031
private theorem box27686_14_gram793_checked : box27686_14_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram791_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram793_run (by decide +kernel)

def box27686_14_gram791 : Tree 12 := .split 13 0x765387a14051632084a781735073607287a15471537175a1a471 3 7 (92883545602738) box27686_14_gram792 box27686_14_gram793
private theorem box27686_14_gram791_checked : box27686_14_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram790_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram791_run box27686_14_gram791_left_eq box27686_14_gram791_right_eq box27686_14_gram792_checked box27686_14_gram793_checked

private def box27686_14_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram790_right.bind (run row27686Orientation.signs 6 0x76536320607275a154a1a471))).map Grid.toRows)
private def box27686_14_gram794_run0 : Option (Grid 12) := box27686_14_gram794_run0Rows.map Grid.ofRows
private theorem box27686_14_gram794_run0_eq : (box27686_14_gram790_right.bind (run row27686Orientation.signs 6 0x76536320607275a154a1a471)) = box27686_14_gram794_run0 := by decide +kernel

private theorem box27686_14_gram794_run : box27686_14_gram790_right.bind (run row27686Orientation.signs 6 0x76536320607275a154a1a471) = box27686_14_gram794_run0 :=
  box27686_14_gram794_run0_eq

private def box27686_14_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram794_run0 0 0 3 7 (92883545602738) false).map Grid.toRows)
private def box27686_14_gram794_left : Option (Grid 12) := box27686_14_gram794_leftRows.map Grid.ofRows
private theorem box27686_14_gram794_left_eq : splitChild? row27686Orientation.signs box27686_14_gram794_run0 0 0 3 7 (92883545602738) false = box27686_14_gram794_left := by decide +kernel

private def box27686_14_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram794_run0 0 0 3 7 (92883545602738) true).map Grid.toRows)
private def box27686_14_gram794_right : Option (Grid 12) := box27686_14_gram794_rightRows.map Grid.ofRows
private theorem box27686_14_gram794_right_eq : splitChild? row27686Orientation.signs box27686_14_gram794_run0 0 0 3 7 (92883545602738) true = box27686_14_gram794_right := by decide +kernel

private def box27686_14_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram794_left.bind (run row27686Orientation.signs 32 0x409898b6807387a184a1967186717621984096b88675617597838573817387a184a18671762184a08490983061a5817321738073a6537653635287a140515031327052738173a0735073a37153717031))).map Grid.toRows)
private def box27686_14_gram795_run0 : Option (Grid 12) := box27686_14_gram795_run0Rows.map Grid.ofRows
private theorem box27686_14_gram795_run0_eq : (box27686_14_gram794_left.bind (run row27686Orientation.signs 32 0x409898b6807387a184a1967186717621984096b88675617597838573817387a184a18671762184a08490983061a5817321738073a6537653635287a140515031327052738173a0735073a37153717031)) = box27686_14_gram795_run0 := by decide +kernel

private def box27686_14_gram795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram795_run0.bind (run row27686Orientation.signs 8 0x409898b6807387a184a1967186717621))).map Grid.toRows)
private def box27686_14_gram795_run32 : Option (Grid 12) := box27686_14_gram795_run32Rows.map Grid.ofRows
private theorem box27686_14_gram795_run32_eq : (box27686_14_gram795_run0.bind (run row27686Orientation.signs 8 0x409898b6807387a184a1967186717621)) = box27686_14_gram795_run32 := by decide +kernel

private theorem box27686_14_gram795_run : box27686_14_gram794_left.bind (run row27686Orientation.signs 40 0x409898b6807387a184a1967186717621984096b88675617597838573817387a184a18671762184a08490983061a5817321738073a6537653635287a140515031327052738173a0735073a37153717031) = box27686_14_gram795_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x409898b6807387a184a1967186717621984096b88675617597838573817387a184a18671762184a08490983061a5817321738073a6537653635287a140515031327052738173a0735073a37153717031 box27686_14_gram795_run0_eq (box27686_14_gram795_run32_eq)

def box27686_14_gram795 : Tree 12 := .close 40 0x409898b6807387a184a1967186717621984096b88675617597838573817387a184a18671762184a08490983061a5817321738073a6537653635287a140515031327052738173a0735073a37153717031
private theorem box27686_14_gram795_checked : box27686_14_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram794_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram795_run (by decide +kernel)

private def box27686_14_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram794_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186717621983096b8867561759783857391738173807387a186717621983061a521738073a6537653635232706320527381736072a371537170313270))).map Grid.toRows)
private def box27686_14_gram796_run0 : Option (Grid 12) := box27686_14_gram796_run0Rows.map Grid.ofRows
private theorem box27686_14_gram796_run0_eq : (box27686_14_gram794_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186717621983096b8867561759783857391738173807387a186717621983061a521738073a6537653635232706320527381736072a371537170313270)) = box27686_14_gram796_run0 := by decide +kernel

private def box27686_14_gram796_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram796_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6))).map Grid.toRows)
private def box27686_14_gram796_run32 : Option (Grid 12) := box27686_14_gram796_run32Rows.map Grid.ofRows
private theorem box27686_14_gram796_run32_eq : (box27686_14_gram796_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6)) = box27686_14_gram796_run32 := by decide +kernel

private theorem box27686_14_gram796_run : box27686_14_gram794_right.bind (run row27686Orientation.signs 36 0x63b996b8b39898b66375967186717621983096b8867561759783857391738173807387a186717621983061a521738073a6537653635232706320527381736072a371537170313270) = box27686_14_gram796_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x63b996b8b39898b66375967186717621983096b8867561759783857391738173807387a186717621983061a521738073a6537653635232706320527381736072a371537170313270 box27686_14_gram796_run0_eq (box27686_14_gram796_run32_eq)

def box27686_14_gram796 : Tree 12 := .close 36 0x63b996b8b39898b66375967186717621983096b8867561759783857391738173807387a186717621983061a521738073a6537653635232706320527381736072a371537170313270
private theorem box27686_14_gram796_checked : box27686_14_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram794_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram796_run (by decide +kernel)

def box27686_14_gram794 : Tree 12 := .split 6 0x76536320607275a154a1a471 3 7 (92883545602738) box27686_14_gram795 box27686_14_gram796
private theorem box27686_14_gram794_checked : box27686_14_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram790_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram794_run box27686_14_gram794_left_eq box27686_14_gram794_right_eq box27686_14_gram795_checked box27686_14_gram796_checked

def box27686_14_gram790 : Tree 12 := .split 2 0x32707031 1 10 (79087867400195) box27686_14_gram791 box27686_14_gram794
private theorem box27686_14_gram790_checked : box27686_14_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram788_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram790_run box27686_14_gram790_left_eq box27686_14_gram790_right_eq box27686_14_gram791_checked box27686_14_gram794_checked

def box27686_14_gram788 : Tree 12 := .split 4 0x9783983080737031 1 7 (-32734854658264) box27686_14_gram789 box27686_14_gram790
theorem box27686_14_gram788_checked : box27686_14_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram787_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram788_run box27686_14_gram788_left_eq box27686_14_gram788_right_eq box27686_14_gram789_checked box27686_14_gram790_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

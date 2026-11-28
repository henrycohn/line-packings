module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram980_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_19_gram981_run0 : Option (Grid 12) := box27686_19_gram981_run0Rows.map Grid.ofRows
private theorem box27686_19_gram981_run0_eq : (box27686_19_gram980_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_19_gram981_run0 := by decide +kernel

private theorem box27686_19_gram981_run : box27686_19_gram980_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_19_gram981_run0 :=
  box27686_19_gram981_run0_eq

private def box27686_19_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram981_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram981_left : Option (Grid 12) := box27686_19_gram981_leftRows.map Grid.ofRows
private theorem box27686_19_gram981_left_eq : splitChild? row27686Orientation.signs box27686_19_gram981_run0 0 0 1 10 (92719166090920) false = box27686_19_gram981_left := by decide +kernel

private def box27686_19_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram981_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram981_right : Option (Grid 12) := box27686_19_gram981_rightRows.map Grid.ofRows
private theorem box27686_19_gram981_right_eq : splitChild? row27686Orientation.signs box27686_19_gram981_run0 0 0 1 10 (92719166090920) true = box27686_19_gram981_right := by decide +kernel

private def box27686_19_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram981_left.bind (run row27686Orientation.signs 32 0x71a88174817387a18741849098407184819391838173807387a1408184718741849098409174819397838173807387a184a1a48140818490984084a7917497838173807387a14081873184a08193917391749783a081a051849098308073507387a175a1a471))).map Grid.toRows)
private def box27686_19_gram982_run0 : Option (Grid 12) := box27686_19_gram982_run0Rows.map Grid.ofRows
private theorem box27686_19_gram982_run0_eq : (box27686_19_gram981_left.bind (run row27686Orientation.signs 32 0x71a88174817387a18741849098407184819391838173807387a1408184718741849098409174819397838173807387a184a1a48140818490984084a7917497838173807387a14081873184a08193917391749783a081a051849098308073507387a175a1a471)) = box27686_19_gram982_run0 := by decide +kernel

private def box27686_19_gram982_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram982_run0.bind (run row27686Orientation.signs 19 0x71a88174817387a18741849098407184819391838173807387a1408184718741849098409174))).map Grid.toRows)
private def box27686_19_gram982_run32 : Option (Grid 12) := box27686_19_gram982_run32Rows.map Grid.ofRows
private theorem box27686_19_gram982_run32_eq : (box27686_19_gram982_run0.bind (run row27686Orientation.signs 19 0x71a88174817387a18741849098407184819391838173807387a1408184718741849098409174)) = box27686_19_gram982_run32 := by decide +kernel

private theorem box27686_19_gram982_run : box27686_19_gram981_left.bind (run row27686Orientation.signs 51 0x71a88174817387a18741849098407184819391838173807387a1408184718741849098409174819397838173807387a184a1a48140818490984084a7917497838173807387a14081873184a08193917391749783a081a051849098308073507387a175a1a471) = box27686_19_gram982_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x71a88174817387a18741849098407184819391838173807387a1408184718741849098409174819397838173807387a184a1a48140818490984084a7917497838173807387a14081873184a08193917391749783a081a051849098308073507387a175a1a471 box27686_19_gram982_run0_eq (box27686_19_gram982_run32_eq)

def box27686_19_gram982 : Tree 12 := .close 51 0x71a88174817387a18741849098407184819391838173807387a1408184718741849098409174819397838173807387a184a1a48140818490984084a7917497838173807387a14081873184a08193917391749783a081a051849098308073507387a175a1a471
private theorem box27686_19_gram982_checked : box27686_19_gram982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram981_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram982_run (by decide +kernel)

private def box27686_19_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram981_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_19_gram983_run0 : Option (Grid 12) := box27686_19_gram983_run0Rows.map Grid.ofRows
private theorem box27686_19_gram983_run0_eq : (box27686_19_gram981_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_19_gram983_run0 := by decide +kernel

private theorem box27686_19_gram983_run : box27686_19_gram981_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_19_gram983_run0 :=
  box27686_19_gram983_run0_eq

private def box27686_19_gram983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram983_run0 0 0 3 7 (100432137046965) false).map Grid.toRows)
private def box27686_19_gram983_left : Option (Grid 12) := box27686_19_gram983_leftRows.map Grid.ofRows
private theorem box27686_19_gram983_left_eq : splitChild? row27686Orientation.signs box27686_19_gram983_run0 0 0 3 7 (100432137046965) false = box27686_19_gram983_left := by decide +kernel

private def box27686_19_gram983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram983_run0 0 0 3 7 (100432137046965) true).map Grid.toRows)
private def box27686_19_gram983_right : Option (Grid 12) := box27686_19_gram983_rightRows.map Grid.ofRows
private theorem box27686_19_gram983_right_eq : splitChild? row27686Orientation.signs box27686_19_gram983_run0 0 0 3 7 (100432137046965) true = box27686_19_gram983_right := by decide +kernel

private def box27686_19_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram983_left.bind (run row27686Orientation.signs 10 0x403192304371a051a941327043a75073a3717031))).map Grid.toRows)
private def box27686_19_gram984_run0 : Option (Grid 12) := box27686_19_gram984_run0Rows.map Grid.ofRows
private theorem box27686_19_gram984_run0_eq : (box27686_19_gram983_left.bind (run row27686Orientation.signs 10 0x403192304371a051a941327043a75073a3717031)) = box27686_19_gram984_run0 := by decide +kernel

private theorem box27686_19_gram984_run : box27686_19_gram983_left.bind (run row27686Orientation.signs 10 0x403192304371a051a941327043a75073a3717031) = box27686_19_gram984_run0 :=
  box27686_19_gram984_run0_eq

private def box27686_19_gram984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram984_run0 0 0 1 7 (-58290243255845) false).map Grid.toRows)
private def box27686_19_gram984_left : Option (Grid 12) := box27686_19_gram984_leftRows.map Grid.ofRows
private theorem box27686_19_gram984_left_eq : splitChild? row27686Orientation.signs box27686_19_gram984_run0 0 0 1 7 (-58290243255845) false = box27686_19_gram984_left := by decide +kernel

private def box27686_19_gram984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram984_run0 0 0 1 7 (-58290243255845) true).map Grid.toRows)
private def box27686_19_gram984_right : Option (Grid 12) := box27686_19_gram984_rightRows.map Grid.ofRows
private theorem box27686_19_gram984_right_eq : splitChild? row27686Orientation.signs box27686_19_gram984_run0 0 0 1 7 (-58290243255845) true = box27686_19_gram984_right := by decide +kernel

private def box27686_19_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram984_left.bind (run row27686Orientation.signs 32 0x409884a7a4879873807387a1408187419731903184a08490984091748193978391738173807387a19031917481939783917398a084a091749783807387a1403198a0a940984084a787a3a0738073a471a371437187317031))).map Grid.toRows)
private def box27686_19_gram985_run0 : Option (Grid 12) := box27686_19_gram985_run0Rows.map Grid.ofRows
private theorem box27686_19_gram985_run0_eq : (box27686_19_gram984_left.bind (run row27686Orientation.signs 32 0x409884a7a4879873807387a1408187419731903184a08490984091748193978391738173807387a19031917481939783917398a084a091749783807387a1403198a0a940984084a787a3a0738073a471a371437187317031)) = box27686_19_gram985_run0 := by decide +kernel

private def box27686_19_gram985_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram985_run0.bind (run row27686Orientation.signs 12 0x409884a7a4879873807387a1408187419731903184a08490))).map Grid.toRows)
private def box27686_19_gram985_run32 : Option (Grid 12) := box27686_19_gram985_run32Rows.map Grid.ofRows
private theorem box27686_19_gram985_run32_eq : (box27686_19_gram985_run0.bind (run row27686Orientation.signs 12 0x409884a7a4879873807387a1408187419731903184a08490)) = box27686_19_gram985_run32 := by decide +kernel

private theorem box27686_19_gram985_run : box27686_19_gram984_left.bind (run row27686Orientation.signs 44 0x409884a7a4879873807387a1408187419731903184a08490984091748193978391738173807387a19031917481939783917398a084a091749783807387a1403198a0a940984084a787a3a0738073a471a371437187317031) = box27686_19_gram985_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x409884a7a4879873807387a1408187419731903184a08490984091748193978391738173807387a19031917481939783917398a084a091749783807387a1403198a0a940984084a787a3a0738073a471a371437187317031 box27686_19_gram985_run0_eq (box27686_19_gram985_run32_eq)

def box27686_19_gram985 : Tree 12 := .close 44 0x409884a7a4879873807387a1408187419731903184a08490984091748193978391738173807387a19031917481939783917398a084a091749783807387a1403198a0a940984084a787a3a0738073a471a371437187317031
private theorem box27686_19_gram985_checked : box27686_19_gram985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram984_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram985_run (by decide +kernel)

private def box27686_19_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram984_right.bind (run row27686Orientation.signs 32 0x82a752b6b2818731b597b297b197819397838273917387a1b7819571973192a0a980a9409840b19882a7b18491749783b1838173807387a1a08140818471873190318490b398b7938193917390319840b39891749783807387a184719840819391739174978387a1819391749783807387a18493819398a084a02173807340313270a94084a787a3a2735273a0739143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_19_gram986_run0 : Option (Grid 12) := box27686_19_gram986_run0Rows.map Grid.ofRows
private theorem box27686_19_gram986_run0_eq : (box27686_19_gram984_right.bind (run row27686Orientation.signs 32 0x82a752b6b2818731b597b297b197819397838273917387a1b7819571973192a0a980a9409840b19882a7b18491749783b1838173807387a1a08140818471873190318490b398b7938193917390319840b39891749783807387a184719840819391739174978387a1819391749783807387a18493819398a084a02173807340313270a94084a787a3a2735273a0739143a07275a1a471a37143717031)) = box27686_19_gram986_run0 := by decide +kernel

private def box27686_19_gram986_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram986_run0.bind (run row27686Orientation.signs 32 0x82a752b6b2818731b597b297b197819397838273917387a1b7819571973192a0a980a9409840b19882a7b18491749783b1838173807387a1a08140818471873190318490b398b7938193917390319840b39891749783807387a18471))).map Grid.toRows)
private def box27686_19_gram986_run32 : Option (Grid 12) := box27686_19_gram986_run32Rows.map Grid.ofRows
private theorem box27686_19_gram986_run32_eq : (box27686_19_gram986_run0.bind (run row27686Orientation.signs 32 0x82a752b6b2818731b597b297b197819397838273917387a1b7819571973192a0a980a9409840b19882a7b18491749783b1838173807387a1a08140818471873190318490b398b7938193917390319840b39891749783807387a18471)) = box27686_19_gram986_run32 := by decide +kernel

private def box27686_19_gram986_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram986_run32.bind (run row27686Orientation.signs 14 0x82a752b6b2818731b597b297b197819397838273917387a1b7819571))).map Grid.toRows)
private def box27686_19_gram986_run64 : Option (Grid 12) := box27686_19_gram986_run64Rows.map Grid.ofRows
private theorem box27686_19_gram986_run64_eq : (box27686_19_gram986_run32.bind (run row27686Orientation.signs 14 0x82a752b6b2818731b597b297b197819397838273917387a1b7819571)) = box27686_19_gram986_run64 := by decide +kernel

private theorem box27686_19_gram986_run : box27686_19_gram984_right.bind (run row27686Orientation.signs 78 0x82a752b6b2818731b597b297b197819397838273917387a1b7819571973192a0a980a9409840b19882a7b18491749783b1838173807387a1a08140818471873190318490b398b7938193917390319840b39891749783807387a184719840819391739174978387a1819391749783807387a18493819398a084a02173807340313270a94084a787a3a2735273a0739143a07275a1a471a37143717031) = box27686_19_gram986_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x82a752b6b2818731b597b297b197819397838273917387a1b7819571973192a0a980a9409840b19882a7b18491749783b1838173807387a1a08140818471873190318490b398b7938193917390319840b39891749783807387a184719840819391739174978387a1819391749783807387a18493819398a084a02173807340313270a94084a787a3a2735273a0739143a07275a1a471a37143717031 box27686_19_gram986_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x82a752b6b2818731b597b297b197819397838273917387a1b7819571973192a0a980a9409840b19882a7b18491749783b1838173807387a1a08140818471873190318490b398b7938193917390319840b39891749783807387a18471 box27686_19_gram986_run32_eq (box27686_19_gram986_run64_eq))

private def box27686_19_gram986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram986_run64 0 0 1 10 (104195473702612) false).map Grid.toRows)
private def box27686_19_gram986_left : Option (Grid 12) := box27686_19_gram986_leftRows.map Grid.ofRows
private theorem box27686_19_gram986_left_eq : splitChild? row27686Orientation.signs box27686_19_gram986_run64 0 0 1 10 (104195473702612) false = box27686_19_gram986_left := by decide +kernel

private def box27686_19_gram986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram986_run64 0 0 1 10 (104195473702612) true).map Grid.toRows)
private def box27686_19_gram986_right : Option (Grid 12) := box27686_19_gram986_rightRows.map Grid.ofRows
private theorem box27686_19_gram986_right_eq : splitChild? row27686Orientation.signs box27686_19_gram986_run64 0 0 1 10 (104195473702612) true = box27686_19_gram986_right := by decide +kernel

private def box27686_19_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram986_left.bind (run row27686Orientation.signs 3 0x725175212180))).map Grid.toRows)
private def box27686_19_gram987_run0 : Option (Grid 12) := box27686_19_gram987_run0Rows.map Grid.ofRows
private theorem box27686_19_gram987_run0_eq : (box27686_19_gram986_left.bind (run row27686Orientation.signs 3 0x725175212180)) = box27686_19_gram987_run0 := by decide +kernel

private theorem box27686_19_gram987_run : box27686_19_gram986_left.bind (run row27686Orientation.signs 3 0x725175212180) = box27686_19_gram987_run0 :=
  box27686_19_gram987_run0_eq

def box27686_19_gram987 : Tree 12 := .close 3 0x725175212180
private theorem box27686_19_gram987_checked : box27686_19_gram987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram986_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram987_run (by decide +kernel)

private def box27686_19_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram986_right.bind (run row27686Orientation.signs 3 0x725175212180))).map Grid.toRows)
private def box27686_19_gram988_run0 : Option (Grid 12) := box27686_19_gram988_run0Rows.map Grid.ofRows
private theorem box27686_19_gram988_run0_eq : (box27686_19_gram986_right.bind (run row27686Orientation.signs 3 0x725175212180)) = box27686_19_gram988_run0 := by decide +kernel

private theorem box27686_19_gram988_run : box27686_19_gram986_right.bind (run row27686Orientation.signs 3 0x725175212180) = box27686_19_gram988_run0 :=
  box27686_19_gram988_run0_eq

def box27686_19_gram988 : Tree 12 := .close 3 0x725175212180
private theorem box27686_19_gram988_checked : box27686_19_gram988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram986_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram988_run (by decide +kernel)

def box27686_19_gram986 : Tree 12 := .split 78 0x82a752b6b2818731b597b297b197819397838273917387a1b7819571973192a0a980a9409840b19882a7b18491749783b1838173807387a1a08140818471873190318490b398b7938193917390319840b39891749783807387a184719840819391739174978387a1819391749783807387a18493819398a084a02173807340313270a94084a787a3a2735273a0739143a07275a1a471a37143717031 1 10 (104195473702612) box27686_19_gram987 box27686_19_gram988
private theorem box27686_19_gram986_checked : box27686_19_gram986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram984_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram986_run box27686_19_gram986_left_eq box27686_19_gram986_right_eq box27686_19_gram987_checked box27686_19_gram988_checked

def box27686_19_gram984 : Tree 12 := .split 10 0x403192304371a051a941327043a75073a3717031 1 7 (-58290243255845) box27686_19_gram985 box27686_19_gram986
private theorem box27686_19_gram984_checked : box27686_19_gram984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram983_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram984_run box27686_19_gram984_left_eq box27686_19_gram984_right_eq box27686_19_gram985_checked box27686_19_gram986_checked

private def box27686_19_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram983_right.bind (run row27686Orientation.signs 6 0xa051a941a2735073a3713271))).map Grid.toRows)
private def box27686_19_gram989_run0 : Option (Grid 12) := box27686_19_gram989_run0Rows.map Grid.ofRows
private theorem box27686_19_gram989_run0_eq : (box27686_19_gram983_right.bind (run row27686Orientation.signs 6 0xa051a941a2735073a3713271)) = box27686_19_gram989_run0 := by decide +kernel

private theorem box27686_19_gram989_run : box27686_19_gram983_right.bind (run row27686Orientation.signs 6 0xa051a941a2735073a3713271) = box27686_19_gram989_run0 :=
  box27686_19_gram989_run0_eq

private def box27686_19_gram989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram989_run0 0 0 1 7 (-58290243255845) false).map Grid.toRows)
private def box27686_19_gram989_left : Option (Grid 12) := box27686_19_gram989_leftRows.map Grid.ofRows
private theorem box27686_19_gram989_left_eq : splitChild? row27686Orientation.signs box27686_19_gram989_run0 0 0 1 7 (-58290243255845) false = box27686_19_gram989_left := by decide +kernel

private def box27686_19_gram989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram989_run0 0 0 1 7 (-58290243255845) true).map Grid.toRows)
private def box27686_19_gram989_right : Option (Grid 12) := box27686_19_gram989_rightRows.map Grid.ofRows
private theorem box27686_19_gram989_right_eq : splitChild? row27686Orientation.signs box27686_19_gram989_run0 0 0 1 7 (-58290243255845) true = box27686_19_gram989_right := by decide +kernel

private def box27686_19_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram989_left.bind (run row27686Orientation.signs 31 0x409884a7a487807387a14081873184a084909840819384a79174849397838173807387a1403198a0a940983087a3a07380739143a471a371437187317031))).map Grid.toRows)
private def box27686_19_gram990_run0 : Option (Grid 12) := box27686_19_gram990_run0Rows.map Grid.ofRows
private theorem box27686_19_gram990_run0_eq : (box27686_19_gram989_left.bind (run row27686Orientation.signs 31 0x409884a7a487807387a14081873184a084909840819384a79174849397838173807387a1403198a0a940983087a3a07380739143a471a371437187317031)) = box27686_19_gram990_run0 := by decide +kernel

private theorem box27686_19_gram990_run : box27686_19_gram989_left.bind (run row27686Orientation.signs 31 0x409884a7a487807387a14081873184a084909840819384a79174849397838173807387a1403198a0a940983087a3a07380739143a471a371437187317031) = box27686_19_gram990_run0 :=
  box27686_19_gram990_run0_eq

def box27686_19_gram990 : Tree 12 := .close 31 0x409884a7a487807387a14081873184a084909840819384a79174849397838173807387a1403198a0a940983087a3a07380739143a471a371437187317031
private theorem box27686_19_gram990_checked : box27686_19_gram990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram989_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram990_run (by decide +kernel)

private def box27686_19_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram989_right.bind (run row27686Orientation.signs 8 0x98302130807387a187a3a37187317031))).map Grid.toRows)
private def box27686_19_gram991_run0 : Option (Grid 12) := box27686_19_gram991_run0Rows.map Grid.ofRows
private theorem box27686_19_gram991_run0_eq : (box27686_19_gram989_right.bind (run row27686Orientation.signs 8 0x98302130807387a187a3a37187317031)) = box27686_19_gram991_run0 := by decide +kernel

private theorem box27686_19_gram991_run : box27686_19_gram989_right.bind (run row27686Orientation.signs 8 0x98302130807387a187a3a37187317031) = box27686_19_gram991_run0 :=
  box27686_19_gram991_run0_eq

private def box27686_19_gram991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram991_run0 0 0 1 10 (104195473702612) false).map Grid.toRows)
private def box27686_19_gram991_left : Option (Grid 12) := box27686_19_gram991_leftRows.map Grid.ofRows
private theorem box27686_19_gram991_left_eq : splitChild? row27686Orientation.signs box27686_19_gram991_run0 0 0 1 10 (104195473702612) false = box27686_19_gram991_left := by decide +kernel

private def box27686_19_gram991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram991_run0 0 0 1 10 (104195473702612) true).map Grid.toRows)
private def box27686_19_gram991_right : Option (Grid 12) := box27686_19_gram991_rightRows.map Grid.ofRows
private theorem box27686_19_gram991_right_eq : splitChild? row27686Orientation.signs box27686_19_gram991_run0 0 0 1 10 (104195473702612) true = box27686_19_gram991_right := by decide +kernel

private def box27686_19_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram991_left.bind (run row27686Orientation.signs 23 0x409884a7a4879083807387a140818731903184909840819391738173408184a0849091749783a073807387a1a471))).map Grid.toRows)
private def box27686_19_gram992_run0 : Option (Grid 12) := box27686_19_gram992_run0Rows.map Grid.ofRows
private theorem box27686_19_gram992_run0_eq : (box27686_19_gram991_left.bind (run row27686Orientation.signs 23 0x409884a7a4879083807387a140818731903184909840819391738173408184a0849091749783a073807387a1a471)) = box27686_19_gram992_run0 := by decide +kernel

private theorem box27686_19_gram992_run : box27686_19_gram991_left.bind (run row27686Orientation.signs 23 0x409884a7a4879083807387a140818731903184909840819391738173408184a0849091749783a073807387a1a471) = box27686_19_gram992_run0 :=
  box27686_19_gram992_run0_eq

def box27686_19_gram992 : Tree 12 := .close 23 0x409884a7a4879083807387a140818731903184909840819391738173408184a0849091749783a073807387a1a471
private theorem box27686_19_gram992_checked : box27686_19_gram992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram991_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram992_run (by decide +kernel)

private def box27686_19_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram991_right.bind (run row27686Orientation.signs 14 0xa27121a076536372a27121a0a051503132705371a271765175a1a471))).map Grid.toRows)
private def box27686_19_gram993_run0 : Option (Grid 12) := box27686_19_gram993_run0Rows.map Grid.ofRows
private theorem box27686_19_gram993_run0_eq : (box27686_19_gram991_right.bind (run row27686Orientation.signs 14 0xa27121a076536372a27121a0a051503132705371a271765175a1a471)) = box27686_19_gram993_run0 := by decide +kernel

private theorem box27686_19_gram993_run : box27686_19_gram991_right.bind (run row27686Orientation.signs 14 0xa27121a076536372a27121a0a051503132705371a271765175a1a471) = box27686_19_gram993_run0 :=
  box27686_19_gram993_run0_eq

private def box27686_19_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram993_run0 0 0 3 7 (106379365111458) false).map Grid.toRows)
private def box27686_19_gram993_left : Option (Grid 12) := box27686_19_gram993_leftRows.map Grid.ofRows
private theorem box27686_19_gram993_left_eq : splitChild? row27686Orientation.signs box27686_19_gram993_run0 0 0 3 7 (106379365111458) false = box27686_19_gram993_left := by decide +kernel

private def box27686_19_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram993_run0 0 0 3 7 (106379365111458) true).map Grid.toRows)
private def box27686_19_gram993_right : Option (Grid 12) := box27686_19_gram993_rightRows.map Grid.ofRows
private theorem box27686_19_gram993_right_eq : splitChild? row27686Orientation.signs box27686_19_gram993_run0 0 0 3 7 (106379365111458) true = box27686_19_gram993_right := by decide +kernel

private def box27686_19_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram993_left.bind (run row27686Orientation.signs 32 0x52b6b2818271873121a0b198b597b19791748193978382739173817387a1b781957197318731b1849174b79381939783b1839173817387a19840b3989174819397838173807387a19840917484938193978352738173914387a1403184a0327043a7849381939143a371537143717031))).map Grid.toRows)
private def box27686_19_gram994_run0 : Option (Grid 12) := box27686_19_gram994_run0Rows.map Grid.ofRows
private theorem box27686_19_gram994_run0_eq : (box27686_19_gram993_left.bind (run row27686Orientation.signs 32 0x52b6b2818271873121a0b198b597b19791748193978382739173817387a1b781957197318731b1849174b79381939783b1839173817387a19840b3989174819397838173807387a19840917484938193978352738173914387a1403184a0327043a7849381939143a371537143717031)) = box27686_19_gram994_run0 := by decide +kernel

private def box27686_19_gram994_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram994_run0.bind (run row27686Orientation.signs 24 0x52b6b2818271873121a0b198b597b19791748193978382739173817387a1b781957197318731b1849174b79381939783))).map Grid.toRows)
private def box27686_19_gram994_run32 : Option (Grid 12) := box27686_19_gram994_run32Rows.map Grid.ofRows
private theorem box27686_19_gram994_run32_eq : (box27686_19_gram994_run0.bind (run row27686Orientation.signs 24 0x52b6b2818271873121a0b198b597b19791748193978382739173817387a1b781957197318731b1849174b79381939783)) = box27686_19_gram994_run32 := by decide +kernel

private theorem box27686_19_gram994_run : box27686_19_gram993_left.bind (run row27686Orientation.signs 56 0x52b6b2818271873121a0b198b597b19791748193978382739173817387a1b781957197318731b1849174b79381939783b1839173817387a19840b3989174819397838173807387a19840917484938193978352738173914387a1403184a0327043a7849381939143a371537143717031) = box27686_19_gram994_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x52b6b2818271873121a0b198b597b19791748193978382739173817387a1b781957197318731b1849174b79381939783b1839173817387a19840b3989174819397838173807387a19840917484938193978352738173914387a1403184a0327043a7849381939143a371537143717031 box27686_19_gram994_run0_eq (box27686_19_gram994_run32_eq)

def box27686_19_gram994 : Tree 12 := .close 56 0x52b6b2818271873121a0b198b597b19791748193978382739173817387a1b781957197318731b1849174b79381939783b1839173817387a19840b3989174819397838173807387a19840917484938193978352738173914387a1403184a0327043a7849381939143a371537143717031
private theorem box27686_19_gram994_checked : box27686_19_gram994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram993_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram994_run (by decide +kernel)

private def box27686_19_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram993_right.bind (run row27686Orientation.signs 32 0x98b69675867597838573975387a195717621984096b861a59174a621862184a082a021a08490984061a597838173807387a1a2718731a62184a021a09840849381939143615252a1a271403184a021a0849043a752738173a073807376536372a371537132717031))).map Grid.toRows)
private def box27686_19_gram995_run0 : Option (Grid 12) := box27686_19_gram995_run0Rows.map Grid.ofRows
private theorem box27686_19_gram995_run0_eq : (box27686_19_gram993_right.bind (run row27686Orientation.signs 32 0x98b69675867597838573975387a195717621984096b861a59174a621862184a082a021a08490984061a597838173807387a1a2718731a62184a021a09840849381939143615252a1a271403184a021a0849043a752738173a073807376536372a371537132717031)) = box27686_19_gram995_run0 := by decide +kernel

private def box27686_19_gram995_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram995_run0.bind (run row27686Orientation.signs 20 0x98b69675867597838573975387a195717621984096b861a59174a621862184a082a021a084909840))).map Grid.toRows)
private def box27686_19_gram995_run32 : Option (Grid 12) := box27686_19_gram995_run32Rows.map Grid.ofRows
private theorem box27686_19_gram995_run32_eq : (box27686_19_gram995_run0.bind (run row27686Orientation.signs 20 0x98b69675867597838573975387a195717621984096b861a59174a621862184a082a021a084909840)) = box27686_19_gram995_run32 := by decide +kernel

private theorem box27686_19_gram995_run : box27686_19_gram993_right.bind (run row27686Orientation.signs 52 0x98b69675867597838573975387a195717621984096b861a59174a621862184a082a021a08490984061a597838173807387a1a2718731a62184a021a09840849381939143615252a1a271403184a021a0849043a752738173a073807376536372a371537132717031) = box27686_19_gram995_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x98b69675867597838573975387a195717621984096b861a59174a621862184a082a021a08490984061a597838173807387a1a2718731a62184a021a09840849381939143615252a1a271403184a021a0849043a752738173a073807376536372a371537132717031 box27686_19_gram995_run0_eq (box27686_19_gram995_run32_eq)

def box27686_19_gram995 : Tree 12 := .close 52 0x98b69675867597838573975387a195717621984096b861a59174a621862184a082a021a08490984061a597838173807387a1a2718731a62184a021a09840849381939143615252a1a271403184a021a0849043a752738173a073807376536372a371537132717031
private theorem box27686_19_gram995_checked : box27686_19_gram995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram993_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram995_run (by decide +kernel)

def box27686_19_gram993 : Tree 12 := .split 14 0xa27121a076536372a27121a0a051503132705371a271765175a1a471 3 7 (106379365111458) box27686_19_gram994 box27686_19_gram995
private theorem box27686_19_gram993_checked : box27686_19_gram993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram991_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram993_run box27686_19_gram993_left_eq box27686_19_gram993_right_eq box27686_19_gram994_checked box27686_19_gram995_checked

def box27686_19_gram991 : Tree 12 := .split 8 0x98302130807387a187a3a37187317031 1 10 (104195473702612) box27686_19_gram992 box27686_19_gram993
private theorem box27686_19_gram991_checked : box27686_19_gram991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram989_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram991_run box27686_19_gram991_left_eq box27686_19_gram991_right_eq box27686_19_gram992_checked box27686_19_gram993_checked

def box27686_19_gram989 : Tree 12 := .split 6 0xa051a941a2735073a3713271 1 7 (-58290243255845) box27686_19_gram990 box27686_19_gram991
private theorem box27686_19_gram989_checked : box27686_19_gram989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram983_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram989_run box27686_19_gram989_left_eq box27686_19_gram989_right_eq box27686_19_gram990_checked box27686_19_gram991_checked

def box27686_19_gram983 : Tree 12 := .split 2 0x75a1a471 3 7 (100432137046965) box27686_19_gram984 box27686_19_gram989
private theorem box27686_19_gram983_checked : box27686_19_gram983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram981_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram983_run box27686_19_gram983_left_eq box27686_19_gram983_right_eq box27686_19_gram984_checked box27686_19_gram989_checked

def box27686_19_gram981 : Tree 12 := .split 1 0x7031 1 10 (92719166090920) box27686_19_gram982 box27686_19_gram983
theorem box27686_19_gram981_checked : box27686_19_gram981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram980_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram981_run box27686_19_gram981_left_eq box27686_19_gram981_right_eq box27686_19_gram982_checked box27686_19_gram983_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1360_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_25_gram1376_run0 : Option (Grid 12) := box27686_25_gram1376_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1376_run0_eq : (box27686_25_gram1360_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_25_gram1376_run0 := by decide +kernel

private theorem box27686_25_gram1376_run : box27686_25_gram1360_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_25_gram1376_run0 :=
  box27686_25_gram1376_run0_eq

private def box27686_25_gram1376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1376_run0 0 0 1 7 (-38475957199676) false).map Grid.toRows)
private def box27686_25_gram1376_left : Option (Grid 12) := box27686_25_gram1376_leftRows.map Grid.ofRows
private theorem box27686_25_gram1376_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1376_run0 0 0 1 7 (-38475957199676) false = box27686_25_gram1376_left := by decide +kernel

private def box27686_25_gram1376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1376_run0 0 0 1 7 (-38475957199676) true).map Grid.toRows)
private def box27686_25_gram1376_right : Option (Grid 12) := box27686_25_gram1376_rightRows.map Grid.ofRows
private theorem box27686_25_gram1376_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1376_run0 0 0 1 7 (-38475957199676) true = box27686_25_gram1376_right := by decide +kernel

private def box27686_25_gram1377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1376_left.bind (run row27686Orientation.signs 32 0xb398917481939783917381739840b7949174978387a1847181938173807387a1917481939783817387a184a191748193978387a191748193978387a191748193978387a191748193978387a1917481939783847387a1403191748493819397832173914343713270983043a7807387a1a471a3717031))).map Grid.toRows)
private def box27686_25_gram1377_run0 : Option (Grid 12) := box27686_25_gram1377_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1377_run0_eq : (box27686_25_gram1376_left.bind (run row27686Orientation.signs 32 0xb398917481939783917381739840b7949174978387a1847181938173807387a1917481939783817387a184a191748193978387a191748193978387a191748193978387a191748193978387a1917481939783847387a1403191748493819397832173914343713270983043a7807387a1a471a3717031)) = box27686_25_gram1377_run0 := by decide +kernel

private def box27686_25_gram1377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1377_run0.bind (run row27686Orientation.signs 27 0xb398917481939783917381739840b7949174978387a1847181938173807387a1917481939783817387a184a191748193978387a19174))).map Grid.toRows)
private def box27686_25_gram1377_run32 : Option (Grid 12) := box27686_25_gram1377_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1377_run32_eq : (box27686_25_gram1377_run0.bind (run row27686Orientation.signs 27 0xb398917481939783917381739840b7949174978387a1847181938173807387a1917481939783817387a184a191748193978387a19174)) = box27686_25_gram1377_run32 := by decide +kernel

private theorem box27686_25_gram1377_run : box27686_25_gram1376_left.bind (run row27686Orientation.signs 59 0xb398917481939783917381739840b7949174978387a1847181938173807387a1917481939783817387a184a191748193978387a191748193978387a191748193978387a191748193978387a1917481939783847387a1403191748493819397832173914343713270983043a7807387a1a471a3717031) = box27686_25_gram1377_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xb398917481939783917381739840b7949174978387a1847181938173807387a1917481939783817387a184a191748193978387a191748193978387a191748193978387a191748193978387a1917481939783847387a1403191748493819397832173914343713270983043a7807387a1a471a3717031 box27686_25_gram1377_run0_eq (box27686_25_gram1377_run32_eq)

private def box27686_25_gram1377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1377_run32 0 0 1 10 (83839848594065) false).map Grid.toRows)
private def box27686_25_gram1377_left : Option (Grid 12) := box27686_25_gram1377_leftRows.map Grid.ofRows
private theorem box27686_25_gram1377_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1377_run32 0 0 1 10 (83839848594065) false = box27686_25_gram1377_left := by decide +kernel

private def box27686_25_gram1377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1377_run32 0 0 1 10 (83839848594065) true).map Grid.toRows)
private def box27686_25_gram1377_right : Option (Grid 12) := box27686_25_gram1377_rightRows.map Grid.ofRows
private theorem box27686_25_gram1377_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1377_run32 0 0 1 10 (83839848594065) true = box27686_25_gram1377_right := by decide +kernel

private def box27686_25_gram1378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1377_left.bind (run row27686Orientation.signs 32 0x715275a152b6b2657194917497839183527381732173b56287a1b28187313270b198b597b297b19791748193978391838273817387a1b7817081957195419731873192a09840b198b197a974917481939783918352738173807387a1b781a08140818471547153719731903184909840b184917481939783b1839183a2738173a073807387a175a184a1a47190318490))).map Grid.toRows)
private def box27686_25_gram1378_run0 : Option (Grid 12) := box27686_25_gram1378_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1378_run0_eq : (box27686_25_gram1377_left.bind (run row27686Orientation.signs 32 0x715275a152b6b2657194917497839183527381732173b56287a1b28187313270b198b597b297b19791748193978391838273817387a1b7817081957195419731873192a09840b198b197a974917481939783918352738173807387a1b781a08140818471547153719731903184909840b184917481939783b1839183a2738173a073807387a175a184a1a47190318490)) = box27686_25_gram1378_run0 := by decide +kernel

private def box27686_25_gram1378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1378_run0.bind (run row27686Orientation.signs 32 0x715275a152b6b2657194917497839183527381732173b56287a1b28187313270b198b597b297b19791748193978391838273817387a1b7817081957195419731873192a09840b198b197a97491748193))).map Grid.toRows)
private def box27686_25_gram1378_run32 : Option (Grid 12) := box27686_25_gram1378_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1378_run32_eq : (box27686_25_gram1378_run0.bind (run row27686Orientation.signs 32 0x715275a152b6b2657194917497839183527381732173b56287a1b28187313270b198b597b297b19791748193978391838273817387a1b7817081957195419731873192a09840b198b197a97491748193)) = box27686_25_gram1378_run32 := by decide +kernel

private def box27686_25_gram1378_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1378_run32.bind (run row27686Orientation.signs 8 0x715275a152b6b2657194917497839183))).map Grid.toRows)
private def box27686_25_gram1378_run64 : Option (Grid 12) := box27686_25_gram1378_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1378_run64_eq : (box27686_25_gram1378_run32.bind (run row27686Orientation.signs 8 0x715275a152b6b2657194917497839183)) = box27686_25_gram1378_run64 := by decide +kernel

private theorem box27686_25_gram1378_run : box27686_25_gram1377_left.bind (run row27686Orientation.signs 72 0x715275a152b6b2657194917497839183527381732173b56287a1b28187313270b198b597b297b19791748193978391838273817387a1b7817081957195419731873192a09840b198b197a974917481939783918352738173807387a1b781a08140818471547153719731903184909840b184917481939783b1839183a2738173a073807387a175a184a1a47190318490) = box27686_25_gram1378_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x715275a152b6b2657194917497839183527381732173b56287a1b28187313270b198b597b297b19791748193978391838273817387a1b7817081957195419731873192a09840b198b197a974917481939783918352738173807387a1b781a08140818471547153719731903184909840b184917481939783b1839183a2738173a073807387a175a184a1a47190318490 box27686_25_gram1378_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x715275a152b6b2657194917497839183527381732173b56287a1b28187313270b198b597b297b19791748193978391838273817387a1b7817081957195419731873192a09840b198b197a97491748193 box27686_25_gram1378_run32_eq (box27686_25_gram1378_run64_eq))

def box27686_25_gram1378 : Tree 12 := .close 72 0x715275a152b6b2657194917497839183527381732173b56287a1b28187313270b198b597b297b19791748193978391838273817387a1b7817081957195419731873192a09840b198b197a974917481939783918352738173807387a1b781a08140818471547153719731903184909840b184917481939783b1839183a2738173a073807387a175a184a1a47190318490
private theorem box27686_25_gram1378_checked : box27686_25_gram1378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1377_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1378_run (by decide +kernel)

private def box27686_25_gram1379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1377_right.bind (run row27686Orientation.signs 32 0xb1849174819397839173817387a1408184719031849091748193978391738173807387a1817387a191748193978387a154719031917481939783b183817387a175a1))).map Grid.toRows)
private def box27686_25_gram1379_run0 : Option (Grid 12) := box27686_25_gram1379_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1379_run0_eq : (box27686_25_gram1377_right.bind (run row27686Orientation.signs 32 0xb1849174819397839173817387a1408184719031849091748193978391738173807387a1817387a191748193978387a154719031917481939783b183817387a175a1)) = box27686_25_gram1379_run0 := by decide +kernel

private def box27686_25_gram1379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1379_run0.bind (run row27686Orientation.signs 1 0xb184))).map Grid.toRows)
private def box27686_25_gram1379_run32 : Option (Grid 12) := box27686_25_gram1379_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1379_run32_eq : (box27686_25_gram1379_run0.bind (run row27686Orientation.signs 1 0xb184)) = box27686_25_gram1379_run32 := by decide +kernel

private theorem box27686_25_gram1379_run : box27686_25_gram1377_right.bind (run row27686Orientation.signs 33 0xb1849174819397839173817387a1408184719031849091748193978391738173807387a1817387a191748193978387a154719031917481939783b183817387a175a1) = box27686_25_gram1379_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb1849174819397839173817387a1408184719031849091748193978391738173807387a1817387a191748193978387a154719031917481939783b183817387a175a1 box27686_25_gram1379_run0_eq (box27686_25_gram1379_run32_eq)

private def box27686_25_gram1379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1379_run32 0 0 3 7 (84620895400745) false).map Grid.toRows)
private def box27686_25_gram1379_left : Option (Grid 12) := box27686_25_gram1379_leftRows.map Grid.ofRows
private theorem box27686_25_gram1379_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1379_run32 0 0 3 7 (84620895400745) false = box27686_25_gram1379_left := by decide +kernel

private def box27686_25_gram1379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1379_run32 0 0 3 7 (84620895400745) true).map Grid.toRows)
private def box27686_25_gram1379_right : Option (Grid 12) := box27686_25_gram1379_rightRows.map Grid.ofRows
private theorem box27686_25_gram1379_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1379_run32 0 0 3 7 (84620895400745) true = box27686_25_gram1379_right := by decide +kernel

private def box27686_25_gram1380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1379_left.bind (run row27686Orientation.signs 32 0x52b6b265b562b281b198b597b297b1979174819397838273527391738173217387a1b78195719541973192a032709840b198b197b184a97491748193a9839783a27391738173a073807387a1b78140818471a37153719031703184909840))).map Grid.toRows)
private def box27686_25_gram1380_run0 : Option (Grid 12) := box27686_25_gram1380_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1380_run0_eq : (box27686_25_gram1379_left.bind (run row27686Orientation.signs 32 0x52b6b265b562b281b198b597b297b1979174819397838273527391738173217387a1b78195719541973192a032709840b198b197b184a97491748193a9839783a27391738173a073807387a1b78140818471a37153719031703184909840)) = box27686_25_gram1380_run0 := by decide +kernel

private def box27686_25_gram1380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1380_run0.bind (run row27686Orientation.signs 15 0x52b6b265b562b281b198b597b297b1979174819397838273527391738173))).map Grid.toRows)
private def box27686_25_gram1380_run32 : Option (Grid 12) := box27686_25_gram1380_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1380_run32_eq : (box27686_25_gram1380_run0.bind (run row27686Orientation.signs 15 0x52b6b265b562b281b198b597b297b1979174819397838273527391738173)) = box27686_25_gram1380_run32 := by decide +kernel

private theorem box27686_25_gram1380_run : box27686_25_gram1379_left.bind (run row27686Orientation.signs 47 0x52b6b265b562b281b198b597b297b1979174819397838273527391738173217387a1b78195719541973192a032709840b198b197b184a97491748193a9839783a27391738173a073807387a1b78140818471a37153719031703184909840) = box27686_25_gram1380_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x52b6b265b562b281b198b597b297b1979174819397838273527391738173217387a1b78195719541973192a032709840b198b197b184a97491748193a9839783a27391738173a073807387a1b78140818471a37153719031703184909840 box27686_25_gram1380_run0_eq (box27686_25_gram1380_run32_eq)

def box27686_25_gram1380 : Tree 12 := .close 47 0x52b6b265b562b281b198b597b297b1979174819397838273527391738173217387a1b78195719541973192a032709840b198b197b184a97491748193a9839783a27391738173a073807387a1b78140818471a37153719031703184909840
private theorem box27686_25_gram1380_checked : box27686_25_gram1380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1379_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1380_run (by decide +kernel)

private def box27686_25_gram1381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1379_right.bind (run row27686Orientation.signs 32 0x52b6b265b562b281b198b597b297b19781939783827352739173217387a1b7819571954153419731873192a032709840b198b197b184a9749174a9839783a27391738173a073807387a1b78170319840))).map Grid.toRows)
private def box27686_25_gram1381_run0 : Option (Grid 12) := box27686_25_gram1381_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1381_run0_eq : (box27686_25_gram1379_right.bind (run row27686Orientation.signs 32 0x52b6b265b562b281b198b597b297b19781939783827352739173217387a1b7819571954153419731873192a032709840b198b197b184a9749174a9839783a27391738173a073807387a1b78170319840)) = box27686_25_gram1381_run0 := by decide +kernel

private def box27686_25_gram1381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1381_run0.bind (run row27686Orientation.signs 8 0x52b6b265b562b281b198b597b297b197))).map Grid.toRows)
private def box27686_25_gram1381_run32 : Option (Grid 12) := box27686_25_gram1381_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1381_run32_eq : (box27686_25_gram1381_run0.bind (run row27686Orientation.signs 8 0x52b6b265b562b281b198b597b297b197)) = box27686_25_gram1381_run32 := by decide +kernel

private theorem box27686_25_gram1381_run : box27686_25_gram1379_right.bind (run row27686Orientation.signs 40 0x52b6b265b562b281b198b597b297b19781939783827352739173217387a1b7819571954153419731873192a032709840b198b197b184a9749174a9839783a27391738173a073807387a1b78170319840) = box27686_25_gram1381_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b265b562b281b198b597b297b19781939783827352739173217387a1b7819571954153419731873192a032709840b198b197b184a9749174a9839783a27391738173a073807387a1b78170319840 box27686_25_gram1381_run0_eq (box27686_25_gram1381_run32_eq)

def box27686_25_gram1381 : Tree 12 := .close 40 0x52b6b265b562b281b198b597b297b19781939783827352739173217387a1b7819571954153419731873192a032709840b198b197b184a9749174a9839783a27391738173a073807387a1b78170319840
private theorem box27686_25_gram1381_checked : box27686_25_gram1381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1379_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1381_run (by decide +kernel)

def box27686_25_gram1379 : Tree 12 := .split 33 0xb1849174819397839173817387a1408184719031849091748193978391738173807387a1817387a191748193978387a154719031917481939783b183817387a175a1 3 7 (84620895400745) box27686_25_gram1380 box27686_25_gram1381
private theorem box27686_25_gram1379_checked : box27686_25_gram1379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1377_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1379_run box27686_25_gram1379_left_eq box27686_25_gram1379_right_eq box27686_25_gram1380_checked box27686_25_gram1381_checked

def box27686_25_gram1377 : Tree 12 := .split 59 0xb398917481939783917381739840b7949174978387a1847181938173807387a1917481939783817387a184a191748193978387a191748193978387a191748193978387a191748193978387a1917481939783847387a1403191748493819397832173914343713270983043a7807387a1a471a3717031 1 10 (83839848594065) box27686_25_gram1378 box27686_25_gram1379
private theorem box27686_25_gram1377_checked : box27686_25_gram1377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1376_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1377_run box27686_25_gram1377_left_eq box27686_25_gram1377_right_eq box27686_25_gram1378_checked box27686_25_gram1379_checked

private def box27686_25_gram1382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1376_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_25_gram1382_run0 : Option (Grid 12) := box27686_25_gram1382_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1382_run0_eq : (box27686_25_gram1376_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_25_gram1382_run0 := by decide +kernel

private theorem box27686_25_gram1382_run : box27686_25_gram1376_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_25_gram1382_run0 :=
  box27686_25_gram1382_run0_eq

private def box27686_25_gram1382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1382_run0 0 0 1 10 (83839848594065) false).map Grid.toRows)
private def box27686_25_gram1382_left : Option (Grid 12) := box27686_25_gram1382_leftRows.map Grid.ofRows
private theorem box27686_25_gram1382_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1382_run0 0 0 1 10 (83839848594065) false = box27686_25_gram1382_left := by decide +kernel

private def box27686_25_gram1382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1382_run0 0 0 1 10 (83839848594065) true).map Grid.toRows)
private def box27686_25_gram1382_right : Option (Grid 12) := box27686_25_gram1382_rightRows.map Grid.ofRows
private theorem box27686_25_gram1382_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1382_run0 0 0 1 10 (83839848594065) true = box27686_25_gram1382_right := by decide +kernel

private def box27686_25_gram1383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1382_left.bind (run row27686Orientation.signs 6 0x765363727653637275a1a471))).map Grid.toRows)
private def box27686_25_gram1383_run0 : Option (Grid 12) := box27686_25_gram1383_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1383_run0_eq : (box27686_25_gram1382_left.bind (run row27686Orientation.signs 6 0x765363727653637275a1a471)) = box27686_25_gram1383_run0 := by decide +kernel

private theorem box27686_25_gram1383_run : box27686_25_gram1382_left.bind (run row27686Orientation.signs 6 0x765363727653637275a1a471) = box27686_25_gram1383_run0 :=
  box27686_25_gram1383_run0_eq

private def box27686_25_gram1383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1383_run0 0 0 3 7 (84620895400745) false).map Grid.toRows)
private def box27686_25_gram1383_left : Option (Grid 12) := box27686_25_gram1383_leftRows.map Grid.ofRows
private theorem box27686_25_gram1383_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1383_run0 0 0 3 7 (84620895400745) false = box27686_25_gram1383_left := by decide +kernel

private def box27686_25_gram1383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1383_run0 0 0 3 7 (84620895400745) true).map Grid.toRows)
private def box27686_25_gram1383_right : Option (Grid 12) := box27686_25_gram1383_rightRows.map Grid.ofRows
private theorem box27686_25_gram1383_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1383_run0 0 0 3 7 (84620895400745) true = box27686_25_gram1383_right := by decide +kernel

private def box27686_25_gram1384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1383_left.bind (run row27686Orientation.signs 28 0x9783817387a1817387a1817387a1817387a1817387a1983061a584735273817321738073a6537653635287a1327043a75273a37153717031))).map Grid.toRows)
private def box27686_25_gram1384_run0 : Option (Grid 12) := box27686_25_gram1384_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1384_run0_eq : (box27686_25_gram1383_left.bind (run row27686Orientation.signs 28 0x9783817387a1817387a1817387a1817387a1817387a1983061a584735273817321738073a6537653635287a1327043a75273a37153717031)) = box27686_25_gram1384_run0 := by decide +kernel

private theorem box27686_25_gram1384_run : box27686_25_gram1383_left.bind (run row27686Orientation.signs 28 0x9783817387a1817387a1817387a1817387a1817387a1983061a584735273817321738073a6537653635287a1327043a75273a37153717031) = box27686_25_gram1384_run0 :=
  box27686_25_gram1384_run0_eq

private def box27686_25_gram1384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1384_run0 0 0 1 7 (-32805470775377) false).map Grid.toRows)
private def box27686_25_gram1384_left : Option (Grid 12) := box27686_25_gram1384_leftRows.map Grid.ofRows
private theorem box27686_25_gram1384_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1384_run0 0 0 1 7 (-32805470775377) false = box27686_25_gram1384_left := by decide +kernel

private def box27686_25_gram1384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1384_run0 0 0 1 7 (-32805470775377) true).map Grid.toRows)
private def box27686_25_gram1384_right : Option (Grid 12) := box27686_25_gram1384_rightRows.map Grid.ofRows
private theorem box27686_25_gram1384_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1384_run0 0 0 1 7 (-32805470775377) true = box27686_25_gram1384_right := by decide +kernel

private def box27686_25_gram1385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1384_left.bind (run row27686Orientation.signs 32 0x768086b996b896a56084a974849386738073a6539843635287a184716471637153714371954140317621327043a764a561a5a68561759174a983978385735273917381732173a6536072635287a175a184a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_25_gram1385_run0 : Option (Grid 12) := box27686_25_gram1385_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1385_run0_eq : (box27686_25_gram1384_left.bind (run row27686Orientation.signs 32 0x768086b996b896a56084a974849386738073a6539843635287a184716471637153714371954140317621327043a764a561a5a68561759174a983978385735273917381732173a6536072635287a175a184a1a4715471a371537143717031)) = box27686_25_gram1385_run0 := by decide +kernel

private def box27686_25_gram1385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1385_run0.bind (run row27686Orientation.signs 15 0x768086b996b896a56084a974849386738073a6539843635287a184716471))).map Grid.toRows)
private def box27686_25_gram1385_run32 : Option (Grid 12) := box27686_25_gram1385_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1385_run32_eq : (box27686_25_gram1385_run0.bind (run row27686Orientation.signs 15 0x768086b996b896a56084a974849386738073a6539843635287a184716471)) = box27686_25_gram1385_run32 := by decide +kernel

private theorem box27686_25_gram1385_run : box27686_25_gram1384_left.bind (run row27686Orientation.signs 47 0x768086b996b896a56084a974849386738073a6539843635287a184716471637153714371954140317621327043a764a561a5a68561759174a983978385735273917381732173a6536072635287a175a184a1a4715471a371537143717031) = box27686_25_gram1385_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x768086b996b896a56084a974849386738073a6539843635287a184716471637153714371954140317621327043a764a561a5a68561759174a983978385735273917381732173a6536072635287a175a184a1a4715471a371537143717031 box27686_25_gram1385_run0_eq (box27686_25_gram1385_run32_eq)

def box27686_25_gram1385 : Tree 12 := .close 47 0x768086b996b896a56084a974849386738073a6539843635287a184716471637153714371954140317621327043a764a561a5a68561759174a983978385735273917381732173a6536072635287a175a184a1a4715471a371537143717031
private theorem box27686_25_gram1385_checked : box27686_25_gram1385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1384_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1385_run (by decide +kernel)

private def box27686_25_gram1386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1384_right.bind (run row27686Orientation.signs 32 0x4098908798b68673807396536352763284a19671954196b863a85286a685617597838573827352738173a6539143635287a18671547153717621327098406175527381732173807387a175a184a1a471a37153714371407170317621))).map Grid.toRows)
private def box27686_25_gram1386_run0 : Option (Grid 12) := box27686_25_gram1386_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1386_run0_eq : (box27686_25_gram1384_right.bind (run row27686Orientation.signs 32 0x4098908798b68673807396536352763284a19671954196b863a85286a685617597838573827352738173a6539143635287a18671547153717621327098406175527381732173807387a175a184a1a471a37153714371407170317621)) = box27686_25_gram1386_run0 := by decide +kernel

private def box27686_25_gram1386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1386_run0.bind (run row27686Orientation.signs 14 0x4098908798b68673807396536352763284a19671954196b863a85286))).map Grid.toRows)
private def box27686_25_gram1386_run32 : Option (Grid 12) := box27686_25_gram1386_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1386_run32_eq : (box27686_25_gram1386_run0.bind (run row27686Orientation.signs 14 0x4098908798b68673807396536352763284a19671954196b863a85286)) = box27686_25_gram1386_run32 := by decide +kernel

private theorem box27686_25_gram1386_run : box27686_25_gram1384_right.bind (run row27686Orientation.signs 46 0x4098908798b68673807396536352763284a19671954196b863a85286a685617597838573827352738173a6539143635287a18671547153717621327098406175527381732173807387a175a184a1a471a37153714371407170317621) = box27686_25_gram1386_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x4098908798b68673807396536352763284a19671954196b863a85286a685617597838573827352738173a6539143635287a18671547153717621327098406175527381732173807387a175a184a1a471a37153714371407170317621 box27686_25_gram1386_run0_eq (box27686_25_gram1386_run32_eq)

def box27686_25_gram1386 : Tree 12 := .close 46 0x4098908798b68673807396536352763284a19671954196b863a85286a685617597838573827352738173a6539143635287a18671547153717621327098406175527381732173807387a175a184a1a471a37153714371407170317621
private theorem box27686_25_gram1386_checked : box27686_25_gram1386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1384_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1386_run (by decide +kernel)

def box27686_25_gram1384 : Tree 12 := .split 28 0x9783817387a1817387a1817387a1817387a1817387a1983061a584735273817321738073a6537653635287a1327043a75273a37153717031 1 7 (-32805470775377) box27686_25_gram1385 box27686_25_gram1386
private theorem box27686_25_gram1384_checked : box27686_25_gram1384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1383_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1384_run box27686_25_gram1384_left_eq box27686_25_gram1384_right_eq box27686_25_gram1385_checked box27686_25_gram1386_checked

private def box27686_25_gram1387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1383_right.bind (run row27686Orientation.signs 16 0x817387a161a581732173a6537653635287a1327052736372a371537170313270))).map Grid.toRows)
private def box27686_25_gram1387_run0 : Option (Grid 12) := box27686_25_gram1387_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1387_run0_eq : (box27686_25_gram1383_right.bind (run row27686Orientation.signs 16 0x817387a161a581732173a6537653635287a1327052736372a371537170313270)) = box27686_25_gram1387_run0 := by decide +kernel

private theorem box27686_25_gram1387_run : box27686_25_gram1383_right.bind (run row27686Orientation.signs 16 0x817387a161a581732173a6537653635287a1327052736372a371537170313270) = box27686_25_gram1387_run0 :=
  box27686_25_gram1387_run0_eq

private def box27686_25_gram1387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1387_run0 0 0 1 7 (-32805470775377) false).map Grid.toRows)
private def box27686_25_gram1387_left : Option (Grid 12) := box27686_25_gram1387_leftRows.map Grid.ofRows
private theorem box27686_25_gram1387_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1387_run0 0 0 1 7 (-32805470775377) false = box27686_25_gram1387_left := by decide +kernel

private def box27686_25_gram1387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1387_run0 0 0 1 7 (-32805470775377) true).map Grid.toRows)
private def box27686_25_gram1387_right : Option (Grid 12) := box27686_25_gram1387_rightRows.map Grid.ofRows
private theorem box27686_25_gram1387_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1387_run0 0 0 1 7 (-32805470775377) true = box27686_25_gram1387_right := by decide +kernel

private def box27686_25_gram1388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1387_left.bind (run row27686Orientation.signs 32 0x98b696759753984386719541762184a096b8617591748493819397838673217391436352763287a1547163714371403163703270983043a7617552738173a0738073607287a175a1a47170317621))).map Grid.toRows)
private def box27686_25_gram1388_run0 : Option (Grid 12) := box27686_25_gram1388_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1388_run0_eq : (box27686_25_gram1387_left.bind (run row27686Orientation.signs 32 0x98b696759753984386719541762184a096b8617591748493819397838673217391436352763287a1547163714371403163703270983043a7617552738173a0738073607287a175a1a47170317621)) = box27686_25_gram1388_run0 := by decide +kernel

private def box27686_25_gram1388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1388_run0.bind (run row27686Orientation.signs 7 0x98b6967597539843867195417621))).map Grid.toRows)
private def box27686_25_gram1388_run32 : Option (Grid 12) := box27686_25_gram1388_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1388_run32_eq : (box27686_25_gram1388_run0.bind (run row27686Orientation.signs 7 0x98b6967597539843867195417621)) = box27686_25_gram1388_run32 := by decide +kernel

private theorem box27686_25_gram1388_run : box27686_25_gram1387_left.bind (run row27686Orientation.signs 39 0x98b696759753984386719541762184a096b8617591748493819397838673217391436352763287a1547163714371403163703270983043a7617552738173a0738073607287a175a1a47170317621) = box27686_25_gram1388_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b696759753984386719541762184a096b8617591748493819397838673217391436352763287a1547163714371403163703270983043a7617552738173a0738073607287a175a1a47170317621 box27686_25_gram1388_run0_eq (box27686_25_gram1388_run32_eq)

def box27686_25_gram1388 : Tree 12 := .close 39 0x98b696759753984386719541762184a096b8617591748493819397838673217391436352763287a1547163714371403163703270983043a7617552738173a0738073607287a175a1a47170317621
private theorem box27686_25_gram1388_checked : box27686_25_gram1388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1387_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1388_run (by decide +kernel)

private def box27686_25_gram1389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1387_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967597838673635287a195417621983096b863a85286a6856175867385738273817321738073a65391436352763287a154716371537163703270983043a76175527381738073607287a175a1a3715371437170317621))).map Grid.toRows)
private def box27686_25_gram1389_run0 : Option (Grid 12) := box27686_25_gram1389_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1389_run0_eq : (box27686_25_gram1387_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967597838673635287a195417621983096b863a85286a6856175867385738273817321738073a65391436352763287a154716371537163703270983043a76175527381738073607287a175a1a3715371437170317621)) = box27686_25_gram1389_run0 := by decide +kernel

private def box27686_25_gram1389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1389_run0.bind (run row27686Orientation.signs 14 0x86b996b898b6967597838673635287a195417621983096b863a85286))).map Grid.toRows)
private def box27686_25_gram1389_run32 : Option (Grid 12) := box27686_25_gram1389_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1389_run32_eq : (box27686_25_gram1389_run0.bind (run row27686Orientation.signs 14 0x86b996b898b6967597838673635287a195417621983096b863a85286)) = box27686_25_gram1389_run32 := by decide +kernel

private theorem box27686_25_gram1389_run : box27686_25_gram1387_right.bind (run row27686Orientation.signs 46 0x86b996b898b6967597838673635287a195417621983096b863a85286a6856175867385738273817321738073a65391436352763287a154716371537163703270983043a76175527381738073607287a175a1a3715371437170317621) = box27686_25_gram1389_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x86b996b898b6967597838673635287a195417621983096b863a85286a6856175867385738273817321738073a65391436352763287a154716371537163703270983043a76175527381738073607287a175a1a3715371437170317621 box27686_25_gram1389_run0_eq (box27686_25_gram1389_run32_eq)

def box27686_25_gram1389 : Tree 12 := .close 46 0x86b996b898b6967597838673635287a195417621983096b863a85286a6856175867385738273817321738073a65391436352763287a154716371537163703270983043a76175527381738073607287a175a1a3715371437170317621
private theorem box27686_25_gram1389_checked : box27686_25_gram1389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1387_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1389_run (by decide +kernel)

def box27686_25_gram1387 : Tree 12 := .split 16 0x817387a161a581732173a6537653635287a1327052736372a371537170313270 1 7 (-32805470775377) box27686_25_gram1388 box27686_25_gram1389
private theorem box27686_25_gram1387_checked : box27686_25_gram1387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1383_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1387_run box27686_25_gram1387_left_eq box27686_25_gram1387_right_eq box27686_25_gram1388_checked box27686_25_gram1389_checked

def box27686_25_gram1383 : Tree 12 := .split 6 0x765363727653637275a1a471 3 7 (84620895400745) box27686_25_gram1384 box27686_25_gram1387
private theorem box27686_25_gram1383_checked : box27686_25_gram1383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1382_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1383_run box27686_25_gram1383_left_eq box27686_25_gram1383_right_eq box27686_25_gram1384_checked box27686_25_gram1387_checked

private def box27686_25_gram1390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1382_right.bind (run row27686Orientation.signs 7 0x7653637276536372537175a1a471))).map Grid.toRows)
private def box27686_25_gram1390_run0 : Option (Grid 12) := box27686_25_gram1390_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1390_run0_eq : (box27686_25_gram1382_right.bind (run row27686Orientation.signs 7 0x7653637276536372537175a1a471)) = box27686_25_gram1390_run0 := by decide +kernel

private theorem box27686_25_gram1390_run : box27686_25_gram1382_right.bind (run row27686Orientation.signs 7 0x7653637276536372537175a1a471) = box27686_25_gram1390_run0 :=
  box27686_25_gram1390_run0_eq

private def box27686_25_gram1390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1390_run0 0 0 3 7 (84620895400745) false).map Grid.toRows)
private def box27686_25_gram1390_left : Option (Grid 12) := box27686_25_gram1390_leftRows.map Grid.ofRows
private theorem box27686_25_gram1390_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1390_run0 0 0 3 7 (84620895400745) false = box27686_25_gram1390_left := by decide +kernel

private def box27686_25_gram1390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1390_run0 0 0 3 7 (84620895400745) true).map Grid.toRows)
private def box27686_25_gram1390_right : Option (Grid 12) := box27686_25_gram1390_rightRows.map Grid.ofRows
private theorem box27686_25_gram1390_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1390_run0 0 0 3 7 (84620895400745) true = box27686_25_gram1390_right := by decide +kernel

private def box27686_25_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1390_left.bind (run row27686Orientation.signs 32 0x96b898b66175a974978396718671762196b898b6617597839173967186717621983096b884a798b697839173807387a19671867196b898b66175978386717621983096b898b661758173807396718671762196b898b66175978387a1967186717621983096b8617597838173807387a186717621983061758173807387a176216175817387a176216175762161a581732173a65376539143635287a1327043a75273a371537170313270))).map Grid.toRows)
private def box27686_25_gram1391_run0 : Option (Grid 12) := box27686_25_gram1391_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1391_run0_eq : (box27686_25_gram1390_left.bind (run row27686Orientation.signs 32 0x96b898b66175a974978396718671762196b898b6617597839173967186717621983096b884a798b697839173807387a19671867196b898b66175978386717621983096b898b661758173807396718671762196b898b66175978387a1967186717621983096b8617597838173807387a186717621983061758173807387a176216175817387a176216175762161a581732173a65376539143635287a1327043a75273a371537170313270)) = box27686_25_gram1391_run0 := by decide +kernel

private def box27686_25_gram1391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1391_run0.bind (run row27686Orientation.signs 32 0x96b898b66175a974978396718671762196b898b6617597839173967186717621983096b884a798b697839173807387a19671867196b898b66175978386717621983096b898b661758173807396718671762196b898b66175978387a1967186717621983096b861759783))).map Grid.toRows)
private def box27686_25_gram1391_run32 : Option (Grid 12) := box27686_25_gram1391_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1391_run32_eq : (box27686_25_gram1391_run0.bind (run row27686Orientation.signs 32 0x96b898b66175a974978396718671762196b898b6617597839173967186717621983096b884a798b697839173807387a19671867196b898b66175978386717621983096b898b661758173807396718671762196b898b66175978387a1967186717621983096b861759783)) = box27686_25_gram1391_run32 := by decide +kernel

private def box27686_25_gram1391_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1391_run32.bind (run row27686Orientation.signs 21 0x96b898b66175a974978396718671762196b898b6617597839173967186717621983096b884a798b69783))).map Grid.toRows)
private def box27686_25_gram1391_run64 : Option (Grid 12) := box27686_25_gram1391_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1391_run64_eq : (box27686_25_gram1391_run32.bind (run row27686Orientation.signs 21 0x96b898b66175a974978396718671762196b898b6617597839173967186717621983096b884a798b69783)) = box27686_25_gram1391_run64 := by decide +kernel

private theorem box27686_25_gram1391_run : box27686_25_gram1390_left.bind (run row27686Orientation.signs 85 0x96b898b66175a974978396718671762196b898b6617597839173967186717621983096b884a798b697839173807387a19671867196b898b66175978386717621983096b898b661758173807396718671762196b898b66175978387a1967186717621983096b8617597838173807387a186717621983061758173807387a176216175817387a176216175762161a581732173a65376539143635287a1327043a75273a371537170313270) = box27686_25_gram1391_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x96b898b66175a974978396718671762196b898b6617597839173967186717621983096b884a798b697839173807387a19671867196b898b66175978386717621983096b898b661758173807396718671762196b898b66175978387a1967186717621983096b8617597838173807387a186717621983061758173807387a176216175817387a176216175762161a581732173a65376539143635287a1327043a75273a371537170313270 box27686_25_gram1391_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x96b898b66175a974978396718671762196b898b6617597839173967186717621983096b884a798b697839173807387a19671867196b898b66175978386717621983096b898b661758173807396718671762196b898b66175978387a1967186717621983096b861759783 box27686_25_gram1391_run32_eq (box27686_25_gram1391_run64_eq))

private def box27686_25_gram1391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1391_run64 0 0 1 7 (-32805470775377) false).map Grid.toRows)
private def box27686_25_gram1391_left : Option (Grid 12) := box27686_25_gram1391_leftRows.map Grid.ofRows
private theorem box27686_25_gram1391_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1391_run64 0 0 1 7 (-32805470775377) false = box27686_25_gram1391_left := by decide +kernel

private def box27686_25_gram1391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1391_run64 0 0 1 7 (-32805470775377) true).map Grid.toRows)
private def box27686_25_gram1391_right : Option (Grid 12) := box27686_25_gram1391_rightRows.map Grid.ofRows
private theorem box27686_25_gram1391_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1391_run64 0 0 1 7 (-32805470775377) true = box27686_25_gram1391_right := by decide +kernel

private def box27686_25_gram1392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1391_left.bind (run row27686Orientation.signs 21 0x409898b696a5a974957498a395a3a98397839083807387a175a184a1a6718671a4715471a37170317621))).map Grid.toRows)
private def box27686_25_gram1392_run0 : Option (Grid 12) := box27686_25_gram1392_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1392_run0_eq : (box27686_25_gram1391_left.bind (run row27686Orientation.signs 21 0x409898b696a5a974957498a395a3a98397839083807387a175a184a1a6718671a4715471a37170317621)) = box27686_25_gram1392_run0 := by decide +kernel

private theorem box27686_25_gram1392_run : box27686_25_gram1391_left.bind (run row27686Orientation.signs 21 0x409898b696a5a974957498a395a3a98397839083807387a175a184a1a6718671a4715471a37170317621) = box27686_25_gram1392_run0 :=
  box27686_25_gram1392_run0_eq

def box27686_25_gram1392 : Tree 12 := .close 21 0x409898b696a5a974957498a395a3a98397839083807387a175a184a1a6718671a4715471a37170317621
private theorem box27686_25_gram1392_checked : box27686_25_gram1392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1391_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1392_run (by decide +kernel)

private def box27686_25_gram1393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1391_right.bind (run row27686Orientation.signs 15 0x826186b996b898b6617598a3a98382738173217375a196718671a3717621))).map Grid.toRows)
private def box27686_25_gram1393_run0 : Option (Grid 12) := box27686_25_gram1393_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1393_run0_eq : (box27686_25_gram1391_right.bind (run row27686Orientation.signs 15 0x826186b996b898b6617598a3a98382738173217375a196718671a3717621)) = box27686_25_gram1393_run0 := by decide +kernel

private theorem box27686_25_gram1393_run : box27686_25_gram1391_right.bind (run row27686Orientation.signs 15 0x826186b996b898b6617598a3a98382738173217375a196718671a3717621) = box27686_25_gram1393_run0 :=
  box27686_25_gram1393_run0_eq

def box27686_25_gram1393 : Tree 12 := .close 15 0x826186b996b898b6617598a3a98382738173217375a196718671a3717621
private theorem box27686_25_gram1393_checked : box27686_25_gram1393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1391_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1393_run (by decide +kernel)

def box27686_25_gram1391 : Tree 12 := .split 85 0x96b898b66175a974978396718671762196b898b6617597839173967186717621983096b884a798b697839173807387a19671867196b898b66175978386717621983096b898b661758173807396718671762196b898b66175978387a1967186717621983096b8617597838173807387a186717621983061758173807387a176216175817387a176216175762161a581732173a65376539143635287a1327043a75273a371537170313270 1 7 (-32805470775377) box27686_25_gram1392 box27686_25_gram1393
private theorem box27686_25_gram1391_checked : box27686_25_gram1391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1390_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1391_run box27686_25_gram1391_left_eq box27686_25_gram1391_right_eq box27686_25_gram1392_checked box27686_25_gram1393_checked

private def box27686_25_gram1394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1390_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661758193827396718671762186b996b898b661759783967186717621983096b898b66175807387a196718671762196b86175978381738671762198306175807387a176216175817387a176216175817387a1762161a581732173a65376539143635287a1327052736372a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram1394_run0 : Option (Grid 12) := box27686_25_gram1394_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1394_run0_eq : (box27686_25_gram1390_right.bind (run row27686Orientation.signs 32 0x826186b996b898b661758193827396718671762186b996b898b661759783967186717621983096b898b66175807387a196718671762196b86175978381738671762198306175807387a176216175817387a176216175817387a1762161a581732173a65376539143635287a1327052736372a3715371437170313270)) = box27686_25_gram1394_run0 := by decide +kernel

private def box27686_25_gram1394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1394_run0.bind (run row27686Orientation.signs 30 0x826186b996b898b661758193827396718671762186b996b898b661759783967186717621983096b898b66175807387a196718671762196b861759783))).map Grid.toRows)
private def box27686_25_gram1394_run32 : Option (Grid 12) := box27686_25_gram1394_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1394_run32_eq : (box27686_25_gram1394_run0.bind (run row27686Orientation.signs 30 0x826186b996b898b661758193827396718671762186b996b898b661759783967186717621983096b898b66175807387a196718671762196b861759783)) = box27686_25_gram1394_run32 := by decide +kernel

private theorem box27686_25_gram1394_run : box27686_25_gram1390_right.bind (run row27686Orientation.signs 62 0x826186b996b898b661758193827396718671762186b996b898b661759783967186717621983096b898b66175807387a196718671762196b86175978381738671762198306175807387a176216175817387a176216175817387a1762161a581732173a65376539143635287a1327052736372a3715371437170313270) = box27686_25_gram1394_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x826186b996b898b661758193827396718671762186b996b898b661759783967186717621983096b898b66175807387a196718671762196b86175978381738671762198306175807387a176216175817387a176216175817387a1762161a581732173a65376539143635287a1327052736372a3715371437170313270 box27686_25_gram1394_run0_eq (box27686_25_gram1394_run32_eq)

def box27686_25_gram1394 : Tree 12 := .close 62 0x826186b996b898b661758193827396718671762186b996b898b661759783967186717621983096b898b66175807387a196718671762196b86175978381738671762198306175807387a176216175817387a176216175817387a1762161a581732173a65376539143635287a1327052736372a3715371437170313270
private theorem box27686_25_gram1394_checked : box27686_25_gram1394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1390_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1394_run (by decide +kernel)

def box27686_25_gram1390 : Tree 12 := .split 7 0x7653637276536372537175a1a471 3 7 (84620895400745) box27686_25_gram1391 box27686_25_gram1394
private theorem box27686_25_gram1390_checked : box27686_25_gram1390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1382_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1390_run box27686_25_gram1390_left_eq box27686_25_gram1390_right_eq box27686_25_gram1391_checked box27686_25_gram1394_checked

def box27686_25_gram1382 : Tree 12 := .split 2 0x32707031 1 10 (83839848594065) box27686_25_gram1383 box27686_25_gram1390
private theorem box27686_25_gram1382_checked : box27686_25_gram1382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1376_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1382_run box27686_25_gram1382_left_eq box27686_25_gram1382_right_eq box27686_25_gram1383_checked box27686_25_gram1390_checked

def box27686_25_gram1376 : Tree 12 := .split 3 0x923032707031 1 7 (-38475957199676) box27686_25_gram1377 box27686_25_gram1382
theorem box27686_25_gram1376_checked : box27686_25_gram1376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1360_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1376_run box27686_25_gram1376_left_eq box27686_25_gram1376_right_eq box27686_25_gram1377_checked box27686_25_gram1382_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

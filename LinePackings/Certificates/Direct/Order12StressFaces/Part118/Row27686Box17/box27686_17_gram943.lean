module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram942_left.bind (run row27686Orientation.signs 3 0x923087a3a371))).map Grid.toRows)
private def box27686_17_gram943_run0 : Option (Grid 12) := box27686_17_gram943_run0Rows.map Grid.ofRows
private theorem box27686_17_gram943_run0_eq : (box27686_17_gram942_left.bind (run row27686Orientation.signs 3 0x923087a3a371)) = box27686_17_gram943_run0 := by decide +kernel

private theorem box27686_17_gram943_run : box27686_17_gram942_left.bind (run row27686Orientation.signs 3 0x923087a3a371) = box27686_17_gram943_run0 :=
  box27686_17_gram943_run0_eq

private def box27686_17_gram943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram943_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram943_left : Option (Grid 12) := box27686_17_gram943_leftRows.map Grid.ofRows
private theorem box27686_17_gram943_left_eq : splitChild? row27686Orientation.signs box27686_17_gram943_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram943_left := by decide +kernel

private def box27686_17_gram943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram943_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram943_right : Option (Grid 12) := box27686_17_gram943_rightRows.map Grid.ofRows
private theorem box27686_17_gram943_right_eq : splitChild? row27686Orientation.signs box27686_17_gram943_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram943_right := by decide +kernel

private def box27686_17_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram943_left.bind (run row27686Orientation.signs 16 0x98409143403184a08490983084a743a7a0738073a07287a1a471a37143717031))).map Grid.toRows)
private def box27686_17_gram944_run0 : Option (Grid 12) := box27686_17_gram944_run0Rows.map Grid.ofRows
private theorem box27686_17_gram944_run0_eq : (box27686_17_gram943_left.bind (run row27686Orientation.signs 16 0x98409143403184a08490983084a743a7a0738073a07287a1a471a37143717031)) = box27686_17_gram944_run0 := by decide +kernel

private theorem box27686_17_gram944_run : box27686_17_gram943_left.bind (run row27686Orientation.signs 16 0x98409143403184a08490983084a743a7a0738073a07287a1a471a37143717031) = box27686_17_gram944_run0 :=
  box27686_17_gram944_run0_eq

private def box27686_17_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram944_run0 0 0 1 10 (103422215487222) false).map Grid.toRows)
private def box27686_17_gram944_left : Option (Grid 12) := box27686_17_gram944_leftRows.map Grid.ofRows
private theorem box27686_17_gram944_left_eq : splitChild? row27686Orientation.signs box27686_17_gram944_run0 0 0 1 10 (103422215487222) false = box27686_17_gram944_left := by decide +kernel

private def box27686_17_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram944_run0 0 0 1 10 (103422215487222) true).map Grid.toRows)
private def box27686_17_gram944_right : Option (Grid 12) := box27686_17_gram944_rightRows.map Grid.ofRows
private theorem box27686_17_gram944_right_eq : splitChild? row27686Orientation.signs box27686_17_gram944_run0 0 0 1 10 (103422215487222) true = box27686_17_gram944_right := by decide +kernel

private def box27686_17_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram944_left.bind (run row27686Orientation.signs 32 0xb1849174819397839173817387a14081847190318490984091748193978391738173807387a140819174819397838173807387a191749783817387a18193b1838471b3989174b7939783817387a19840b398819384718490984091749783807387a184718490819391749783807387a184a1819384a09174978387a175a154a1a471))).map Grid.toRows)
private def box27686_17_gram945_run0 : Option (Grid 12) := box27686_17_gram945_run0Rows.map Grid.ofRows
private theorem box27686_17_gram945_run0_eq : (box27686_17_gram944_left.bind (run row27686Orientation.signs 32 0xb1849174819397839173817387a14081847190318490984091748193978391738173807387a140819174819397838173807387a191749783817387a18193b1838471b3989174b7939783817387a19840b398819384718490984091749783807387a184718490819391749783807387a184a1819384a09174978387a175a154a1a471)) = box27686_17_gram945_run0 := by decide +kernel

private def box27686_17_gram945_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram945_run0.bind (run row27686Orientation.signs 32 0xb1849174819397839173817387a14081847190318490984091748193978391738173807387a140819174819397838173807387a191749783817387a18193b1838471))).map Grid.toRows)
private def box27686_17_gram945_run32 : Option (Grid 12) := box27686_17_gram945_run32Rows.map Grid.ofRows
private theorem box27686_17_gram945_run32_eq : (box27686_17_gram945_run0.bind (run row27686Orientation.signs 32 0xb1849174819397839173817387a14081847190318490984091748193978391738173807387a140819174819397838173807387a191749783817387a18193b1838471)) = box27686_17_gram945_run32 := by decide +kernel

private def box27686_17_gram945_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram945_run32.bind (run row27686Orientation.signs 1 0xb184))).map Grid.toRows)
private def box27686_17_gram945_run64 : Option (Grid 12) := box27686_17_gram945_run64Rows.map Grid.ofRows
private theorem box27686_17_gram945_run64_eq : (box27686_17_gram945_run32.bind (run row27686Orientation.signs 1 0xb184)) = box27686_17_gram945_run64 := by decide +kernel

private theorem box27686_17_gram945_run : box27686_17_gram944_left.bind (run row27686Orientation.signs 65 0xb1849174819397839173817387a14081847190318490984091748193978391738173807387a140819174819397838173807387a191749783817387a18193b1838471b3989174b7939783817387a19840b398819384718490984091749783807387a184718490819391749783807387a184a1819384a09174978387a175a154a1a471) = box27686_17_gram945_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xb1849174819397839173817387a14081847190318490984091748193978391738173807387a140819174819397838173807387a191749783817387a18193b1838471b3989174b7939783817387a19840b398819384718490984091749783807387a184718490819391749783807387a184a1819384a09174978387a175a154a1a471 box27686_17_gram945_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xb1849174819397839173817387a14081847190318490984091748193978391738173807387a140819174819397838173807387a191749783817387a18193b1838471 box27686_17_gram945_run32_eq (box27686_17_gram945_run64_eq))

private def box27686_17_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram945_run64 0 0 3 7 (93842460516065) false).map Grid.toRows)
private def box27686_17_gram945_left : Option (Grid 12) := box27686_17_gram945_leftRows.map Grid.ofRows
private theorem box27686_17_gram945_left_eq : splitChild? row27686Orientation.signs box27686_17_gram945_run64 0 0 3 7 (93842460516065) false = box27686_17_gram945_left := by decide +kernel

private def box27686_17_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram945_run64 0 0 3 7 (93842460516065) true).map Grid.toRows)
private def box27686_17_gram945_right : Option (Grid 12) := box27686_17_gram945_rightRows.map Grid.ofRows
private theorem box27686_17_gram945_right_eq : splitChild? row27686Orientation.signs box27686_17_gram945_run64 0 0 3 7 (93842460516065) true = box27686_17_gram945_right := by decide +kernel

private def box27686_17_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram945_left.bind (run row27686Orientation.signs 32 0xb562b28182b992b8b597b297b19752b6b265917481939783827391738173b79287a1b781957195419731873192a09840b597b297b197917481939783a2735273917381732173807387a1b78140819571847195419731903192a03270b198b197b184a97491748193a9839783a27391738173a0738073a07287a1b781a3715371973190317031849032709840))).map Grid.toRows)
private def box27686_17_gram946_run0 : Option (Grid 12) := box27686_17_gram946_run0Rows.map Grid.ofRows
private theorem box27686_17_gram946_run0_eq : (box27686_17_gram945_left.bind (run row27686Orientation.signs 32 0xb562b28182b992b8b597b297b19752b6b265917481939783827391738173b79287a1b781957195419731873192a09840b597b297b197917481939783a2735273917381732173807387a1b78140819571847195419731903192a03270b198b197b184a97491748193a9839783a27391738173a0738073a07287a1b781a3715371973190317031849032709840)) = box27686_17_gram946_run0 := by decide +kernel

private def box27686_17_gram946_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram946_run0.bind (run row27686Orientation.signs 32 0xb562b28182b992b8b597b297b19752b6b265917481939783827391738173b79287a1b781957195419731873192a09840b597b297b197917481939783a2735273917381732173807387a1b781))).map Grid.toRows)
private def box27686_17_gram946_run32 : Option (Grid 12) := box27686_17_gram946_run32Rows.map Grid.ofRows
private theorem box27686_17_gram946_run32_eq : (box27686_17_gram946_run0.bind (run row27686Orientation.signs 32 0xb562b28182b992b8b597b297b19752b6b265917481939783827391738173b79287a1b781957195419731873192a09840b597b297b197917481939783a2735273917381732173807387a1b781)) = box27686_17_gram946_run32 := by decide +kernel

private def box27686_17_gram946_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram946_run32.bind (run row27686Orientation.signs 6 0xb562b28182b992b8b597b297))).map Grid.toRows)
private def box27686_17_gram946_run64 : Option (Grid 12) := box27686_17_gram946_run64Rows.map Grid.ofRows
private theorem box27686_17_gram946_run64_eq : (box27686_17_gram946_run32.bind (run row27686Orientation.signs 6 0xb562b28182b992b8b597b297)) = box27686_17_gram946_run64 := by decide +kernel

private theorem box27686_17_gram946_run : box27686_17_gram945_left.bind (run row27686Orientation.signs 70 0xb562b28182b992b8b597b297b19752b6b265917481939783827391738173b79287a1b781957195419731873192a09840b597b297b197917481939783a2735273917381732173807387a1b78140819571847195419731903192a03270b198b197b184a97491748193a9839783a27391738173a0738073a07287a1b781a3715371973190317031849032709840) = box27686_17_gram946_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0xb562b28182b992b8b597b297b19752b6b265917481939783827391738173b79287a1b781957195419731873192a09840b597b297b197917481939783a2735273917381732173807387a1b78140819571847195419731903192a03270b198b197b184a97491748193a9839783a27391738173a0738073a07287a1b781a3715371973190317031849032709840 box27686_17_gram946_run0_eq (run_from_eq row27686Orientation.signs 32 6 0xb562b28182b992b8b597b297b19752b6b265917481939783827391738173b79287a1b781957195419731873192a09840b597b297b197917481939783a2735273917381732173807387a1b781 box27686_17_gram946_run32_eq (box27686_17_gram946_run64_eq))

def box27686_17_gram946 : Tree 12 := .close 70 0xb562b28182b992b8b597b297b19752b6b265917481939783827391738173b79287a1b781957195419731873192a09840b597b297b197917481939783a2735273917381732173807387a1b78140819571847195419731903192a03270b198b197b184a97491748193a9839783a27391738173a0738073a07287a1b781a3715371973190317031849032709840
private theorem box27686_17_gram946_checked : box27686_17_gram946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram945_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram946_run (by decide +kernel)

private def box27686_17_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram945_right.bind (run row27686Orientation.signs 32 0x52b6b265b562b28182a0b597b297b19781939783b79287a1b781a08195719541973192a0b184a9749174a9839783a27382735273917381732173a07387a1a3719731873170313270))).map Grid.toRows)
private def box27686_17_gram947_run0 : Option (Grid 12) := box27686_17_gram947_run0Rows.map Grid.ofRows
private theorem box27686_17_gram947_run0_eq : (box27686_17_gram945_right.bind (run row27686Orientation.signs 32 0x52b6b265b562b28182a0b597b297b19781939783b79287a1b781a08195719541973192a0b184a9749174a9839783a27382735273917381732173a07387a1a3719731873170313270)) = box27686_17_gram947_run0 := by decide +kernel

private def box27686_17_gram947_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram947_run0.bind (run row27686Orientation.signs 4 0x52b6b265b562b281))).map Grid.toRows)
private def box27686_17_gram947_run32 : Option (Grid 12) := box27686_17_gram947_run32Rows.map Grid.ofRows
private theorem box27686_17_gram947_run32_eq : (box27686_17_gram947_run0.bind (run row27686Orientation.signs 4 0x52b6b265b562b281)) = box27686_17_gram947_run32 := by decide +kernel

private theorem box27686_17_gram947_run : box27686_17_gram945_right.bind (run row27686Orientation.signs 36 0x52b6b265b562b28182a0b597b297b19781939783b79287a1b781a08195719541973192a0b184a9749174a9839783a27382735273917381732173a07387a1a3719731873170313270) = box27686_17_gram947_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b265b562b28182a0b597b297b19781939783b79287a1b781a08195719541973192a0b184a9749174a9839783a27382735273917381732173a07387a1a3719731873170313270 box27686_17_gram947_run0_eq (box27686_17_gram947_run32_eq)

def box27686_17_gram947 : Tree 12 := .close 36 0x52b6b265b562b28182a0b597b297b19781939783b79287a1b781a08195719541973192a0b184a9749174a9839783a27382735273917381732173a07387a1a3719731873170313270
private theorem box27686_17_gram947_checked : box27686_17_gram947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram945_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram947_run (by decide +kernel)

def box27686_17_gram945 : Tree 12 := .split 65 0xb1849174819397839173817387a14081847190318490984091748193978391738173807387a140819174819397838173807387a191749783817387a18193b1838471b3989174b7939783817387a19840b398819384718490984091749783807387a184718490819391749783807387a184a1819384a09174978387a175a154a1a471 3 7 (93842460516065) box27686_17_gram946 box27686_17_gram947
private theorem box27686_17_gram945_checked : box27686_17_gram945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram944_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram945_run box27686_17_gram945_left_eq box27686_17_gram945_right_eq box27686_17_gram946_checked box27686_17_gram947_checked

private def box27686_17_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram944_right.bind (run row27686Orientation.signs 3 0x547175a1a471))).map Grid.toRows)
private def box27686_17_gram948_run0 : Option (Grid 12) := box27686_17_gram948_run0Rows.map Grid.ofRows
private theorem box27686_17_gram948_run0_eq : (box27686_17_gram944_right.bind (run row27686Orientation.signs 3 0x547175a1a471)) = box27686_17_gram948_run0 := by decide +kernel

private theorem box27686_17_gram948_run : box27686_17_gram944_right.bind (run row27686Orientation.signs 3 0x547175a1a471) = box27686_17_gram948_run0 :=
  box27686_17_gram948_run0_eq

private def box27686_17_gram948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram948_run0 0 0 3 7 (93842460516065) false).map Grid.toRows)
private def box27686_17_gram948_left : Option (Grid 12) := box27686_17_gram948_leftRows.map Grid.ofRows
private theorem box27686_17_gram948_left_eq : splitChild? row27686Orientation.signs box27686_17_gram948_run0 0 0 3 7 (93842460516065) false = box27686_17_gram948_left := by decide +kernel

private def box27686_17_gram948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram948_run0 0 0 3 7 (93842460516065) true).map Grid.toRows)
private def box27686_17_gram948_right : Option (Grid 12) := box27686_17_gram948_rightRows.map Grid.ofRows
private theorem box27686_17_gram948_right_eq : splitChild? row27686Orientation.signs box27686_17_gram948_run0 0 0 3 7 (93842460516065) true = box27686_17_gram948_right := by decide +kernel

private def box27686_17_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram948_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759671762196b861a5a621862161a5a653635298407692637297838573827380737692967287a19571954184a092a081939783a27352732173807398439143403184a03270a94043a787a38493a983a0738073a072a371537143717031))).map Grid.toRows)
private def box27686_17_gram949_run0 : Option (Grid 12) := box27686_17_gram949_run0Rows.map Grid.ofRows
private theorem box27686_17_gram949_run0_eq : (box27686_17_gram948_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759671762196b861a5a621862161a5a653635298407692637297838573827380737692967287a19571954184a092a081939783a27352732173807398439143403184a03270a94043a787a38493a983a0738073a072a371537143717031)) = box27686_17_gram949_run0 := by decide +kernel

private def box27686_17_gram949_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram949_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b69675867563759671762196b861a5a621862161a5a653635298407692637297838573))).map Grid.toRows)
private def box27686_17_gram949_run32 : Option (Grid 12) := box27686_17_gram949_run32Rows.map Grid.ofRows
private theorem box27686_17_gram949_run32_eq : (box27686_17_gram949_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b69675867563759671762196b861a5a621862161a5a653635298407692637297838573)) = box27686_17_gram949_run32 := by decide +kernel

private theorem box27686_17_gram949_run : box27686_17_gram948_left.bind (run row27686Orientation.signs 53 0x63b996b8b39898b69675867563759671762196b861a5a621862161a5a653635298407692637297838573827380737692967287a19571954184a092a081939783a27352732173807398439143403184a03270a94043a787a38493a983a0738073a072a371537143717031) = box27686_17_gram949_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b996b8b39898b69675867563759671762196b861a5a621862161a5a653635298407692637297838573827380737692967287a19571954184a092a081939783a27352732173807398439143403184a03270a94043a787a38493a983a0738073a072a371537143717031 box27686_17_gram949_run0_eq (box27686_17_gram949_run32_eq)

def box27686_17_gram949 : Tree 12 := .close 53 0x63b996b8b39898b69675867563759671762196b861a5a621862161a5a653635298407692637297838573827380737692967287a19571954184a092a081939783a27352732173807398439143403184a03270a94043a787a38493a983a0738073a072a371537143717031
private theorem box27686_17_gram949_checked : box27686_17_gram949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram948_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram949_run (by decide +kernel)

private def box27686_17_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram948_right.bind (run row27686Orientation.signs 19 0x63727692978387a192a03270a94032a78193a983a273a0739143a072a3715371437170313270))).map Grid.toRows)
private def box27686_17_gram950_run0 : Option (Grid 12) := box27686_17_gram950_run0Rows.map Grid.ofRows
private theorem box27686_17_gram950_run0_eq : (box27686_17_gram948_right.bind (run row27686Orientation.signs 19 0x63727692978387a192a03270a94032a78193a983a273a0739143a072a3715371437170313270)) = box27686_17_gram950_run0 := by decide +kernel

private theorem box27686_17_gram950_run : box27686_17_gram948_right.bind (run row27686Orientation.signs 19 0x63727692978387a192a03270a94032a78193a983a273a0739143a072a3715371437170313270) = box27686_17_gram950_run0 :=
  box27686_17_gram950_run0_eq

private def box27686_17_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram950_run0 0 0 1 10 (109182803865760) false).map Grid.toRows)
private def box27686_17_gram950_left : Option (Grid 12) := box27686_17_gram950_leftRows.map Grid.ofRows
private theorem box27686_17_gram950_left_eq : splitChild? row27686Orientation.signs box27686_17_gram950_run0 0 0 1 10 (109182803865760) false = box27686_17_gram950_left := by decide +kernel

private def box27686_17_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram950_run0 0 0 1 10 (109182803865760) true).map Grid.toRows)
private def box27686_17_gram950_right : Option (Grid 12) := box27686_17_gram950_rightRows.map Grid.ofRows
private theorem box27686_17_gram950_right_eq : splitChild? row27686Orientation.signs box27686_17_gram950_run0 0 0 1 10 (109182803865760) true = box27686_17_gram950_right := by decide +kernel

private def box27686_17_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram950_left.bind (run row27686Orientation.signs 32 0x409898b696758675978385738073975387a185a18671957185719541762184a0984061a58493819397838073a65391437692635287a15371403184a092a021a0a94043a75273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_17_gram951_run0 : Option (Grid 12) := box27686_17_gram951_run0Rows.map Grid.ofRows
private theorem box27686_17_gram951_run0_eq : (box27686_17_gram950_left.bind (run row27686Orientation.signs 32 0x409898b696758675978385738073975387a185a18671957185719541762184a0984061a58493819397838073a65391437692635287a15371403184a092a021a0a94043a75273a07375a154a1a471a371)) = box27686_17_gram951_run0 := by decide +kernel

private def box27686_17_gram951_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram951_run0.bind (run row27686Orientation.signs 8 0x409898b6967586759783857380739753))).map Grid.toRows)
private def box27686_17_gram951_run32 : Option (Grid 12) := box27686_17_gram951_run32Rows.map Grid.ofRows
private theorem box27686_17_gram951_run32_eq : (box27686_17_gram951_run0.bind (run row27686Orientation.signs 8 0x409898b6967586759783857380739753)) = box27686_17_gram951_run32 := by decide +kernel

private theorem box27686_17_gram951_run : box27686_17_gram950_left.bind (run row27686Orientation.signs 40 0x409898b696758675978385738073975387a185a18671957185719541762184a0984061a58493819397838073a65391437692635287a15371403184a092a021a0a94043a75273a07375a154a1a471a371) = box27686_17_gram951_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x409898b696758675978385738073975387a185a18671957185719541762184a0984061a58493819397838073a65391437692635287a15371403184a092a021a0a94043a75273a07375a154a1a471a371 box27686_17_gram951_run0_eq (box27686_17_gram951_run32_eq)

def box27686_17_gram951 : Tree 12 := .close 40 0x409898b696758675978385738073975387a185a18671957185719541762184a0984061a58493819397838073a65391437692635287a15371403184a092a021a0a94043a75273a07375a154a1a471a371
private theorem box27686_17_gram951_checked : box27686_17_gram951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram950_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram951_run (by decide +kernel)

private def box27686_17_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram950_right.bind (run row27686Orientation.signs 32 0x409898b696758675978385738073975387a1867195719541762184a0984021a761a584938193a273a653914363525371403184a0213043a732a787a35273a073807375a154a1a471a371))).map Grid.toRows)
private def box27686_17_gram952_run0 : Option (Grid 12) := box27686_17_gram952_run0Rows.map Grid.ofRows
private theorem box27686_17_gram952_run0_eq : (box27686_17_gram950_right.bind (run row27686Orientation.signs 32 0x409898b696758675978385738073975387a1867195719541762184a0984021a761a584938193a273a653914363525371403184a0213043a732a787a35273a073807375a154a1a471a371)) = box27686_17_gram952_run0 := by decide +kernel

private def box27686_17_gram952_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram952_run0.bind (run row27686Orientation.signs 5 0x409898b6967586759783))).map Grid.toRows)
private def box27686_17_gram952_run32 : Option (Grid 12) := box27686_17_gram952_run32Rows.map Grid.ofRows
private theorem box27686_17_gram952_run32_eq : (box27686_17_gram952_run0.bind (run row27686Orientation.signs 5 0x409898b6967586759783)) = box27686_17_gram952_run32 := by decide +kernel

private theorem box27686_17_gram952_run : box27686_17_gram950_right.bind (run row27686Orientation.signs 37 0x409898b696758675978385738073975387a1867195719541762184a0984021a761a584938193a273a653914363525371403184a0213043a732a787a35273a073807375a154a1a471a371) = box27686_17_gram952_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x409898b696758675978385738073975387a1867195719541762184a0984021a761a584938193a273a653914363525371403184a0213043a732a787a35273a073807375a154a1a471a371 box27686_17_gram952_run0_eq (box27686_17_gram952_run32_eq)

def box27686_17_gram952 : Tree 12 := .close 37 0x409898b696758675978385738073975387a1867195719541762184a0984021a761a584938193a273a653914363525371403184a0213043a732a787a35273a073807375a154a1a471a371
private theorem box27686_17_gram952_checked : box27686_17_gram952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram950_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram952_run (by decide +kernel)

def box27686_17_gram950 : Tree 12 := .split 19 0x63727692978387a192a03270a94032a78193a983a273a0739143a072a3715371437170313270 1 10 (109182803865760) box27686_17_gram951 box27686_17_gram952
private theorem box27686_17_gram950_checked : box27686_17_gram950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram948_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram950_run box27686_17_gram950_left_eq box27686_17_gram950_right_eq box27686_17_gram951_checked box27686_17_gram952_checked

def box27686_17_gram948 : Tree 12 := .split 3 0x547175a1a471 3 7 (93842460516065) box27686_17_gram949 box27686_17_gram950
private theorem box27686_17_gram948_checked : box27686_17_gram948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram944_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram948_run box27686_17_gram948_left_eq box27686_17_gram948_right_eq box27686_17_gram949_checked box27686_17_gram950_checked

def box27686_17_gram944 : Tree 12 := .split 16 0x98409143403184a08490983084a743a7a0738073a07287a1a471a37143717031 1 10 (103422215487222) box27686_17_gram945 box27686_17_gram948
private theorem box27686_17_gram944_checked : box27686_17_gram944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram943_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram944_run box27686_17_gram944_left_eq box27686_17_gram944_right_eq box27686_17_gram945_checked box27686_17_gram948_checked

private def box27686_17_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram943_right.bind (run row27686Orientation.signs 3 0x547176517031))).map Grid.toRows)
private def box27686_17_gram953_run0 : Option (Grid 12) := box27686_17_gram953_run0Rows.map Grid.ofRows
private theorem box27686_17_gram953_run0_eq : (box27686_17_gram943_right.bind (run row27686Orientation.signs 3 0x547176517031)) = box27686_17_gram953_run0 := by decide +kernel

private theorem box27686_17_gram953_run : box27686_17_gram943_right.bind (run row27686Orientation.signs 3 0x547176517031) = box27686_17_gram953_run0 :=
  box27686_17_gram953_run0_eq

private def box27686_17_gram953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram953_run0 0 0 1 10 (103422215487222) false).map Grid.toRows)
private def box27686_17_gram953_left : Option (Grid 12) := box27686_17_gram953_leftRows.map Grid.ofRows
private theorem box27686_17_gram953_left_eq : splitChild? row27686Orientation.signs box27686_17_gram953_run0 0 0 1 10 (103422215487222) false = box27686_17_gram953_left := by decide +kernel

private def box27686_17_gram953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram953_run0 0 0 1 10 (103422215487222) true).map Grid.toRows)
private def box27686_17_gram953_right : Option (Grid 12) := box27686_17_gram953_rightRows.map Grid.ofRows
private theorem box27686_17_gram953_right_eq : splitChild? row27686Orientation.signs box27686_17_gram953_run0 0 0 1 10 (103422215487222) true = box27686_17_gram953_right := by decide +kernel

private def box27686_17_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram953_left.bind (run row27686Orientation.signs 4 0x87a175a154a1a471))).map Grid.toRows)
private def box27686_17_gram954_run0 : Option (Grid 12) := box27686_17_gram954_run0Rows.map Grid.ofRows
private theorem box27686_17_gram954_run0_eq : (box27686_17_gram953_left.bind (run row27686Orientation.signs 4 0x87a175a154a1a471)) = box27686_17_gram954_run0 := by decide +kernel

private theorem box27686_17_gram954_run : box27686_17_gram953_left.bind (run row27686Orientation.signs 4 0x87a175a154a1a471) = box27686_17_gram954_run0 :=
  box27686_17_gram954_run0_eq

private def box27686_17_gram954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram954_run0 0 0 3 7 (93842460516065) false).map Grid.toRows)
private def box27686_17_gram954_left : Option (Grid 12) := box27686_17_gram954_leftRows.map Grid.ofRows
private theorem box27686_17_gram954_left_eq : splitChild? row27686Orientation.signs box27686_17_gram954_run0 0 0 3 7 (93842460516065) false = box27686_17_gram954_left := by decide +kernel

private def box27686_17_gram954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram954_run0 0 0 3 7 (93842460516065) true).map Grid.toRows)
private def box27686_17_gram954_right : Option (Grid 12) := box27686_17_gram954_rightRows.map Grid.ofRows
private theorem box27686_17_gram954_right_eq : splitChild? row27686Orientation.signs box27686_17_gram954_run0 0 0 3 7 (93842460516065) true = box27686_17_gram954_right := by decide +kernel

private def box27686_17_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram954_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978386717621984096b886756175857387a184a186719541762184a08490983061a5817321738073a65376539143635287a1405150313270632043a752738173a07350736072a371537170313270))).map Grid.toRows)
private def box27686_17_gram955_run0 : Option (Grid 12) := box27686_17_gram955_run0Rows.map Grid.ofRows
private theorem box27686_17_gram955_run0_eq : (box27686_17_gram954_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978386717621984096b886756175857387a184a186719541762184a08490983061a5817321738073a65376539143635287a1405150313270632043a752738173a07350736072a371537170313270)) = box27686_17_gram955_run0 := by decide +kernel

private def box27686_17_gram955_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram955_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b696756375978386717621984096b886756175))).map Grid.toRows)
private def box27686_17_gram955_run32 : Option (Grid 12) := box27686_17_gram955_run32Rows.map Grid.ofRows
private theorem box27686_17_gram955_run32_eq : (box27686_17_gram955_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b696756375978386717621984096b886756175)) = box27686_17_gram955_run32 := by decide +kernel

private theorem box27686_17_gram955_run : box27686_17_gram954_left.bind (run row27686Orientation.signs 45 0x63b996b8b39898b696756375978386717621984096b886756175857387a184a186719541762184a08490983061a5817321738073a65376539143635287a1405150313270632043a752738173a07350736072a371537170313270) = box27686_17_gram955_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b696756375978386717621984096b886756175857387a184a186719541762184a08490983061a5817321738073a65376539143635287a1405150313270632043a752738173a07350736072a371537170313270 box27686_17_gram955_run0_eq (box27686_17_gram955_run32_eq)

def box27686_17_gram955 : Tree 12 := .close 45 0x63b996b8b39898b696756375978386717621984096b886756175857387a184a186719541762184a08490983061a5817321738073a65376539143635287a1405150313270632043a752738173a07350736072a371537170313270
private theorem box27686_17_gram955_checked : box27686_17_gram955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram954_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram955_run (by decide +kernel)

private def box27686_17_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram954_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762196b8867561759783857387a18671762161a5a62161a58173a6537653635287a1954198306320a2735273817321738073914360723270a371537143717031))).map Grid.toRows)
private def box27686_17_gram956_run0 : Option (Grid 12) := box27686_17_gram956_run0Rows.map Grid.ofRows
private theorem box27686_17_gram956_run0_eq : (box27686_17_gram954_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762196b8867561759783857387a18671762161a5a62161a58173a6537653635287a1954198306320a2735273817321738073914360723270a371537143717031)) = box27686_17_gram956_run0 := by decide +kernel

private def box27686_17_gram956_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram956_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696758671))).map Grid.toRows)
private def box27686_17_gram956_run32 : Option (Grid 12) := box27686_17_gram956_run32Rows.map Grid.ofRows
private theorem box27686_17_gram956_run32_eq : (box27686_17_gram956_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696758671)) = box27686_17_gram956_run32 := by decide +kernel

private theorem box27686_17_gram956_run : box27686_17_gram954_right.bind (run row27686Orientation.signs 37 0x86b996b898b696758671762196b8867561759783857387a18671762161a5a62161a58173a6537653635287a1954198306320a2735273817321738073914360723270a371537143717031) = box27686_17_gram956_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b696758671762196b8867561759783857387a18671762161a5a62161a58173a6537653635287a1954198306320a2735273817321738073914360723270a371537143717031 box27686_17_gram956_run0_eq (box27686_17_gram956_run32_eq)

def box27686_17_gram956 : Tree 12 := .close 37 0x86b996b898b696758671762196b8867561759783857387a18671762161a5a62161a58173a6537653635287a1954198306320a2735273817321738073914360723270a371537143717031
private theorem box27686_17_gram956_checked : box27686_17_gram956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram954_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram956_run (by decide +kernel)

def box27686_17_gram954 : Tree 12 := .split 4 0x87a175a154a1a471 3 7 (93842460516065) box27686_17_gram955 box27686_17_gram956
private theorem box27686_17_gram954_checked : box27686_17_gram954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram953_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram954_run box27686_17_gram954_left_eq box27686_17_gram954_right_eq box27686_17_gram955_checked box27686_17_gram956_checked

private def box27686_17_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram953_right.bind (run row27686Orientation.signs 10 0x847140515031537187a3507375a154a1a471a371))).map Grid.toRows)
private def box27686_17_gram957_run0 : Option (Grid 12) := box27686_17_gram957_run0Rows.map Grid.ofRows
private theorem box27686_17_gram957_run0_eq : (box27686_17_gram953_right.bind (run row27686Orientation.signs 10 0x847140515031537187a3507375a154a1a471a371)) = box27686_17_gram957_run0 := by decide +kernel

private theorem box27686_17_gram957_run : box27686_17_gram953_right.bind (run row27686Orientation.signs 10 0x847140515031537187a3507375a154a1a471a371) = box27686_17_gram957_run0 :=
  box27686_17_gram957_run0_eq

private def box27686_17_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram957_run0 0 0 3 7 (93842460516065) false).map Grid.toRows)
private def box27686_17_gram957_left : Option (Grid 12) := box27686_17_gram957_leftRows.map Grid.ofRows
private theorem box27686_17_gram957_left_eq : splitChild? row27686Orientation.signs box27686_17_gram957_run0 0 0 3 7 (93842460516065) false = box27686_17_gram957_left := by decide +kernel

private def box27686_17_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram957_run0 0 0 3 7 (93842460516065) true).map Grid.toRows)
private def box27686_17_gram957_right : Option (Grid 12) := box27686_17_gram957_rightRows.map Grid.ofRows
private theorem box27686_17_gram957_right_eq : splitChild? row27686Orientation.signs box27686_17_gram957_run0 0 0 3 7 (93842460516065) true = box27686_17_gram957_right := by decide +kernel

private def box27686_17_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram957_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978386717621984096b88675617585739753954185418621762184a0984061a5817321738073a65376539143635284a082a03270632043a787a3a2735273a0738073a0726072a371537170313270))).map Grid.toRows)
private def box27686_17_gram958_run0 : Option (Grid 12) := box27686_17_gram958_run0Rows.map Grid.ofRows
private theorem box27686_17_gram958_run0_eq : (box27686_17_gram957_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978386717621984096b88675617585739753954185418621762184a0984061a5817321738073a65376539143635284a082a03270632043a787a3a2735273a0738073a0726072a371537170313270)) = box27686_17_gram958_run0 := by decide +kernel

private def box27686_17_gram958_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram958_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b696756375978386717621984096b886756175))).map Grid.toRows)
private def box27686_17_gram958_run32 : Option (Grid 12) := box27686_17_gram958_run32Rows.map Grid.ofRows
private theorem box27686_17_gram958_run32_eq : (box27686_17_gram958_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b696756375978386717621984096b886756175)) = box27686_17_gram958_run32 := by decide +kernel

private theorem box27686_17_gram958_run : box27686_17_gram957_left.bind (run row27686Orientation.signs 45 0x63b996b8b39898b696756375978386717621984096b88675617585739753954185418621762184a0984061a5817321738073a65376539143635284a082a03270632043a787a3a2735273a0738073a0726072a371537170313270) = box27686_17_gram958_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b696756375978386717621984096b88675617585739753954185418621762184a0984061a5817321738073a65376539143635284a082a03270632043a787a3a2735273a0738073a0726072a371537170313270 box27686_17_gram958_run0_eq (box27686_17_gram958_run32_eq)

def box27686_17_gram958 : Tree 12 := .close 45 0x63b996b8b39898b696756375978386717621984096b88675617585739753954185418621762184a0984061a5817321738073a65376539143635284a082a03270632043a787a3a2735273a0738073a0726072a371537170313270
private theorem box27686_17_gram958_checked : box27686_17_gram958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram957_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram958_run (by decide +kernel)

private def box27686_17_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram957_right.bind (run row27686Orientation.signs 32 0x98b6967598a3a983a38286718261762132a0a940213086b996b89675867561758573a27382738173975387a18671405195418541762184a032a09840213021a761a5a27381738073a65376539143635250a14051503184a032709740632043a732a787a35273a0738073a0726072a371537170313270))).map Grid.toRows)
private def box27686_17_gram959_run0 : Option (Grid 12) := box27686_17_gram959_run0Rows.map Grid.ofRows
private theorem box27686_17_gram959_run0_eq : (box27686_17_gram957_right.bind (run row27686Orientation.signs 32 0x98b6967598a3a983a38286718261762132a0a940213086b996b89675867561758573a27382738173975387a18671405195418541762184a032a09840213021a761a5a27381738073a65376539143635250a14051503184a032709740632043a732a787a35273a0738073a0726072a371537170313270)) = box27686_17_gram959_run0 := by decide +kernel

private def box27686_17_gram959_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram959_run0.bind (run row27686Orientation.signs 27 0x98b6967598a3a983a38286718261762132a0a940213086b996b89675867561758573a27382738173975387a186714051954185417621))).map Grid.toRows)
private def box27686_17_gram959_run32 : Option (Grid 12) := box27686_17_gram959_run32Rows.map Grid.ofRows
private theorem box27686_17_gram959_run32_eq : (box27686_17_gram959_run0.bind (run row27686Orientation.signs 27 0x98b6967598a3a983a38286718261762132a0a940213086b996b89675867561758573a27382738173975387a186714051954185417621)) = box27686_17_gram959_run32 := by decide +kernel

private theorem box27686_17_gram959_run : box27686_17_gram957_right.bind (run row27686Orientation.signs 59 0x98b6967598a3a983a38286718261762132a0a940213086b996b89675867561758573a27382738173975387a18671405195418541762184a032a09840213021a761a5a27381738073a65376539143635250a14051503184a032709740632043a732a787a35273a0738073a0726072a371537170313270) = box27686_17_gram959_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x98b6967598a3a983a38286718261762132a0a940213086b996b89675867561758573a27382738173975387a18671405195418541762184a032a09840213021a761a5a27381738073a65376539143635250a14051503184a032709740632043a732a787a35273a0738073a0726072a371537170313270 box27686_17_gram959_run0_eq (box27686_17_gram959_run32_eq)

def box27686_17_gram959 : Tree 12 := .close 59 0x98b6967598a3a983a38286718261762132a0a940213086b996b89675867561758573a27382738173975387a18671405195418541762184a032a09840213021a761a5a27381738073a65376539143635250a14051503184a032709740632043a732a787a35273a0738073a0726072a371537170313270
private theorem box27686_17_gram959_checked : box27686_17_gram959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram957_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram959_run (by decide +kernel)

def box27686_17_gram957 : Tree 12 := .split 10 0x847140515031537187a3507375a154a1a471a371 3 7 (93842460516065) box27686_17_gram958 box27686_17_gram959
private theorem box27686_17_gram957_checked : box27686_17_gram957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram953_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram957_run box27686_17_gram957_left_eq box27686_17_gram957_right_eq box27686_17_gram958_checked box27686_17_gram959_checked

def box27686_17_gram953 : Tree 12 := .split 3 0x547176517031 1 10 (103422215487222) box27686_17_gram954 box27686_17_gram957
private theorem box27686_17_gram953_checked : box27686_17_gram953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram943_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram953_run box27686_17_gram953_left_eq box27686_17_gram953_right_eq box27686_17_gram954_checked box27686_17_gram957_checked

def box27686_17_gram943 : Tree 12 := .split 3 0x923087a3a371 1 7 (-34295154944767) box27686_17_gram944 box27686_17_gram953
theorem box27686_17_gram943_checked : box27686_17_gram943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram942_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram943_run box27686_17_gram943_left_eq box27686_17_gram943_right_eq box27686_17_gram944_checked box27686_17_gram953_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

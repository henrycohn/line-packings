module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box14.Bounds

/-! # Gram checks for row 13231 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram23_left.bind (run row13231Orientation.signs 2 0x6497ba74))).map Grid.toRows)
private def box13231_14_gram24_run0 : Option (Grid 12) := box13231_14_gram24_run0Rows.map Grid.ofRows
private theorem box13231_14_gram24_run0_eq : (box13231_14_gram23_left.bind (run row13231Orientation.signs 2 0x6497ba74)) = box13231_14_gram24_run0 := by decide +kernel

private theorem box13231_14_gram24_run : box13231_14_gram23_left.bind (run row13231Orientation.signs 2 0x6497ba74) = box13231_14_gram24_run0 :=
  box13231_14_gram24_run0_eq

private def box13231_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram24_run0 0 0 3 4 (50056480677171) false).map Grid.toRows)
private def box13231_14_gram24_left : Option (Grid 12) := box13231_14_gram24_leftRows.map Grid.ofRows
private theorem box13231_14_gram24_left_eq : splitChild? row13231Orientation.signs box13231_14_gram24_run0 0 0 3 4 (50056480677171) false = box13231_14_gram24_left := by decide +kernel

private def box13231_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram24_run0 0 0 3 4 (50056480677171) true).map Grid.toRows)
private def box13231_14_gram24_right : Option (Grid 12) := box13231_14_gram24_rightRows.map Grid.ofRows
private theorem box13231_14_gram24_right_eq : splitChild? row13231Orientation.signs box13231_14_gram24_run0 0 0 3 4 (50056480677171) true = box13231_14_gram24_right := by decide +kernel

private def box13231_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram24_left.bind (run row13231Orientation.signs 15 0x704370b3b043b3a7a3b4b3a7a3b4a374b05454b35043b3a7a3b490414031))).map Grid.toRows)
private def box13231_14_gram25_run0 : Option (Grid 12) := box13231_14_gram25_run0Rows.map Grid.ofRows
private theorem box13231_14_gram25_run0_eq : (box13231_14_gram24_left.bind (run row13231Orientation.signs 15 0x704370b3b043b3a7a3b4b3a7a3b4a374b05454b35043b3a7a3b490414031)) = box13231_14_gram25_run0 := by decide +kernel

private theorem box13231_14_gram25_run : box13231_14_gram24_left.bind (run row13231Orientation.signs 15 0x704370b3b043b3a7a3b4b3a7a3b4a374b05454b35043b3a7a3b490414031) = box13231_14_gram25_run0 :=
  box13231_14_gram25_run0_eq

private def box13231_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram25_run0 0 0 4 7 (-104056390865289) false).map Grid.toRows)
private def box13231_14_gram25_left : Option (Grid 12) := box13231_14_gram25_leftRows.map Grid.ofRows
private theorem box13231_14_gram25_left_eq : splitChild? row13231Orientation.signs box13231_14_gram25_run0 0 0 4 7 (-104056390865289) false = box13231_14_gram25_left := by decide +kernel

private def box13231_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram25_run0 0 0 4 7 (-104056390865289) true).map Grid.toRows)
private def box13231_14_gram25_right : Option (Grid 12) := box13231_14_gram25_rightRows.map Grid.ofRows
private theorem box13231_14_gram25_right_eq : splitChild? row13231Orientation.signs box13231_14_gram25_run0 0 0 4 7 (-104056390865289) true = box13231_14_gram25_right := by decide +kernel

private def box13231_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram25_left.bind (run row13231Orientation.signs 32 0xa9b7a1b4b9a4a9b7b1a7a1b4b9a4a9b7b1a7a1b4b9a4605276a16170a9b7b1a7b9a45043605276a16170a9b7b9a465a454b3a9b7a5b7b3a7a3b4a1b4b9a4a9b7b3a7b1a7a3b4a1b4b9a4754350436052a9b7b3a7b1a7a3b4a1b4b9a476a465a4619454b39071a9b7a5b7b3a7b1a76497a3b4ba74b974a974a3749374b174a174917484737543))).map Grid.toRows)
private def box13231_14_gram26_run0 : Option (Grid 12) := box13231_14_gram26_run0Rows.map Grid.ofRows
private theorem box13231_14_gram26_run0_eq : (box13231_14_gram25_left.bind (run row13231Orientation.signs 32 0xa9b7a1b4b9a4a9b7b1a7a1b4b9a4a9b7b1a7a1b4b9a4605276a16170a9b7b1a7b9a45043605276a16170a9b7b9a465a454b3a9b7a5b7b3a7a3b4a1b4b9a4a9b7b3a7b1a7a3b4a1b4b9a4754350436052a9b7b3a7b1a7a3b4a1b4b9a476a465a4619454b39071a9b7a5b7b3a7b1a76497a3b4ba74b974a974a3749374b174a174917484737543)) = box13231_14_gram26_run0 := by decide +kernel

private def box13231_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram26_run0.bind (run row13231Orientation.signs 32 0xa9b7a1b4b9a4a9b7b1a7a1b4b9a4a9b7b1a7a1b4b9a4605276a16170a9b7b1a7b9a45043605276a16170a9b7b9a465a454b3a9b7a5b7b3a7a3b4a1b4b9a4a9b7b3a7b1a7a3b4))).map Grid.toRows)
private def box13231_14_gram26_run32 : Option (Grid 12) := box13231_14_gram26_run32Rows.map Grid.ofRows
private theorem box13231_14_gram26_run32_eq : (box13231_14_gram26_run0.bind (run row13231Orientation.signs 32 0xa9b7a1b4b9a4a9b7b1a7a1b4b9a4a9b7b1a7a1b4b9a4605276a16170a9b7b1a7b9a45043605276a16170a9b7b9a465a454b3a9b7a5b7b3a7a3b4a1b4b9a4a9b7b3a7b1a7a3b4)) = box13231_14_gram26_run32 := by decide +kernel

private def box13231_14_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram26_run32.bind (run row13231Orientation.signs 3 0xa9b7a1b4b9a4))).map Grid.toRows)
private def box13231_14_gram26_run64 : Option (Grid 12) := box13231_14_gram26_run64Rows.map Grid.ofRows
private theorem box13231_14_gram26_run64_eq : (box13231_14_gram26_run32.bind (run row13231Orientation.signs 3 0xa9b7a1b4b9a4)) = box13231_14_gram26_run64 := by decide +kernel

private theorem box13231_14_gram26_run : box13231_14_gram25_left.bind (run row13231Orientation.signs 67 0xa9b7a1b4b9a4a9b7b1a7a1b4b9a4a9b7b1a7a1b4b9a4605276a16170a9b7b1a7b9a45043605276a16170a9b7b9a465a454b3a9b7a5b7b3a7a3b4a1b4b9a4a9b7b3a7b1a7a3b4a1b4b9a4754350436052a9b7b3a7b1a7a3b4a1b4b9a476a465a4619454b39071a9b7a5b7b3a7b1a76497a3b4ba74b974a974a3749374b174a174917484737543) = box13231_14_gram26_run64 :=
  run_from_eq row13231Orientation.signs 32 35 0xa9b7a1b4b9a4a9b7b1a7a1b4b9a4a9b7b1a7a1b4b9a4605276a16170a9b7b1a7b9a45043605276a16170a9b7b9a465a454b3a9b7a5b7b3a7a3b4a1b4b9a4a9b7b3a7b1a7a3b4a1b4b9a4754350436052a9b7b3a7b1a7a3b4a1b4b9a476a465a4619454b39071a9b7a5b7b3a7b1a76497a3b4ba74b974a974a3749374b174a174917484737543 box13231_14_gram26_run0_eq (run_from_eq row13231Orientation.signs 32 3 0xa9b7a1b4b9a4a9b7b1a7a1b4b9a4a9b7b1a7a1b4b9a4605276a16170a9b7b1a7b9a45043605276a16170a9b7b9a465a454b3a9b7a5b7b3a7a3b4a1b4b9a4a9b7b3a7b1a7a3b4 box13231_14_gram26_run32_eq (box13231_14_gram26_run64_eq))

private def box13231_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram26_run64 0 0 3 4 (39417421467940) false).map Grid.toRows)
private def box13231_14_gram26_left : Option (Grid 12) := box13231_14_gram26_leftRows.map Grid.ofRows
private theorem box13231_14_gram26_left_eq : splitChild? row13231Orientation.signs box13231_14_gram26_run64 0 0 3 4 (39417421467940) false = box13231_14_gram26_left := by decide +kernel

private def box13231_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram26_run64 0 0 3 4 (39417421467940) true).map Grid.toRows)
private def box13231_14_gram26_right : Option (Grid 12) := box13231_14_gram26_rightRows.map Grid.ofRows
private theorem box13231_14_gram26_right_eq : splitChild? row13231Orientation.signs box13231_14_gram26_run64 0 0 3 4 (39417421467940) true = box13231_14_gram26_right := by decide +kernel

private def box13231_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram26_left.bind (run row13231Orientation.signs 32 0x9076605276a176909780617060b990a6a1b4a0b4b6a465a46194a984a974b174a9b354b37183a873b943b1438143b043904380435043605276a16470a5b7b3a7a3b465a4a584938454b384737543704350434031))).map Grid.toRows)
private def box13231_14_gram27_run0 : Option (Grid 12) := box13231_14_gram27_run0Rows.map Grid.ofRows
private theorem box13231_14_gram27_run0_eq : (box13231_14_gram26_left.bind (run row13231Orientation.signs 32 0x9076605276a176909780617060b990a6a1b4a0b4b6a465a46194a984a974b174a9b354b37183a873b943b1438143b043904380435043605276a16470a5b7b3a7a3b465a4a584938454b384737543704350434031)) = box13231_14_gram27_run0 := by decide +kernel

private def box13231_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram27_run0.bind (run row13231Orientation.signs 10 0x9076605276a176909780617060b990a6a1b4a0b4))).map Grid.toRows)
private def box13231_14_gram27_run32 : Option (Grid 12) := box13231_14_gram27_run32Rows.map Grid.ofRows
private theorem box13231_14_gram27_run32_eq : (box13231_14_gram27_run0.bind (run row13231Orientation.signs 10 0x9076605276a176909780617060b990a6a1b4a0b4)) = box13231_14_gram27_run32 := by decide +kernel

private theorem box13231_14_gram27_run : box13231_14_gram26_left.bind (run row13231Orientation.signs 42 0x9076605276a176909780617060b990a6a1b4a0b4b6a465a46194a984a974b174a9b354b37183a873b943b1438143b043904380435043605276a16470a5b7b3a7a3b465a4a584938454b384737543704350434031) = box13231_14_gram27_run32 :=
  run_from_eq row13231Orientation.signs 32 10 0x9076605276a176909780617060b990a6a1b4a0b4b6a465a46194a984a974b174a9b354b37183a873b943b1438143b043904380435043605276a16470a5b7b3a7a3b465a4a584938454b384737543704350434031 box13231_14_gram27_run0_eq (box13231_14_gram27_run32_eq)

def box13231_14_gram27 : Tree 12 := .close 42 0x9076605276a176909780617060b990a6a1b4a0b4b6a465a46194a984a974b174a9b354b37183a873b943b1438143b043904380435043605276a16470a5b7b3a7a3b465a4a584938454b384737543704350434031
private theorem box13231_14_gram27_checked : box13231_14_gram27.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box13231_14_gram27_run (by decide +kernel)

private def box13231_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram26_right.bind (run row13231Orientation.signs 13 0x8374849090a6a0b4908460748473b0438043704376a140316170))).map Grid.toRows)
private def box13231_14_gram28_run0 : Option (Grid 12) := box13231_14_gram28_run0Rows.map Grid.ofRows
private theorem box13231_14_gram28_run0_eq : (box13231_14_gram26_right.bind (run row13231Orientation.signs 13 0x8374849090a6a0b4908460748473b0438043704376a140316170)) = box13231_14_gram28_run0 := by decide +kernel

private theorem box13231_14_gram28_run : box13231_14_gram26_right.bind (run row13231Orientation.signs 13 0x8374849090a6a0b4908460748473b0438043704376a140316170) = box13231_14_gram28_run0 :=
  box13231_14_gram28_run0_eq

def box13231_14_gram28 : Tree 12 := .close 13 0x8374849090a6a0b4908460748473b0438043704376a140316170
private theorem box13231_14_gram28_checked : box13231_14_gram28.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box13231_14_gram28_run (by decide +kernel)

def box13231_14_gram26 : Tree 12 := .split 67 0xa9b7a1b4b9a4a9b7b1a7a1b4b9a4a9b7b1a7a1b4b9a4605276a16170a9b7b1a7b9a45043605276a16170a9b7b9a465a454b3a9b7a5b7b3a7a3b4a1b4b9a4a9b7b3a7b1a7a3b4a1b4b9a4754350436052a9b7b3a7b1a7a3b4a1b4b9a476a465a4619454b39071a9b7a5b7b3a7b1a76497a3b4ba74b974a974a3749374b174a174917484737543 3 4 (39417421467940) box13231_14_gram27 box13231_14_gram28
private theorem box13231_14_gram26_checked : box13231_14_gram26.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box13231_14_gram26_run box13231_14_gram26_left_eq box13231_14_gram26_right_eq box13231_14_gram27_checked box13231_14_gram28_checked

private def box13231_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram25_right.bind (run row13231Orientation.signs 22 0x605265a4a5b750435174754351b4b9a4a974b17454b3a873a9b7b3a7b1a7b6a476a4ba74b974a374a1748473))).map Grid.toRows)
private def box13231_14_gram29_run0 : Option (Grid 12) := box13231_14_gram29_run0Rows.map Grid.ofRows
private theorem box13231_14_gram29_run0_eq : (box13231_14_gram25_right.bind (run row13231Orientation.signs 22 0x605265a4a5b750435174754351b4b9a4a974b17454b3a873a9b7b3a7b1a7b6a476a4ba74b974a374a1748473)) = box13231_14_gram29_run0 := by decide +kernel

private theorem box13231_14_gram29_run : box13231_14_gram25_right.bind (run row13231Orientation.signs 22 0x605265a4a5b750435174754351b4b9a4a974b17454b3a873a9b7b3a7b1a7b6a476a4ba74b974a374a1748473) = box13231_14_gram29_run0 :=
  box13231_14_gram29_run0_eq

private def box13231_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram29_run0 0 0 3 4 (39417421467940) false).map Grid.toRows)
private def box13231_14_gram29_left : Option (Grid 12) := box13231_14_gram29_leftRows.map Grid.ofRows
private theorem box13231_14_gram29_left_eq : splitChild? row13231Orientation.signs box13231_14_gram29_run0 0 0 3 4 (39417421467940) false = box13231_14_gram29_left := by decide +kernel

private def box13231_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram29_run0 0 0 3 4 (39417421467940) true).map Grid.toRows)
private def box13231_14_gram29_right : Option (Grid 12) := box13231_14_gram29_rightRows.map Grid.ofRows
private theorem box13231_14_gram29_right_eq : splitChild? row13231Orientation.signs box13231_14_gram29_run0 0 0 3 4 (39417421467940) true = box13231_14_gram29_right := by decide +kernel

private def box13231_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram29_left.bind (run row13231Orientation.signs 32 0x90a6a09660949084a974605265a18490978064706170609790a651435043605276a165a1a071617061a8a5b7a1b4a0b4538454b371837543b14381435143904380435043605265a461949384538454b384739143704350434031))).map Grid.toRows)
private def box13231_14_gram30_run0 : Option (Grid 12) := box13231_14_gram30_run0Rows.map Grid.ofRows
private theorem box13231_14_gram30_run0_eq : (box13231_14_gram29_left.bind (run row13231Orientation.signs 32 0x90a6a09660949084a974605265a18490978064706170609790a651435043605276a165a1a071617061a8a5b7a1b4a0b4538454b371837543b14381435143904380435043605265a461949384538454b384739143704350434031)) = box13231_14_gram30_run0 := by decide +kernel

private def box13231_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram30_run0.bind (run row13231Orientation.signs 13 0x90a6a09660949084a974605265a18490978064706170609790a6))).map Grid.toRows)
private def box13231_14_gram30_run32 : Option (Grid 12) := box13231_14_gram30_run32Rows.map Grid.ofRows
private theorem box13231_14_gram30_run32_eq : (box13231_14_gram30_run0.bind (run row13231Orientation.signs 13 0x90a6a09660949084a974605265a18490978064706170609790a6)) = box13231_14_gram30_run32 := by decide +kernel

private theorem box13231_14_gram30_run : box13231_14_gram29_left.bind (run row13231Orientation.signs 45 0x90a6a09660949084a974605265a18490978064706170609790a651435043605276a165a1a071617061a8a5b7a1b4a0b4538454b371837543b14381435143904380435043605265a461949384538454b384739143704350434031) = box13231_14_gram30_run32 :=
  run_from_eq row13231Orientation.signs 32 13 0x90a6a09660949084a974605265a18490978064706170609790a651435043605276a165a1a071617061a8a5b7a1b4a0b4538454b371837543b14381435143904380435043605265a461949384538454b384739143704350434031 box13231_14_gram30_run0_eq (box13231_14_gram30_run32_eq)

def box13231_14_gram30 : Tree 12 := .close 45 0x90a6a09660949084a974605265a18490978064706170609790a651435043605276a165a1a071617061a8a5b7a1b4a0b4538454b371837543b14381435143904380435043605265a461949384538454b384739143704350434031
private theorem box13231_14_gram30_checked : box13231_14_gram30.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box13231_14_gram30_run (by decide +kernel)

private def box13231_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram29_right.bind (run row13231Orientation.signs 30 0x8374849090a660748043605276a1617060b961a890a6a1b4a0b465a4619490849174a074907454b38473a073b14381437143b0438043704350434031))).map Grid.toRows)
private def box13231_14_gram31_run0 : Option (Grid 12) := box13231_14_gram31_run0Rows.map Grid.ofRows
private theorem box13231_14_gram31_run0_eq : (box13231_14_gram29_right.bind (run row13231Orientation.signs 30 0x8374849090a660748043605276a1617060b961a890a6a1b4a0b465a4619490849174a074907454b38473a073b14381437143b0438043704350434031)) = box13231_14_gram31_run0 := by decide +kernel

private theorem box13231_14_gram31_run : box13231_14_gram29_right.bind (run row13231Orientation.signs 30 0x8374849090a660748043605276a1617060b961a890a6a1b4a0b465a4619490849174a074907454b38473a073b14381437143b0438043704350434031) = box13231_14_gram31_run0 :=
  box13231_14_gram31_run0_eq

def box13231_14_gram31 : Tree 12 := .close 30 0x8374849090a660748043605276a1617060b961a890a6a1b4a0b465a4619490849174a074907454b38473a073b14381437143b0438043704350434031
private theorem box13231_14_gram31_checked : box13231_14_gram31.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box13231_14_gram31_run (by decide +kernel)

def box13231_14_gram29 : Tree 12 := .split 22 0x605265a4a5b750435174754351b4b9a4a974b17454b3a873a9b7b3a7b1a7b6a476a4ba74b974a374a1748473 3 4 (39417421467940) box13231_14_gram30 box13231_14_gram31
private theorem box13231_14_gram29_checked : box13231_14_gram29.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box13231_14_gram29_run box13231_14_gram29_left_eq box13231_14_gram29_right_eq box13231_14_gram30_checked box13231_14_gram31_checked

def box13231_14_gram25 : Tree 12 := .split 15 0x704370b3b043b3a7a3b4b3a7a3b4a374b05454b35043b3a7a3b490414031 4 7 (-104056390865289) box13231_14_gram26 box13231_14_gram29
private theorem box13231_14_gram25_checked : box13231_14_gram25.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box13231_14_gram25_run box13231_14_gram25_left_eq box13231_14_gram25_right_eq box13231_14_gram26_checked box13231_14_gram29_checked

private def box13231_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram24_right.bind (run row13231Orientation.signs 9 0x70838043a3b49374b0548473504390414031))).map Grid.toRows)
private def box13231_14_gram32_run0 : Option (Grid 12) := box13231_14_gram32_run0Rows.map Grid.ofRows
private theorem box13231_14_gram32_run0_eq : (box13231_14_gram24_right.bind (run row13231Orientation.signs 9 0x70838043a3b49374b0548473504390414031)) = box13231_14_gram32_run0 := by decide +kernel

private theorem box13231_14_gram32_run : box13231_14_gram24_right.bind (run row13231Orientation.signs 9 0x70838043a3b49374b0548473504390414031) = box13231_14_gram32_run0 :=
  box13231_14_gram32_run0_eq

private def box13231_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram32_run0 0 0 4 7 (-104056390865289) false).map Grid.toRows)
private def box13231_14_gram32_left : Option (Grid 12) := box13231_14_gram32_leftRows.map Grid.ofRows
private theorem box13231_14_gram32_left_eq : splitChild? row13231Orientation.signs box13231_14_gram32_run0 0 0 4 7 (-104056390865289) false = box13231_14_gram32_left := by decide +kernel

private def box13231_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram32_run0 0 0 4 7 (-104056390865289) true).map Grid.toRows)
private def box13231_14_gram32_right : Option (Grid 12) := box13231_14_gram32_rightRows.map Grid.ofRows
private theorem box13231_14_gram32_right_eq : splitChild? row13231Orientation.signs box13231_14_gram32_run0 0 0 4 7 (-104056390865289) true = box13231_14_gram32_right := by decide +kernel

private def box13231_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram32_left.bind (run row13231Orientation.signs 22 0x605265a4a5b7a5b375435043b140a5b7a3b454b3b043b3a7b6a476a46194a3746497a3b4ba74a974b3749174))).map Grid.toRows)
private def box13231_14_gram33_run0 : Option (Grid 12) := box13231_14_gram33_run0Rows.map Grid.ofRows
private theorem box13231_14_gram33_run0_eq : (box13231_14_gram32_left.bind (run row13231Orientation.signs 22 0x605265a4a5b7a5b375435043b140a5b7a3b454b3b043b3a7b6a476a46194a3746497a3b4ba74a974b3749174)) = box13231_14_gram33_run0 := by decide +kernel

private theorem box13231_14_gram33_run : box13231_14_gram32_left.bind (run row13231Orientation.signs 22 0x605265a4a5b7a5b375435043b140a5b7a3b454b3b043b3a7b6a476a46194a3746497a3b4ba74a974b3749174) = box13231_14_gram33_run0 :=
  box13231_14_gram33_run0_eq

private def box13231_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram33_run0 0 0 3 4 (60695539886401) false).map Grid.toRows)
private def box13231_14_gram33_left : Option (Grid 12) := box13231_14_gram33_leftRows.map Grid.ofRows
private theorem box13231_14_gram33_left_eq : splitChild? row13231Orientation.signs box13231_14_gram33_run0 0 0 3 4 (60695539886401) false = box13231_14_gram33_left := by decide +kernel

private def box13231_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram33_run0 0 0 3 4 (60695539886401) true).map Grid.toRows)
private def box13231_14_gram33_right : Option (Grid 12) := box13231_14_gram33_rightRows.map Grid.ofRows
private theorem box13231_14_gram33_right_eq : splitChild? row13231Orientation.signs box13231_14_gram33_run0 0 0 3 4 (60695539886401) true = box13231_14_gram33_right := by decide +kernel

private def box13231_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram33_left.bind (run row13231Orientation.signs 30 0x60949084804360528490647090a6a0b465a46074a5b354b3b0439043804350436052a9b7a5b7b3a7a3b465a4a584938454b384737543704350434031))).map Grid.toRows)
private def box13231_14_gram34_run0 : Option (Grid 12) := box13231_14_gram34_run0Rows.map Grid.ofRows
private theorem box13231_14_gram34_run0_eq : (box13231_14_gram33_left.bind (run row13231Orientation.signs 30 0x60949084804360528490647090a6a0b465a46074a5b354b3b0439043804350436052a9b7a5b7b3a7a3b465a4a584938454b384737543704350434031)) = box13231_14_gram34_run0 := by decide +kernel

private theorem box13231_14_gram34_run : box13231_14_gram33_left.bind (run row13231Orientation.signs 30 0x60949084804360528490647090a6a0b465a46074a5b354b3b0439043804350436052a9b7a5b7b3a7a3b465a4a584938454b384737543704350434031) = box13231_14_gram34_run0 :=
  box13231_14_gram34_run0_eq

def box13231_14_gram34 : Tree 12 := .close 30 0x60949084804360528490647090a6a0b465a46074a5b354b3b0439043804350436052a9b7a5b7b3a7a3b465a4a584938454b384737543704350434031
private theorem box13231_14_gram34_checked : box13231_14_gram34.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box13231_14_gram34_run (by decide +kernel)

private def box13231_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram33_right.bind (run row13231Orientation.signs 32 0x605265a1a56160316170634051406520431063b94098a5b7619791769076b9a4758493845084b6538043605276a163a08490647061706520a9b761979076b9a4607465b3754351435043605276a163a06170a9b790a6a3b4b9a4607465b354b3714380435043605276a163a0a9b7b3a763a7a3b4a1b4a0b465a4a3749074607454b371838473b1438143b0437043504390414031))).map Grid.toRows)
private def box13231_14_gram35_run0 : Option (Grid 12) := box13231_14_gram35_run0Rows.map Grid.ofRows
private theorem box13231_14_gram35_run0_eq : (box13231_14_gram33_right.bind (run row13231Orientation.signs 32 0x605265a1a56160316170634051406520431063b94098a5b7619791769076b9a4758493845084b6538043605276a163a08490647061706520a9b761979076b9a4607465b3754351435043605276a163a06170a9b790a6a3b4b9a4607465b354b3714380435043605276a163a0a9b7b3a763a7a3b4a1b4a0b465a4a3749074607454b371838473b1438143b0437043504390414031)) = box13231_14_gram35_run0 := by decide +kernel

private def box13231_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram35_run0.bind (run row13231Orientation.signs 32 0x605265a1a56160316170634051406520431063b94098a5b7619791769076b9a4758493845084b6538043605276a163a08490647061706520a9b761979076b9a4607465b3754351435043605276a163a06170a9b7))).map Grid.toRows)
private def box13231_14_gram35_run32 : Option (Grid 12) := box13231_14_gram35_run32Rows.map Grid.ofRows
private theorem box13231_14_gram35_run32_eq : (box13231_14_gram35_run0.bind (run row13231Orientation.signs 32 0x605265a1a56160316170634051406520431063b94098a5b7619791769076b9a4758493845084b6538043605276a163a08490647061706520a9b761979076b9a4607465b3754351435043605276a163a06170a9b7)) = box13231_14_gram35_run32 := by decide +kernel

private def box13231_14_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram35_run32.bind (run row13231Orientation.signs 10 0x605265a1a56160316170634051406520431063b9))).map Grid.toRows)
private def box13231_14_gram35_run64 : Option (Grid 12) := box13231_14_gram35_run64Rows.map Grid.ofRows
private theorem box13231_14_gram35_run64_eq : (box13231_14_gram35_run32.bind (run row13231Orientation.signs 10 0x605265a1a56160316170634051406520431063b9)) = box13231_14_gram35_run64 := by decide +kernel

private theorem box13231_14_gram35_run : box13231_14_gram33_right.bind (run row13231Orientation.signs 74 0x605265a1a56160316170634051406520431063b94098a5b7619791769076b9a4758493845084b6538043605276a163a08490647061706520a9b761979076b9a4607465b3754351435043605276a163a06170a9b790a6a3b4b9a4607465b354b3714380435043605276a163a0a9b7b3a763a7a3b4a1b4a0b465a4a3749074607454b371838473b1438143b0437043504390414031) = box13231_14_gram35_run64 :=
  run_from_eq row13231Orientation.signs 32 42 0x605265a1a56160316170634051406520431063b94098a5b7619791769076b9a4758493845084b6538043605276a163a08490647061706520a9b761979076b9a4607465b3754351435043605276a163a06170a9b790a6a3b4b9a4607465b354b3714380435043605276a163a0a9b7b3a763a7a3b4a1b4a0b465a4a3749074607454b371838473b1438143b0437043504390414031 box13231_14_gram35_run0_eq (run_from_eq row13231Orientation.signs 32 10 0x605265a1a56160316170634051406520431063b94098a5b7619791769076b9a4758493845084b6538043605276a163a08490647061706520a9b761979076b9a4607465b3754351435043605276a163a06170a9b7 box13231_14_gram35_run32_eq (box13231_14_gram35_run64_eq))

def box13231_14_gram35 : Tree 12 := .close 74 0x605265a1a56160316170634051406520431063b94098a5b7619791769076b9a4758493845084b6538043605276a163a08490647061706520a9b761979076b9a4607465b3754351435043605276a163a06170a9b790a6a3b4b9a4607465b354b3714380435043605276a163a0a9b7b3a763a7a3b4a1b4a0b465a4a3749074607454b371838473b1438143b0437043504390414031
private theorem box13231_14_gram35_checked : box13231_14_gram35.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box13231_14_gram35_run (by decide +kernel)

def box13231_14_gram33 : Tree 12 := .split 22 0x605265a4a5b7a5b375435043b140a5b7a3b454b3b043b3a7b6a476a46194a3746497a3b4ba74a974b3749174 3 4 (60695539886401) box13231_14_gram34 box13231_14_gram35
private theorem box13231_14_gram33_checked : box13231_14_gram33.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box13231_14_gram33_run box13231_14_gram33_left_eq box13231_14_gram33_right_eq box13231_14_gram34_checked box13231_14_gram35_checked

private def box13231_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram32_right.bind (run row13231Orientation.signs 12 0x5140b9a4a97454b3a9b7b3a7b1a7b6a476a4ba74b974a374))).map Grid.toRows)
private def box13231_14_gram36_run0 : Option (Grid 12) := box13231_14_gram36_run0Rows.map Grid.ofRows
private theorem box13231_14_gram36_run0_eq : (box13231_14_gram32_right.bind (run row13231Orientation.signs 12 0x5140b9a4a97454b3a9b7b3a7b1a7b6a476a4ba74b974a374)) = box13231_14_gram36_run0 := by decide +kernel

private theorem box13231_14_gram36_run : box13231_14_gram32_right.bind (run row13231Orientation.signs 12 0x5140b9a4a97454b3a9b7b3a7b1a7b6a476a4ba74b974a374) = box13231_14_gram36_run0 :=
  box13231_14_gram36_run0_eq

private def box13231_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram36_run0 0 0 3 4 (60695539886401) false).map Grid.toRows)
private def box13231_14_gram36_left : Option (Grid 12) := box13231_14_gram36_leftRows.map Grid.ofRows
private theorem box13231_14_gram36_left_eq : splitChild? row13231Orientation.signs box13231_14_gram36_run0 0 0 3 4 (60695539886401) false = box13231_14_gram36_left := by decide +kernel

private def box13231_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram36_run0 0 0 3 4 (60695539886401) true).map Grid.toRows)
private def box13231_14_gram36_right : Option (Grid 12) := box13231_14_gram36_rightRows.map Grid.ofRows
private theorem box13231_14_gram36_right_eq : splitChild? row13231Orientation.signs box13231_14_gram36_run0 0 0 3 4 (60695539886401) true = box13231_14_gram36_right := by decide +kernel

private def box13231_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram36_left.bind (run row13231Orientation.signs 32 0x5432429092403240409892a642a690a6a296a28592b3b253605265a1a52182a032a061704250215060b951a8a5b790a6a296a1b4a0b46194908454b3a8737543b143914381435143b04380435043605276a192b042b0b25060b9b3a7a1b4619493849084a374b1749174907454b384737143b04390438043704350434031))).map Grid.toRows)
private def box13231_14_gram37_run0 : Option (Grid 12) := box13231_14_gram37_run0Rows.map Grid.ofRows
private theorem box13231_14_gram37_run0_eq : (box13231_14_gram36_left.bind (run row13231Orientation.signs 32 0x5432429092403240409892a642a690a6a296a28592b3b253605265a1a52182a032a061704250215060b951a8a5b790a6a296a1b4a0b46194908454b3a8737543b143914381435143b04380435043605276a192b042b0b25060b9b3a7a1b4619493849084a374b1749174907454b384737143b04390438043704350434031)) = box13231_14_gram37_run0 := by decide +kernel

private def box13231_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram37_run0.bind (run row13231Orientation.signs 31 0x5432429092403240409892a642a690a6a296a28592b3b253605265a1a52182a032a061704250215060b951a8a5b790a6a296a1b4a0b46194908454b3a873))).map Grid.toRows)
private def box13231_14_gram37_run32 : Option (Grid 12) := box13231_14_gram37_run32Rows.map Grid.ofRows
private theorem box13231_14_gram37_run32_eq : (box13231_14_gram37_run0.bind (run row13231Orientation.signs 31 0x5432429092403240409892a642a690a6a296a28592b3b253605265a1a52182a032a061704250215060b951a8a5b790a6a296a1b4a0b46194908454b3a873)) = box13231_14_gram37_run32 := by decide +kernel

private theorem box13231_14_gram37_run : box13231_14_gram36_left.bind (run row13231Orientation.signs 63 0x5432429092403240409892a642a690a6a296a28592b3b253605265a1a52182a032a061704250215060b951a8a5b790a6a296a1b4a0b46194908454b3a8737543b143914381435143b04380435043605276a192b042b0b25060b9b3a7a1b4619493849084a374b1749174907454b384737143b04390438043704350434031) = box13231_14_gram37_run32 :=
  run_from_eq row13231Orientation.signs 32 31 0x5432429092403240409892a642a690a6a296a28592b3b253605265a1a52182a032a061704250215060b951a8a5b790a6a296a1b4a0b46194908454b3a8737543b143914381435143b04380435043605276a192b042b0b25060b9b3a7a1b4619493849084a374b1749174907454b384737143b04390438043704350434031 box13231_14_gram37_run0_eq (box13231_14_gram37_run32_eq)

def box13231_14_gram37 : Tree 12 := .close 63 0x5432429092403240409892a642a690a6a296a28592b3b253605265a1a52182a032a061704250215060b951a8a5b790a6a296a1b4a0b46194908454b3a8737543b143914381435143b04380435043605276a192b042b0b25060b9b3a7a1b4619493849084a374b1749174907454b384737143b04390438043704350434031
private theorem box13231_14_gram37_checked : box13231_14_gram37.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box13231_14_gram37_run (by decide +kernel)

private def box13231_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram36_right.bind (run row13231Orientation.signs 27 0xa352a532324042a6a296a2b392b3b25332a04250a296a0b4a5b392b042b0b250b3a793849084a37490748473b0438043704350434031))).map Grid.toRows)
private def box13231_14_gram38_run0 : Option (Grid 12) := box13231_14_gram38_run0Rows.map Grid.ofRows
private theorem box13231_14_gram38_run0_eq : (box13231_14_gram36_right.bind (run row13231Orientation.signs 27 0xa352a532324042a6a296a2b392b3b25332a04250a296a0b4a5b392b042b0b250b3a793849084a37490748473b0438043704350434031)) = box13231_14_gram38_run0 := by decide +kernel

private theorem box13231_14_gram38_run : box13231_14_gram36_right.bind (run row13231Orientation.signs 27 0xa352a532324042a6a296a2b392b3b25332a04250a296a0b4a5b392b042b0b250b3a793849084a37490748473b0438043704350434031) = box13231_14_gram38_run0 :=
  box13231_14_gram38_run0_eq

def box13231_14_gram38 : Tree 12 := .close 27 0xa352a532324042a6a296a2b392b3b25332a04250a296a0b4a5b392b042b0b250b3a793849084a37490748473b0438043704350434031
private theorem box13231_14_gram38_checked : box13231_14_gram38.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box13231_14_gram38_run (by decide +kernel)

def box13231_14_gram36 : Tree 12 := .split 12 0x5140b9a4a97454b3a9b7b3a7b1a7b6a476a4ba74b974a374 3 4 (60695539886401) box13231_14_gram37 box13231_14_gram38
private theorem box13231_14_gram36_checked : box13231_14_gram36.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box13231_14_gram36_run box13231_14_gram36_left_eq box13231_14_gram36_right_eq box13231_14_gram37_checked box13231_14_gram38_checked

def box13231_14_gram32 : Tree 12 := .split 9 0x70838043a3b49374b0548473504390414031 4 7 (-104056390865289) box13231_14_gram33 box13231_14_gram36
private theorem box13231_14_gram32_checked : box13231_14_gram32.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box13231_14_gram32_run box13231_14_gram32_left_eq box13231_14_gram32_right_eq box13231_14_gram33_checked box13231_14_gram36_checked

def box13231_14_gram24 : Tree 12 := .split 2 0x6497ba74 3 4 (50056480677171) box13231_14_gram25 box13231_14_gram32
theorem box13231_14_gram24_checked : box13231_14_gram24.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box13231_14_gram24_run box13231_14_gram24_left_eq box13231_14_gram24_right_eq box13231_14_gram25_checked box13231_14_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.Bounds

/-! # Gram checks for row 27773 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram22_left.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27773_13_gram23_run0 : Option (Grid 12) := box27773_13_gram23_run0Rows.map Grid.ofRows
private theorem box27773_13_gram23_run0_eq : (box27773_13_gram22_left.bind (run row27773Orientation.signs 1 0x4051)) = box27773_13_gram23_run0 := by decide +kernel

private theorem box27773_13_gram23_run : box27773_13_gram22_left.bind (run row27773Orientation.signs 1 0x4051) = box27773_13_gram23_run0 :=
  box27773_13_gram23_run0_eq

private def box27773_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram23_run0 0 0 1 2 (75629228445363) false).map Grid.toRows)
private def box27773_13_gram23_left : Option (Grid 12) := box27773_13_gram23_leftRows.map Grid.ofRows
private theorem box27773_13_gram23_left_eq : splitChild? row27773Orientation.signs box27773_13_gram23_run0 0 0 1 2 (75629228445363) false = box27773_13_gram23_left := by decide +kernel

private def box27773_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram23_run0 0 0 1 2 (75629228445363) true).map Grid.toRows)
private def box27773_13_gram23_right : Option (Grid 12) := box27773_13_gram23_rightRows.map Grid.ofRows
private theorem box27773_13_gram23_right_eq : splitChild? row27773Orientation.signs box27773_13_gram23_run0 0 0 1 2 (75629228445363) true = box27773_13_gram23_right := by decide +kernel

private def box27773_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram23_left.bind (run row27773Orientation.signs 18 0x6072a78170217154a287a265b26470549253905363527532827142517321532152103210))).map Grid.toRows)
private def box27773_13_gram24_run0 : Option (Grid 12) := box27773_13_gram24_run0Rows.map Grid.ofRows
private theorem box27773_13_gram24_run0_eq : (box27773_13_gram23_left.bind (run row27773Orientation.signs 18 0x6072a78170217154a287a265b26470549253905363527532827142517321532152103210)) = box27773_13_gram24_run0 := by decide +kernel

private theorem box27773_13_gram24_run : box27773_13_gram23_left.bind (run row27773Orientation.signs 18 0x6072a78170217154a287a265b26470549253905363527532827142517321532152103210) = box27773_13_gram24_run0 :=
  box27773_13_gram24_run0_eq

private def box27773_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram24_run0 0 0 0 5 (87082582046288) false).map Grid.toRows)
private def box27773_13_gram24_left : Option (Grid 12) := box27773_13_gram24_leftRows.map Grid.ofRows
private theorem box27773_13_gram24_left_eq : splitChild? row27773Orientation.signs box27773_13_gram24_run0 0 0 0 5 (87082582046288) false = box27773_13_gram24_left := by decide +kernel

private def box27773_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram24_run0 0 0 0 5 (87082582046288) true).map Grid.toRows)
private def box27773_13_gram24_right : Option (Grid 12) := box27773_13_gram24_rightRows.map Grid.ofRows
private theorem box27773_13_gram24_right_eq : splitChild? row27773Orientation.signs box27773_13_gram24_run0 0 0 0 5 (87082582046288) true = box27773_13_gram24_right := by decide +kernel

private def box27773_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram24_left.bind (run row27773Orientation.signs 32 0x52ba52b6b276b2a5b764b593a283a35276328271b4909540a2b652b6b276b2a5b365b764b0647154b593905363726072b362b05276327532a671a2717321b49095406120b2a5b064735471547054b593905363726072b36276327532a781a28182717321b49043509540a265b264b0647354715470549053b49264726372b0626352615260527532405142317321532143509250325095405210))).map Grid.toRows)
private def box27773_13_gram25_run0 : Option (Grid 12) := box27773_13_gram25_run0Rows.map Grid.ofRows
private theorem box27773_13_gram25_run0_eq : (box27773_13_gram24_left.bind (run row27773Orientation.signs 32 0x52ba52b6b276b2a5b764b593a283a35276328271b4909540a2b652b6b276b2a5b365b764b0647154b593905363726072b362b05276327532a671a2717321b49095406120b2a5b064735471547054b593905363726072b36276327532a781a28182717321b49043509540a265b264b0647354715470549053b49264726372b0626352615260527532405142317321532143509250325095405210)) = box27773_13_gram25_run0 := by decide +kernel

private def box27773_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram25_run0.bind (run row27773Orientation.signs 32 0x52ba52b6b276b2a5b764b593a283a35276328271b4909540a2b652b6b276b2a5b365b764b0647154b593905363726072b362b05276327532a671a2717321b49095406120b2a5b064735471547054b593905363726072b3627632))).map Grid.toRows)
private def box27773_13_gram25_run32 : Option (Grid 12) := box27773_13_gram25_run32Rows.map Grid.ofRows
private theorem box27773_13_gram25_run32_eq : (box27773_13_gram25_run0.bind (run row27773Orientation.signs 32 0x52ba52b6b276b2a5b764b593a283a35276328271b4909540a2b652b6b276b2a5b365b764b0647154b593905363726072b362b05276327532a671a2717321b49095406120b2a5b064735471547054b593905363726072b3627632)) = box27773_13_gram25_run32 := by decide +kernel

private def box27773_13_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram25_run32.bind (run row27773Orientation.signs 13 0x52ba52b6b276b2a5b764b593a283a35276328271b4909540a2b6))).map Grid.toRows)
private def box27773_13_gram25_run64 : Option (Grid 12) := box27773_13_gram25_run64Rows.map Grid.ofRows
private theorem box27773_13_gram25_run64_eq : (box27773_13_gram25_run32.bind (run row27773Orientation.signs 13 0x52ba52b6b276b2a5b764b593a283a35276328271b4909540a2b6)) = box27773_13_gram25_run64 := by decide +kernel

private theorem box27773_13_gram25_run : box27773_13_gram24_left.bind (run row27773Orientation.signs 77 0x52ba52b6b276b2a5b764b593a283a35276328271b4909540a2b652b6b276b2a5b365b764b0647154b593905363726072b362b05276327532a671a2717321b49095406120b2a5b064735471547054b593905363726072b36276327532a781a28182717321b49043509540a265b264b0647354715470549053b49264726372b0626352615260527532405142317321532143509250325095405210) = box27773_13_gram25_run64 :=
  run_from_eq row27773Orientation.signs 32 45 0x52ba52b6b276b2a5b764b593a283a35276328271b4909540a2b652b6b276b2a5b365b764b0647154b593905363726072b362b05276327532a671a2717321b49095406120b2a5b064735471547054b593905363726072b36276327532a781a28182717321b49043509540a265b264b0647354715470549053b49264726372b0626352615260527532405142317321532143509250325095405210 box27773_13_gram25_run0_eq (run_from_eq row27773Orientation.signs 32 13 0x52ba52b6b276b2a5b764b593a283a35276328271b4909540a2b652b6b276b2a5b365b764b0647154b593905363726072b362b05276327532a671a2717321b49095406120b2a5b064735471547054b593905363726072b3627632 box27773_13_gram25_run32_eq (box27773_13_gram25_run64_eq))

def box27773_13_gram25 : Tree 12 := .close 77 0x52ba52b6b276b2a5b764b593a283a35276328271b4909540a2b652b6b276b2a5b365b764b0647154b593905363726072b362b05276327532a671a2717321b49095406120b2a5b064735471547054b593905363726072b36276327532a781a28182717321b49043509540a265b264b0647354715470549053b49264726372b0626352615260527532405142317321532143509250325095405210
private theorem box27773_13_gram25_checked : box27773_13_gram25.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box27773_13_gram25_run (by decide +kernel)

private def box27773_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram24_right.bind (run row27773Orientation.signs 6 0x954090539540905395404051))).map Grid.toRows)
private def box27773_13_gram26_run0 : Option (Grid 12) := box27773_13_gram26_run0Rows.map Grid.ofRows
private theorem box27773_13_gram26_run0_eq : (box27773_13_gram24_right.bind (run row27773Orientation.signs 6 0x954090539540905395404051)) = box27773_13_gram26_run0 := by decide +kernel

private theorem box27773_13_gram26_run : box27773_13_gram24_right.bind (run row27773Orientation.signs 6 0x954090539540905395404051) = box27773_13_gram26_run0 :=
  box27773_13_gram26_run0_eq

private def box27773_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram26_run0 0 0 1 2 (67638072388190) false).map Grid.toRows)
private def box27773_13_gram26_left : Option (Grid 12) := box27773_13_gram26_leftRows.map Grid.ofRows
private theorem box27773_13_gram26_left_eq : splitChild? row27773Orientation.signs box27773_13_gram26_run0 0 0 1 2 (67638072388190) false = box27773_13_gram26_left := by decide +kernel

private def box27773_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram26_run0 0 0 1 2 (67638072388190) true).map Grid.toRows)
private def box27773_13_gram26_right : Option (Grid 12) := box27773_13_gram26_rightRows.map Grid.ofRows
private theorem box27773_13_gram26_right_eq : splitChild? row27773Orientation.signs box27773_13_gram26_run0 0 0 1 2 (67638072388190) true = box27773_13_gram26_right := by decide +kernel

private def box27773_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram26_left.bind (run row27773Orientation.signs 32 0xa2b4b264a2836472a452a3524251a4b0b490a450a2b652b6b276b2a5b764b064b593a283b043a35276328271a621a321a021b49095406120a2b6b2a5b365a065b0647154b593b04363726072b36276327532a2818271a62173217021b49043506120a265b264b06471549053b492647263726072b0626352615260427532a28182714251732153217021925052103210))).map Grid.toRows)
private def box27773_13_gram27_run0 : Option (Grid 12) := box27773_13_gram27_run0Rows.map Grid.ofRows
private theorem box27773_13_gram27_run0_eq : (box27773_13_gram26_left.bind (run row27773Orientation.signs 32 0xa2b4b264a2836472a452a3524251a4b0b490a450a2b652b6b276b2a5b764b064b593a283b043a35276328271a621a321a021b49095406120a2b6b2a5b365a065b0647154b593b04363726072b36276327532a2818271a62173217021b49043506120a265b264b06471549053b492647263726072b0626352615260427532a28182714251732153217021925052103210)) = box27773_13_gram27_run0 := by decide +kernel

private def box27773_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram27_run0.bind (run row27773Orientation.signs 32 0xa2b4b264a2836472a452a3524251a4b0b490a450a2b652b6b276b2a5b764b064b593a283b043a35276328271a621a321a021b49095406120a2b6b2a5b365a065b0647154b593b04363726072b3627632))).map Grid.toRows)
private def box27773_13_gram27_run32 : Option (Grid 12) := box27773_13_gram27_run32Rows.map Grid.ofRows
private theorem box27773_13_gram27_run32_eq : (box27773_13_gram27_run0.bind (run row27773Orientation.signs 32 0xa2b4b264a2836472a452a3524251a4b0b490a450a2b652b6b276b2a5b764b064b593a283b043a35276328271a621a321a021b49095406120a2b6b2a5b365a065b0647154b593b04363726072b3627632)) = box27773_13_gram27_run32 := by decide +kernel

private def box27773_13_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram27_run32.bind (run row27773Orientation.signs 8 0xa2b4b264a2836472a452a3524251a4b0))).map Grid.toRows)
private def box27773_13_gram27_run64 : Option (Grid 12) := box27773_13_gram27_run64Rows.map Grid.ofRows
private theorem box27773_13_gram27_run64_eq : (box27773_13_gram27_run32.bind (run row27773Orientation.signs 8 0xa2b4b264a2836472a452a3524251a4b0)) = box27773_13_gram27_run64 := by decide +kernel

private theorem box27773_13_gram27_run : box27773_13_gram26_left.bind (run row27773Orientation.signs 72 0xa2b4b264a2836472a452a3524251a4b0b490a450a2b652b6b276b2a5b764b064b593a283b043a35276328271a621a321a021b49095406120a2b6b2a5b365a065b0647154b593b04363726072b36276327532a2818271a62173217021b49043506120a265b264b06471549053b492647263726072b0626352615260427532a28182714251732153217021925052103210) = box27773_13_gram27_run64 :=
  run_from_eq row27773Orientation.signs 32 40 0xa2b4b264a2836472a452a3524251a4b0b490a450a2b652b6b276b2a5b764b064b593a283b043a35276328271a621a321a021b49095406120a2b6b2a5b365a065b0647154b593b04363726072b36276327532a2818271a62173217021b49043506120a265b264b06471549053b492647263726072b0626352615260427532a28182714251732153217021925052103210 box27773_13_gram27_run0_eq (run_from_eq row27773Orientation.signs 32 8 0xa2b4b264a2836472a452a3524251a4b0b490a450a2b652b6b276b2a5b764b064b593a283b043a35276328271a621a321a021b49095406120a2b6b2a5b365a065b0647154b593b04363726072b3627632 box27773_13_gram27_run32_eq (box27773_13_gram27_run64_eq))

def box27773_13_gram27 : Tree 12 := .close 72 0xa2b4b264a2836472a452a3524251a4b0b490a450a2b652b6b276b2a5b764b064b593a283b043a35276328271a621a321a021b49095406120a2b6b2a5b365a065b0647154b593b04363726072b36276327532a2818271a62173217021b49043506120a265b264b06471549053b492647263726072b0626352615260427532a28182714251732153217021925052103210
private theorem box27773_13_gram27_checked : box27773_13_gram27.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box27773_13_gram27_run (by decide +kernel)

private def box27773_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram26_right.bind (run row27773Orientation.signs 32 0xb593b562b362635253213250954052ba52b6b2a5b265a265b593a2839053a352a2818271a621a3219540b365a2657154b593a6739053b362a3526352615276327532a281a3217321532152103210))).map Grid.toRows)
private def box27773_13_gram28_run0 : Option (Grid 12) := box27773_13_gram28_run0Rows.map Grid.ofRows
private theorem box27773_13_gram28_run0_eq : (box27773_13_gram26_right.bind (run row27773Orientation.signs 32 0xb593b562b362635253213250954052ba52b6b2a5b265a265b593a2839053a352a2818271a621a3219540b365a2657154b593a6739053b362a3526352615276327532a281a3217321532152103210)) = box27773_13_gram28_run0 := by decide +kernel

private def box27773_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram28_run0.bind (run row27773Orientation.signs 7 0xb593b562b3626352532132509540))).map Grid.toRows)
private def box27773_13_gram28_run32 : Option (Grid 12) := box27773_13_gram28_run32Rows.map Grid.ofRows
private theorem box27773_13_gram28_run32_eq : (box27773_13_gram28_run0.bind (run row27773Orientation.signs 7 0xb593b562b3626352532132509540)) = box27773_13_gram28_run32 := by decide +kernel

private theorem box27773_13_gram28_run : box27773_13_gram26_right.bind (run row27773Orientation.signs 39 0xb593b562b362635253213250954052ba52b6b2a5b265a265b593a2839053a352a2818271a621a3219540b365a2657154b593a6739053b362a3526352615276327532a281a3217321532152103210) = box27773_13_gram28_run32 :=
  run_from_eq row27773Orientation.signs 32 7 0xb593b562b362635253213250954052ba52b6b2a5b265a265b593a2839053a352a2818271a621a3219540b365a2657154b593a6739053b362a3526352615276327532a281a3217321532152103210 box27773_13_gram28_run0_eq (box27773_13_gram28_run32_eq)

def box27773_13_gram28 : Tree 12 := .close 39 0xb593b562b362635253213250954052ba52b6b2a5b265a265b593a2839053a352a2818271a621a3219540b365a2657154b593a6739053b362a3526352615276327532a281a3217321532152103210
private theorem box27773_13_gram28_checked : box27773_13_gram28.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box27773_13_gram28_run (by decide +kernel)

def box27773_13_gram26 : Tree 12 := .split 6 0x954090539540905395404051 1 2 (67638072388190) box27773_13_gram27 box27773_13_gram28
private theorem box27773_13_gram26_checked : box27773_13_gram26.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box27773_13_gram26_run box27773_13_gram26_left_eq box27773_13_gram26_right_eq box27773_13_gram27_checked box27773_13_gram28_checked

def box27773_13_gram24 : Tree 12 := .split 18 0x6072a78170217154a287a265b26470549253905363527532827142517321532152103210 0 5 (87082582046288) box27773_13_gram25 box27773_13_gram26
private theorem box27773_13_gram24_checked : box27773_13_gram24.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box27773_13_gram24_run box27773_13_gram24_left_eq box27773_13_gram24_right_eq box27773_13_gram25_checked box27773_13_gram26_checked

private def box27773_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram23_right.bind (run row27773Orientation.signs 7 0x8032a281a2878271823173213210))).map Grid.toRows)
private def box27773_13_gram29_run0 : Option (Grid 12) := box27773_13_gram29_run0Rows.map Grid.ofRows
private theorem box27773_13_gram29_run0_eq : (box27773_13_gram23_right.bind (run row27773Orientation.signs 7 0x8032a281a2878271823173213210)) = box27773_13_gram29_run0 := by decide +kernel

private theorem box27773_13_gram29_run : box27773_13_gram23_right.bind (run row27773Orientation.signs 7 0x8032a281a2878271823173213210) = box27773_13_gram29_run0 :=
  box27773_13_gram29_run0_eq

private def box27773_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram29_run0 0 0 0 5 (87082582046288) false).map Grid.toRows)
private def box27773_13_gram29_left : Option (Grid 12) := box27773_13_gram29_leftRows.map Grid.ofRows
private theorem box27773_13_gram29_left_eq : splitChild? row27773Orientation.signs box27773_13_gram29_run0 0 0 0 5 (87082582046288) false = box27773_13_gram29_left := by decide +kernel

private def box27773_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram29_run0 0 0 0 5 (87082582046288) true).map Grid.toRows)
private def box27773_13_gram29_right : Option (Grid 12) := box27773_13_gram29_rightRows.map Grid.ofRows
private theorem box27773_13_gram29_right_eq : splitChild? row27773Orientation.signs box27773_13_gram29_run0 0 0 0 5 (87082582046288) true = box27773_13_gram29_right := by decide +kernel

private def box27773_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram29_left.bind (run row27773Orientation.signs 32 0xa265a083a352a321a450a640a265a065a083a352a321a450a640a265a065a083a352a321a450a640a265a065a450a6409540a065a0836072a352a321a475a2657054604275324051423173214350325053105210))).map Grid.toRows)
private def box27773_13_gram30_run0 : Option (Grid 12) := box27773_13_gram30_run0Rows.map Grid.ofRows
private theorem box27773_13_gram30_run0_eq : (box27773_13_gram29_left.bind (run row27773Orientation.signs 32 0xa265a083a352a321a450a640a265a065a083a352a321a450a640a265a065a083a352a321a450a640a265a065a450a6409540a065a0836072a352a321a475a2657054604275324051423173214350325053105210)) = box27773_13_gram30_run0 := by decide +kernel

private def box27773_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram30_run0.bind (run row27773Orientation.signs 10 0xa265a083a352a321a450a640a265a065a083a352))).map Grid.toRows)
private def box27773_13_gram30_run32 : Option (Grid 12) := box27773_13_gram30_run32Rows.map Grid.ofRows
private theorem box27773_13_gram30_run32_eq : (box27773_13_gram30_run0.bind (run row27773Orientation.signs 10 0xa265a083a352a321a450a640a265a065a083a352)) = box27773_13_gram30_run32 := by decide +kernel

private theorem box27773_13_gram30_run : box27773_13_gram29_left.bind (run row27773Orientation.signs 42 0xa265a083a352a321a450a640a265a065a083a352a321a450a640a265a065a083a352a321a450a640a265a065a450a6409540a065a0836072a352a321a475a2657054604275324051423173214350325053105210) = box27773_13_gram30_run32 :=
  run_from_eq row27773Orientation.signs 32 10 0xa265a083a352a321a450a640a265a065a083a352a321a450a640a265a065a083a352a321a450a640a265a065a450a6409540a065a0836072a352a321a475a2657054604275324051423173214350325053105210 box27773_13_gram30_run0_eq (box27773_13_gram30_run32_eq)

private def box27773_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram30_run32 0 0 1 2 (83620384502535) false).map Grid.toRows)
private def box27773_13_gram30_left : Option (Grid 12) := box27773_13_gram30_leftRows.map Grid.ofRows
private theorem box27773_13_gram30_left_eq : splitChild? row27773Orientation.signs box27773_13_gram30_run32 0 0 1 2 (83620384502535) false = box27773_13_gram30_left := by decide +kernel

private def box27773_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram30_run32 0 0 1 2 (83620384502535) true).map Grid.toRows)
private def box27773_13_gram30_right : Option (Grid 12) := box27773_13_gram30_rightRows.map Grid.ofRows
private theorem box27773_13_gram30_right_eq : splitChild? row27773Orientation.signs box27773_13_gram30_run32 0 0 1 2 (83620384502535) true = box27773_13_gram30_right := by decide +kernel

private def box27773_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram30_left.bind (run row27773Orientation.signs 32 0xa054a083a452a352425140515021a4b0b490a250a0b952b6b2a5b0a5b265b065b593a283a0839053b362a352b052a321a95063509540b2a560a5a265a065b593a283a08390536072b362a352a2818271a3217021a6409540a265b2647154a08390536372a35263527532425173215321a64052103210))).map Grid.toRows)
private def box27773_13_gram31_run0 : Option (Grid 12) := box27773_13_gram31_run0Rows.map Grid.ofRows
private theorem box27773_13_gram31_run0_eq : (box27773_13_gram30_left.bind (run row27773Orientation.signs 32 0xa054a083a452a352425140515021a4b0b490a250a0b952b6b2a5b0a5b265b065b593a283a0839053b362a352b052a321a95063509540b2a560a5a265a065b593a283a08390536072b362a352a2818271a3217021a6409540a265b2647154a08390536372a35263527532425173215321a64052103210)) = box27773_13_gram31_run0 := by decide +kernel

private def box27773_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram31_run0.bind (run row27773Orientation.signs 27 0xa054a083a452a352425140515021a4b0b490a250a0b952b6b2a5b0a5b265b065b593a283a0839053b362a352b052a321a95063509540))).map Grid.toRows)
private def box27773_13_gram31_run32 : Option (Grid 12) := box27773_13_gram31_run32Rows.map Grid.ofRows
private theorem box27773_13_gram31_run32_eq : (box27773_13_gram31_run0.bind (run row27773Orientation.signs 27 0xa054a083a452a352425140515021a4b0b490a250a0b952b6b2a5b0a5b265b065b593a283a0839053b362a352b052a321a95063509540)) = box27773_13_gram31_run32 := by decide +kernel

private theorem box27773_13_gram31_run : box27773_13_gram30_left.bind (run row27773Orientation.signs 59 0xa054a083a452a352425140515021a4b0b490a250a0b952b6b2a5b0a5b265b065b593a283a0839053b362a352b052a321a95063509540b2a560a5a265a065b593a283a08390536072b362a352a2818271a3217021a6409540a265b2647154a08390536372a35263527532425173215321a64052103210) = box27773_13_gram31_run32 :=
  run_from_eq row27773Orientation.signs 32 27 0xa054a083a452a352425140515021a4b0b490a250a0b952b6b2a5b0a5b265b065b593a283a0839053b362a352b052a321a95063509540b2a560a5a265a065b593a283a08390536072b362a352a2818271a3217021a6409540a265b2647154a08390536372a35263527532425173215321a64052103210 box27773_13_gram31_run0_eq (box27773_13_gram31_run32_eq)

def box27773_13_gram31 : Tree 12 := .close 59 0xa054a083a452a352425140515021a4b0b490a250a0b952b6b2a5b0a5b265b065b593a283a0839053b362a352b052a321a95063509540b2a560a5a265a065b593a283a08390536072b362a352a2818271a3217021a6409540a265b2647154a08390536372a35263527532425173215321a64052103210
private theorem box27773_13_gram31_checked : box27773_13_gram31.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box27773_13_gram31_run (by decide +kernel)

private def box27773_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram30_right.bind (run row27773Orientation.signs 25 0x52b6b2a5b265b593a283b362a3526350954060a5a265b264a283a0839053a3526352a28142518231a3215321a64052103210))).map Grid.toRows)
private def box27773_13_gram32_run0 : Option (Grid 12) := box27773_13_gram32_run0Rows.map Grid.ofRows
private theorem box27773_13_gram32_run0_eq : (box27773_13_gram30_right.bind (run row27773Orientation.signs 25 0x52b6b2a5b265b593a283b362a3526350954060a5a265b264a283a0839053a3526352a28142518231a3215321a64052103210)) = box27773_13_gram32_run0 := by decide +kernel

private theorem box27773_13_gram32_run : box27773_13_gram30_right.bind (run row27773Orientation.signs 25 0x52b6b2a5b265b593a283b362a3526350954060a5a265b264a283a0839053a3526352a28142518231a3215321a64052103210) = box27773_13_gram32_run0 :=
  box27773_13_gram32_run0_eq

def box27773_13_gram32 : Tree 12 := .close 25 0x52b6b2a5b265b593a283b362a3526350954060a5a265b264a283a0839053a3526352a28142518231a3215321a64052103210
private theorem box27773_13_gram32_checked : box27773_13_gram32.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box27773_13_gram32_run (by decide +kernel)

def box27773_13_gram30 : Tree 12 := .split 42 0xa265a083a352a321a450a640a265a065a083a352a321a450a640a265a065a083a352a321a450a640a265a065a450a6409540a065a0836072a352a321a475a2657054604275324051423173214350325053105210 1 2 (83620384502535) box27773_13_gram31 box27773_13_gram32
private theorem box27773_13_gram30_checked : box27773_13_gram30.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box27773_13_gram30_run box27773_13_gram30_left_eq box27773_13_gram30_right_eq box27773_13_gram31_checked box27773_13_gram32_checked

private def box27773_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram29_right.bind (run row27773Orientation.signs 32 0xa865a6b486747632b490a650a450645085ba63b984a5a095609596b4b864b064b593a08386539053a35263526052a321a9b0a4b0b4909650645052b6b2a5b365a265b065a065b59352636053b043954063b9b36596b4b593b49063b9b36596b4b064b593b4909650b34063b996b4b0649053b490b340b064b342b4909540b29696b4b064a0839053a352a621a321b4909650954086a5a265b06492539053b492b062a6216450435095408430a265b264925390536352615260526042853242514051423143509540853053105210))).map Grid.toRows)
private def box27773_13_gram33_run0 : Option (Grid 12) := box27773_13_gram33_run0Rows.map Grid.ofRows
private theorem box27773_13_gram33_run0_eq : (box27773_13_gram29_right.bind (run row27773Orientation.signs 32 0xa865a6b486747632b490a650a450645085ba63b984a5a095609596b4b864b064b593a08386539053a35263526052a321a9b0a4b0b4909650645052b6b2a5b365a265b065a065b59352636053b043954063b9b36596b4b593b49063b9b36596b4b064b593b4909650b34063b996b4b0649053b490b340b064b342b4909540b29696b4b064a0839053a352a621a321b4909650954086a5a265b06492539053b492b062a6216450435095408430a265b264925390536352615260526042853242514051423143509540853053105210)) = box27773_13_gram33_run0 := by decide +kernel

private def box27773_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram33_run0.bind (run row27773Orientation.signs 32 0xa865a6b486747632b490a650a450645085ba63b984a5a095609596b4b864b064b593a08386539053a35263526052a321a9b0a4b0b4909650645052b6b2a5b365a265b065a065b59352636053b043954063b9b36596b4b593b49063b9b36596b4b064b593b4909650b34063b996b4b0649053b490b340b064b342b4909540b29696b4b064a0839053a352a621a321))).map Grid.toRows)
private def box27773_13_gram33_run32 : Option (Grid 12) := box27773_13_gram33_run32Rows.map Grid.ofRows
private theorem box27773_13_gram33_run32_eq : (box27773_13_gram33_run0.bind (run row27773Orientation.signs 32 0xa865a6b486747632b490a650a450645085ba63b984a5a095609596b4b864b064b593a08386539053a35263526052a321a9b0a4b0b4909650645052b6b2a5b365a265b065a065b59352636053b043954063b9b36596b4b593b49063b9b36596b4b064b593b4909650b34063b996b4b0649053b490b340b064b342b4909540b29696b4b064a0839053a352a621a321)) = box27773_13_gram33_run32 := by decide +kernel

private def box27773_13_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram33_run32.bind (run row27773Orientation.signs 32 0xa865a6b486747632b490a650a450645085ba63b984a5a095609596b4b864b064b593a08386539053a35263526052a321a9b0a4b0b4909650645052b6b2a5b365a265b065a065b59352636053b043))).map Grid.toRows)
private def box27773_13_gram33_run64 : Option (Grid 12) := box27773_13_gram33_run64Rows.map Grid.ofRows
private theorem box27773_13_gram33_run64_eq : (box27773_13_gram33_run32.bind (run row27773Orientation.signs 32 0xa865a6b486747632b490a650a450645085ba63b984a5a095609596b4b864b064b593a08386539053a35263526052a321a9b0a4b0b4909650645052b6b2a5b365a265b065a065b59352636053b043)) = box27773_13_gram33_run64 := by decide +kernel

private def box27773_13_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram33_run64.bind (run row27773Orientation.signs 7 0xa865a6b486747632b490a650a450))).map Grid.toRows)
private def box27773_13_gram33_run96 : Option (Grid 12) := box27773_13_gram33_run96Rows.map Grid.ofRows
private theorem box27773_13_gram33_run96_eq : (box27773_13_gram33_run64.bind (run row27773Orientation.signs 7 0xa865a6b486747632b490a650a450)) = box27773_13_gram33_run96 := by decide +kernel

private theorem box27773_13_gram33_run : box27773_13_gram29_right.bind (run row27773Orientation.signs 103 0xa865a6b486747632b490a650a450645085ba63b984a5a095609596b4b864b064b593a08386539053a35263526052a321a9b0a4b0b4909650645052b6b2a5b365a265b065a065b59352636053b043954063b9b36596b4b593b49063b9b36596b4b064b593b4909650b34063b996b4b0649053b490b340b064b342b4909540b29696b4b064a0839053a352a621a321b4909650954086a5a265b06492539053b492b062a6216450435095408430a265b264925390536352615260526042853242514051423143509540853053105210) = box27773_13_gram33_run96 :=
  run_from_eq row27773Orientation.signs 32 71 0xa865a6b486747632b490a650a450645085ba63b984a5a095609596b4b864b064b593a08386539053a35263526052a321a9b0a4b0b4909650645052b6b2a5b365a265b065a065b59352636053b043954063b9b36596b4b593b49063b9b36596b4b064b593b4909650b34063b996b4b0649053b490b340b064b342b4909540b29696b4b064a0839053a352a621a321b4909650954086a5a265b06492539053b492b062a6216450435095408430a265b264925390536352615260526042853242514051423143509540853053105210 box27773_13_gram33_run0_eq (run_from_eq row27773Orientation.signs 32 39 0xa865a6b486747632b490a650a450645085ba63b984a5a095609596b4b864b064b593a08386539053a35263526052a321a9b0a4b0b4909650645052b6b2a5b365a265b065a065b59352636053b043954063b9b36596b4b593b49063b9b36596b4b064b593b4909650b34063b996b4b0649053b490b340b064b342b4909540b29696b4b064a0839053a352a621a321 box27773_13_gram33_run32_eq (run_from_eq row27773Orientation.signs 32 7 0xa865a6b486747632b490a650a450645085ba63b984a5a095609596b4b864b064b593a08386539053a35263526052a321a9b0a4b0b4909650645052b6b2a5b365a265b065a065b59352636053b043 box27773_13_gram33_run64_eq (box27773_13_gram33_run96_eq)))

def box27773_13_gram33 : Tree 12 := .close 103 0xa865a6b486747632b490a650a450645085ba63b984a5a095609596b4b864b064b593a08386539053a35263526052a321a9b0a4b0b4909650645052b6b2a5b365a265b065a065b59352636053b043954063b9b36596b4b593b49063b9b36596b4b064b593b4909650b34063b996b4b0649053b490b340b064b342b4909540b29696b4b064a0839053a352a621a321b4909650954086a5a265b06492539053b492b062a6216450435095408430a265b264925390536352615260526042853242514051423143509540853053105210
private theorem box27773_13_gram33_checked : box27773_13_gram33.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box27773_13_gram33_run (by decide +kernel)

def box27773_13_gram29 : Tree 12 := .split 7 0x8032a281a2878271823173213210 0 5 (87082582046288) box27773_13_gram30 box27773_13_gram33
private theorem box27773_13_gram29_checked : box27773_13_gram29.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box27773_13_gram29_run box27773_13_gram29_left_eq box27773_13_gram29_right_eq box27773_13_gram30_checked box27773_13_gram33_checked

def box27773_13_gram23 : Tree 12 := .split 1 0x4051 1 2 (75629228445363) box27773_13_gram24 box27773_13_gram29
theorem box27773_13_gram23_checked : box27773_13_gram23.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box27773_13_gram23_run box27773_13_gram23_left_eq box27773_13_gram23_right_eq box27773_13_gram24_checked box27773_13_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

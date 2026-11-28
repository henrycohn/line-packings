module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14457Box15.Bounds

/-! # Gram checks for row 14457 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box14457_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram0_right.bind (run row14457Orientation.signs 30 0x8043408184904310804340818490431080434081849043108043408143108043408184904310804340818490431040818490b0974081b041b1a7ba74))).map Grid.toRows)
private def box14457_15_gram26_run0 : Option (Grid 12) := box14457_15_gram26_run0Rows.map Grid.ofRows
private theorem box14457_15_gram26_run0_eq : (box14457_15_gram0_right.bind (run row14457Orientation.signs 30 0x8043408184904310804340818490431080434081849043108043408143108043408184904310804340818490431040818490b0974081b041b1a7ba74)) = box14457_15_gram26_run0 := by decide +kernel

private theorem box14457_15_gram26_run : box14457_15_gram0_right.bind (run row14457Orientation.signs 30 0x8043408184904310804340818490431080434081849043108043408143108043408184904310804340818490431040818490b0974081b041b1a7ba74) = box14457_15_gram26_run0 :=
  box14457_15_gram26_run0_eq

private def box14457_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram26_run0 0 0 3 4 (88455474637143) false).map Grid.toRows)
private def box14457_15_gram26_left : Option (Grid 12) := box14457_15_gram26_leftRows.map Grid.ofRows
private theorem box14457_15_gram26_left_eq : splitChild? row14457Orientation.signs box14457_15_gram26_run0 0 0 3 4 (88455474637143) false = box14457_15_gram26_left := by decide +kernel

private def box14457_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram26_run0 0 0 3 4 (88455474637143) true).map Grid.toRows)
private def box14457_15_gram26_right : Option (Grid 12) := box14457_15_gram26_rightRows.map Grid.ofRows
private theorem box14457_15_gram26_right_eq : splitChild? row14457Orientation.signs box14457_15_gram26_run0 0 0 3 4 (88455474637143) true = box14457_15_gram26_right := by decide +kernel

private def box14457_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram26_left.bind (run row14457Orientation.signs 13 0x40812130a8b7b097ba74a174819374839143904380433260b840))).map Grid.toRows)
private def box14457_15_gram27_run0 : Option (Grid 12) := box14457_15_gram27_run0Rows.map Grid.ofRows
private theorem box14457_15_gram27_run0_eq : (box14457_15_gram26_left.bind (run row14457Orientation.signs 13 0x40812130a8b7b097ba74a174819374839143904380433260b840)) = box14457_15_gram27_run0 := by decide +kernel

private theorem box14457_15_gram27_run : box14457_15_gram26_left.bind (run row14457Orientation.signs 13 0x40812130a8b7b097ba74a174819374839143904380433260b840) = box14457_15_gram27_run0 :=
  box14457_15_gram27_run0_eq

private def box14457_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram27_run0 0 0 3 4 (76439664898218) false).map Grid.toRows)
private def box14457_15_gram27_left : Option (Grid 12) := box14457_15_gram27_leftRows.map Grid.ofRows
private theorem box14457_15_gram27_left_eq : splitChild? row14457Orientation.signs box14457_15_gram27_run0 0 0 3 4 (76439664898218) false = box14457_15_gram27_left := by decide +kernel

private def box14457_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram27_run0 0 0 3 4 (76439664898218) true).map Grid.toRows)
private def box14457_15_gram27_right : Option (Grid 12) := box14457_15_gram27_rightRows.map Grid.ofRows
private theorem box14457_15_gram27_right_eq : splitChild? row14457Orientation.signs box14457_15_gram27_run0 0 0 3 4 (76439664898218) true = box14457_15_gram27_right := by decide +kernel

private def box14457_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram27_left.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_15_gram28_run0 : Option (Grid 12) := box14457_15_gram28_run0Rows.map Grid.ofRows
private theorem box14457_15_gram28_run0_eq : (box14457_15_gram27_left.bind (run row14457Orientation.signs 1 0x7043)) = box14457_15_gram28_run0 := by decide +kernel

private theorem box14457_15_gram28_run : box14457_15_gram27_left.bind (run row14457Orientation.signs 1 0x7043) = box14457_15_gram28_run0 :=
  box14457_15_gram28_run0_eq

def box14457_15_gram28 : Tree 12 := .close 1 0x7043
private theorem box14457_15_gram28_checked : box14457_15_gram28.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box14457_15_gram28_run (by decide +kernel)

private def box14457_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram27_right.bind (run row14457Orientation.signs 19 0x4231324042312130324042312130324042b08490b0744081a871649381939143904380434210))).map Grid.toRows)
private def box14457_15_gram29_run0 : Option (Grid 12) := box14457_15_gram29_run0Rows.map Grid.ofRows
private theorem box14457_15_gram29_run0_eq : (box14457_15_gram27_right.bind (run row14457Orientation.signs 19 0x4231324042312130324042312130324042b08490b0744081a871649381939143904380434210)) = box14457_15_gram29_run0 := by decide +kernel

private theorem box14457_15_gram29_run : box14457_15_gram27_right.bind (run row14457Orientation.signs 19 0x4231324042312130324042312130324042b08490b0744081a871649381939143904380434210) = box14457_15_gram29_run0 :=
  box14457_15_gram29_run0_eq

private def box14457_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram29_run0 0 0 4 7 (-93515304497305) false).map Grid.toRows)
private def box14457_15_gram29_left : Option (Grid 12) := box14457_15_gram29_leftRows.map Grid.ofRows
private theorem box14457_15_gram29_left_eq : splitChild? row14457Orientation.signs box14457_15_gram29_run0 0 0 4 7 (-93515304497305) false = box14457_15_gram29_left := by decide +kernel

private def box14457_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram29_run0 0 0 4 7 (-93515304497305) true).map Grid.toRows)
private def box14457_15_gram29_right : Option (Grid 12) := box14457_15_gram29_rightRows.map Grid.ofRows
private theorem box14457_15_gram29_right_eq : splitChild? row14457Orientation.signs box14457_15_gram29_run0 0 0 4 7 (-93515304497305) true = box14457_15_gram29_right := by decide +kernel

private def box14457_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram29_left.bind (run row14457Orientation.signs 32 0x432042baa2b992b642a6a296b285b6a4a294b692b6326432423192b0b84082403240213042a6a296b285b092423192b0b8408240324092a642a6a296b285b092423192b08240a230213092a6b285a081b341423182403240a2302130a1b4b9a4a394a974b174423142b0b84032402130a9b7b1a7a184a084ba74b974a874b074a074423132402130))).map Grid.toRows)
private def box14457_15_gram30_run0 : Option (Grid 12) := box14457_15_gram30_run0Rows.map Grid.ofRows
private theorem box14457_15_gram30_run0_eq : (box14457_15_gram29_left.bind (run row14457Orientation.signs 32 0x432042baa2b992b642a6a296b285b6a4a294b692b6326432423192b0b84082403240213042a6a296b285b092423192b0b8408240324092a642a6a296b285b092423192b08240a230213092a6b285a081b341423182403240a2302130a1b4b9a4a394a974b174423142b0b84032402130a9b7b1a7a184a084ba74b974a874b074a074423132402130)) = box14457_15_gram30_run0 := by decide +kernel

private def box14457_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram30_run0.bind (run row14457Orientation.signs 32 0x432042baa2b992b642a6a296b285b6a4a294b692b6326432423192b0b84082403240213042a6a296b285b092423192b0b8408240324092a642a6a296b285b092423192b08240a230))).map Grid.toRows)
private def box14457_15_gram30_run32 : Option (Grid 12) := box14457_15_gram30_run32Rows.map Grid.ofRows
private theorem box14457_15_gram30_run32_eq : (box14457_15_gram30_run0.bind (run row14457Orientation.signs 32 0x432042baa2b992b642a6a296b285b6a4a294b692b6326432423192b0b84082403240213042a6a296b285b092423192b0b8408240324092a642a6a296b285b092423192b08240a230)) = box14457_15_gram30_run32 := by decide +kernel

private def box14457_15_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram30_run32.bind (run row14457Orientation.signs 4 0x432042baa2b992b6))).map Grid.toRows)
private def box14457_15_gram30_run64 : Option (Grid 12) := box14457_15_gram30_run64Rows.map Grid.ofRows
private theorem box14457_15_gram30_run64_eq : (box14457_15_gram30_run32.bind (run row14457Orientation.signs 4 0x432042baa2b992b6)) = box14457_15_gram30_run64 := by decide +kernel

private theorem box14457_15_gram30_run : box14457_15_gram29_left.bind (run row14457Orientation.signs 68 0x432042baa2b992b642a6a296b285b6a4a294b692b6326432423192b0b84082403240213042a6a296b285b092423192b0b8408240324092a642a6a296b285b092423192b08240a230213092a6b285a081b341423182403240a2302130a1b4b9a4a394a974b174423142b0b84032402130a9b7b1a7a184a084ba74b974a874b074a074423132402130) = box14457_15_gram30_run64 :=
  run_from_eq row14457Orientation.signs 32 36 0x432042baa2b992b642a6a296b285b6a4a294b692b6326432423192b0b84082403240213042a6a296b285b092423192b0b8408240324092a642a6a296b285b092423192b08240a230213092a6b285a081b341423182403240a2302130a1b4b9a4a394a974b174423142b0b84032402130a9b7b1a7a184a084ba74b974a874b074a074423132402130 box14457_15_gram30_run0_eq (run_from_eq row14457Orientation.signs 32 4 0x432042baa2b992b642a6a296b285b6a4a294b692b6326432423192b0b84082403240213042a6a296b285b092423192b0b8408240324092a642a6a296b285b092423192b08240a230 box14457_15_gram30_run32_eq (box14457_15_gram30_run64_eq))

def box14457_15_gram30 : Tree 12 := .close 68 0x432042baa2b992b642a6a296b285b6a4a294b692b6326432423192b0b84082403240213042a6a296b285b092423192b0b8408240324092a642a6a296b285b092423192b08240a230213092a6b285a081b341423182403240a2302130a1b4b9a4a394a974b174423142b0b84032402130a9b7b1a7a184a084ba74b974a874b074a074423132402130
private theorem box14457_15_gram30_checked : box14457_15_gram30.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box14457_15_gram30_run (by decide +kernel)

private def box14457_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram29_right.bind (run row14457Orientation.signs 1 0x7043))).map Grid.toRows)
private def box14457_15_gram31_run0 : Option (Grid 12) := box14457_15_gram31_run0Rows.map Grid.ofRows
private theorem box14457_15_gram31_run0_eq : (box14457_15_gram29_right.bind (run row14457Orientation.signs 1 0x7043)) = box14457_15_gram31_run0 := by decide +kernel

private theorem box14457_15_gram31_run : box14457_15_gram29_right.bind (run row14457Orientation.signs 1 0x7043) = box14457_15_gram31_run0 :=
  box14457_15_gram31_run0_eq

def box14457_15_gram31 : Tree 12 := .close 1 0x7043
private theorem box14457_15_gram31_checked : box14457_15_gram31.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box14457_15_gram31_run (by decide +kernel)

def box14457_15_gram29 : Tree 12 := .split 19 0x4231324042312130324042312130324042b08490b0744081a871649381939143904380434210 4 7 (-93515304497305) box14457_15_gram30 box14457_15_gram31
private theorem box14457_15_gram29_checked : box14457_15_gram29.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box14457_15_gram29_run box14457_15_gram29_left_eq box14457_15_gram29_right_eq box14457_15_gram30_checked box14457_15_gram31_checked

def box14457_15_gram27 : Tree 12 := .split 13 0x40812130a8b7b097ba74a174819374839143904380433260b840 3 4 (76439664898218) box14457_15_gram28 box14457_15_gram29
private theorem box14457_15_gram27_checked : box14457_15_gram27.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box14457_15_gram27_run box14457_15_gram27_left_eq box14457_15_gram27_right_eq box14457_15_gram28_checked box14457_15_gram29_checked

private def box14457_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram26_right.bind (run row14457Orientation.signs 6 0x40314310a8b764a34031b840))).map Grid.toRows)
private def box14457_15_gram32_run0 : Option (Grid 12) := box14457_15_gram32_run0Rows.map Grid.ofRows
private theorem box14457_15_gram32_run0_eq : (box14457_15_gram26_right.bind (run row14457Orientation.signs 6 0x40314310a8b764a34031b840)) = box14457_15_gram32_run0 := by decide +kernel

private theorem box14457_15_gram32_run : box14457_15_gram26_right.bind (run row14457Orientation.signs 6 0x40314310a8b764a34031b840) = box14457_15_gram32_run0 :=
  box14457_15_gram32_run0_eq

private def box14457_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram32_run0 0 0 4 7 (-77192051512751) false).map Grid.toRows)
private def box14457_15_gram32_left : Option (Grid 12) := box14457_15_gram32_leftRows.map Grid.ofRows
private theorem box14457_15_gram32_left_eq : splitChild? row14457Orientation.signs box14457_15_gram32_run0 0 0 4 7 (-77192051512751) false = box14457_15_gram32_left := by decide +kernel

private def box14457_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram32_run0 0 0 4 7 (-77192051512751) true).map Grid.toRows)
private def box14457_15_gram32_right : Option (Grid 12) := box14457_15_gram32_rightRows.map Grid.ofRows
private theorem box14457_15_gram32_right_eq : splitChild? row14457Orientation.signs box14457_15_gram32_run0 0 0 4 7 (-77192051512751) true = box14457_15_gram32_right := by decide +kernel

private def box14457_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram32_left.bind (run row14457Orientation.signs 32 0x8193914380436032408184904310408181939143804384904310804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143408184904310819391438043408184904310408184908193914380434310))).map Grid.toRows)
private def box14457_15_gram33_run0 : Option (Grid 12) := box14457_15_gram33_run0Rows.map Grid.ofRows
private theorem box14457_15_gram33_run0_eq : (box14457_15_gram32_left.bind (run row14457Orientation.signs 32 0x8193914380436032408184904310408181939143804384904310804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143408184904310819391438043408184904310408184908193914380434310)) = box14457_15_gram33_run0 := by decide +kernel

private def box14457_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram33_run0.bind (run row14457Orientation.signs 20 0x81939143804360324081849043104081819391438043849043108043408184904310819391438043))).map Grid.toRows)
private def box14457_15_gram33_run32 : Option (Grid 12) := box14457_15_gram33_run32Rows.map Grid.ofRows
private theorem box14457_15_gram33_run32_eq : (box14457_15_gram33_run0.bind (run row14457Orientation.signs 20 0x81939143804360324081849043104081819391438043849043108043408184904310819391438043)) = box14457_15_gram33_run32 := by decide +kernel

private theorem box14457_15_gram33_run : box14457_15_gram32_left.bind (run row14457Orientation.signs 52 0x8193914380436032408184904310408181939143804384904310804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143408184904310819391438043408184904310408184908193914380434310) = box14457_15_gram33_run32 :=
  run_from_eq row14457Orientation.signs 32 20 0x8193914380436032408184904310408181939143804384904310804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143408184904310819391438043408184904310408184908193914380434310 box14457_15_gram33_run0_eq (box14457_15_gram33_run32_eq)

private def box14457_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram33_run32 0 0 4 7 (-90166652344203) false).map Grid.toRows)
private def box14457_15_gram33_left : Option (Grid 12) := box14457_15_gram33_leftRows.map Grid.ofRows
private theorem box14457_15_gram33_left_eq : splitChild? row14457Orientation.signs box14457_15_gram33_run32 0 0 4 7 (-90166652344203) false = box14457_15_gram33_left := by decide +kernel

private def box14457_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram33_run32 0 0 4 7 (-90166652344203) true).map Grid.toRows)
private def box14457_15_gram33_right : Option (Grid 12) := box14457_15_gram33_rightRows.map Grid.ofRows
private theorem box14457_15_gram33_right_eq : splitChild? row14457Orientation.signs box14457_15_gram33_run32 0 0 4 7 (-90166652344203) true = box14457_15_gram33_right := by decide +kernel

private def box14457_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram33_left.bind (run row14457Orientation.signs 18 0x42313240213042313240a87142313240421042b02130b0743260b097ba74b974a1746043))).map Grid.toRows)
private def box14457_15_gram34_run0 : Option (Grid 12) := box14457_15_gram34_run0Rows.map Grid.ofRows
private theorem box14457_15_gram34_run0_eq : (box14457_15_gram33_left.bind (run row14457Orientation.signs 18 0x42313240213042313240a87142313240421042b02130b0743260b097ba74b974a1746043)) = box14457_15_gram34_run0 := by decide +kernel

private theorem box14457_15_gram34_run : box14457_15_gram33_left.bind (run row14457Orientation.signs 18 0x42313240213042313240a87142313240421042b02130b0743260b097ba74b974a1746043) = box14457_15_gram34_run0 :=
  box14457_15_gram34_run0_eq

private def box14457_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram34_run0 0 0 3 4 (100917588636179) false).map Grid.toRows)
private def box14457_15_gram34_left : Option (Grid 12) := box14457_15_gram34_leftRows.map Grid.ofRows
private theorem box14457_15_gram34_left_eq : splitChild? row14457Orientation.signs box14457_15_gram34_run0 0 0 3 4 (100917588636179) false = box14457_15_gram34_left := by decide +kernel

private def box14457_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram34_run0 0 0 3 4 (100917588636179) true).map Grid.toRows)
private def box14457_15_gram34_right : Option (Grid 12) := box14457_15_gram34_rightRows.map Grid.ofRows
private theorem box14457_15_gram34_right_eq : splitChild? row14457Orientation.signs box14457_15_gram34_run0 0 0 3 4 (100917588636179) true = box14457_15_gram34_right := by decide +kernel

private def box14457_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram34_left.bind (run row14457Orientation.signs 24 0x423121303240423132402130a9b7423142b0b8403240b07490434081423142b0b1a7b074849381939143804340313240))).map Grid.toRows)
private def box14457_15_gram35_run0 : Option (Grid 12) := box14457_15_gram35_run0Rows.map Grid.ofRows
private theorem box14457_15_gram35_run0_eq : (box14457_15_gram34_left.bind (run row14457Orientation.signs 24 0x423121303240423132402130a9b7423142b0b8403240b07490434081423142b0b1a7b074849381939143804340313240)) = box14457_15_gram35_run0 := by decide +kernel

private theorem box14457_15_gram35_run : box14457_15_gram34_left.bind (run row14457Orientation.signs 24 0x423121303240423132402130a9b7423142b0b8403240b07490434081423142b0b1a7b074849381939143804340313240) = box14457_15_gram35_run0 :=
  box14457_15_gram35_run0_eq

private def box14457_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram35_run0 0 0 4 7 (-96653952759929) false).map Grid.toRows)
private def box14457_15_gram35_left : Option (Grid 12) := box14457_15_gram35_leftRows.map Grid.ofRows
private theorem box14457_15_gram35_left_eq : splitChild? row14457Orientation.signs box14457_15_gram35_run0 0 0 4 7 (-96653952759929) false = box14457_15_gram35_left := by decide +kernel

private def box14457_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14457Orientation.signs box14457_15_gram35_run0 0 0 4 7 (-96653952759929) true).map Grid.toRows)
private def box14457_15_gram35_right : Option (Grid 12) := box14457_15_gram35_rightRows.map Grid.ofRows
private theorem box14457_15_gram35_right_eq : splitChild? row14457Orientation.signs box14457_15_gram35_run0 0 0 4 7 (-96653952759929) true = box14457_15_gram35_right := by decide +kernel

private def box14457_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram35_left.bind (run row14457Orientation.signs 31 0x439232414231429092402130321021b992a642a6a296b285a2946432423192b042b0b840213092a6b285b9a4a284ba74a974a874b174b074824382403240))).map Grid.toRows)
private def box14457_15_gram36_run0 : Option (Grid 12) := box14457_15_gram36_run0Rows.map Grid.ofRows
private theorem box14457_15_gram36_run0_eq : (box14457_15_gram35_left.bind (run row14457Orientation.signs 31 0x439232414231429092402130321021b992a642a6a296b285a2946432423192b042b0b840213092a6b285b9a4a284ba74a974a874b174b074824382403240)) = box14457_15_gram36_run0 := by decide +kernel

private theorem box14457_15_gram36_run : box14457_15_gram35_left.bind (run row14457Orientation.signs 31 0x439232414231429092402130321021b992a642a6a296b285a2946432423192b042b0b840213092a6b285b9a4a284ba74a974a874b174b074824382403240) = box14457_15_gram36_run0 :=
  box14457_15_gram36_run0_eq

def box14457_15_gram36 : Tree 12 := .close 31 0x439232414231429092402130321021b992a642a6a296b285a2946432423192b042b0b840213092a6b285b9a4a284ba74a974a874b174b074824382403240
private theorem box14457_15_gram36_checked : box14457_15_gram36.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box14457_15_gram36_run (by decide +kernel)

private def box14457_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram35_right.bind (run row14457Orientation.signs 16 0x429092a642a6a296a29492b042b092a6b285b9a4a284a974a874b07482438240))).map Grid.toRows)
private def box14457_15_gram37_run0 : Option (Grid 12) := box14457_15_gram37_run0Rows.map Grid.ofRows
private theorem box14457_15_gram37_run0_eq : (box14457_15_gram35_right.bind (run row14457Orientation.signs 16 0x429092a642a6a296a29492b042b092a6b285b9a4a284a974a874b07482438240)) = box14457_15_gram37_run0 := by decide +kernel

private theorem box14457_15_gram37_run : box14457_15_gram35_right.bind (run row14457Orientation.signs 16 0x429092a642a6a296a29492b042b092a6b285b9a4a284a974a874b07482438240) = box14457_15_gram37_run0 :=
  box14457_15_gram37_run0_eq

def box14457_15_gram37 : Tree 12 := .close 16 0x429092a642a6a296a29492b042b092a6b285b9a4a284a974a874b07482438240
private theorem box14457_15_gram37_checked : box14457_15_gram37.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box14457_15_gram37_run (by decide +kernel)

def box14457_15_gram35 : Tree 12 := .split 24 0x423121303240423132402130a9b7423142b0b8403240b07490434081423142b0b1a7b074849381939143804340313240 4 7 (-96653952759929) box14457_15_gram36 box14457_15_gram37
private theorem box14457_15_gram35_checked : box14457_15_gram35.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram34_left = true :=
  Tree.checkToFrom_split_eq box14457_15_gram35_run box14457_15_gram35_left_eq box14457_15_gram35_right_eq box14457_15_gram36_checked box14457_15_gram37_checked

private def box14457_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram34_right.bind (run row14457Orientation.signs 32 0x432142902130321092a642a621a6a2966194a184a974a8748493914390436432a97187314231403142b092403240a23021304310a184a084a874a374a07442b384938193a8439143b0439043804342314031b34032402130))).map Grid.toRows)
private def box14457_15_gram38_run0 : Option (Grid 12) := box14457_15_gram38_run0Rows.map Grid.ofRows
private theorem box14457_15_gram38_run0_eq : (box14457_15_gram34_right.bind (run row14457Orientation.signs 32 0x432142902130321092a642a621a6a2966194a184a974a8748493914390436432a97187314231403142b092403240a23021304310a184a084a874a374a07442b384938193a8439143b0439043804342314031b34032402130)) = box14457_15_gram38_run0 := by decide +kernel

private def box14457_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram38_run0.bind (run row14457Orientation.signs 12 0x432142902130321092a642a621a6a2966194a184a974a874))).map Grid.toRows)
private def box14457_15_gram38_run32 : Option (Grid 12) := box14457_15_gram38_run32Rows.map Grid.ofRows
private theorem box14457_15_gram38_run32_eq : (box14457_15_gram38_run0.bind (run row14457Orientation.signs 12 0x432142902130321092a642a621a6a2966194a184a974a874)) = box14457_15_gram38_run32 := by decide +kernel

private theorem box14457_15_gram38_run : box14457_15_gram34_right.bind (run row14457Orientation.signs 44 0x432142902130321092a642a621a6a2966194a184a974a8748493914390436432a97187314231403142b092403240a23021304310a184a084a874a374a07442b384938193a8439143b0439043804342314031b34032402130) = box14457_15_gram38_run32 :=
  run_from_eq row14457Orientation.signs 32 12 0x432142902130321092a642a621a6a2966194a184a974a8748493914390436432a97187314231403142b092403240a23021304310a184a084a874a374a07442b384938193a8439143b0439043804342314031b34032402130 box14457_15_gram38_run0_eq (box14457_15_gram38_run32_eq)

def box14457_15_gram38 : Tree 12 := .close 44 0x432142902130321092a642a621a6a2966194a184a974a8748493914390436432a97187314231403142b092403240a23021304310a184a084a874a374a07442b384938193a8439143b0439043804342314031b34032402130
private theorem box14457_15_gram38_checked : box14457_15_gram38.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box14457_15_gram38_run (by decide +kernel)

def box14457_15_gram34 : Tree 12 := .split 18 0x42313240213042313240a87142313240421042b02130b0743260b097ba74b974a1746043 3 4 (100917588636179) box14457_15_gram35 box14457_15_gram38
private theorem box14457_15_gram34_checked : box14457_15_gram34.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box14457_15_gram34_run box14457_15_gram34_left_eq box14457_15_gram34_right_eq box14457_15_gram35_checked box14457_15_gram38_checked

private def box14457_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram33_right.bind (run row14457Orientation.signs 32 0x4290429792a642a6a29472946432423142b0324021304310321021b992a6b285a294b0744081423142b0b84082403240213092a6b0748493819391438043423142b03240a230723021304310a394a0947094b0744081b041423142b032402130421072b9a296b9a4a974b174b074819342b032602130a9b7b1a7a0b47094ba74b974a1749174b0746043408184903260))).map Grid.toRows)
private def box14457_15_gram39_run0 : Option (Grid 12) := box14457_15_gram39_run0Rows.map Grid.ofRows
private theorem box14457_15_gram39_run0_eq : (box14457_15_gram33_right.bind (run row14457Orientation.signs 32 0x4290429792a642a6a29472946432423142b0324021304310321021b992a6b285a294b0744081423142b0b84082403240213092a6b0748493819391438043423142b03240a230723021304310a394a0947094b0744081b041423142b032402130421072b9a296b9a4a974b174b074819342b032602130a9b7b1a7a0b47094ba74b974a1749174b0746043408184903260)) = box14457_15_gram39_run0 := by decide +kernel

private def box14457_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram39_run0.bind (run row14457Orientation.signs 32 0x4290429792a642a6a29472946432423142b0324021304310321021b992a6b285a294b0744081423142b0b84082403240213092a6b0748493819391438043423142b03240a230723021304310a394a094))).map Grid.toRows)
private def box14457_15_gram39_run32 : Option (Grid 12) := box14457_15_gram39_run32Rows.map Grid.ofRows
private theorem box14457_15_gram39_run32_eq : (box14457_15_gram39_run0.bind (run row14457Orientation.signs 32 0x4290429792a642a6a29472946432423142b0324021304310321021b992a6b285a294b0744081423142b0b84082403240213092a6b0748493819391438043423142b03240a230723021304310a394a094)) = box14457_15_gram39_run32 := by decide +kernel

private def box14457_15_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram39_run32.bind (run row14457Orientation.signs 8 0x4290429792a642a6a294729464324231))).map Grid.toRows)
private def box14457_15_gram39_run64 : Option (Grid 12) := box14457_15_gram39_run64Rows.map Grid.ofRows
private theorem box14457_15_gram39_run64_eq : (box14457_15_gram39_run32.bind (run row14457Orientation.signs 8 0x4290429792a642a6a294729464324231)) = box14457_15_gram39_run64 := by decide +kernel

private theorem box14457_15_gram39_run : box14457_15_gram33_right.bind (run row14457Orientation.signs 72 0x4290429792a642a6a29472946432423142b0324021304310321021b992a6b285a294b0744081423142b0b84082403240213092a6b0748493819391438043423142b03240a230723021304310a394a0947094b0744081b041423142b032402130421072b9a296b9a4a974b174b074819342b032602130a9b7b1a7a0b47094ba74b974a1749174b0746043408184903260) = box14457_15_gram39_run64 :=
  run_from_eq row14457Orientation.signs 32 40 0x4290429792a642a6a29472946432423142b0324021304310321021b992a6b285a294b0744081423142b0b84082403240213092a6b0748493819391438043423142b03240a230723021304310a394a0947094b0744081b041423142b032402130421072b9a296b9a4a974b174b074819342b032602130a9b7b1a7a0b47094ba74b974a1749174b0746043408184903260 box14457_15_gram39_run0_eq (run_from_eq row14457Orientation.signs 32 8 0x4290429792a642a6a29472946432423142b0324021304310321021b992a6b285a294b0744081423142b0b84082403240213092a6b0748493819391438043423142b03240a230723021304310a394a094 box14457_15_gram39_run32_eq (box14457_15_gram39_run64_eq))

def box14457_15_gram39 : Tree 12 := .close 72 0x4290429792a642a6a29472946432423142b0324021304310321021b992a6b285a294b0744081423142b0b84082403240213092a6b0748493819391438043423142b03240a230723021304310a394a0947094b0744081b041423142b032402130421072b9a296b9a4a974b174b074819342b032602130a9b7b1a7a0b47094ba74b974a1749174b0746043408184903260
private theorem box14457_15_gram39_checked : box14457_15_gram39.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box14457_15_gram39_run (by decide +kernel)

def box14457_15_gram33 : Tree 12 := .split 52 0x8193914380436032408184904310408181939143804384904310804340818490431081939143804340818490431081939143804340818490431081939143804340818490431081939143408184904310819391438043408184904310408184908193914380434310 4 7 (-90166652344203) box14457_15_gram34 box14457_15_gram39
private theorem box14457_15_gram33_checked : box14457_15_gram33.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box14457_15_gram33_run box14457_15_gram33_left_eq box14457_15_gram33_right_eq box14457_15_gram34_checked box14457_15_gram39_checked

private def box14457_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14457_15_gram32_right.bind (run row14457Orientation.signs 10 0x7043437174ba71947094ba749174748391434310))).map Grid.toRows)
private def box14457_15_gram40_run0 : Option (Grid 12) := box14457_15_gram40_run0Rows.map Grid.ofRows
private theorem box14457_15_gram40_run0_eq : (box14457_15_gram32_right.bind (run row14457Orientation.signs 10 0x7043437174ba71947094ba749174748391434310)) = box14457_15_gram40_run0 := by decide +kernel

private theorem box14457_15_gram40_run : box14457_15_gram32_right.bind (run row14457Orientation.signs 10 0x7043437174ba71947094ba749174748391434310) = box14457_15_gram40_run0 :=
  box14457_15_gram40_run0_eq

def box14457_15_gram40 : Tree 12 := .close 10 0x7043437174ba71947094ba749174748391434310
private theorem box14457_15_gram40_checked : box14457_15_gram40.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box14457_15_gram40_run (by decide +kernel)

def box14457_15_gram32 : Tree 12 := .split 6 0x40314310a8b764a34031b840 4 7 (-77192051512751) box14457_15_gram33 box14457_15_gram40
private theorem box14457_15_gram32_checked : box14457_15_gram32.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box14457_15_gram32_run box14457_15_gram32_left_eq box14457_15_gram32_right_eq box14457_15_gram33_checked box14457_15_gram40_checked

def box14457_15_gram26 : Tree 12 := .split 30 0x8043408184904310804340818490431080434081849043108043408143108043408184904310804340818490431040818490b0974081b041b1a7ba74 3 4 (88455474637143) box14457_15_gram27 box14457_15_gram32
theorem box14457_15_gram26_checked : box14457_15_gram26.checkToFrom row14457Orientation.signs (fun _ => false) box14457_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box14457_15_gram26_run box14457_15_gram26_left_eq box14457_15_gram26_right_eq box14457_15_gram27_checked box14457_15_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

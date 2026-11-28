module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box09.Bounds

/-! # Gram checks for row 26397 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26397_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram22_left.bind (run row26397Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26397_9_gram23_run0 : Option (Grid 12) := box26397_9_gram23_run0Rows.map Grid.ofRows
private theorem box26397_9_gram23_run0_eq : (box26397_9_gram22_left.bind (run row26397Orientation.signs 2 0x32402140)) = box26397_9_gram23_run0 := by decide +kernel

private theorem box26397_9_gram23_run : box26397_9_gram22_left.bind (run row26397Orientation.signs 2 0x32402140) = box26397_9_gram23_run0 :=
  box26397_9_gram23_run0_eq

private def box26397_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram23_run0 0 0 4 7 (-69358615698396) false).map Grid.toRows)
private def box26397_9_gram23_left : Option (Grid 12) := box26397_9_gram23_leftRows.map Grid.ofRows
private theorem box26397_9_gram23_left_eq : splitChild? row26397Orientation.signs box26397_9_gram23_run0 0 0 4 7 (-69358615698396) false = box26397_9_gram23_left := by decide +kernel

private def box26397_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram23_run0 0 0 4 7 (-69358615698396) true).map Grid.toRows)
private def box26397_9_gram23_right : Option (Grid 12) := box26397_9_gram23_rightRows.map Grid.ofRows
private theorem box26397_9_gram23_right_eq : splitChild? row26397Orientation.signs box26397_9_gram23_run0 0 0 4 7 (-69358615698396) true = box26397_9_gram23_right := by decide +kernel

private theorem box26397_9_gram24_run : box26397_9_gram23_left.bind (run row26397Orientation.signs 0 0x0) = box26397_9_gram23_left :=
  run_from_zero row26397Orientation.signs 0 box26397_9_gram23_left

private def box26397_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram23_left 0 0 2 4 (-141660124258648) false).map Grid.toRows)
private def box26397_9_gram24_left : Option (Grid 12) := box26397_9_gram24_leftRows.map Grid.ofRows
private theorem box26397_9_gram24_left_eq : splitChild? row26397Orientation.signs box26397_9_gram23_left 0 0 2 4 (-141660124258648) false = box26397_9_gram24_left := by decide +kernel

private def box26397_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram23_left 0 0 2 4 (-141660124258648) true).map Grid.toRows)
private def box26397_9_gram24_right : Option (Grid 12) := box26397_9_gram24_rightRows.map Grid.ofRows
private theorem box26397_9_gram24_right_eq : splitChild? row26397Orientation.signs box26397_9_gram23_left 0 0 2 4 (-141660124258648) true = box26397_9_gram24_right := by decide +kernel

private def box26397_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram24_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_9_gram25_run0 : Option (Grid 12) := box26397_9_gram25_run0Rows.map Grid.ofRows
private theorem box26397_9_gram25_run0_eq : (box26397_9_gram24_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_9_gram25_run0 := by decide +kernel

private theorem box26397_9_gram25_run : box26397_9_gram24_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_9_gram25_run0 :=
  box26397_9_gram25_run0_eq

def box26397_9_gram25 : Tree 12 := .close 1 0x4120
private theorem box26397_9_gram25_checked : box26397_9_gram25.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram25_run (by decide +kernel)

private theorem box26397_9_gram26_run : box26397_9_gram24_right.bind (run row26397Orientation.signs 0 0x0) = box26397_9_gram24_right :=
  run_from_zero row26397Orientation.signs 0 box26397_9_gram24_right

private def box26397_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram24_right 0 0 4 7 (-92379220116637) false).map Grid.toRows)
private def box26397_9_gram26_left : Option (Grid 12) := box26397_9_gram26_leftRows.map Grid.ofRows
private theorem box26397_9_gram26_left_eq : splitChild? row26397Orientation.signs box26397_9_gram24_right 0 0 4 7 (-92379220116637) false = box26397_9_gram26_left := by decide +kernel

private def box26397_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram24_right 0 0 4 7 (-92379220116637) true).map Grid.toRows)
private def box26397_9_gram26_right : Option (Grid 12) := box26397_9_gram26_rightRows.map Grid.ofRows
private theorem box26397_9_gram26_right_eq : splitChild? row26397Orientation.signs box26397_9_gram24_right 0 0 4 7 (-92379220116637) true = box26397_9_gram26_right := by decide +kernel

private def box26397_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram26_left.bind (run row26397Orientation.signs 9 0xb16552936340a2976094a784967492747642))).map Grid.toRows)
private def box26397_9_gram27_run0 : Option (Grid 12) := box26397_9_gram27_run0Rows.map Grid.ofRows
private theorem box26397_9_gram27_run0_eq : (box26397_9_gram26_left.bind (run row26397Orientation.signs 9 0xb16552936340a2976094a784967492747642)) = box26397_9_gram27_run0 := by decide +kernel

private theorem box26397_9_gram27_run : box26397_9_gram26_left.bind (run row26397Orientation.signs 9 0xb16552936340a2976094a784967492747642) = box26397_9_gram27_run0 :=
  box26397_9_gram27_run0_eq

private def box26397_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram27_run0 0 0 2 4 (-124270483907112) false).map Grid.toRows)
private def box26397_9_gram27_left : Option (Grid 12) := box26397_9_gram27_leftRows.map Grid.ofRows
private theorem box26397_9_gram27_left_eq : splitChild? row26397Orientation.signs box26397_9_gram27_run0 0 0 2 4 (-124270483907112) false = box26397_9_gram27_left := by decide +kernel

private def box26397_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram27_run0 0 0 2 4 (-124270483907112) true).map Grid.toRows)
private def box26397_9_gram27_right : Option (Grid 12) := box26397_9_gram27_rightRows.map Grid.ofRows
private theorem box26397_9_gram27_right_eq : splitChild? row26397Orientation.signs box26397_9_gram27_run0 0 0 2 4 (-124270483907112) true = box26397_9_gram27_right := by decide +kernel

private def box26397_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram27_left.bind (run row26397Orientation.signs 32 0xba61ba51a621b176a6b5a1b561b5b1a5a194a253a24365b1a4b8ba97b176a1b561b5b1a5ba74b974b9646593a1327132b951a490954063409140541084b7b476b176b165609473646593a293a04290427132b471904150216340a6976394719460949674927473647164a29352937642a4325432913232402140))).map Grid.toRows)
private def box26397_9_gram28_run0 : Option (Grid 12) := box26397_9_gram28_run0Rows.map Grid.ofRows
private theorem box26397_9_gram28_run0_eq : (box26397_9_gram27_left.bind (run row26397Orientation.signs 32 0xba61ba51a621b176a6b5a1b561b5b1a5a194a253a24365b1a4b8ba97b176a1b561b5b1a5ba74b974b9646593a1327132b951a490954063409140541084b7b476b176b165609473646593a293a04290427132b471904150216340a6976394719460949674927473647164a29352937642a4325432913232402140)) = box26397_9_gram28_run0 := by decide +kernel

private def box26397_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram28_run0.bind (run row26397Orientation.signs 29 0xba61ba51a621b176a6b5a1b561b5b1a5a194a253a24365b1a4b8ba97b176a1b561b5b1a5ba74b974b9646593a1327132b951a490954063409140))).map Grid.toRows)
private def box26397_9_gram28_run32 : Option (Grid 12) := box26397_9_gram28_run32Rows.map Grid.ofRows
private theorem box26397_9_gram28_run32_eq : (box26397_9_gram28_run0.bind (run row26397Orientation.signs 29 0xba61ba51a621b176a6b5a1b561b5b1a5a194a253a24365b1a4b8ba97b176a1b561b5b1a5ba74b974b9646593a1327132b951a490954063409140)) = box26397_9_gram28_run32 := by decide +kernel

private theorem box26397_9_gram28_run : box26397_9_gram27_left.bind (run row26397Orientation.signs 61 0xba61ba51a621b176a6b5a1b561b5b1a5a194a253a24365b1a4b8ba97b176a1b561b5b1a5ba74b974b9646593a1327132b951a490954063409140541084b7b476b176b165609473646593a293a04290427132b471904150216340a6976394719460949674927473647164a29352937642a4325432913232402140) = box26397_9_gram28_run32 :=
  run_from_eq row26397Orientation.signs 32 29 0xba61ba51a621b176a6b5a1b561b5b1a5a194a253a24365b1a4b8ba97b176a1b561b5b1a5ba74b974b9646593a1327132b951a490954063409140541084b7b476b176b165609473646593a293a04290427132b471904150216340a6976394719460949674927473647164a29352937642a4325432913232402140 box26397_9_gram28_run0_eq (box26397_9_gram28_run32_eq)

def box26397_9_gram28 : Tree 12 := .close 61 0xba61ba51a621b176a6b5a1b561b5b1a5a194a253a24365b1a4b8ba97b176a1b561b5b1a5ba74b974b9646593a1327132b951a490954063409140541084b7b476b176b165609473646593a293a04290427132b471904150216340a6976394719460949674927473647164a29352937642a4325432913232402140
private theorem box26397_9_gram28_checked : box26397_9_gram28.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram28_run (by decide +kernel)

private def box26397_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram27_right.bind (run row26397Orientation.signs 16 0xb964b043b476b47171323210b387719421947364913263949674927471647642))).map Grid.toRows)
private def box26397_9_gram29_run0 : Option (Grid 12) := box26397_9_gram29_run0Rows.map Grid.ofRows
private theorem box26397_9_gram29_run0_eq : (box26397_9_gram27_right.bind (run row26397Orientation.signs 16 0xb964b043b476b47171323210b387719421947364913263949674927471647642)) = box26397_9_gram29_run0 := by decide +kernel

private theorem box26397_9_gram29_run : box26397_9_gram27_right.bind (run row26397Orientation.signs 16 0xb964b043b476b47171323210b387719421947364913263949674927471647642) = box26397_9_gram29_run0 :=
  box26397_9_gram29_run0_eq

private def box26397_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram29_run0 0 0 4 7 (-103889522325758) false).map Grid.toRows)
private def box26397_9_gram29_left : Option (Grid 12) := box26397_9_gram29_leftRows.map Grid.ofRows
private theorem box26397_9_gram29_left_eq : splitChild? row26397Orientation.signs box26397_9_gram29_run0 0 0 4 7 (-103889522325758) false = box26397_9_gram29_left := by decide +kernel

private def box26397_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram29_run0 0 0 4 7 (-103889522325758) true).map Grid.toRows)
private def box26397_9_gram29_right : Option (Grid 12) := box26397_9_gram29_rightRows.map Grid.ofRows
private theorem box26397_9_gram29_right_eq : splitChild? row26397Orientation.signs box26397_9_gram29_run0 0 0 4 7 (-103889522325758) true = box26397_9_gram29_right := by decide +kernel

private def box26397_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram29_left.bind (run row26397Orientation.signs 17 0x72b6b796b296b9a5ba74b974953232403210a497b4762194a7849674b27492747642))).map Grid.toRows)
private def box26397_9_gram30_run0 : Option (Grid 12) := box26397_9_gram30_run0Rows.map Grid.ofRows
private theorem box26397_9_gram30_run0_eq : (box26397_9_gram29_left.bind (run row26397Orientation.signs 17 0x72b6b796b296b9a5ba74b974953232403210a497b4762194a7849674b27492747642)) = box26397_9_gram30_run0 := by decide +kernel

private theorem box26397_9_gram30_run : box26397_9_gram29_left.bind (run row26397Orientation.signs 17 0x72b6b796b296b9a5ba74b974953232403210a497b4762194a7849674b27492747642) = box26397_9_gram30_run0 :=
  box26397_9_gram30_run0_eq

def box26397_9_gram30 : Tree 12 := .close 17 0x72b6b796b296b9a5ba74b974953232403210a497b4762194a7849674b27492747642
private theorem box26397_9_gram30_checked : box26397_9_gram30.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram30_run (by decide +kernel)

private def box26397_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram29_right.bind (run row26397Orientation.signs 26 0xb297b796b296b9a5953232403210ba97b9a5b974b2745293ba739532b34021403210b387b4762194967492749174b07473647642))).map Grid.toRows)
private def box26397_9_gram31_run0 : Option (Grid 12) := box26397_9_gram31_run0Rows.map Grid.ofRows
private theorem box26397_9_gram31_run0_eq : (box26397_9_gram29_right.bind (run row26397Orientation.signs 26 0xb297b796b296b9a5953232403210ba97b9a5b974b2745293ba739532b34021403210b387b4762194967492749174b07473647642)) = box26397_9_gram31_run0 := by decide +kernel

private theorem box26397_9_gram31_run : box26397_9_gram29_right.bind (run row26397Orientation.signs 26 0xb297b796b296b9a5953232403210ba97b9a5b974b2745293ba739532b34021403210b387b4762194967492749174b07473647642) = box26397_9_gram31_run0 :=
  box26397_9_gram31_run0_eq

def box26397_9_gram31 : Tree 12 := .close 26 0xb297b796b296b9a5953232403210ba97b9a5b974b2745293ba739532b34021403210b387b4762194967492749174b07473647642
private theorem box26397_9_gram31_checked : box26397_9_gram31.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box26397_9_gram31_run (by decide +kernel)

def box26397_9_gram29 : Tree 12 := .split 16 0xb964b043b476b47171323210b387719421947364913263949674927471647642 4 7 (-103889522325758) box26397_9_gram30 box26397_9_gram31
private theorem box26397_9_gram29_checked : box26397_9_gram29.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram29_run box26397_9_gram29_left_eq box26397_9_gram29_right_eq box26397_9_gram30_checked box26397_9_gram31_checked

def box26397_9_gram27 : Tree 12 := .split 9 0xb16552936340a2976094a784967492747642 2 4 (-124270483907112) box26397_9_gram28 box26397_9_gram29
private theorem box26397_9_gram27_checked : box26397_9_gram27.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box26397_9_gram27_run box26397_9_gram27_left_eq box26397_9_gram27_right_eq box26397_9_gram28_checked box26397_9_gram29_checked

private def box26397_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram26_right.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_9_gram32_run0 : Option (Grid 12) := box26397_9_gram32_run0Rows.map Grid.ofRows
private theorem box26397_9_gram32_run0_eq : (box26397_9_gram26_right.bind (run row26397Orientation.signs 1 0x9274)) = box26397_9_gram32_run0 := by decide +kernel

private theorem box26397_9_gram32_run : box26397_9_gram26_right.bind (run row26397Orientation.signs 1 0x9274) = box26397_9_gram32_run0 :=
  box26397_9_gram32_run0_eq

private def box26397_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram32_run0 0 0 2 4 (-124270483907112) false).map Grid.toRows)
private def box26397_9_gram32_left : Option (Grid 12) := box26397_9_gram32_leftRows.map Grid.ofRows
private theorem box26397_9_gram32_left_eq : splitChild? row26397Orientation.signs box26397_9_gram32_run0 0 0 2 4 (-124270483907112) false = box26397_9_gram32_left := by decide +kernel

private def box26397_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram32_run0 0 0 2 4 (-124270483907112) true).map Grid.toRows)
private def box26397_9_gram32_right : Option (Grid 12) := box26397_9_gram32_rightRows.map Grid.ofRows
private theorem box26397_9_gram32_right_eq : splitChild? row26397Orientation.signs box26397_9_gram32_run0 0 0 2 4 (-124270483907112) true = box26397_9_gram32_right := by decide +kernel

private def box26397_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram32_left.bind (run row26397Orientation.signs 19 0xb964b043b476a253b471713073646340b1656394719460949674529376427042913232402140))).map Grid.toRows)
private def box26397_9_gram33_run0 : Option (Grid 12) := box26397_9_gram33_run0Rows.map Grid.ofRows
private theorem box26397_9_gram33_run0_eq : (box26397_9_gram32_left.bind (run row26397Orientation.signs 19 0xb964b043b476a253b471713073646340b1656394719460949674529376427042913232402140)) = box26397_9_gram33_run0 := by decide +kernel

private theorem box26397_9_gram33_run : box26397_9_gram32_left.bind (run row26397Orientation.signs 19 0xb964b043b476a253b471713073646340b1656394719460949674529376427042913232402140) = box26397_9_gram33_run0 :=
  box26397_9_gram33_run0_eq

private def box26397_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram33_run0 0 0 4 7 (-80868917907517) false).map Grid.toRows)
private def box26397_9_gram33_left : Option (Grid 12) := box26397_9_gram33_leftRows.map Grid.ofRows
private theorem box26397_9_gram33_left_eq : splitChild? row26397Orientation.signs box26397_9_gram33_run0 0 0 4 7 (-80868917907517) false = box26397_9_gram33_left := by decide +kernel

private def box26397_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram33_run0 0 0 4 7 (-80868917907517) true).map Grid.toRows)
private def box26397_9_gram33_right : Option (Grid 12) := box26397_9_gram33_rightRows.map Grid.ofRows
private theorem box26397_9_gram33_right_eq : splitChild? row26397Orientation.signs box26397_9_gram33_run0 0 0 4 7 (-80868917907517) true = box26397_9_gram33_right := by decide +kernel

private def box26397_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram33_left.bind (run row26397Orientation.signs 10 0x61b5b17661b5b17465937132b476967473647642))).map Grid.toRows)
private def box26397_9_gram34_run0 : Option (Grid 12) := box26397_9_gram34_run0Rows.map Grid.ofRows
private theorem box26397_9_gram34_run0_eq : (box26397_9_gram33_left.bind (run row26397Orientation.signs 10 0x61b5b17661b5b17465937132b476967473647642)) = box26397_9_gram34_run0 := by decide +kernel

private theorem box26397_9_gram34_run : box26397_9_gram33_left.bind (run row26397Orientation.signs 10 0x61b5b17661b5b17465937132b476967473647642) = box26397_9_gram34_run0 :=
  box26397_9_gram34_run0_eq

def box26397_9_gram34 : Tree 12 := .close 10 0x61b5b17661b5b17465937132b476967473647642
private theorem box26397_9_gram34_checked : box26397_9_gram34.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram34_run (by decide +kernel)

private def box26397_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram33_right.bind (run row26397Orientation.signs 32 0x109771b661b5b1a5ba93ba73a132b951b3409140b176a1b561b5b165b9746574b174b07490746593a293ba7390727132b3406340b4766394609496749274b07473647642))).map Grid.toRows)
private def box26397_9_gram35_run0 : Option (Grid 12) := box26397_9_gram35_run0Rows.map Grid.ofRows
private theorem box26397_9_gram35_run0_eq : (box26397_9_gram33_right.bind (run row26397Orientation.signs 32 0x109771b661b5b1a5ba93ba73a132b951b3409140b176a1b561b5b165b9746574b174b07490746593a293ba7390727132b3406340b4766394609496749274b07473647642)) = box26397_9_gram35_run0 := by decide +kernel

private def box26397_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram35_run0.bind (run row26397Orientation.signs 2 0x109771b6))).map Grid.toRows)
private def box26397_9_gram35_run32 : Option (Grid 12) := box26397_9_gram35_run32Rows.map Grid.ofRows
private theorem box26397_9_gram35_run32_eq : (box26397_9_gram35_run0.bind (run row26397Orientation.signs 2 0x109771b6)) = box26397_9_gram35_run32 := by decide +kernel

private theorem box26397_9_gram35_run : box26397_9_gram33_right.bind (run row26397Orientation.signs 34 0x109771b661b5b1a5ba93ba73a132b951b3409140b176a1b561b5b165b9746574b174b07490746593a293ba7390727132b3406340b4766394609496749274b07473647642) = box26397_9_gram35_run32 :=
  run_from_eq row26397Orientation.signs 32 2 0x109771b661b5b1a5ba93ba73a132b951b3409140b176a1b561b5b165b9746574b174b07490746593a293ba7390727132b3406340b4766394609496749274b07473647642 box26397_9_gram35_run0_eq (box26397_9_gram35_run32_eq)

def box26397_9_gram35 : Tree 12 := .close 34 0x109771b661b5b1a5ba93ba73a132b951b3409140b176a1b561b5b165b9746574b174b07490746593a293ba7390727132b3406340b4766394609496749274b07473647642
private theorem box26397_9_gram35_checked : box26397_9_gram35.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box26397_9_gram35_run (by decide +kernel)

def box26397_9_gram33 : Tree 12 := .split 19 0xb964b043b476a253b471713073646340b1656394719460949674529376427042913232402140 4 7 (-80868917907517) box26397_9_gram34 box26397_9_gram35
private theorem box26397_9_gram33_checked : box26397_9_gram33.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram32_left = true :=
  Tree.checkToFrom_split_eq box26397_9_gram33_run box26397_9_gram33_left_eq box26397_9_gram33_right_eq box26397_9_gram34_checked box26397_9_gram35_checked

private def box26397_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram32_right.bind (run row26397Orientation.signs 14 0x7130b165709490727194709473649164907263949674927476427042))).map Grid.toRows)
private def box26397_9_gram36_run0 : Option (Grid 12) := box26397_9_gram36_run0Rows.map Grid.ofRows
private theorem box26397_9_gram36_run0_eq : (box26397_9_gram32_right.bind (run row26397Orientation.signs 14 0x7130b165709490727194709473649164907263949674927476427042)) = box26397_9_gram36_run0 := by decide +kernel

private theorem box26397_9_gram36_run : box26397_9_gram32_right.bind (run row26397Orientation.signs 14 0x7130b165709490727194709473649164907263949674927476427042) = box26397_9_gram36_run0 :=
  box26397_9_gram36_run0_eq

private def box26397_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram36_run0 0 0 4 7 (-80868917907517) false).map Grid.toRows)
private def box26397_9_gram36_left : Option (Grid 12) := box26397_9_gram36_leftRows.map Grid.ofRows
private theorem box26397_9_gram36_left_eq : splitChild? row26397Orientation.signs box26397_9_gram36_run0 0 0 4 7 (-80868917907517) false = box26397_9_gram36_left := by decide +kernel

private def box26397_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram36_run0 0 0 4 7 (-80868917907517) true).map Grid.toRows)
private def box26397_9_gram36_right : Option (Grid 12) := box26397_9_gram36_rightRows.map Grid.ofRows
private theorem box26397_9_gram36_right_eq : splitChild? row26397Orientation.signs box26397_9_gram36_run0 0 0 4 7 (-80868917907517) true = box26397_9_gram36_right := by decide +kernel

private def box26397_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram36_left.bind (run row26397Orientation.signs 18 0x604161b5b1746593604263407140713060727042709490729042b476967492747642b471))).map Grid.toRows)
private def box26397_9_gram37_run0 : Option (Grid 12) := box26397_9_gram37_run0Rows.map Grid.ofRows
private theorem box26397_9_gram37_run0_eq : (box26397_9_gram36_left.bind (run row26397Orientation.signs 18 0x604161b5b1746593604263407140713060727042709490729042b476967492747642b471)) = box26397_9_gram37_run0 := by decide +kernel

private theorem box26397_9_gram37_run : box26397_9_gram36_left.bind (run row26397Orientation.signs 18 0x604161b5b1746593604263407140713060727042709490729042b476967492747642b471) = box26397_9_gram37_run0 :=
  box26397_9_gram37_run0_eq

def box26397_9_gram37 : Tree 12 := .close 18 0x604161b5b1746593604263407140713060727042709490729042b476967492747642b471
private theorem box26397_9_gram37_checked : box26397_9_gram37.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram37_run (by decide +kernel)

private def box26397_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram36_right.bind (run row26397Orientation.signs 32 0xb1a5ba95b194a19495a1b951a431b140ba97a1b5b1a5b194ba93b043a7b1b951b140a1b5b3a5b1a5a194ba93b043a4b8b9a8ba97a1b5b395a7b3ba73b951b340b140b395b043b95195405410b395b1656574b174659350937581b9519540b14091405410b176b1657194657450935491984190419140913098b775b4b974b0749074b96473646593b0439072634084b7b476639470946094967492747642))).map Grid.toRows)
private def box26397_9_gram38_run0 : Option (Grid 12) := box26397_9_gram38_run0Rows.map Grid.ofRows
private theorem box26397_9_gram38_run0_eq : (box26397_9_gram36_right.bind (run row26397Orientation.signs 32 0xb1a5ba95b194a19495a1b951a431b140ba97a1b5b1a5b194ba93b043a7b1b951b140a1b5b3a5b1a5a194ba93b043a4b8b9a8ba97a1b5b395a7b3ba73b951b340b140b395b043b95195405410b395b1656574b174659350937581b9519540b14091405410b176b1657194657450935491984190419140913098b775b4b974b0749074b96473646593b0439072634084b7b476639470946094967492747642)) = box26397_9_gram38_run0 := by decide +kernel

private def box26397_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram38_run0.bind (run row26397Orientation.signs 32 0xb1a5ba95b194a19495a1b951a431b140ba97a1b5b1a5b194ba93b043a7b1b951b140a1b5b3a5b1a5a194ba93b043a4b8b9a8ba97a1b5b395a7b3ba73b951b340b140b395b043b95195405410b395b1656574b174659350937581b9519540))).map Grid.toRows)
private def box26397_9_gram38_run32 : Option (Grid 12) := box26397_9_gram38_run32Rows.map Grid.ofRows
private theorem box26397_9_gram38_run32_eq : (box26397_9_gram38_run0.bind (run row26397Orientation.signs 32 0xb1a5ba95b194a19495a1b951a431b140ba97a1b5b1a5b194ba93b043a7b1b951b140a1b5b3a5b1a5a194ba93b043a4b8b9a8ba97a1b5b395a7b3ba73b951b340b140b395b043b95195405410b395b1656574b174659350937581b9519540)) = box26397_9_gram38_run32 := by decide +kernel

private def box26397_9_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram38_run32.bind (run row26397Orientation.signs 15 0xb1a5ba95b194a19495a1b951a431b140ba97a1b5b1a5b194ba93b043a7b1))).map Grid.toRows)
private def box26397_9_gram38_run64 : Option (Grid 12) := box26397_9_gram38_run64Rows.map Grid.ofRows
private theorem box26397_9_gram38_run64_eq : (box26397_9_gram38_run32.bind (run row26397Orientation.signs 15 0xb1a5ba95b194a19495a1b951a431b140ba97a1b5b1a5b194ba93b043a7b1)) = box26397_9_gram38_run64 := by decide +kernel

private theorem box26397_9_gram38_run : box26397_9_gram36_right.bind (run row26397Orientation.signs 79 0xb1a5ba95b194a19495a1b951a431b140ba97a1b5b1a5b194ba93b043a7b1b951b140a1b5b3a5b1a5a194ba93b043a4b8b9a8ba97a1b5b395a7b3ba73b951b340b140b395b043b95195405410b395b1656574b174659350937581b9519540b14091405410b176b1657194657450935491984190419140913098b775b4b974b0749074b96473646593b0439072634084b7b476639470946094967492747642) = box26397_9_gram38_run64 :=
  run_from_eq row26397Orientation.signs 32 47 0xb1a5ba95b194a19495a1b951a431b140ba97a1b5b1a5b194ba93b043a7b1b951b140a1b5b3a5b1a5a194ba93b043a4b8b9a8ba97a1b5b395a7b3ba73b951b340b140b395b043b95195405410b395b1656574b174659350937581b9519540b14091405410b176b1657194657450935491984190419140913098b775b4b974b0749074b96473646593b0439072634084b7b476639470946094967492747642 box26397_9_gram38_run0_eq (run_from_eq row26397Orientation.signs 32 15 0xb1a5ba95b194a19495a1b951a431b140ba97a1b5b1a5b194ba93b043a7b1b951b140a1b5b3a5b1a5a194ba93b043a4b8b9a8ba97a1b5b395a7b3ba73b951b340b140b395b043b95195405410b395b1656574b174659350937581b9519540 box26397_9_gram38_run32_eq (box26397_9_gram38_run64_eq))

def box26397_9_gram38 : Tree 12 := .close 79 0xb1a5ba95b194a19495a1b951a431b140ba97a1b5b1a5b194ba93b043a7b1b951b140a1b5b3a5b1a5a194ba93b043a4b8b9a8ba97a1b5b395a7b3ba73b951b340b140b395b043b95195405410b395b1656574b174659350937581b9519540b14091405410b176b1657194657450935491984190419140913098b775b4b974b0749074b96473646593b0439072634084b7b476639470946094967492747642
private theorem box26397_9_gram38_checked : box26397_9_gram38.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box26397_9_gram38_run (by decide +kernel)

def box26397_9_gram36 : Tree 12 := .split 14 0x7130b165709490727194709473649164907263949674927476427042 4 7 (-80868917907517) box26397_9_gram37 box26397_9_gram38
private theorem box26397_9_gram36_checked : box26397_9_gram36.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram32_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram36_run box26397_9_gram36_left_eq box26397_9_gram36_right_eq box26397_9_gram37_checked box26397_9_gram38_checked

def box26397_9_gram32 : Tree 12 := .split 1 0x9274 2 4 (-124270483907112) box26397_9_gram33 box26397_9_gram36
private theorem box26397_9_gram32_checked : box26397_9_gram32.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram32_run box26397_9_gram32_left_eq box26397_9_gram32_right_eq box26397_9_gram33_checked box26397_9_gram36_checked

def box26397_9_gram26 : Tree 12 := .split 0 0x0 4 7 (-92379220116637) box26397_9_gram27 box26397_9_gram32
private theorem box26397_9_gram26_checked : box26397_9_gram26.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram26_run box26397_9_gram26_left_eq box26397_9_gram26_right_eq box26397_9_gram27_checked box26397_9_gram32_checked

def box26397_9_gram24 : Tree 12 := .split 0 0x0 2 4 (-141660124258648) box26397_9_gram25 box26397_9_gram26
private theorem box26397_9_gram24_checked : box26397_9_gram24.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box26397_9_gram24_run box26397_9_gram24_left_eq box26397_9_gram24_right_eq box26397_9_gram25_checked box26397_9_gram26_checked

private theorem box26397_9_gram39_run : box26397_9_gram23_right.bind (run row26397Orientation.signs 0 0x0) = box26397_9_gram23_right :=
  run_from_zero row26397Orientation.signs 0 box26397_9_gram23_right

private def box26397_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram23_right 0 0 2 4 (-141660124258648) false).map Grid.toRows)
private def box26397_9_gram39_left : Option (Grid 12) := box26397_9_gram39_leftRows.map Grid.ofRows
private theorem box26397_9_gram39_left_eq : splitChild? row26397Orientation.signs box26397_9_gram23_right 0 0 2 4 (-141660124258648) false = box26397_9_gram39_left := by decide +kernel

private def box26397_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram23_right 0 0 2 4 (-141660124258648) true).map Grid.toRows)
private def box26397_9_gram39_right : Option (Grid 12) := box26397_9_gram39_rightRows.map Grid.ofRows
private theorem box26397_9_gram39_right_eq : splitChild? row26397Orientation.signs box26397_9_gram23_right 0 0 2 4 (-141660124258648) true = box26397_9_gram39_right := by decide +kernel

private def box26397_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram39_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_9_gram40_run0 : Option (Grid 12) := box26397_9_gram40_run0Rows.map Grid.ofRows
private theorem box26397_9_gram40_run0_eq : (box26397_9_gram39_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_9_gram40_run0 := by decide +kernel

private theorem box26397_9_gram40_run : box26397_9_gram39_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_9_gram40_run0 :=
  box26397_9_gram40_run0_eq

def box26397_9_gram40 : Tree 12 := .close 1 0x4120
private theorem box26397_9_gram40_checked : box26397_9_gram40.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram40_run (by decide +kernel)

private theorem box26397_9_gram41_run : box26397_9_gram39_right.bind (run row26397Orientation.signs 0 0x0) = box26397_9_gram39_right :=
  run_from_zero row26397Orientation.signs 0 box26397_9_gram39_right

private def box26397_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram39_right 0 0 4 7 (-46338011280155) false).map Grid.toRows)
private def box26397_9_gram41_left : Option (Grid 12) := box26397_9_gram41_leftRows.map Grid.ofRows
private theorem box26397_9_gram41_left_eq : splitChild? row26397Orientation.signs box26397_9_gram39_right 0 0 4 7 (-46338011280155) false = box26397_9_gram41_left := by decide +kernel

private def box26397_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram39_right 0 0 4 7 (-46338011280155) true).map Grid.toRows)
private def box26397_9_gram41_right : Option (Grid 12) := box26397_9_gram41_rightRows.map Grid.ofRows
private theorem box26397_9_gram41_right_eq : splitChild? row26397Orientation.signs box26397_9_gram39_right 0 0 4 7 (-46338011280155) true = box26397_9_gram41_right := by decide +kernel

private def box26397_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram41_left.bind (run row26397Orientation.signs 2 0xa2979274))).map Grid.toRows)
private def box26397_9_gram42_run0 : Option (Grid 12) := box26397_9_gram42_run0Rows.map Grid.ofRows
private theorem box26397_9_gram42_run0_eq : (box26397_9_gram41_left.bind (run row26397Orientation.signs 2 0xa2979274)) = box26397_9_gram42_run0 := by decide +kernel

private theorem box26397_9_gram42_run : box26397_9_gram41_left.bind (run row26397Orientation.signs 2 0xa2979274) = box26397_9_gram42_run0 :=
  box26397_9_gram42_run0_eq

private def box26397_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram42_run0 0 0 2 4 (-124270483907112) false).map Grid.toRows)
private def box26397_9_gram42_left : Option (Grid 12) := box26397_9_gram42_leftRows.map Grid.ofRows
private theorem box26397_9_gram42_left_eq : splitChild? row26397Orientation.signs box26397_9_gram42_run0 0 0 2 4 (-124270483907112) false = box26397_9_gram42_left := by decide +kernel

private def box26397_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram42_run0 0 0 2 4 (-124270483907112) true).map Grid.toRows)
private def box26397_9_gram42_right : Option (Grid 12) := box26397_9_gram42_rightRows.map Grid.ofRows
private theorem box26397_9_gram42_right_eq : splitChild? row26397Orientation.signs box26397_9_gram42_run0 0 0 2 4 (-124270483907112) true = box26397_9_gram42_right := by decide +kernel

private def box26397_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram42_left.bind (run row26397Orientation.signs 13 0xa132b964a293b0436340b4766394967476427042604232402140))).map Grid.toRows)
private def box26397_9_gram43_run0 : Option (Grid 12) := box26397_9_gram43_run0Rows.map Grid.ofRows
private theorem box26397_9_gram43_run0_eq : (box26397_9_gram42_left.bind (run row26397Orientation.signs 13 0xa132b964a293b0436340b4766394967476427042604232402140)) = box26397_9_gram43_run0 := by decide +kernel

private theorem box26397_9_gram43_run : box26397_9_gram42_left.bind (run row26397Orientation.signs 13 0xa132b964a293b0436340b4766394967476427042604232402140) = box26397_9_gram43_run0 :=
  box26397_9_gram43_run0_eq

private def box26397_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram43_run0 0 0 4 7 (-57848313489276) false).map Grid.toRows)
private def box26397_9_gram43_left : Option (Grid 12) := box26397_9_gram43_leftRows.map Grid.ofRows
private theorem box26397_9_gram43_left_eq : splitChild? row26397Orientation.signs box26397_9_gram43_run0 0 0 4 7 (-57848313489276) false = box26397_9_gram43_left := by decide +kernel

private def box26397_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram43_run0 0 0 4 7 (-57848313489276) true).map Grid.toRows)
private def box26397_9_gram43_right : Option (Grid 12) := box26397_9_gram43_rightRows.map Grid.ofRows
private theorem box26397_9_gram43_right_eq : splitChild? row26397Orientation.signs box26397_9_gram43_run0 0 0 4 7 (-57848313489276) true = box26397_9_gram43_right := by decide +kernel

private def box26397_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram43_left.bind (run row26397Orientation.signs 32 0x712021a8829771b621b6a1b561b5b1a5ba93ba73a1328132b951b340b1409140913098b7a2978297a1b5b165b974b274b07490747364a7b36593a293ba73b0439072b340b14098b7b4766394b97496749274b07473647642))).map Grid.toRows)
private def box26397_9_gram44_run0 : Option (Grid 12) := box26397_9_gram44_run0Rows.map Grid.ofRows
private theorem box26397_9_gram44_run0_eq : (box26397_9_gram43_left.bind (run row26397Orientation.signs 32 0x712021a8829771b621b6a1b561b5b1a5ba93ba73a1328132b951b340b1409140913098b7a2978297a1b5b165b974b274b07490747364a7b36593a293ba73b0439072b340b14098b7b4766394b97496749274b07473647642)) = box26397_9_gram44_run0 := by decide +kernel

private def box26397_9_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram44_run0.bind (run row26397Orientation.signs 12 0x712021a8829771b621b6a1b561b5b1a5ba93ba73a1328132))).map Grid.toRows)
private def box26397_9_gram44_run32 : Option (Grid 12) := box26397_9_gram44_run32Rows.map Grid.ofRows
private theorem box26397_9_gram44_run32_eq : (box26397_9_gram44_run0.bind (run row26397Orientation.signs 12 0x712021a8829771b621b6a1b561b5b1a5ba93ba73a1328132)) = box26397_9_gram44_run32 := by decide +kernel

private theorem box26397_9_gram44_run : box26397_9_gram43_left.bind (run row26397Orientation.signs 44 0x712021a8829771b621b6a1b561b5b1a5ba93ba73a1328132b951b340b1409140913098b7a2978297a1b5b165b974b274b07490747364a7b36593a293ba73b0439072b340b14098b7b4766394b97496749274b07473647642) = box26397_9_gram44_run32 :=
  run_from_eq row26397Orientation.signs 32 12 0x712021a8829771b621b6a1b561b5b1a5ba93ba73a1328132b951b340b1409140913098b7a2978297a1b5b165b974b274b07490747364a7b36593a293ba73b0439072b340b14098b7b4766394b97496749274b07473647642 box26397_9_gram44_run0_eq (box26397_9_gram44_run32_eq)

def box26397_9_gram44 : Tree 12 := .close 44 0x712021a8829771b621b6a1b561b5b1a5ba93ba73a1328132b951b340b1409140913098b7a2978297a1b5b165b974b274b07490747364a7b36593a293ba73b0439072b340b14098b7b4766394b97496749274b07473647642
private theorem box26397_9_gram44_checked : box26397_9_gram44.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram43_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram44_run (by decide +kernel)

private def box26397_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram43_right.bind (run row26397Orientation.signs 30 0x21a8a2978297a1b5a7b3ba938132b340b14098b7ba97829773b4b9749874b074a7b3a293b043ba81b340b14098b7b476b395b9749274b07473647642))).map Grid.toRows)
private def box26397_9_gram45_run0 : Option (Grid 12) := box26397_9_gram45_run0Rows.map Grid.ofRows
private theorem box26397_9_gram45_run0_eq : (box26397_9_gram43_right.bind (run row26397Orientation.signs 30 0x21a8a2978297a1b5a7b3ba938132b340b14098b7ba97829773b4b9749874b074a7b3a293b043ba81b340b14098b7b476b395b9749274b07473647642)) = box26397_9_gram45_run0 := by decide +kernel

private theorem box26397_9_gram45_run : box26397_9_gram43_right.bind (run row26397Orientation.signs 30 0x21a8a2978297a1b5a7b3ba938132b340b14098b7ba97829773b4b9749874b074a7b3a293b043ba81b340b14098b7b476b395b9749274b07473647642) = box26397_9_gram45_run0 :=
  box26397_9_gram45_run0_eq

def box26397_9_gram45 : Tree 12 := .close 30 0x21a8a2978297a1b5a7b3ba938132b340b14098b7ba97829773b4b9749874b074a7b3a293b043ba81b340b14098b7b476b395b9749274b07473647642
private theorem box26397_9_gram45_checked : box26397_9_gram45.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box26397_9_gram45_run (by decide +kernel)

def box26397_9_gram43 : Tree 12 := .split 13 0xa132b964a293b0436340b4766394967476427042604232402140 4 7 (-57848313489276) box26397_9_gram44 box26397_9_gram45
private theorem box26397_9_gram43_checked : box26397_9_gram43.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box26397_9_gram43_run box26397_9_gram43_left_eq box26397_9_gram43_right_eq box26397_9_gram44_checked box26397_9_gram45_checked

private def box26397_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram42_right.bind (run row26397Orientation.signs 6 0x70b4b964b043b47696747642))).map Grid.toRows)
private def box26397_9_gram46_run0 : Option (Grid 12) := box26397_9_gram46_run0Rows.map Grid.ofRows
private theorem box26397_9_gram46_run0_eq : (box26397_9_gram42_right.bind (run row26397Orientation.signs 6 0x70b4b964b043b47696747642)) = box26397_9_gram46_run0 := by decide +kernel

private theorem box26397_9_gram46_run : box26397_9_gram42_right.bind (run row26397Orientation.signs 6 0x70b4b964b043b47696747642) = box26397_9_gram46_run0 :=
  box26397_9_gram46_run0_eq

private def box26397_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram46_run0 0 0 4 7 (-57848313489276) false).map Grid.toRows)
private def box26397_9_gram46_left : Option (Grid 12) := box26397_9_gram46_leftRows.map Grid.ofRows
private theorem box26397_9_gram46_left_eq : splitChild? row26397Orientation.signs box26397_9_gram46_run0 0 0 4 7 (-57848313489276) false = box26397_9_gram46_left := by decide +kernel

private def box26397_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram46_run0 0 0 4 7 (-57848313489276) true).map Grid.toRows)
private def box26397_9_gram46_right : Option (Grid 12) := box26397_9_gram46_rightRows.map Grid.ofRows
private theorem box26397_9_gram46_right_eq : splitChild? row26397Orientation.signs box26397_9_gram46_run0 0 0 4 7 (-57848313489276) true = box26397_9_gram46_right := by decide +kernel

private def box26397_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram46_left.bind (run row26397Orientation.signs 32 0xb041b1a5a194a431a1b5ba93a132ba97b951b140a297b0439140b395b16565b1b951904191409130b1659074a7b3ba7365b1b340b140b16570b4b9746574b07473646593a293b04390726340b47675b463946094967492747642))).map Grid.toRows)
private def box26397_9_gram47_run0 : Option (Grid 12) := box26397_9_gram47_run0Rows.map Grid.ofRows
private theorem box26397_9_gram47_run0_eq : (box26397_9_gram46_left.bind (run row26397Orientation.signs 32 0xb041b1a5a194a431a1b5ba93a132ba97b951b140a297b0439140b395b16565b1b951904191409130b1659074a7b3ba7365b1b340b140b16570b4b9746574b07473646593a293b04390726340b47675b463946094967492747642)) = box26397_9_gram47_run0 := by decide +kernel

private def box26397_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram47_run0.bind (run row26397Orientation.signs 13 0xb041b1a5a194a431a1b5ba93a132ba97b951b140a297b0439140))).map Grid.toRows)
private def box26397_9_gram47_run32 : Option (Grid 12) := box26397_9_gram47_run32Rows.map Grid.ofRows
private theorem box26397_9_gram47_run32_eq : (box26397_9_gram47_run0.bind (run row26397Orientation.signs 13 0xb041b1a5a194a431a1b5ba93a132ba97b951b140a297b0439140)) = box26397_9_gram47_run32 := by decide +kernel

private theorem box26397_9_gram47_run : box26397_9_gram46_left.bind (run row26397Orientation.signs 45 0xb041b1a5a194a431a1b5ba93a132ba97b951b140a297b0439140b395b16565b1b951904191409130b1659074a7b3ba7365b1b340b140b16570b4b9746574b07473646593a293b04390726340b47675b463946094967492747642) = box26397_9_gram47_run32 :=
  run_from_eq row26397Orientation.signs 32 13 0xb041b1a5a194a431a1b5ba93a132ba97b951b140a297b0439140b395b16565b1b951904191409130b1659074a7b3ba7365b1b340b140b16570b4b9746574b07473646593a293b04390726340b47675b463946094967492747642 box26397_9_gram47_run0_eq (box26397_9_gram47_run32_eq)

def box26397_9_gram47 : Tree 12 := .close 45 0xb041b1a5a194a431a1b5ba93a132ba97b951b140a297b0439140b395b16565b1b951904191409130b1659074a7b3ba7365b1b340b140b16570b4b9746574b07473646593a293b04390726340b47675b463946094967492747642
private theorem box26397_9_gram47_checked : box26397_9_gram47.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram47_run (by decide +kernel)

private def box26397_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram46_right.bind (run row26397Orientation.signs 16 0x52a3a297a7b3b9747364a2935293b043b340b976b476639496749274b0747642))).map Grid.toRows)
private def box26397_9_gram48_run0 : Option (Grid 12) := box26397_9_gram48_run0Rows.map Grid.ofRows
private theorem box26397_9_gram48_run0_eq : (box26397_9_gram46_right.bind (run row26397Orientation.signs 16 0x52a3a297a7b3b9747364a2935293b043b340b976b476639496749274b0747642)) = box26397_9_gram48_run0 := by decide +kernel

private theorem box26397_9_gram48_run : box26397_9_gram46_right.bind (run row26397Orientation.signs 16 0x52a3a297a7b3b9747364a2935293b043b340b976b476639496749274b0747642) = box26397_9_gram48_run0 :=
  box26397_9_gram48_run0_eq

private def box26397_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram48_run0 0 0 2 4 (-115575663731344) false).map Grid.toRows)
private def box26397_9_gram48_left : Option (Grid 12) := box26397_9_gram48_leftRows.map Grid.ofRows
private theorem box26397_9_gram48_left_eq : splitChild? row26397Orientation.signs box26397_9_gram48_run0 0 0 2 4 (-115575663731344) false = box26397_9_gram48_left := by decide +kernel

private def box26397_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram48_run0 0 0 2 4 (-115575663731344) true).map Grid.toRows)
private def box26397_9_gram48_right : Option (Grid 12) := box26397_9_gram48_rightRows.map Grid.ofRows
private theorem box26397_9_gram48_right_eq : splitChild? row26397Orientation.signs box26397_9_gram48_run0 0 0 2 4 (-115575663731344) true = box26397_9_gram48_right := by decide +kernel

private def box26397_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram48_left.bind (run row26397Orientation.signs 12 0x54b0541050b9b476b0749074509390727642704254323240))).map Grid.toRows)
private def box26397_9_gram49_run0 : Option (Grid 12) := box26397_9_gram49_run0Rows.map Grid.ofRows
private theorem box26397_9_gram49_run0_eq : (box26397_9_gram48_left.bind (run row26397Orientation.signs 12 0x54b0541050b9b476b0749074509390727642704254323240)) = box26397_9_gram49_run0 := by decide +kernel

private theorem box26397_9_gram49_run : box26397_9_gram48_left.bind (run row26397Orientation.signs 12 0x54b0541050b9b476b0749074509390727642704254323240) = box26397_9_gram49_run0 :=
  box26397_9_gram49_run0_eq

def box26397_9_gram49 : Tree 12 := .close 12 0x54b0541050b9b476b0749074509390727642704254323240
private theorem box26397_9_gram49_checked : box26397_9_gram49.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram48_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram49_run (by decide +kernel)

private def box26397_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram48_right.bind (run row26397Orientation.signs 6 0x90b5b0749074509390727042))).map Grid.toRows)
private def box26397_9_gram50_run0 : Option (Grid 12) := box26397_9_gram50_run0Rows.map Grid.ofRows
private theorem box26397_9_gram50_run0_eq : (box26397_9_gram48_right.bind (run row26397Orientation.signs 6 0x90b5b0749074509390727042)) = box26397_9_gram50_run0 := by decide +kernel

private theorem box26397_9_gram50_run : box26397_9_gram48_right.bind (run row26397Orientation.signs 6 0x90b5b0749074509390727042) = box26397_9_gram50_run0 :=
  box26397_9_gram50_run0_eq

def box26397_9_gram50 : Tree 12 := .close 6 0x90b5b0749074509390727042
private theorem box26397_9_gram50_checked : box26397_9_gram50.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram48_right = true :=
  Tree.checkToFrom_close_eq box26397_9_gram50_run (by decide +kernel)

def box26397_9_gram48 : Tree 12 := .split 16 0x52a3a297a7b3b9747364a2935293b043b340b976b476639496749274b0747642 2 4 (-115575663731344) box26397_9_gram49 box26397_9_gram50
private theorem box26397_9_gram48_checked : box26397_9_gram48.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram46_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram48_run box26397_9_gram48_left_eq box26397_9_gram48_right_eq box26397_9_gram49_checked box26397_9_gram50_checked

def box26397_9_gram46 : Tree 12 := .split 6 0x70b4b964b043b47696747642 4 7 (-57848313489276) box26397_9_gram47 box26397_9_gram48
private theorem box26397_9_gram46_checked : box26397_9_gram46.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram42_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram46_run box26397_9_gram46_left_eq box26397_9_gram46_right_eq box26397_9_gram47_checked box26397_9_gram48_checked

def box26397_9_gram42 : Tree 12 := .split 2 0xa2979274 2 4 (-124270483907112) box26397_9_gram43 box26397_9_gram46
private theorem box26397_9_gram42_checked : box26397_9_gram42.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram41_left = true :=
  Tree.checkToFrom_split_eq box26397_9_gram42_run box26397_9_gram42_left_eq box26397_9_gram42_right_eq box26397_9_gram43_checked box26397_9_gram46_checked

private theorem box26397_9_gram51_run : box26397_9_gram41_right.bind (run row26397Orientation.signs 0 0x0) = box26397_9_gram41_right :=
  run_from_zero row26397Orientation.signs 0 box26397_9_gram41_right

private def box26397_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram41_right 0 0 2 4 (-124270483907112) false).map Grid.toRows)
private def box26397_9_gram51_left : Option (Grid 12) := box26397_9_gram51_leftRows.map Grid.ofRows
private theorem box26397_9_gram51_left_eq : splitChild? row26397Orientation.signs box26397_9_gram41_right 0 0 2 4 (-124270483907112) false = box26397_9_gram51_left := by decide +kernel

private def box26397_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram41_right 0 0 2 4 (-124270483907112) true).map Grid.toRows)
private def box26397_9_gram51_right : Option (Grid 12) := box26397_9_gram51_rightRows.map Grid.ofRows
private theorem box26397_9_gram51_right_eq : splitChild? row26397Orientation.signs box26397_9_gram41_right 0 0 2 4 (-124270483907112) true = box26397_9_gram51_right := by decide +kernel

private def box26397_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram51_left.bind (run row26397Orientation.signs 14 0xb940b964b04390729642b47692747364764271427042632132402140))).map Grid.toRows)
private def box26397_9_gram52_run0 : Option (Grid 12) := box26397_9_gram52_run0Rows.map Grid.ofRows
private theorem box26397_9_gram52_run0_eq : (box26397_9_gram51_left.bind (run row26397Orientation.signs 14 0xb940b964b04390729642b47692747364764271427042632132402140)) = box26397_9_gram52_run0 := by decide +kernel

private theorem box26397_9_gram52_run : box26397_9_gram51_left.bind (run row26397Orientation.signs 14 0xb940b964b04390729642b47692747364764271427042632132402140) = box26397_9_gram52_run0 :=
  box26397_9_gram52_run0_eq

private def box26397_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram52_run0 0 0 4 7 (-34827709071035) false).map Grid.toRows)
private def box26397_9_gram52_left : Option (Grid 12) := box26397_9_gram52_leftRows.map Grid.ofRows
private theorem box26397_9_gram52_left_eq : splitChild? row26397Orientation.signs box26397_9_gram52_run0 0 0 4 7 (-34827709071035) false = box26397_9_gram52_left := by decide +kernel

private def box26397_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram52_run0 0 0 4 7 (-34827709071035) true).map Grid.toRows)
private def box26397_9_gram52_right : Option (Grid 12) := box26397_9_gram52_rightRows.map Grid.ofRows
private theorem box26397_9_gram52_right_eq : splitChild? row26397Orientation.signs box26397_9_gram52_run0 0 0 4 7 (-34827709071035) true = box26397_9_gram52_right := by decide +kernel

private def box26397_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram52_left.bind (run row26397Orientation.signs 24 0xa321321021a8a297a1b5b174a7b3ba93a293ba818271b340b14071407130b976b476b97496749274b074736476427340))).map Grid.toRows)
private def box26397_9_gram53_run0 : Option (Grid 12) := box26397_9_gram53_run0Rows.map Grid.ofRows
private theorem box26397_9_gram53_run0_eq : (box26397_9_gram52_left.bind (run row26397Orientation.signs 24 0xa321321021a8a297a1b5b174a7b3ba93a293ba818271b340b14071407130b976b476b97496749274b074736476427340)) = box26397_9_gram53_run0 := by decide +kernel

private theorem box26397_9_gram53_run : box26397_9_gram52_left.bind (run row26397Orientation.signs 24 0xa321321021a8a297a1b5b174a7b3ba93a293ba818271b340b14071407130b976b476b97496749274b074736476427340) = box26397_9_gram53_run0 :=
  box26397_9_gram53_run0_eq

def box26397_9_gram53 : Tree 12 := .close 24 0xa321321021a8a297a1b5b174a7b3ba93a293ba818271b340b14071407130b976b476b97496749274b074736476427340
private theorem box26397_9_gram53_checked : box26397_9_gram53.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram52_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram53_run (by decide +kernel)

private def box26397_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram52_right.bind (run row26397Orientation.signs 28 0x71ba71a8a1b5b1a5b174a7b3ba93ba53a13281328271b340734071407130a297b976b476b97496749274b0747364a7937642714270427340))).map Grid.toRows)
private def box26397_9_gram54_run0 : Option (Grid 12) := box26397_9_gram54_run0Rows.map Grid.ofRows
private theorem box26397_9_gram54_run0_eq : (box26397_9_gram52_right.bind (run row26397Orientation.signs 28 0x71ba71a8a1b5b1a5b174a7b3ba93ba53a13281328271b340734071407130a297b976b476b97496749274b0747364a7937642714270427340)) = box26397_9_gram54_run0 := by decide +kernel

private theorem box26397_9_gram54_run : box26397_9_gram52_right.bind (run row26397Orientation.signs 28 0x71ba71a8a1b5b1a5b174a7b3ba93ba53a13281328271b340734071407130a297b976b476b97496749274b0747364a7937642714270427340) = box26397_9_gram54_run0 :=
  box26397_9_gram54_run0_eq

def box26397_9_gram54 : Tree 12 := .close 28 0x71ba71a8a1b5b1a5b174a7b3ba93ba53a13281328271b340734071407130a297b976b476b97496749274b0747364a7937642714270427340
private theorem box26397_9_gram54_checked : box26397_9_gram54.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box26397_9_gram54_run (by decide +kernel)

def box26397_9_gram52 : Tree 12 := .split 14 0xb940b964b04390729642b47692747364764271427042632132402140 4 7 (-34827709071035) box26397_9_gram53 box26397_9_gram54
private theorem box26397_9_gram52_checked : box26397_9_gram52.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram51_left = true :=
  Tree.checkToFrom_split_eq box26397_9_gram52_run box26397_9_gram52_left_eq box26397_9_gram52_right_eq box26397_9_gram53_checked box26397_9_gram54_checked

private def box26397_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram51_right.bind (run row26397Orientation.signs 5 0xb165b043b47692747642))).map Grid.toRows)
private def box26397_9_gram55_run0 : Option (Grid 12) := box26397_9_gram55_run0Rows.map Grid.ofRows
private theorem box26397_9_gram55_run0_eq : (box26397_9_gram51_right.bind (run row26397Orientation.signs 5 0xb165b043b47692747642)) = box26397_9_gram55_run0 := by decide +kernel

private theorem box26397_9_gram55_run : box26397_9_gram51_right.bind (run row26397Orientation.signs 5 0xb165b043b47692747642) = box26397_9_gram55_run0 :=
  box26397_9_gram55_run0_eq

private def box26397_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram55_run0 0 0 4 7 (-34827709071035) false).map Grid.toRows)
private def box26397_9_gram55_left : Option (Grid 12) := box26397_9_gram55_leftRows.map Grid.ofRows
private theorem box26397_9_gram55_left_eq : splitChild? row26397Orientation.signs box26397_9_gram55_run0 0 0 4 7 (-34827709071035) false = box26397_9_gram55_left := by decide +kernel

private def box26397_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_9_gram55_run0 0 0 4 7 (-34827709071035) true).map Grid.toRows)
private def box26397_9_gram55_right : Option (Grid 12) := box26397_9_gram55_rightRows.map Grid.ofRows
private theorem box26397_9_gram55_right_eq : splitChild? row26397Orientation.signs box26397_9_gram55_run0 0 0 4 7 (-34827709071035) true = box26397_9_gram55_right := by decide +kernel

private def box26397_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram55_left.bind (run row26397Orientation.signs 14 0xb951954154b0b940b14091409130b476b974b0749074509390727042))).map Grid.toRows)
private def box26397_9_gram56_run0 : Option (Grid 12) := box26397_9_gram56_run0Rows.map Grid.ofRows
private theorem box26397_9_gram56_run0_eq : (box26397_9_gram55_left.bind (run row26397Orientation.signs 14 0xb951954154b0b940b14091409130b476b974b0749074509390727042)) = box26397_9_gram56_run0 := by decide +kernel

private theorem box26397_9_gram56_run : box26397_9_gram55_left.bind (run row26397Orientation.signs 14 0xb951954154b0b940b14091409130b476b974b0749074509390727042) = box26397_9_gram56_run0 :=
  box26397_9_gram56_run0_eq

def box26397_9_gram56 : Tree 12 := .close 14 0xb951954154b0b940b14091409130b476b974b0749074509390727042
private theorem box26397_9_gram56_checked : box26397_9_gram56.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram55_left = true :=
  Tree.checkToFrom_close_eq box26397_9_gram56_run (by decide +kernel)

private def box26397_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_9_gram55_right.bind (run row26397Orientation.signs 9 0xb953b940b340b476b974b074907276427042))).map Grid.toRows)
private def box26397_9_gram57_run0 : Option (Grid 12) := box26397_9_gram57_run0Rows.map Grid.ofRows
private theorem box26397_9_gram57_run0_eq : (box26397_9_gram55_right.bind (run row26397Orientation.signs 9 0xb953b940b340b476b974b074907276427042)) = box26397_9_gram57_run0 := by decide +kernel

private theorem box26397_9_gram57_run : box26397_9_gram55_right.bind (run row26397Orientation.signs 9 0xb953b940b340b476b974b074907276427042) = box26397_9_gram57_run0 :=
  box26397_9_gram57_run0_eq

def box26397_9_gram57 : Tree 12 := .close 9 0xb953b940b340b476b974b074907276427042
private theorem box26397_9_gram57_checked : box26397_9_gram57.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram55_right = true :=
  Tree.checkToFrom_close_eq box26397_9_gram57_run (by decide +kernel)

def box26397_9_gram55 : Tree 12 := .split 5 0xb165b043b47692747642 4 7 (-34827709071035) box26397_9_gram56 box26397_9_gram57
private theorem box26397_9_gram55_checked : box26397_9_gram55.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram51_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram55_run box26397_9_gram55_left_eq box26397_9_gram55_right_eq box26397_9_gram56_checked box26397_9_gram57_checked

def box26397_9_gram51 : Tree 12 := .split 0 0x0 2 4 (-124270483907112) box26397_9_gram52 box26397_9_gram55
private theorem box26397_9_gram51_checked : box26397_9_gram51.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram41_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram51_run box26397_9_gram51_left_eq box26397_9_gram51_right_eq box26397_9_gram52_checked box26397_9_gram55_checked

def box26397_9_gram41 : Tree 12 := .split 0 0x0 4 7 (-46338011280155) box26397_9_gram42 box26397_9_gram51
private theorem box26397_9_gram41_checked : box26397_9_gram41.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram39_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram41_run box26397_9_gram41_left_eq box26397_9_gram41_right_eq box26397_9_gram42_checked box26397_9_gram51_checked

def box26397_9_gram39 : Tree 12 := .split 0 0x0 2 4 (-141660124258648) box26397_9_gram40 box26397_9_gram41
private theorem box26397_9_gram39_checked : box26397_9_gram39.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box26397_9_gram39_run box26397_9_gram39_left_eq box26397_9_gram39_right_eq box26397_9_gram40_checked box26397_9_gram41_checked

def box26397_9_gram23 : Tree 12 := .split 2 0x32402140 4 7 (-69358615698396) box26397_9_gram24 box26397_9_gram39
theorem box26397_9_gram23_checked : box26397_9_gram23.checkToFrom row26397Orientation.signs (fun _ => false) box26397_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box26397_9_gram23_run box26397_9_gram23_left_eq box26397_9_gram23_right_eq box26397_9_gram24_checked box26397_9_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

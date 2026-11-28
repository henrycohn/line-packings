module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box15.Bounds

/-! # Gram checks for row 30327 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30327_15_gram31_run : box30327_15_gram30_left.bind (run row30327Orientation.signs 0 0x0) = box30327_15_gram30_left :=
  run_from_zero row30327Orientation.signs 0 box30327_15_gram30_left

private def box30327_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram30_left 0 0 0 8 (164743236225479) false).map Grid.toRows)
private def box30327_15_gram31_left : Option (Grid 12) := box30327_15_gram31_leftRows.map Grid.ofRows
private theorem box30327_15_gram31_left_eq : splitChild? row30327Orientation.signs box30327_15_gram30_left 0 0 0 8 (164743236225479) false = box30327_15_gram31_left := by decide +kernel

private def box30327_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram30_left 0 0 0 8 (164743236225479) true).map Grid.toRows)
private def box30327_15_gram31_right : Option (Grid 12) := box30327_15_gram31_rightRows.map Grid.ofRows
private theorem box30327_15_gram31_right_eq : splitChild? row30327Orientation.signs box30327_15_gram30_left 0 0 0 8 (164743236225479) true = box30327_15_gram31_right := by decide +kernel

private theorem box30327_15_gram32_run : box30327_15_gram31_left.bind (run row30327Orientation.signs 0 0x0) = box30327_15_gram31_left :=
  run_from_zero row30327Orientation.signs 0 box30327_15_gram31_left

private def box30327_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram31_left 0 0 0 5 (142265425513499) false).map Grid.toRows)
private def box30327_15_gram32_left : Option (Grid 12) := box30327_15_gram32_leftRows.map Grid.ofRows
private theorem box30327_15_gram32_left_eq : splitChild? row30327Orientation.signs box30327_15_gram31_left 0 0 0 5 (142265425513499) false = box30327_15_gram32_left := by decide +kernel

private def box30327_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram31_left 0 0 0 5 (142265425513499) true).map Grid.toRows)
private def box30327_15_gram32_right : Option (Grid 12) := box30327_15_gram32_rightRows.map Grid.ofRows
private theorem box30327_15_gram32_right_eq : splitChild? row30327Orientation.signs box30327_15_gram31_left 0 0 0 5 (142265425513499) true = box30327_15_gram32_right := by decide +kernel

private def box30327_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram32_left.bind (run row30327Orientation.signs 27 0x80535380531080bab0a5a085a083a0528052a3b131b03180821082b5a0b5a185a0828152b05282508150b2a8a2858052825082102150))).map Grid.toRows)
private def box30327_15_gram33_run0 : Option (Grid 12) := box30327_15_gram33_run0Rows.map Grid.ofRows
private theorem box30327_15_gram33_run0_eq : (box30327_15_gram32_left.bind (run row30327Orientation.signs 27 0x80535380531080bab0a5a085a083a0528052a3b131b03180821082b5a0b5a185a0828152b05282508150b2a8a2858052825082102150)) = box30327_15_gram33_run0 := by decide +kernel

private theorem box30327_15_gram33_run : box30327_15_gram32_left.bind (run row30327Orientation.signs 27 0x80535380531080bab0a5a085a083a0528052a3b131b03180821082b5a0b5a185a0828152b05282508150b2a8a2858052825082102150) = box30327_15_gram33_run0 :=
  box30327_15_gram33_run0_eq

def box30327_15_gram33 : Tree 12 := .close 27 0x80535380531080bab0a5a085a083a0528052a3b131b03180821082b5a0b5a185a0828152b05282508150b2a8a2858052825082102150
private theorem box30327_15_gram33_checked : box30327_15_gram33.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box30327_15_gram33_run (by decide +kernel)

private def box30327_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram32_right.bind (run row30327Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box30327_15_gram34_run0 : Option (Grid 12) := box30327_15_gram34_run0Rows.map Grid.ofRows
private theorem box30327_15_gram34_run0_eq : (box30327_15_gram32_right.bind (run row30327Orientation.signs 2 0x40512150)) = box30327_15_gram34_run0 := by decide +kernel

private theorem box30327_15_gram34_run : box30327_15_gram32_right.bind (run row30327Orientation.signs 2 0x40512150) = box30327_15_gram34_run0 :=
  box30327_15_gram34_run0_eq

private def box30327_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram34_run0 0 0 0 8 (142265425513499) false).map Grid.toRows)
private def box30327_15_gram34_left : Option (Grid 12) := box30327_15_gram34_leftRows.map Grid.ofRows
private theorem box30327_15_gram34_left_eq : splitChild? row30327Orientation.signs box30327_15_gram34_run0 0 0 0 8 (142265425513499) false = box30327_15_gram34_left := by decide +kernel

private def box30327_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram34_run0 0 0 0 8 (142265425513499) true).map Grid.toRows)
private def box30327_15_gram34_right : Option (Grid 12) := box30327_15_gram34_rightRows.map Grid.ofRows
private theorem box30327_15_gram34_right_eq : splitChild? row30327Orientation.signs box30327_15_gram34_run0 0 0 0 8 (142265425513499) true = box30327_15_gram34_right := by decide +kernel

private def box30327_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram34_left.bind (run row30327Orientation.signs 5 0x82505082805282508210))).map Grid.toRows)
private def box30327_15_gram35_run0 : Option (Grid 12) := box30327_15_gram35_run0Rows.map Grid.ofRows
private theorem box30327_15_gram35_run0_eq : (box30327_15_gram34_left.bind (run row30327Orientation.signs 5 0x82505082805282508210)) = box30327_15_gram35_run0 := by decide +kernel

private theorem box30327_15_gram35_run : box30327_15_gram34_left.bind (run row30327Orientation.signs 5 0x82505082805282508210) = box30327_15_gram35_run0 :=
  box30327_15_gram35_run0_eq

def box30327_15_gram35 : Tree 12 := .close 5 0x82505082805282508210
private theorem box30327_15_gram35_checked : box30327_15_gram35.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box30327_15_gram35_run (by decide +kernel)

private def box30327_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram34_right.bind (run row30327Orientation.signs 30 0x31b0b4a042a64385a08365b265a264a2b052a052a3b1543131b05340a2b54385b2855482a082b052b2a843808250531082104210a185408531808150))).map Grid.toRows)
private def box30327_15_gram36_run0 : Option (Grid 12) := box30327_15_gram36_run0Rows.map Grid.ofRows
private theorem box30327_15_gram36_run0_eq : (box30327_15_gram34_right.bind (run row30327Orientation.signs 30 0x31b0b4a042a64385a08365b265a264a2b052a052a3b1543131b05340a2b54385b2855482a082b052b2a843808250531082104210a185408531808150)) = box30327_15_gram36_run0 := by decide +kernel

private theorem box30327_15_gram36_run : box30327_15_gram34_right.bind (run row30327Orientation.signs 30 0x31b0b4a042a64385a08365b265a264a2b052a052a3b1543131b05340a2b54385b2855482a082b052b2a843808250531082104210a185408531808150) = box30327_15_gram36_run0 :=
  box30327_15_gram36_run0_eq

private def box30327_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram36_run0 0 0 0 5 (153504330869489) false).map Grid.toRows)
private def box30327_15_gram36_left : Option (Grid 12) := box30327_15_gram36_leftRows.map Grid.ofRows
private theorem box30327_15_gram36_left_eq : splitChild? row30327Orientation.signs box30327_15_gram36_run0 0 0 0 5 (153504330869489) false = box30327_15_gram36_left := by decide +kernel

private def box30327_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram36_run0 0 0 0 5 (153504330869489) true).map Grid.toRows)
private def box30327_15_gram36_right : Option (Grid 12) := box30327_15_gram36_rightRows.map Grid.ofRows
private theorem box30327_15_gram36_right_eq : splitChild? row30327Orientation.signs box30327_15_gram36_run0 0 0 0 5 (153504330869489) true = box30327_15_gram36_right := by decide +kernel

private def box30327_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram36_left.bind (run row30327Orientation.signs 32 0x64977496769464a2a6b076b0b7a074a0a4b842a640a6b4854285408570b3a08360a2543131b0b7a0b150a485b385a3854385a285b085a085a35470b3b0525431538082505340))).map Grid.toRows)
private def box30327_15_gram37_run0 : Option (Grid 12) := box30327_15_gram37_run0Rows.map Grid.ofRows
private theorem box30327_15_gram37_run0_eq : (box30327_15_gram36_left.bind (run row30327Orientation.signs 32 0x64977496769464a2a6b076b0b7a074a0a4b842a640a6b4854285408570b3a08360a2543131b0b7a0b150a485b385a3854385a285b085a085a35470b3b0525431538082505340)) = box30327_15_gram37_run0 := by decide +kernel

private def box30327_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram37_run0.bind (run row30327Orientation.signs 3 0x649774967694))).map Grid.toRows)
private def box30327_15_gram37_run32 : Option (Grid 12) := box30327_15_gram37_run32Rows.map Grid.ofRows
private theorem box30327_15_gram37_run32_eq : (box30327_15_gram37_run0.bind (run row30327Orientation.signs 3 0x649774967694)) = box30327_15_gram37_run32 := by decide +kernel

private theorem box30327_15_gram37_run : box30327_15_gram36_left.bind (run row30327Orientation.signs 35 0x64977496769464a2a6b076b0b7a074a0a4b842a640a6b4854285408570b3a08360a2543131b0b7a0b150a485b385a3854385a285b085a085a35470b3b0525431538082505340) = box30327_15_gram37_run32 :=
  run_from_eq row30327Orientation.signs 32 3 0x64977496769464a2a6b076b0b7a074a0a4b842a640a6b4854285408570b3a08360a2543131b0b7a0b150a485b385a3854385a285b085a085a35470b3b0525431538082505340 box30327_15_gram37_run0_eq (box30327_15_gram37_run32_eq)

def box30327_15_gram37 : Tree 12 := .close 35 0x64977496769464a2a6b076b0b7a074a0a4b842a640a6b4854285408570b3a08360a2543131b0b7a0b150a485b385a3854385a285b085a085a35470b3b0525431538082505340
private theorem box30327_15_gram37_checked : box30327_15_gram37.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box30327_15_gram37_run (by decide +kernel)

private def box30327_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram36_right.bind (run row30327Orientation.signs 32 0xa07660a4769470b3a08364a260a2a6b076b0b7a074a04210a4b8649742a640a67496b485a385769470b3a08364a260a25431a6b076b031b0b7a074a0b150421074a9a4b8b3a853a842a640a6b485a485a385438570b3a08364a2a982b0525431a6b0a3b031b0b7a053804380b15053404210a2b5b285b085a085408570b3b0526052405182502150))).map Grid.toRows)
private def box30327_15_gram38_run0 : Option (Grid 12) := box30327_15_gram38_run0Rows.map Grid.ofRows
private theorem box30327_15_gram38_run0_eq : (box30327_15_gram36_right.bind (run row30327Orientation.signs 32 0xa07660a4769470b3a08364a260a2a6b076b0b7a074a04210a4b8649742a640a67496b485a385769470b3a08364a260a25431a6b076b031b0b7a074a0b150421074a9a4b8b3a853a842a640a6b485a485a385438570b3a08364a2a982b0525431a6b0a3b031b0b7a053804380b15053404210a2b5b285b085a085408570b3b0526052405182502150)) = box30327_15_gram38_run0 := by decide +kernel

private def box30327_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram38_run0.bind (run row30327Orientation.signs 32 0xa07660a4769470b3a08364a260a2a6b076b0b7a074a04210a4b8649742a640a67496b485a385769470b3a08364a260a25431a6b076b031b0b7a074a0b150421074a9a4b8b3a853a8))).map Grid.toRows)
private def box30327_15_gram38_run32 : Option (Grid 12) := box30327_15_gram38_run32Rows.map Grid.ofRows
private theorem box30327_15_gram38_run32_eq : (box30327_15_gram38_run0.bind (run row30327Orientation.signs 32 0xa07660a4769470b3a08364a260a2a6b076b0b7a074a04210a4b8649742a640a67496b485a385769470b3a08364a260a25431a6b076b031b0b7a074a0b150421074a9a4b8b3a853a8)) = box30327_15_gram38_run32 := by decide +kernel

private def box30327_15_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram38_run32.bind (run row30327Orientation.signs 4 0xa07660a4769470b3))).map Grid.toRows)
private def box30327_15_gram38_run64 : Option (Grid 12) := box30327_15_gram38_run64Rows.map Grid.ofRows
private theorem box30327_15_gram38_run64_eq : (box30327_15_gram38_run32.bind (run row30327Orientation.signs 4 0xa07660a4769470b3)) = box30327_15_gram38_run64 := by decide +kernel

private theorem box30327_15_gram38_run : box30327_15_gram36_right.bind (run row30327Orientation.signs 68 0xa07660a4769470b3a08364a260a2a6b076b0b7a074a04210a4b8649742a640a67496b485a385769470b3a08364a260a25431a6b076b031b0b7a074a0b150421074a9a4b8b3a853a842a640a6b485a485a385438570b3a08364a2a982b0525431a6b0a3b031b0b7a053804380b15053404210a2b5b285b085a085408570b3b0526052405182502150) = box30327_15_gram38_run64 :=
  run_from_eq row30327Orientation.signs 32 36 0xa07660a4769470b3a08364a260a2a6b076b0b7a074a04210a4b8649742a640a67496b485a385769470b3a08364a260a25431a6b076b031b0b7a074a0b150421074a9a4b8b3a853a842a640a6b485a485a385438570b3a08364a2a982b0525431a6b0a3b031b0b7a053804380b15053404210a2b5b285b085a085408570b3b0526052405182502150 box30327_15_gram38_run0_eq (run_from_eq row30327Orientation.signs 32 4 0xa07660a4769470b3a08364a260a2a6b076b0b7a074a04210a4b8649742a640a67496b485a385769470b3a08364a260a25431a6b076b031b0b7a074a0b150421074a9a4b8b3a853a8 box30327_15_gram38_run32_eq (box30327_15_gram38_run64_eq))

def box30327_15_gram38 : Tree 12 := .close 68 0xa07660a4769470b3a08364a260a2a6b076b0b7a074a04210a4b8649742a640a67496b485a385769470b3a08364a260a25431a6b076b031b0b7a074a0b150421074a9a4b8b3a853a842a640a6b485a485a385438570b3a08364a2a982b0525431a6b0a3b031b0b7a053804380b15053404210a2b5b285b085a085408570b3b0526052405182502150
private theorem box30327_15_gram38_checked : box30327_15_gram38.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box30327_15_gram38_run (by decide +kernel)

def box30327_15_gram36 : Tree 12 := .split 30 0x31b0b4a042a64385a08365b265a264a2b052a052a3b1543131b05340a2b54385b2855482a082b052b2a843808250531082104210a185408531808150 0 5 (153504330869489) box30327_15_gram37 box30327_15_gram38
private theorem box30327_15_gram36_checked : box30327_15_gram36.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box30327_15_gram36_run box30327_15_gram36_left_eq box30327_15_gram36_right_eq box30327_15_gram37_checked box30327_15_gram38_checked

def box30327_15_gram34 : Tree 12 := .split 2 0x40512150 0 8 (142265425513499) box30327_15_gram35 box30327_15_gram36
private theorem box30327_15_gram34_checked : box30327_15_gram34.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box30327_15_gram34_run box30327_15_gram34_left_eq box30327_15_gram34_right_eq box30327_15_gram35_checked box30327_15_gram36_checked

def box30327_15_gram32 : Tree 12 := .split 0 0x0 0 5 (142265425513499) box30327_15_gram33 box30327_15_gram34
private theorem box30327_15_gram32_checked : box30327_15_gram32.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box30327_15_gram32_run box30327_15_gram32_left_eq box30327_15_gram32_right_eq box30327_15_gram33_checked box30327_15_gram34_checked

private def box30327_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram31_right.bind (run row30327Orientation.signs 1 0x4085))).map Grid.toRows)
private def box30327_15_gram39_run0 : Option (Grid 12) := box30327_15_gram39_run0Rows.map Grid.ofRows
private theorem box30327_15_gram39_run0_eq : (box30327_15_gram31_right.bind (run row30327Orientation.signs 1 0x4085)) = box30327_15_gram39_run0 := by decide +kernel

private theorem box30327_15_gram39_run : box30327_15_gram31_right.bind (run row30327Orientation.signs 1 0x4085) = box30327_15_gram39_run0 :=
  box30327_15_gram39_run0_eq

private def box30327_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram39_run0 0 0 0 8 (187221046937459) false).map Grid.toRows)
private def box30327_15_gram39_left : Option (Grid 12) := box30327_15_gram39_leftRows.map Grid.ofRows
private theorem box30327_15_gram39_left_eq : splitChild? row30327Orientation.signs box30327_15_gram39_run0 0 0 0 8 (187221046937459) false = box30327_15_gram39_left := by decide +kernel

private def box30327_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram39_run0 0 0 0 8 (187221046937459) true).map Grid.toRows)
private def box30327_15_gram39_right : Option (Grid 12) := box30327_15_gram39_rightRows.map Grid.ofRows
private theorem box30327_15_gram39_right_eq : splitChild? row30327Orientation.signs box30327_15_gram39_run0 0 0 0 8 (187221046937459) true = box30327_15_gram39_right := by decide +kernel

private theorem box30327_15_gram40_run : box30327_15_gram39_left.bind (run row30327Orientation.signs 0 0x0) = box30327_15_gram39_left :=
  run_from_zero row30327Orientation.signs 0 box30327_15_gram39_left

private def box30327_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram39_left 0 0 0 5 (142265425513499) false).map Grid.toRows)
private def box30327_15_gram40_left : Option (Grid 12) := box30327_15_gram40_leftRows.map Grid.ofRows
private theorem box30327_15_gram40_left_eq : splitChild? row30327Orientation.signs box30327_15_gram39_left 0 0 0 5 (142265425513499) false = box30327_15_gram40_left := by decide +kernel

private def box30327_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram39_left 0 0 0 5 (142265425513499) true).map Grid.toRows)
private def box30327_15_gram40_right : Option (Grid 12) := box30327_15_gram40_rightRows.map Grid.ofRows
private theorem box30327_15_gram40_right_eq : splitChild? row30327Orientation.signs box30327_15_gram39_left 0 0 0 5 (142265425513499) true = box30327_15_gram40_right := by decide +kernel

private def box30327_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram40_left.bind (run row30327Orientation.signs 2 0x21505410))).map Grid.toRows)
private def box30327_15_gram41_run0 : Option (Grid 12) := box30327_15_gram41_run0Rows.map Grid.ofRows
private theorem box30327_15_gram41_run0_eq : (box30327_15_gram40_left.bind (run row30327Orientation.signs 2 0x21505410)) = box30327_15_gram41_run0 := by decide +kernel

private theorem box30327_15_gram41_run : box30327_15_gram40_left.bind (run row30327Orientation.signs 2 0x21505410) = box30327_15_gram41_run0 :=
  box30327_15_gram41_run0_eq

private def box30327_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram41_run0 0 0 0 8 (175982141581469) false).map Grid.toRows)
private def box30327_15_gram41_left : Option (Grid 12) := box30327_15_gram41_leftRows.map Grid.ofRows
private theorem box30327_15_gram41_left_eq : splitChild? row30327Orientation.signs box30327_15_gram41_run0 0 0 0 8 (175982141581469) false = box30327_15_gram41_left := by decide +kernel

private def box30327_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram41_run0 0 0 0 8 (175982141581469) true).map Grid.toRows)
private def box30327_15_gram41_right : Option (Grid 12) := box30327_15_gram41_rightRows.map Grid.ofRows
private theorem box30327_15_gram41_right_eq : splitChild? row30327Orientation.signs box30327_15_gram41_run0 0 0 0 8 (175982141581469) true = box30327_15_gram41_right := by decide +kernel

private def box30327_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram41_left.bind (run row30327Orientation.signs 32 0xa076769470b3a08364a260a24231a6b076b0b7a074a0215031204210a4b874b8b3a8b485a3854385a285b085a085408587b370b387a3a0835083b453b053405360a254315380825032503150215053a8b385a3854385a2853285b085a0835083a3b154315380531082104385a185438031808150))).map Grid.toRows)
private def box30327_15_gram42_run0 : Option (Grid 12) := box30327_15_gram42_run0Rows.map Grid.ofRows
private theorem box30327_15_gram42_run0_eq : (box30327_15_gram41_left.bind (run row30327Orientation.signs 32 0xa076769470b3a08364a260a24231a6b076b0b7a074a0215031204210a4b874b8b3a8b485a3854385a285b085a085408587b370b387a3a0835083b453b053405360a254315380825032503150215053a8b385a3854385a2853285b085a0835083a3b154315380531082104385a185438031808150)) = box30327_15_gram42_run0 := by decide +kernel

private def box30327_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram42_run0.bind (run row30327Orientation.signs 26 0xa076769470b3a08364a260a24231a6b076b0b7a074a0215031204210a4b874b8b3a8b485a3854385a285b085a085408587b370b3))).map Grid.toRows)
private def box30327_15_gram42_run32 : Option (Grid 12) := box30327_15_gram42_run32Rows.map Grid.ofRows
private theorem box30327_15_gram42_run32_eq : (box30327_15_gram42_run0.bind (run row30327Orientation.signs 26 0xa076769470b3a08364a260a24231a6b076b0b7a074a0215031204210a4b874b8b3a8b485a3854385a285b085a085408587b370b3)) = box30327_15_gram42_run32 := by decide +kernel

private theorem box30327_15_gram42_run : box30327_15_gram41_left.bind (run row30327Orientation.signs 58 0xa076769470b3a08364a260a24231a6b076b0b7a074a0215031204210a4b874b8b3a8b485a3854385a285b085a085408587b370b387a3a0835083b453b053405360a254315380825032503150215053a8b385a3854385a2853285b085a0835083a3b154315380531082104385a185438031808150) = box30327_15_gram42_run32 :=
  run_from_eq row30327Orientation.signs 32 26 0xa076769470b3a08364a260a24231a6b076b0b7a074a0215031204210a4b874b8b3a8b485a3854385a285b085a085408587b370b387a3a0835083b453b053405360a254315380825032503150215053a8b385a3854385a2853285b085a0835083a3b154315380531082104385a185438031808150 box30327_15_gram42_run0_eq (box30327_15_gram42_run32_eq)

def box30327_15_gram42 : Tree 12 := .close 58 0xa076769470b3a08364a260a24231a6b076b0b7a074a0215031204210a4b874b8b3a8b485a3854385a285b085a085408587b370b387a3a0835083b453b053405360a254315380825032503150215053a8b385a3854385a2853285b085a0835083a3b154315380531082104385a185438031808150
private theorem box30327_15_gram42_checked : box30327_15_gram42.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box30327_15_gram42_run (by decide +kernel)

private def box30327_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram41_right.bind (run row30327Orientation.signs 32 0xb7a0823031204385b08570b3b083a083543132503120b3a832b5a3854385b43154315380531031b0a982b052a3b1a2b5b285b2a88210a1854380318081508130))).map Grid.toRows)
private def box30327_15_gram43_run0 : Option (Grid 12) := box30327_15_gram43_run0Rows.map Grid.ofRows
private theorem box30327_15_gram43_run0_eq : (box30327_15_gram41_right.bind (run row30327Orientation.signs 32 0xb7a0823031204385b08570b3b083a083543132503120b3a832b5a3854385b43154315380531031b0a982b052a3b1a2b5b285b2a88210a1854380318081508130)) = box30327_15_gram43_run0 := by decide +kernel

private theorem box30327_15_gram43_run : box30327_15_gram41_right.bind (run row30327Orientation.signs 32 0xb7a0823031204385b08570b3b083a083543132503120b3a832b5a3854385b43154315380531031b0a982b052a3b1a2b5b285b2a88210a1854380318081508130) = box30327_15_gram43_run0 :=
  box30327_15_gram43_run0_eq

private def box30327_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram43_run0 0 0 0 5 (131026520157509) false).map Grid.toRows)
private def box30327_15_gram43_left : Option (Grid 12) := box30327_15_gram43_leftRows.map Grid.ofRows
private theorem box30327_15_gram43_left_eq : splitChild? row30327Orientation.signs box30327_15_gram43_run0 0 0 0 5 (131026520157509) false = box30327_15_gram43_left := by decide +kernel

private def box30327_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram43_run0 0 0 0 5 (131026520157509) true).map Grid.toRows)
private def box30327_15_gram43_right : Option (Grid 12) := box30327_15_gram43_rightRows.map Grid.ofRows
private theorem box30327_15_gram43_right_eq : splitChild? row30327Orientation.signs box30327_15_gram43_run0 0 0 0 5 (131026520157509) true = box30327_15_gram43_right := by decide +kernel

private def box30327_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram43_left.bind (run row30327Orientation.signs 1 0x8350))).map Grid.toRows)
private def box30327_15_gram44_run0 : Option (Grid 12) := box30327_15_gram44_run0Rows.map Grid.ofRows
private theorem box30327_15_gram44_run0_eq : (box30327_15_gram43_left.bind (run row30327Orientation.signs 1 0x8350)) = box30327_15_gram44_run0 := by decide +kernel

private theorem box30327_15_gram44_run : box30327_15_gram43_left.bind (run row30327Orientation.signs 1 0x8350) = box30327_15_gram44_run0 :=
  box30327_15_gram44_run0_eq

def box30327_15_gram44 : Tree 12 := .close 1 0x8350
private theorem box30327_15_gram44_checked : box30327_15_gram44.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box30327_15_gram44_run (by decide +kernel)

private def box30327_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram43_right.bind (run row30327Orientation.signs 24 0x64977496769464a2a6b076b0b7a074a0421074a9a4b8a2b5b485b2854285b085a08570b3408360a24051543182502150))).map Grid.toRows)
private def box30327_15_gram45_run0 : Option (Grid 12) := box30327_15_gram45_run0Rows.map Grid.ofRows
private theorem box30327_15_gram45_run0_eq : (box30327_15_gram43_right.bind (run row30327Orientation.signs 24 0x64977496769464a2a6b076b0b7a074a0421074a9a4b8a2b5b485b2854285b085a08570b3408360a24051543182502150)) = box30327_15_gram45_run0 := by decide +kernel

private theorem box30327_15_gram45_run : box30327_15_gram43_right.bind (run row30327Orientation.signs 24 0x64977496769464a2a6b076b0b7a074a0421074a9a4b8a2b5b485b2854285b085a08570b3408360a24051543182502150) = box30327_15_gram45_run0 :=
  box30327_15_gram45_run0_eq

def box30327_15_gram45 : Tree 12 := .close 24 0x64977496769464a2a6b076b0b7a074a0421074a9a4b8a2b5b485b2854285b085a08570b3408360a24051543182502150
private theorem box30327_15_gram45_checked : box30327_15_gram45.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box30327_15_gram45_run (by decide +kernel)

def box30327_15_gram43 : Tree 12 := .split 32 0xb7a0823031204385b08570b3b083a083543132503120b3a832b5a3854385b43154315380531031b0a982b052a3b1a2b5b285b2a88210a1854380318081508130 0 5 (131026520157509) box30327_15_gram44 box30327_15_gram45
private theorem box30327_15_gram43_checked : box30327_15_gram43.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box30327_15_gram43_run box30327_15_gram43_left_eq box30327_15_gram43_right_eq box30327_15_gram44_checked box30327_15_gram45_checked

def box30327_15_gram41 : Tree 12 := .split 2 0x21505410 0 8 (175982141581469) box30327_15_gram42 box30327_15_gram43
private theorem box30327_15_gram41_checked : box30327_15_gram41.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box30327_15_gram41_run box30327_15_gram41_left_eq box30327_15_gram41_right_eq box30327_15_gram42_checked box30327_15_gram43_checked

private def box30327_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram40_right.bind (run row30327Orientation.signs 5 0x43854380541040854051))).map Grid.toRows)
private def box30327_15_gram46_run0 : Option (Grid 12) := box30327_15_gram46_run0Rows.map Grid.ofRows
private theorem box30327_15_gram46_run0_eq : (box30327_15_gram40_right.bind (run row30327Orientation.signs 5 0x43854380541040854051)) = box30327_15_gram46_run0 := by decide +kernel

private theorem box30327_15_gram46_run : box30327_15_gram40_right.bind (run row30327Orientation.signs 5 0x43854380541040854051) = box30327_15_gram46_run0 :=
  box30327_15_gram46_run0_eq

private def box30327_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram46_run0 0 0 0 5 (153504330869489) false).map Grid.toRows)
private def box30327_15_gram46_left : Option (Grid 12) := box30327_15_gram46_leftRows.map Grid.ofRows
private theorem box30327_15_gram46_left_eq : splitChild? row30327Orientation.signs box30327_15_gram46_run0 0 0 0 5 (153504330869489) false = box30327_15_gram46_left := by decide +kernel

private def box30327_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram46_run0 0 0 0 5 (153504330869489) true).map Grid.toRows)
private def box30327_15_gram46_right : Option (Grid 12) := box30327_15_gram46_rightRows.map Grid.ofRows
private theorem box30327_15_gram46_right_eq : splitChild? row30327Orientation.signs box30327_15_gram46_run0 0 0 0 5 (153504330869489) true = box30327_15_gram46_right := by decide +kernel

private def box30327_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram46_left.bind (run row30327Orientation.signs 30 0x70b36052a94231b0b3a842a6a38565a264a2b05253403120a4b8a2b5b4854385b285b2a4a2548254421053a8a3b5b4a5b485a485b085215053405410))).map Grid.toRows)
private def box30327_15_gram47_run0 : Option (Grid 12) := box30327_15_gram47_run0Rows.map Grid.ofRows
private theorem box30327_15_gram47_run0_eq : (box30327_15_gram46_left.bind (run row30327Orientation.signs 30 0x70b36052a94231b0b3a842a6a38565a264a2b05253403120a4b8a2b5b4854385b285b2a4a2548254421053a8a3b5b4a5b485a485b085215053405410)) = box30327_15_gram47_run0 := by decide +kernel

private theorem box30327_15_gram47_run : box30327_15_gram46_left.bind (run row30327Orientation.signs 30 0x70b36052a94231b0b3a842a6a38565a264a2b05253403120a4b8a2b5b4854385b285b2a4a2548254421053a8a3b5b4a5b485a485b085215053405410) = box30327_15_gram47_run0 :=
  box30327_15_gram47_run0_eq

private def box30327_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram47_run0 0 0 0 8 (175982141581469) false).map Grid.toRows)
private def box30327_15_gram47_left : Option (Grid 12) := box30327_15_gram47_leftRows.map Grid.ofRows
private theorem box30327_15_gram47_left_eq : splitChild? row30327Orientation.signs box30327_15_gram47_run0 0 0 0 8 (175982141581469) false = box30327_15_gram47_left := by decide +kernel

private def box30327_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram47_run0 0 0 0 8 (175982141581469) true).map Grid.toRows)
private def box30327_15_gram47_right : Option (Grid 12) := box30327_15_gram47_rightRows.map Grid.ofRows
private theorem box30327_15_gram47_right_eq : splitChild? row30327Orientation.signs box30327_15_gram47_run0 0 0 0 8 (175982141581469) true = box30327_15_gram47_right := by decide +kernel

private def box30327_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram47_left.bind (run row30327Orientation.signs 32 0xb076769464a260a2a6b076b0b7a074a0a4b8649742a67496b485a085769470b3a08364a260a25431a6b076b031b0b7a074a074a9a4b8b3a8a2b5a0b5b485a3854385b285b085a083b1535431538043808250))).map Grid.toRows)
private def box30327_15_gram48_run0 : Option (Grid 12) := box30327_15_gram48_run0Rows.map Grid.ofRows
private theorem box30327_15_gram48_run0_eq : (box30327_15_gram47_left.bind (run row30327Orientation.signs 32 0xb076769464a260a2a6b076b0b7a074a0a4b8649742a67496b485a085769470b3a08364a260a25431a6b076b031b0b7a074a074a9a4b8b3a8a2b5a0b5b485a3854385b285b085a083b1535431538043808250)) = box30327_15_gram48_run0 := by decide +kernel

private def box30327_15_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram48_run0.bind (run row30327Orientation.signs 9 0xb076769464a260a2a6b076b0b7a074a0a4b8))).map Grid.toRows)
private def box30327_15_gram48_run32 : Option (Grid 12) := box30327_15_gram48_run32Rows.map Grid.ofRows
private theorem box30327_15_gram48_run32_eq : (box30327_15_gram48_run0.bind (run row30327Orientation.signs 9 0xb076769464a260a2a6b076b0b7a074a0a4b8)) = box30327_15_gram48_run32 := by decide +kernel

private theorem box30327_15_gram48_run : box30327_15_gram47_left.bind (run row30327Orientation.signs 41 0xb076769464a260a2a6b076b0b7a074a0a4b8649742a67496b485a085769470b3a08364a260a25431a6b076b031b0b7a074a074a9a4b8b3a8a2b5a0b5b485a3854385b285b085a083b1535431538043808250) = box30327_15_gram48_run32 :=
  run_from_eq row30327Orientation.signs 32 9 0xb076769464a260a2a6b076b0b7a074a0a4b8649742a67496b485a085769470b3a08364a260a25431a6b076b031b0b7a074a074a9a4b8b3a8a2b5a0b5b485a3854385b285b085a083b1535431538043808250 box30327_15_gram48_run0_eq (box30327_15_gram48_run32_eq)

def box30327_15_gram48 : Tree 12 := .close 41 0xb076769464a260a2a6b076b0b7a074a0a4b8649742a67496b485a085769470b3a08364a260a25431a6b076b031b0b7a074a074a9a4b8b3a8a2b5a0b5b485a3854385b285b085a083b1535431538043808250
private theorem box30327_15_gram48_checked : box30327_15_gram48.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box30327_15_gram48_run (by decide +kernel)

private def box30327_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram47_right.bind (run row30327Orientation.signs 32 0x64977496769464a2a6b076b0b7a074a07496769470b364a260a2b052a05276b0b7a074a074a9a4b8b3a8a2b5b485a385b28542858254a05470b35340541082104210a4b8b485b085a0854085543143808150))).map Grid.toRows)
private def box30327_15_gram49_run0 : Option (Grid 12) := box30327_15_gram49_run0Rows.map Grid.ofRows
private theorem box30327_15_gram49_run0_eq : (box30327_15_gram47_right.bind (run row30327Orientation.signs 32 0x64977496769464a2a6b076b0b7a074a07496769470b364a260a2b052a05276b0b7a074a074a9a4b8b3a8a2b5b485a385b28542858254a05470b35340541082104210a4b8b485b085a0854085543143808150)) = box30327_15_gram49_run0 := by decide +kernel

private def box30327_15_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram49_run0.bind (run row30327Orientation.signs 9 0x64977496769464a2a6b076b0b7a074a07496))).map Grid.toRows)
private def box30327_15_gram49_run32 : Option (Grid 12) := box30327_15_gram49_run32Rows.map Grid.ofRows
private theorem box30327_15_gram49_run32_eq : (box30327_15_gram49_run0.bind (run row30327Orientation.signs 9 0x64977496769464a2a6b076b0b7a074a07496)) = box30327_15_gram49_run32 := by decide +kernel

private theorem box30327_15_gram49_run : box30327_15_gram47_right.bind (run row30327Orientation.signs 41 0x64977496769464a2a6b076b0b7a074a07496769470b364a260a2b052a05276b0b7a074a074a9a4b8b3a8a2b5b485a385b28542858254a05470b35340541082104210a4b8b485b085a0854085543143808150) = box30327_15_gram49_run32 :=
  run_from_eq row30327Orientation.signs 32 9 0x64977496769464a2a6b076b0b7a074a07496769470b364a260a2b052a05276b0b7a074a074a9a4b8b3a8a2b5b485a385b28542858254a05470b35340541082104210a4b8b485b085a0854085543143808150 box30327_15_gram49_run0_eq (box30327_15_gram49_run32_eq)

def box30327_15_gram49 : Tree 12 := .close 41 0x64977496769464a2a6b076b0b7a074a07496769470b364a260a2b052a05276b0b7a074a074a9a4b8b3a8a2b5b485a385b28542858254a05470b35340541082104210a4b8b485b085a0854085543143808150
private theorem box30327_15_gram49_checked : box30327_15_gram49.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box30327_15_gram49_run (by decide +kernel)

def box30327_15_gram47 : Tree 12 := .split 30 0x70b36052a94231b0b3a842a6a38565a264a2b05253403120a4b8a2b5b4854385b285b2a4a2548254421053a8a3b5b4a5b485a485b085215053405410 0 8 (175982141581469) box30327_15_gram48 box30327_15_gram49
private theorem box30327_15_gram47_checked : box30327_15_gram47.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box30327_15_gram47_run box30327_15_gram47_left_eq box30327_15_gram47_right_eq box30327_15_gram48_checked box30327_15_gram49_checked

private def box30327_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram46_right.bind (run row30327Orientation.signs 32 0x64977496769464a2a6b076b0b7a074a0649742a67496769470b364a26052a6b076b0b7a074a074a942a6a05470b365b265a264a260a2a982b052a4b8b3a8a2b5b485a385b285b2a4a35482545340b430541082104210b4854385b085a08540854051815021505410))).map Grid.toRows)
private def box30327_15_gram50_run0 : Option (Grid 12) := box30327_15_gram50_run0Rows.map Grid.ofRows
private theorem box30327_15_gram50_run0_eq : (box30327_15_gram46_right.bind (run row30327Orientation.signs 32 0x64977496769464a2a6b076b0b7a074a0649742a67496769470b364a26052a6b076b0b7a074a074a942a6a05470b365b265a264a260a2a982b052a4b8b3a8a2b5b485a385b285b2a4a35482545340b430541082104210b4854385b085a08540854051815021505410)) = box30327_15_gram50_run0 := by decide +kernel

private def box30327_15_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram50_run0.bind (run row30327Orientation.signs 20 0x64977496769464a2a6b076b0b7a074a0649742a67496769470b364a26052a6b076b0b7a074a074a9))).map Grid.toRows)
private def box30327_15_gram50_run32 : Option (Grid 12) := box30327_15_gram50_run32Rows.map Grid.ofRows
private theorem box30327_15_gram50_run32_eq : (box30327_15_gram50_run0.bind (run row30327Orientation.signs 20 0x64977496769464a2a6b076b0b7a074a0649742a67496769470b364a26052a6b076b0b7a074a074a9)) = box30327_15_gram50_run32 := by decide +kernel

private theorem box30327_15_gram50_run : box30327_15_gram46_right.bind (run row30327Orientation.signs 52 0x64977496769464a2a6b076b0b7a074a0649742a67496769470b364a26052a6b076b0b7a074a074a942a6a05470b365b265a264a260a2a982b052a4b8b3a8a2b5b485a385b285b2a4a35482545340b430541082104210b4854385b085a08540854051815021505410) = box30327_15_gram50_run32 :=
  run_from_eq row30327Orientation.signs 32 20 0x64977496769464a2a6b076b0b7a074a0649742a67496769470b364a26052a6b076b0b7a074a074a942a6a05470b365b265a264a260a2a982b052a4b8b3a8a2b5b485a385b285b2a4a35482545340b430541082104210b4854385b085a08540854051815021505410 box30327_15_gram50_run0_eq (box30327_15_gram50_run32_eq)

def box30327_15_gram50 : Tree 12 := .close 52 0x64977496769464a2a6b076b0b7a074a0649742a67496769470b364a26052a6b076b0b7a074a074a942a6a05470b365b265a264a260a2a982b052a4b8b3a8a2b5b485a385b285b2a4a35482545340b430541082104210b4854385b085a08540854051815021505410
private theorem box30327_15_gram50_checked : box30327_15_gram50.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box30327_15_gram50_run (by decide +kernel)

def box30327_15_gram46 : Tree 12 := .split 5 0x43854380541040854051 0 5 (153504330869489) box30327_15_gram47 box30327_15_gram50
private theorem box30327_15_gram46_checked : box30327_15_gram46.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box30327_15_gram46_run box30327_15_gram46_left_eq box30327_15_gram46_right_eq box30327_15_gram47_checked box30327_15_gram50_checked

def box30327_15_gram40 : Tree 12 := .split 0 0x0 0 5 (142265425513499) box30327_15_gram41 box30327_15_gram46
private theorem box30327_15_gram40_checked : box30327_15_gram40.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box30327_15_gram40_run box30327_15_gram40_left_eq box30327_15_gram40_right_eq box30327_15_gram41_checked box30327_15_gram46_checked

private def box30327_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram39_right.bind (run row30327Orientation.signs 3 0xa18540858130))).map Grid.toRows)
private def box30327_15_gram51_run0 : Option (Grid 12) := box30327_15_gram51_run0Rows.map Grid.ofRows
private theorem box30327_15_gram51_run0_eq : (box30327_15_gram39_right.bind (run row30327Orientation.signs 3 0xa18540858130)) = box30327_15_gram51_run0 := by decide +kernel

private theorem box30327_15_gram51_run : box30327_15_gram39_right.bind (run row30327Orientation.signs 3 0xa18540858130) = box30327_15_gram51_run0 :=
  box30327_15_gram51_run0_eq

private def box30327_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram51_run0 0 0 0 5 (142265425513499) false).map Grid.toRows)
private def box30327_15_gram51_left : Option (Grid 12) := box30327_15_gram51_leftRows.map Grid.ofRows
private theorem box30327_15_gram51_left_eq : splitChild? row30327Orientation.signs box30327_15_gram51_run0 0 0 0 5 (142265425513499) false = box30327_15_gram51_left := by decide +kernel

private def box30327_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram51_run0 0 0 0 5 (142265425513499) true).map Grid.toRows)
private def box30327_15_gram51_right : Option (Grid 12) := box30327_15_gram51_rightRows.map Grid.ofRows
private theorem box30327_15_gram51_right_eq : splitChild? row30327Orientation.signs box30327_15_gram51_run0 0 0 0 5 (142265425513499) true = box30327_15_gram51_right := by decide +kernel

private def box30327_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram51_left.bind (run row30327Orientation.signs 2 0xb2a12150))).map Grid.toRows)
private def box30327_15_gram52_run0 : Option (Grid 12) := box30327_15_gram52_run0Rows.map Grid.ofRows
private theorem box30327_15_gram52_run0_eq : (box30327_15_gram51_left.bind (run row30327Orientation.signs 2 0xb2a12150)) = box30327_15_gram52_run0 := by decide +kernel

private theorem box30327_15_gram52_run : box30327_15_gram51_left.bind (run row30327Orientation.signs 2 0xb2a12150) = box30327_15_gram52_run0 :=
  box30327_15_gram52_run0_eq

private def box30327_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram52_run0 0 0 0 8 (198459952293449) false).map Grid.toRows)
private def box30327_15_gram52_left : Option (Grid 12) := box30327_15_gram52_leftRows.map Grid.ofRows
private theorem box30327_15_gram52_left_eq : splitChild? row30327Orientation.signs box30327_15_gram52_run0 0 0 0 8 (198459952293449) false = box30327_15_gram52_left := by decide +kernel

private def box30327_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram52_run0 0 0 0 8 (198459952293449) true).map Grid.toRows)
private def box30327_15_gram52_right : Option (Grid 12) := box30327_15_gram52_rightRows.map Grid.ofRows
private theorem box30327_15_gram52_right_eq : splitChild? row30327Orientation.signs box30327_15_gram52_run0 0 0 0 8 (198459952293449) true = box30327_15_gram52_right := by decide +kernel

private def box30327_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram52_left.bind (run row30327Orientation.signs 6 0xa3b1b4314380318081508210))).map Grid.toRows)
private def box30327_15_gram53_run0 : Option (Grid 12) := box30327_15_gram53_run0Rows.map Grid.ofRows
private theorem box30327_15_gram53_run0_eq : (box30327_15_gram52_left.bind (run row30327Orientation.signs 6 0xa3b1b4314380318081508210)) = box30327_15_gram53_run0 := by decide +kernel

private theorem box30327_15_gram53_run : box30327_15_gram52_left.bind (run row30327Orientation.signs 6 0xa3b1b4314380318081508210) = box30327_15_gram53_run0 :=
  box30327_15_gram53_run0_eq

private def box30327_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram53_run0 0 0 0 5 (131026520157509) false).map Grid.toRows)
private def box30327_15_gram53_left : Option (Grid 12) := box30327_15_gram53_leftRows.map Grid.ofRows
private theorem box30327_15_gram53_left_eq : splitChild? row30327Orientation.signs box30327_15_gram53_run0 0 0 0 5 (131026520157509) false = box30327_15_gram53_left := by decide +kernel

private def box30327_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram53_run0 0 0 0 5 (131026520157509) true).map Grid.toRows)
private def box30327_15_gram53_right : Option (Grid 12) := box30327_15_gram53_rightRows.map Grid.ofRows
private theorem box30327_15_gram53_right_eq : splitChild? row30327Orientation.signs box30327_15_gram53_run0 0 0 0 5 (131026520157509) true = box30327_15_gram53_right := by decide +kernel

private def box30327_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram53_left.bind (run row30327Orientation.signs 32 0x64977496769464a2a6b076b0b7a074a0421074a9a4b8b485a08570b3405360a2a9825431a2b5a0b54385b285b085a083b052543131208210b3a832b5a385b285b2a15380825021505310))).map Grid.toRows)
private def box30327_15_gram54_run0 : Option (Grid 12) := box30327_15_gram54_run0Rows.map Grid.ofRows
private theorem box30327_15_gram54_run0_eq : (box30327_15_gram53_left.bind (run row30327Orientation.signs 32 0x64977496769464a2a6b076b0b7a074a0421074a9a4b8b485a08570b3405360a2a9825431a2b5a0b54385b285b085a083b052543131208210b3a832b5a385b285b2a15380825021505310)) = box30327_15_gram54_run0 := by decide +kernel

private def box30327_15_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram54_run0.bind (run row30327Orientation.signs 5 0x64977496769464a2a6b0))).map Grid.toRows)
private def box30327_15_gram54_run32 : Option (Grid 12) := box30327_15_gram54_run32Rows.map Grid.ofRows
private theorem box30327_15_gram54_run32_eq : (box30327_15_gram54_run0.bind (run row30327Orientation.signs 5 0x64977496769464a2a6b0)) = box30327_15_gram54_run32 := by decide +kernel

private theorem box30327_15_gram54_run : box30327_15_gram53_left.bind (run row30327Orientation.signs 37 0x64977496769464a2a6b076b0b7a074a0421074a9a4b8b485a08570b3405360a2a9825431a2b5a0b54385b285b085a083b052543131208210b3a832b5a385b285b2a15380825021505310) = box30327_15_gram54_run32 :=
  run_from_eq row30327Orientation.signs 32 5 0x64977496769464a2a6b076b0b7a074a0421074a9a4b8b485a08570b3405360a2a9825431a2b5a0b54385b285b085a083b052543131208210b3a832b5a385b285b2a15380825021505310 box30327_15_gram54_run0_eq (box30327_15_gram54_run32_eq)

def box30327_15_gram54 : Tree 12 := .close 37 0x64977496769464a2a6b076b0b7a074a0421074a9a4b8b485a08570b3405360a2a9825431a2b5a0b54385b285b085a083b052543131208210b3a832b5a385b285b2a15380825021505310
private theorem box30327_15_gram54_checked : box30327_15_gram54.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box30327_15_gram54_run (by decide +kernel)

private def box30327_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram53_right.bind (run row30327Orientation.signs 32 0x64977496769476b0b7a074a0a4b864977496b4857694a05470b364a25431a6b076b0b7a074a05320312074a9a4b8b3a8b485a38570b360a2a982b052a0525431325053203120b3a8a2b5a3854385b285428532858254438054105310821042103210b085a08540854051318081502150))).map Grid.toRows)
private def box30327_15_gram55_run0 : Option (Grid 12) := box30327_15_gram55_run0Rows.map Grid.ofRows
private theorem box30327_15_gram55_run0_eq : (box30327_15_gram53_right.bind (run row30327Orientation.signs 32 0x64977496769476b0b7a074a0a4b864977496b4857694a05470b364a25431a6b076b0b7a074a05320312074a9a4b8b3a8b485a38570b360a2a982b052a0525431325053203120b3a8a2b5a3854385b285428532858254438054105310821042103210b085a08540854051318081502150)) = box30327_15_gram55_run0 := by decide +kernel

private def box30327_15_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram55_run0.bind (run row30327Orientation.signs 24 0x64977496769476b0b7a074a0a4b864977496b4857694a05470b364a25431a6b076b0b7a074a05320312074a9a4b8b3a8))).map Grid.toRows)
private def box30327_15_gram55_run32 : Option (Grid 12) := box30327_15_gram55_run32Rows.map Grid.ofRows
private theorem box30327_15_gram55_run32_eq : (box30327_15_gram55_run0.bind (run row30327Orientation.signs 24 0x64977496769476b0b7a074a0a4b864977496b4857694a05470b364a25431a6b076b0b7a074a05320312074a9a4b8b3a8)) = box30327_15_gram55_run32 := by decide +kernel

private theorem box30327_15_gram55_run : box30327_15_gram53_right.bind (run row30327Orientation.signs 56 0x64977496769476b0b7a074a0a4b864977496b4857694a05470b364a25431a6b076b0b7a074a05320312074a9a4b8b3a8b485a38570b360a2a982b052a0525431325053203120b3a8a2b5a3854385b285428532858254438054105310821042103210b085a08540854051318081502150) = box30327_15_gram55_run32 :=
  run_from_eq row30327Orientation.signs 32 24 0x64977496769476b0b7a074a0a4b864977496b4857694a05470b364a25431a6b076b0b7a074a05320312074a9a4b8b3a8b485a38570b360a2a982b052a0525431325053203120b3a8a2b5a3854385b285428532858254438054105310821042103210b085a08540854051318081502150 box30327_15_gram55_run0_eq (box30327_15_gram55_run32_eq)

def box30327_15_gram55 : Tree 12 := .close 56 0x64977496769476b0b7a074a0a4b864977496b4857694a05470b364a25431a6b076b0b7a074a05320312074a9a4b8b3a8b485a38570b360a2a982b052a0525431325053203120b3a8a2b5a3854385b285428532858254438054105310821042103210b085a08540854051318081502150
private theorem box30327_15_gram55_checked : box30327_15_gram55.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box30327_15_gram55_run (by decide +kernel)

def box30327_15_gram53 : Tree 12 := .split 6 0xa3b1b4314380318081508210 0 5 (131026520157509) box30327_15_gram54 box30327_15_gram55
private theorem box30327_15_gram53_checked : box30327_15_gram53.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram52_left = true :=
  Tree.checkToFrom_split_eq box30327_15_gram53_run box30327_15_gram53_left_eq box30327_15_gram53_right_eq box30327_15_gram54_checked box30327_15_gram55_checked

private def box30327_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram52_right.bind (run row30327Orientation.signs 32 0x3120a4b8b48570b365a2b0529041543132503120b3a8a2b532b5a3854385b28591a4825443805410531082104210b0854085a083a3b1b4314380318081508130))).map Grid.toRows)
private def box30327_15_gram56_run0 : Option (Grid 12) := box30327_15_gram56_run0Rows.map Grid.ofRows
private theorem box30327_15_gram56_run0_eq : (box30327_15_gram52_right.bind (run row30327Orientation.signs 32 0x3120a4b8b48570b365a2b0529041543132503120b3a8a2b532b5a3854385b28591a4825443805410531082104210b0854085a083a3b1b4314380318081508130)) = box30327_15_gram56_run0 := by decide +kernel

private theorem box30327_15_gram56_run : box30327_15_gram52_right.bind (run row30327Orientation.signs 32 0x3120a4b8b48570b365a2b0529041543132503120b3a8a2b532b5a3854385b28591a4825443805410531082104210b0854085a083a3b1b4314380318081508130) = box30327_15_gram56_run0 :=
  box30327_15_gram56_run0_eq

private def box30327_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram56_run0 0 0 0 5 (131026520157509) false).map Grid.toRows)
private def box30327_15_gram56_left : Option (Grid 12) := box30327_15_gram56_leftRows.map Grid.ofRows
private theorem box30327_15_gram56_left_eq : splitChild? row30327Orientation.signs box30327_15_gram56_run0 0 0 0 5 (131026520157509) false = box30327_15_gram56_left := by decide +kernel

private def box30327_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_15_gram56_run0 0 0 0 5 (131026520157509) true).map Grid.toRows)
private def box30327_15_gram56_right : Option (Grid 12) := box30327_15_gram56_rightRows.map Grid.ofRows
private theorem box30327_15_gram56_right_eq : splitChild? row30327Orientation.signs box30327_15_gram56_run0 0 0 0 5 (131026520157509) true = box30327_15_gram56_right := by decide +kernel

private def box30327_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram56_left.bind (run row30327Orientation.signs 32 0xb29692a4b970a970a4b8b48590a470b3a083b05290415431b7a0a970a4b8b3a891a7a2b5b485a3854385b285a185905471b370b3a083b153a9829582b052b3815431b7a0823071305320312042103210a385b085a085a054b1533250815021505310))).map Grid.toRows)
private def box30327_15_gram57_run0 : Option (Grid 12) := box30327_15_gram57_run0Rows.map Grid.ofRows
private theorem box30327_15_gram57_run0_eq : (box30327_15_gram56_left.bind (run row30327Orientation.signs 32 0xb29692a4b970a970a4b8b48590a470b3a083b05290415431b7a0a970a4b8b3a891a7a2b5b485a3854385b285a185905471b370b3a083b153a9829582b052b3815431b7a0823071305320312042103210a385b085a085a054b1533250815021505310)) = box30327_15_gram57_run0 := by decide +kernel

private def box30327_15_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram57_run0.bind (run row30327Orientation.signs 17 0xb29692a4b970a970a4b8b48590a470b3a083b05290415431b7a0a970a4b8b3a891a7))).map Grid.toRows)
private def box30327_15_gram57_run32 : Option (Grid 12) := box30327_15_gram57_run32Rows.map Grid.ofRows
private theorem box30327_15_gram57_run32_eq : (box30327_15_gram57_run0.bind (run row30327Orientation.signs 17 0xb29692a4b970a970a4b8b48590a470b3a083b05290415431b7a0a970a4b8b3a891a7)) = box30327_15_gram57_run32 := by decide +kernel

private theorem box30327_15_gram57_run : box30327_15_gram56_left.bind (run row30327Orientation.signs 49 0xb29692a4b970a970a4b8b48590a470b3a083b05290415431b7a0a970a4b8b3a891a7a2b5b485a3854385b285a185905471b370b3a083b153a9829582b052b3815431b7a0823071305320312042103210a385b085a085a054b1533250815021505310) = box30327_15_gram57_run32 :=
  run_from_eq row30327Orientation.signs 32 17 0xb29692a4b970a970a4b8b48590a470b3a083b05290415431b7a0a970a4b8b3a891a7a2b5b485a3854385b285a185905471b370b3a083b153a9829582b052b3815431b7a0823071305320312042103210a385b085a085a054b1533250815021505310 box30327_15_gram57_run0_eq (box30327_15_gram57_run32_eq)

def box30327_15_gram57 : Tree 12 := .close 49 0xb29692a4b970a970a4b8b48590a470b3a083b05290415431b7a0a970a4b8b3a891a7a2b5b485a3854385b285a185905471b370b3a083b153a9829582b052b3815431b7a0823071305320312042103210a385b085a085a054b1533250815021505310
private theorem box30327_15_gram57_checked : box30327_15_gram57.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram56_left = true :=
  Tree.checkToFrom_close_eq box30327_15_gram57_run (by decide +kernel)

private def box30327_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram56_right.bind (run row30327Orientation.signs 22 0x64977496769464a2a6b076b0b7a074a0421074a9a2b5b285b085a0854085a084a982b0526052405182502150))).map Grid.toRows)
private def box30327_15_gram58_run0 : Option (Grid 12) := box30327_15_gram58_run0Rows.map Grid.ofRows
private theorem box30327_15_gram58_run0_eq : (box30327_15_gram56_right.bind (run row30327Orientation.signs 22 0x64977496769464a2a6b076b0b7a074a0421074a9a2b5b285b085a0854085a084a982b0526052405182502150)) = box30327_15_gram58_run0 := by decide +kernel

private theorem box30327_15_gram58_run : box30327_15_gram56_right.bind (run row30327Orientation.signs 22 0x64977496769464a2a6b076b0b7a074a0421074a9a2b5b285b085a0854085a084a982b0526052405182502150) = box30327_15_gram58_run0 :=
  box30327_15_gram58_run0_eq

def box30327_15_gram58 : Tree 12 := .close 22 0x64977496769464a2a6b076b0b7a074a0421074a9a2b5b285b085a0854085a084a982b0526052405182502150
private theorem box30327_15_gram58_checked : box30327_15_gram58.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram56_right = true :=
  Tree.checkToFrom_close_eq box30327_15_gram58_run (by decide +kernel)

def box30327_15_gram56 : Tree 12 := .split 32 0x3120a4b8b48570b365a2b0529041543132503120b3a8a2b532b5a3854385b28591a4825443805410531082104210b0854085a083a3b1b4314380318081508130 0 5 (131026520157509) box30327_15_gram57 box30327_15_gram58
private theorem box30327_15_gram56_checked : box30327_15_gram56.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram52_right = true :=
  Tree.checkToFrom_split_eq box30327_15_gram56_run box30327_15_gram56_left_eq box30327_15_gram56_right_eq box30327_15_gram57_checked box30327_15_gram58_checked

def box30327_15_gram52 : Tree 12 := .split 2 0xb2a12150 0 8 (198459952293449) box30327_15_gram53 box30327_15_gram56
private theorem box30327_15_gram52_checked : box30327_15_gram52.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box30327_15_gram52_run box30327_15_gram52_left_eq box30327_15_gram52_right_eq box30327_15_gram53_checked box30327_15_gram56_checked

private def box30327_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram51_right.bind (run row30327Orientation.signs 32 0xb7a0b790b960907690a47694a08470b364a2b052605265b0b7a076a074a0a97074a9a4b8b485b285b085a0858254a0549054805470b3a98295826052b2a18251504165b08140b430541082104210b085a0854085908498a24051825081502150))).map Grid.toRows)
private def box30327_15_gram59_run0 : Option (Grid 12) := box30327_15_gram59_run0Rows.map Grid.ofRows
private theorem box30327_15_gram59_run0_eq : (box30327_15_gram51_right.bind (run row30327Orientation.signs 32 0xb7a0b790b960907690a47694a08470b364a2b052605265b0b7a076a074a0a97074a9a4b8b485b285b085a0858254a0549054805470b3a98295826052b2a18251504165b08140b430541082104210b085a0854085908498a24051825081502150)) = box30327_15_gram59_run0 := by decide +kernel

private def box30327_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_15_gram59_run0.bind (run row30327Orientation.signs 16 0xb7a0b790b960907690a47694a08470b364a2b052605265b0b7a076a074a0a970))).map Grid.toRows)
private def box30327_15_gram59_run32 : Option (Grid 12) := box30327_15_gram59_run32Rows.map Grid.ofRows
private theorem box30327_15_gram59_run32_eq : (box30327_15_gram59_run0.bind (run row30327Orientation.signs 16 0xb7a0b790b960907690a47694a08470b364a2b052605265b0b7a076a074a0a970)) = box30327_15_gram59_run32 := by decide +kernel

private theorem box30327_15_gram59_run : box30327_15_gram51_right.bind (run row30327Orientation.signs 48 0xb7a0b790b960907690a47694a08470b364a2b052605265b0b7a076a074a0a97074a9a4b8b485b285b085a0858254a0549054805470b3a98295826052b2a18251504165b08140b430541082104210b085a0854085908498a24051825081502150) = box30327_15_gram59_run32 :=
  run_from_eq row30327Orientation.signs 32 16 0xb7a0b790b960907690a47694a08470b364a2b052605265b0b7a076a074a0a97074a9a4b8b485b285b085a0858254a0549054805470b3a98295826052b2a18251504165b08140b430541082104210b085a0854085908498a24051825081502150 box30327_15_gram59_run0_eq (box30327_15_gram59_run32_eq)

def box30327_15_gram59 : Tree 12 := .close 48 0xb7a0b790b960907690a47694a08470b364a2b052605265b0b7a076a074a0a97074a9a4b8b485b285b085a0858254a0549054805470b3a98295826052b2a18251504165b08140b430541082104210b085a0854085908498a24051825081502150
private theorem box30327_15_gram59_checked : box30327_15_gram59.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram51_right = true :=
  Tree.checkToFrom_close_eq box30327_15_gram59_run (by decide +kernel)

def box30327_15_gram51 : Tree 12 := .split 3 0xa18540858130 0 5 (142265425513499) box30327_15_gram52 box30327_15_gram59
private theorem box30327_15_gram51_checked : box30327_15_gram51.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box30327_15_gram51_run box30327_15_gram51_left_eq box30327_15_gram51_right_eq box30327_15_gram52_checked box30327_15_gram59_checked

def box30327_15_gram39 : Tree 12 := .split 1 0x4085 0 8 (187221046937459) box30327_15_gram40 box30327_15_gram51
private theorem box30327_15_gram39_checked : box30327_15_gram39.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box30327_15_gram39_run box30327_15_gram39_left_eq box30327_15_gram39_right_eq box30327_15_gram40_checked box30327_15_gram51_checked

def box30327_15_gram31 : Tree 12 := .split 0 0x0 0 8 (164743236225479) box30327_15_gram32 box30327_15_gram39
theorem box30327_15_gram31_checked : box30327_15_gram31.checkToFrom row30327Orientation.signs (fun _ => false) box30327_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box30327_15_gram31_run box30327_15_gram31_left_eq box30327_15_gram31_right_eq box30327_15_gram32_checked box30327_15_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

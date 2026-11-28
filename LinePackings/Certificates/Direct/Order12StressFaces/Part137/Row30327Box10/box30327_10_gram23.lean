module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box10.Bounds

/-! # Gram checks for row 30327 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30327_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram22_left.bind (run row30327Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30327_10_gram23_run0 : Option (Grid 12) := box30327_10_gram23_run0Rows.map Grid.ofRows
private theorem box30327_10_gram23_run0_eq : (box30327_10_gram22_left.bind (run row30327Orientation.signs 1 0x6052)) = box30327_10_gram23_run0 := by decide +kernel

private theorem box30327_10_gram23_run : box30327_10_gram22_left.bind (run row30327Orientation.signs 1 0x6052) = box30327_10_gram23_run0 :=
  box30327_10_gram23_run0_eq

private def box30327_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram23_run0 0 0 0 8 (161990188302143) false).map Grid.toRows)
private def box30327_10_gram23_left : Option (Grid 12) := box30327_10_gram23_leftRows.map Grid.ofRows
private theorem box30327_10_gram23_left_eq : splitChild? row30327Orientation.signs box30327_10_gram23_run0 0 0 0 8 (161990188302143) false = box30327_10_gram23_left := by decide +kernel

private def box30327_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram23_run0 0 0 0 8 (161990188302143) true).map Grid.toRows)
private def box30327_10_gram23_right : Option (Grid 12) := box30327_10_gram23_rightRows.map Grid.ofRows
private theorem box30327_10_gram23_right_eq : splitChild? row30327Orientation.signs box30327_10_gram23_run0 0 0 0 8 (161990188302143) true = box30327_10_gram23_right := by decide +kernel

private theorem box30327_10_gram24_run : box30327_10_gram23_left.bind (run row30327Orientation.signs 0 0x0) = box30327_10_gram23_left :=
  run_from_zero row30327Orientation.signs 0 box30327_10_gram23_left

private def box30327_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram23_left 0 0 0 5 (139059443395827) false).map Grid.toRows)
private def box30327_10_gram24_left : Option (Grid 12) := box30327_10_gram24_leftRows.map Grid.ofRows
private theorem box30327_10_gram24_left_eq : splitChild? row30327Orientation.signs box30327_10_gram23_left 0 0 0 5 (139059443395827) false = box30327_10_gram24_left := by decide +kernel

private def box30327_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram23_left 0 0 0 5 (139059443395827) true).map Grid.toRows)
private def box30327_10_gram24_right : Option (Grid 12) := box30327_10_gram24_rightRows.map Grid.ofRows
private theorem box30327_10_gram24_right_eq : splitChild? row30327Orientation.signs box30327_10_gram23_left 0 0 0 5 (139059443395827) true = box30327_10_gram24_right := by decide +kernel

private def box30327_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram24_left.bind (run row30327Orientation.signs 8 0x80535380532032a88052825082102150))).map Grid.toRows)
private def box30327_10_gram25_run0 : Option (Grid 12) := box30327_10_gram25_run0Rows.map Grid.ofRows
private theorem box30327_10_gram25_run0_eq : (box30327_10_gram24_left.bind (run row30327Orientation.signs 8 0x80535380532032a88052825082102150)) = box30327_10_gram25_run0 := by decide +kernel

private theorem box30327_10_gram25_run : box30327_10_gram24_left.bind (run row30327Orientation.signs 8 0x80535380532032a88052825082102150) = box30327_10_gram25_run0 :=
  box30327_10_gram25_run0_eq

def box30327_10_gram25 : Tree 12 := .close 8 0x80535380532032a88052825082102150
private theorem box30327_10_gram25_checked : box30327_10_gram25.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box30327_10_gram25_run (by decide +kernel)

private def box30327_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram24_right.bind (run row30327Orientation.signs 32 0x769464a276b0b7a074a042a0a4b842a640a67496a2b5b485a48570b3a083b45364a260a25431a6b076b0a3b031b0b7a042a053804380532032a842a640a6b285b085a08570b3a08360a2b052a0528052a3b131b08250a2b582b5b285a185a085b05280523180825081508210b2a8805282104210405181502150))).map Grid.toRows)
private def box30327_10_gram26_run0 : Option (Grid 12) := box30327_10_gram26_run0Rows.map Grid.ofRows
private theorem box30327_10_gram26_run0_eq : (box30327_10_gram24_right.bind (run row30327Orientation.signs 32 0x769464a276b0b7a074a042a0a4b842a640a67496a2b5b485a48570b3a083b45364a260a25431a6b076b0a3b031b0b7a042a053804380532032a842a640a6b285b085a08570b3a08360a2b052a0528052a3b131b08250a2b582b5b285a185a085b05280523180825081508210b2a8805282104210405181502150)) = box30327_10_gram26_run0 := by decide +kernel

private def box30327_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram26_run0.bind (run row30327Orientation.signs 29 0x769464a276b0b7a074a042a0a4b842a640a67496a2b5b485a48570b3a083b45364a260a25431a6b076b0a3b031b0b7a042a053804380532032a8))).map Grid.toRows)
private def box30327_10_gram26_run32 : Option (Grid 12) := box30327_10_gram26_run32Rows.map Grid.ofRows
private theorem box30327_10_gram26_run32_eq : (box30327_10_gram26_run0.bind (run row30327Orientation.signs 29 0x769464a276b0b7a074a042a0a4b842a640a67496a2b5b485a48570b3a083b45364a260a25431a6b076b0a3b031b0b7a042a053804380532032a8)) = box30327_10_gram26_run32 := by decide +kernel

private theorem box30327_10_gram26_run : box30327_10_gram24_right.bind (run row30327Orientation.signs 61 0x769464a276b0b7a074a042a0a4b842a640a67496a2b5b485a48570b3a083b45364a260a25431a6b076b0a3b031b0b7a042a053804380532032a842a640a6b285b085a08570b3a08360a2b052a0528052a3b131b08250a2b582b5b285a185a085b05280523180825081508210b2a8805282104210405181502150) = box30327_10_gram26_run32 :=
  run_from_eq row30327Orientation.signs 32 29 0x769464a276b0b7a074a042a0a4b842a640a67496a2b5b485a48570b3a083b45364a260a25431a6b076b0a3b031b0b7a042a053804380532032a842a640a6b285b085a08570b3a08360a2b052a0528052a3b131b08250a2b582b5b285a185a085b05280523180825081508210b2a8805282104210405181502150 box30327_10_gram26_run0_eq (box30327_10_gram26_run32_eq)

def box30327_10_gram26 : Tree 12 := .close 61 0x769464a276b0b7a074a042a0a4b842a640a67496a2b5b485a48570b3a083b45364a260a25431a6b076b0a3b031b0b7a042a053804380532032a842a640a6b285b085a08570b3a08360a2b052a0528052a3b131b08250a2b582b5b285a185a085b05280523180825081508210b2a8805282104210405181502150
private theorem box30327_10_gram26_checked : box30327_10_gram26.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box30327_10_gram26_run (by decide +kernel)

def box30327_10_gram24 : Tree 12 := .split 0 0x0 0 5 (139059443395827) box30327_10_gram25 box30327_10_gram26
private theorem box30327_10_gram24_checked : box30327_10_gram24.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box30327_10_gram24_run box30327_10_gram24_left_eq box30327_10_gram24_right_eq box30327_10_gram25_checked box30327_10_gram26_checked

private def box30327_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram23_right.bind (run row30327Orientation.signs 1 0x8130))).map Grid.toRows)
private def box30327_10_gram27_run0 : Option (Grid 12) := box30327_10_gram27_run0Rows.map Grid.ofRows
private theorem box30327_10_gram27_run0_eq : (box30327_10_gram23_right.bind (run row30327Orientation.signs 1 0x8130)) = box30327_10_gram27_run0 := by decide +kernel

private theorem box30327_10_gram27_run : box30327_10_gram23_right.bind (run row30327Orientation.signs 1 0x8130) = box30327_10_gram27_run0 :=
  box30327_10_gram27_run0_eq

private def box30327_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram27_run0 0 0 0 5 (139059443395827) false).map Grid.toRows)
private def box30327_10_gram27_left : Option (Grid 12) := box30327_10_gram27_leftRows.map Grid.ofRows
private theorem box30327_10_gram27_left_eq : splitChild? row30327Orientation.signs box30327_10_gram27_run0 0 0 0 5 (139059443395827) false = box30327_10_gram27_left := by decide +kernel

private def box30327_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram27_run0 0 0 0 5 (139059443395827) true).map Grid.toRows)
private def box30327_10_gram27_right : Option (Grid 12) := box30327_10_gram27_rightRows.map Grid.ofRows
private theorem box30327_10_gram27_right_eq : splitChild? row30327Orientation.signs box30327_10_gram27_run0 0 0 0 5 (139059443395827) true = box30327_10_gram27_right := by decide +kernel

private def box30327_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram27_left.bind (run row30327Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box30327_10_gram28_run0 : Option (Grid 12) := box30327_10_gram28_run0Rows.map Grid.ofRows
private theorem box30327_10_gram28_run0_eq : (box30327_10_gram27_left.bind (run row30327Orientation.signs 2 0x32102150)) = box30327_10_gram28_run0 := by decide +kernel

private theorem box30327_10_gram28_run : box30327_10_gram27_left.bind (run row30327Orientation.signs 2 0x32102150) = box30327_10_gram28_run0 :=
  box30327_10_gram28_run0_eq

private def box30327_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram28_run0 0 0 0 8 (184920933208458) false).map Grid.toRows)
private def box30327_10_gram28_left : Option (Grid 12) := box30327_10_gram28_leftRows.map Grid.ofRows
private theorem box30327_10_gram28_left_eq : splitChild? row30327Orientation.signs box30327_10_gram28_run0 0 0 0 8 (184920933208458) false = box30327_10_gram28_left := by decide +kernel

private def box30327_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram28_run0 0 0 0 8 (184920933208458) true).map Grid.toRows)
private def box30327_10_gram28_right : Option (Grid 12) := box30327_10_gram28_rightRows.map Grid.ofRows
private theorem box30327_10_gram28_right_eq : splitChild? row30327Orientation.signs box30327_10_gram28_run0 0 0 0 8 (184920933208458) true = box30327_10_gram28_right := by decide +kernel

private def box30327_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram28_left.bind (run row30327Orientation.signs 14 0x83505083538053103150531031505310315053103150531031808150))).map Grid.toRows)
private def box30327_10_gram29_run0 : Option (Grid 12) := box30327_10_gram29_run0Rows.map Grid.ofRows
private theorem box30327_10_gram29_run0_eq : (box30327_10_gram28_left.bind (run row30327Orientation.signs 14 0x83505083538053103150531031505310315053103150531031808150)) = box30327_10_gram29_run0 := by decide +kernel

private theorem box30327_10_gram29_run : box30327_10_gram28_left.bind (run row30327Orientation.signs 14 0x83505083538053103150531031505310315053103150531031808150) = box30327_10_gram29_run0 :=
  box30327_10_gram29_run0_eq

def box30327_10_gram29 : Tree 12 := .close 14 0x83505083538053103150531031505310315053103150531031808150
private theorem box30327_10_gram29_checked : box30327_10_gram29.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box30327_10_gram29_run (by decide +kernel)

private def box30327_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram28_right.bind (run row30327Orientation.signs 8 0x31505310a18540857183318081508130))).map Grid.toRows)
private def box30327_10_gram30_run0 : Option (Grid 12) := box30327_10_gram30_run0Rows.map Grid.ofRows
private theorem box30327_10_gram30_run0_eq : (box30327_10_gram28_right.bind (run row30327Orientation.signs 8 0x31505310a18540857183318081508130)) = box30327_10_gram30_run0 := by decide +kernel

private theorem box30327_10_gram30_run : box30327_10_gram28_right.bind (run row30327Orientation.signs 8 0x31505310a18540857183318081508130) = box30327_10_gram30_run0 :=
  box30327_10_gram30_run0_eq

private def box30327_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram30_run0 0 0 0 8 (196386305661616) false).map Grid.toRows)
private def box30327_10_gram30_left : Option (Grid 12) := box30327_10_gram30_leftRows.map Grid.ofRows
private theorem box30327_10_gram30_left_eq : splitChild? row30327Orientation.signs box30327_10_gram30_run0 0 0 0 8 (196386305661616) false = box30327_10_gram30_left := by decide +kernel

private def box30327_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram30_run0 0 0 0 8 (196386305661616) true).map Grid.toRows)
private def box30327_10_gram30_right : Option (Grid 12) := box30327_10_gram30_rightRows.map Grid.ofRows
private theorem box30327_10_gram30_right_eq : splitChild? row30327Orientation.signs box30327_10_gram30_run0 0 0 0 8 (196386305661616) true = box30327_10_gram30_right := by decide +kernel

private def box30327_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram30_left.bind (run row30327Orientation.signs 32 0xa642649742a674964285769474b364a25431b7a076a074a9a4b8649742a6a2b5b4854385b28542857694a97464a260a2543176a074a082303120421074a9a4b842a6a2b5b485a4854385b28570b3b083a083405360a2a9825431325082303120b3a853a892b6a2b532b5a3854385b28553805320b2a83285b085a083a3b13251b431543143803180815053108210))).map Grid.toRows)
private def box30327_10_gram31_run0 : Option (Grid 12) := box30327_10_gram31_run0Rows.map Grid.ofRows
private theorem box30327_10_gram31_run0_eq : (box30327_10_gram30_left.bind (run row30327Orientation.signs 32 0xa642649742a674964285769474b364a25431b7a076a074a9a4b8649742a6a2b5b4854385b28542857694a97464a260a2543176a074a082303120421074a9a4b842a6a2b5b485a4854385b28570b3b083a083405360a2a9825431325082303120b3a853a892b6a2b532b5a3854385b28553805320b2a83285b085a083a3b13251b431543143803180815053108210)) = box30327_10_gram31_run0 := by decide +kernel

private def box30327_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram31_run0.bind (run row30327Orientation.signs 32 0xa642649742a674964285769474b364a25431b7a076a074a9a4b8649742a6a2b5b4854385b28542857694a97464a260a2543176a074a082303120421074a9a4b842a6a2b5b485a4854385b28570b3))).map Grid.toRows)
private def box30327_10_gram31_run32 : Option (Grid 12) := box30327_10_gram31_run32Rows.map Grid.ofRows
private theorem box30327_10_gram31_run32_eq : (box30327_10_gram31_run0.bind (run row30327Orientation.signs 32 0xa642649742a674964285769474b364a25431b7a076a074a9a4b8649742a6a2b5b4854385b28542857694a97464a260a2543176a074a082303120421074a9a4b842a6a2b5b485a4854385b28570b3)) = box30327_10_gram31_run32 := by decide +kernel

private def box30327_10_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram31_run32.bind (run row30327Orientation.signs 7 0xa642649742a674964285769474b3))).map Grid.toRows)
private def box30327_10_gram31_run64 : Option (Grid 12) := box30327_10_gram31_run64Rows.map Grid.ofRows
private theorem box30327_10_gram31_run64_eq : (box30327_10_gram31_run32.bind (run row30327Orientation.signs 7 0xa642649742a674964285769474b3)) = box30327_10_gram31_run64 := by decide +kernel

private theorem box30327_10_gram31_run : box30327_10_gram30_left.bind (run row30327Orientation.signs 71 0xa642649742a674964285769474b364a25431b7a076a074a9a4b8649742a6a2b5b4854385b28542857694a97464a260a2543176a074a082303120421074a9a4b842a6a2b5b485a4854385b28570b3b083a083405360a2a9825431325082303120b3a853a892b6a2b532b5a3854385b28553805320b2a83285b085a083a3b13251b431543143803180815053108210) = box30327_10_gram31_run64 :=
  run_from_eq row30327Orientation.signs 32 39 0xa642649742a674964285769474b364a25431b7a076a074a9a4b8649742a6a2b5b4854385b28542857694a97464a260a2543176a074a082303120421074a9a4b842a6a2b5b485a4854385b28570b3b083a083405360a2a9825431325082303120b3a853a892b6a2b532b5a3854385b28553805320b2a83285b085a083a3b13251b431543143803180815053108210 box30327_10_gram31_run0_eq (run_from_eq row30327Orientation.signs 32 7 0xa642649742a674964285769474b364a25431b7a076a074a9a4b8649742a6a2b5b4854385b28542857694a97464a260a2543176a074a082303120421074a9a4b842a6a2b5b485a4854385b28570b3 box30327_10_gram31_run32_eq (box30327_10_gram31_run64_eq))

def box30327_10_gram31 : Tree 12 := .close 71 0xa642649742a674964285769474b364a25431b7a076a074a9a4b8649742a6a2b5b4854385b28542857694a97464a260a2543176a074a082303120421074a9a4b842a6a2b5b485a4854385b28570b3b083a083405360a2a9825431325082303120b3a853a892b6a2b532b5a3854385b28553805320b2a83285b085a083a3b13251b431543143803180815053108210
private theorem box30327_10_gram31_checked : box30327_10_gram31.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box30327_10_gram31_run (by decide +kernel)

private def box30327_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram30_right.bind (run row30327Orientation.signs 32 0xb296b27672b575a492a4769472a0b970a9704210a4b864977496b48590a47694905470b3408364a25431b7a076a074a0a970421074a9a4b864979586b485438576949854905470b3a083408390415431b7a076a074a0a97074a9a4b8b3a891a7958686b5b485a3854385a9749854905471b370b3a0834083b15365b286a265a264a260a2b05290415431b7a074a0531074a9a4b8b3a891a7a2b5b485a3854385b285428571b370b3a083b153a9829582b05254318230723053203120b3a8a3854385b28598b495a4b96464a254313250823053203120a2b532b5b485b2854285b2a154314380531082104210a4b853a8b485a185b0854085a3b1b43154314380318081508130))).map Grid.toRows)
private def box30327_10_gram32_run0 : Option (Grid 12) := box30327_10_gram32_run0Rows.map Grid.ofRows
private theorem box30327_10_gram32_run0_eq : (box30327_10_gram30_right.bind (run row30327Orientation.signs 32 0xb296b27672b575a492a4769472a0b970a9704210a4b864977496b48590a47694905470b3408364a25431b7a076a074a0a970421074a9a4b864979586b485438576949854905470b3a083408390415431b7a076a074a0a97074a9a4b8b3a891a7958686b5b485a3854385a9749854905471b370b3a0834083b15365b286a265a264a260a2b05290415431b7a074a0531074a9a4b8b3a891a7a2b5b485a3854385b285428571b370b3a083b153a9829582b05254318230723053203120b3a8a3854385b28598b495a4b96464a254313250823053203120a2b532b5b485b2854285b2a154314380531082104210a4b853a8b485a185b0854085a3b1b43154314380318081508130)) = box30327_10_gram32_run0 := by decide +kernel

private def box30327_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram32_run0.bind (run row30327Orientation.signs 32 0xb296b27672b575a492a4769472a0b970a9704210a4b864977496b48590a47694905470b3408364a25431b7a076a074a0a970421074a9a4b864979586b485438576949854905470b3a083408390415431b7a076a074a0a97074a9a4b8b3a891a7958686b5b485a3854385a9749854905471b370b3a0834083b15365b286a265a264a260a2b05290415431b7a074a0531074a9a4b8b3a891a7a2b5b485a3854385b285428571b370b3a083b153a9829582b05254318230723053203120b3a8a3854385b28598b4))).map Grid.toRows)
private def box30327_10_gram32_run32 : Option (Grid 12) := box30327_10_gram32_run32Rows.map Grid.ofRows
private theorem box30327_10_gram32_run32_eq : (box30327_10_gram32_run0.bind (run row30327Orientation.signs 32 0xb296b27672b575a492a4769472a0b970a9704210a4b864977496b48590a47694905470b3408364a25431b7a076a074a0a970421074a9a4b864979586b485438576949854905470b3a083408390415431b7a076a074a0a97074a9a4b8b3a891a7958686b5b485a3854385a9749854905471b370b3a0834083b15365b286a265a264a260a2b05290415431b7a074a0531074a9a4b8b3a891a7a2b5b485a3854385b285428571b370b3a083b153a9829582b05254318230723053203120b3a8a3854385b28598b4)) = box30327_10_gram32_run32 := by decide +kernel

private def box30327_10_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram32_run32.bind (run row30327Orientation.signs 32 0xb296b27672b575a492a4769472a0b970a9704210a4b864977496b48590a47694905470b3408364a25431b7a076a074a0a970421074a9a4b864979586b485438576949854905470b3a083408390415431b7a076a074a0a97074a9a4b8b3a891a7958686b5b485a3854385a9749854905471b370b3a0834083b15365b286a265a264a260a2b052))).map Grid.toRows)
private def box30327_10_gram32_run64 : Option (Grid 12) := box30327_10_gram32_run64Rows.map Grid.ofRows
private theorem box30327_10_gram32_run64_eq : (box30327_10_gram32_run32.bind (run row30327Orientation.signs 32 0xb296b27672b575a492a4769472a0b970a9704210a4b864977496b48590a47694905470b3408364a25431b7a076a074a0a970421074a9a4b864979586b485438576949854905470b3a083408390415431b7a076a074a0a97074a9a4b8b3a891a7958686b5b485a3854385a9749854905471b370b3a0834083b15365b286a265a264a260a2b052)) = box30327_10_gram32_run64 := by decide +kernel

private def box30327_10_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram32_run64.bind (run row30327Orientation.signs 32 0xb296b27672b575a492a4769472a0b970a9704210a4b864977496b48590a47694905470b3408364a25431b7a076a074a0a970421074a9a4b864979586b4854385769498549054))).map Grid.toRows)
private def box30327_10_gram32_run96 : Option (Grid 12) := box30327_10_gram32_run96Rows.map Grid.ofRows
private theorem box30327_10_gram32_run96_eq : (box30327_10_gram32_run64.bind (run row30327Orientation.signs 32 0xb296b27672b575a492a4769472a0b970a9704210a4b864977496b48590a47694905470b3408364a25431b7a076a074a0a970421074a9a4b864979586b4854385769498549054)) = box30327_10_gram32_run96 := by decide +kernel

private def box30327_10_gram32_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram32_run96.bind (run row30327Orientation.signs 3 0xb296b27672b5))).map Grid.toRows)
private def box30327_10_gram32_run128 : Option (Grid 12) := box30327_10_gram32_run128Rows.map Grid.ofRows
private theorem box30327_10_gram32_run128_eq : (box30327_10_gram32_run96.bind (run row30327Orientation.signs 3 0xb296b27672b5)) = box30327_10_gram32_run128 := by decide +kernel

private theorem box30327_10_gram32_run : box30327_10_gram30_right.bind (run row30327Orientation.signs 131 0xb296b27672b575a492a4769472a0b970a9704210a4b864977496b48590a47694905470b3408364a25431b7a076a074a0a970421074a9a4b864979586b485438576949854905470b3a083408390415431b7a076a074a0a97074a9a4b8b3a891a7958686b5b485a3854385a9749854905471b370b3a0834083b15365b286a265a264a260a2b05290415431b7a074a0531074a9a4b8b3a891a7a2b5b485a3854385b285428571b370b3a083b153a9829582b05254318230723053203120b3a8a3854385b28598b495a4b96464a254313250823053203120a2b532b5b485b2854285b2a154314380531082104210a4b853a8b485a185b0854085a3b1b43154314380318081508130) = box30327_10_gram32_run128 :=
  run_from_eq row30327Orientation.signs 32 99 0xb296b27672b575a492a4769472a0b970a9704210a4b864977496b48590a47694905470b3408364a25431b7a076a074a0a970421074a9a4b864979586b485438576949854905470b3a083408390415431b7a076a074a0a97074a9a4b8b3a891a7958686b5b485a3854385a9749854905471b370b3a0834083b15365b286a265a264a260a2b05290415431b7a074a0531074a9a4b8b3a891a7a2b5b485a3854385b285428571b370b3a083b153a9829582b05254318230723053203120b3a8a3854385b28598b495a4b96464a254313250823053203120a2b532b5b485b2854285b2a154314380531082104210a4b853a8b485a185b0854085a3b1b43154314380318081508130 box30327_10_gram32_run0_eq (run_from_eq row30327Orientation.signs 32 67 0xb296b27672b575a492a4769472a0b970a9704210a4b864977496b48590a47694905470b3408364a25431b7a076a074a0a970421074a9a4b864979586b485438576949854905470b3a083408390415431b7a076a074a0a97074a9a4b8b3a891a7958686b5b485a3854385a9749854905471b370b3a0834083b15365b286a265a264a260a2b05290415431b7a074a0531074a9a4b8b3a891a7a2b5b485a3854385b285428571b370b3a083b153a9829582b05254318230723053203120b3a8a3854385b28598b4 box30327_10_gram32_run32_eq (run_from_eq row30327Orientation.signs 32 35 0xb296b27672b575a492a4769472a0b970a9704210a4b864977496b48590a47694905470b3408364a25431b7a076a074a0a970421074a9a4b864979586b485438576949854905470b3a083408390415431b7a076a074a0a97074a9a4b8b3a891a7958686b5b485a3854385a9749854905471b370b3a0834083b15365b286a265a264a260a2b052 box30327_10_gram32_run64_eq (run_from_eq row30327Orientation.signs 32 3 0xb296b27672b575a492a4769472a0b970a9704210a4b864977496b48590a47694905470b3408364a25431b7a076a074a0a970421074a9a4b864979586b4854385769498549054 box30327_10_gram32_run96_eq (box30327_10_gram32_run128_eq))))

def box30327_10_gram32 : Tree 12 := .close 131 0xb296b27672b575a492a4769472a0b970a9704210a4b864977496b48590a47694905470b3408364a25431b7a076a074a0a970421074a9a4b864979586b485438576949854905470b3a083408390415431b7a076a074a0a97074a9a4b8b3a891a7958686b5b485a3854385a9749854905471b370b3a0834083b15365b286a265a264a260a2b05290415431b7a074a0531074a9a4b8b3a891a7a2b5b485a3854385b285428571b370b3a083b153a9829582b05254318230723053203120b3a8a3854385b28598b495a4b96464a254313250823053203120a2b532b5b485b2854285b2a154314380531082104210a4b853a8b485a185b0854085a3b1b43154314380318081508130
private theorem box30327_10_gram32_checked : box30327_10_gram32.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box30327_10_gram32_run (by decide +kernel)

def box30327_10_gram30 : Tree 12 := .split 8 0x31505310a18540857183318081508130 0 8 (196386305661616) box30327_10_gram31 box30327_10_gram32
private theorem box30327_10_gram30_checked : box30327_10_gram30.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box30327_10_gram30_run box30327_10_gram30_left_eq box30327_10_gram30_right_eq box30327_10_gram31_checked box30327_10_gram32_checked

def box30327_10_gram28 : Tree 12 := .split 2 0x32102150 0 8 (184920933208458) box30327_10_gram29 box30327_10_gram30
private theorem box30327_10_gram28_checked : box30327_10_gram28.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box30327_10_gram28_run box30327_10_gram28_left_eq box30327_10_gram28_right_eq box30327_10_gram29_checked box30327_10_gram30_checked

private def box30327_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram27_right.bind (run row30327Orientation.signs 4 0x42a6408540512150))).map Grid.toRows)
private def box30327_10_gram33_run0 : Option (Grid 12) := box30327_10_gram33_run0Rows.map Grid.ofRows
private theorem box30327_10_gram33_run0_eq : (box30327_10_gram27_right.bind (run row30327Orientation.signs 4 0x42a6408540512150)) = box30327_10_gram33_run0 := by decide +kernel

private theorem box30327_10_gram33_run : box30327_10_gram27_right.bind (run row30327Orientation.signs 4 0x42a6408540512150) = box30327_10_gram33_run0 :=
  box30327_10_gram33_run0_eq

private def box30327_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram33_run0 0 0 0 8 (184920933208458) false).map Grid.toRows)
private def box30327_10_gram33_left : Option (Grid 12) := box30327_10_gram33_leftRows.map Grid.ofRows
private theorem box30327_10_gram33_left_eq : splitChild? row30327Orientation.signs box30327_10_gram33_run0 0 0 0 8 (184920933208458) false = box30327_10_gram33_left := by decide +kernel

private def box30327_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram33_run0 0 0 0 8 (184920933208458) true).map Grid.toRows)
private def box30327_10_gram33_right : Option (Grid 12) := box30327_10_gram33_rightRows.map Grid.ofRows
private theorem box30327_10_gram33_right_eq : splitChild? row30327Orientation.signs box30327_10_gram33_run0 0 0 0 8 (184920933208458) true = box30327_10_gram33_right := by decide +kernel

private def box30327_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram33_left.bind (run row30327Orientation.signs 3 0x438031808150))).map Grid.toRows)
private def box30327_10_gram34_run0 : Option (Grid 12) := box30327_10_gram34_run0Rows.map Grid.ofRows
private theorem box30327_10_gram34_run0_eq : (box30327_10_gram33_left.bind (run row30327Orientation.signs 3 0x438031808150)) = box30327_10_gram34_run0 := by decide +kernel

private theorem box30327_10_gram34_run : box30327_10_gram33_left.bind (run row30327Orientation.signs 3 0x438031808150) = box30327_10_gram34_run0 :=
  box30327_10_gram34_run0_eq

private def box30327_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram34_run0 0 0 0 5 (150524815848985) false).map Grid.toRows)
private def box30327_10_gram34_left : Option (Grid 12) := box30327_10_gram34_leftRows.map Grid.ofRows
private theorem box30327_10_gram34_left_eq : splitChild? row30327Orientation.signs box30327_10_gram34_run0 0 0 0 5 (150524815848985) false = box30327_10_gram34_left := by decide +kernel

private def box30327_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_10_gram34_run0 0 0 0 5 (150524815848985) true).map Grid.toRows)
private def box30327_10_gram34_right : Option (Grid 12) := box30327_10_gram34_rightRows.map Grid.ofRows
private theorem box30327_10_gram34_right_eq : splitChild? row30327Orientation.signs box30327_10_gram34_run0 0 0 0 5 (150524815848985) true = box30327_10_gram34_right := by decide +kernel

private def box30327_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram34_left.bind (run row30327Orientation.signs 32 0x769464a2a6b076b0b7a074a04210a4b8649742a67496a0b5b485b085769470b364a260a2b0524052543176a074a03120421074a9a4b842a6a2b5b4854385b28570b3a083405364a260a25431825032503150b3a8b2a8a385438532858254a083b45353805340421053a8a3b54385b08554313150215053405410))).map Grid.toRows)
private def box30327_10_gram35_run0 : Option (Grid 12) := box30327_10_gram35_run0Rows.map Grid.ofRows
private theorem box30327_10_gram35_run0_eq : (box30327_10_gram34_left.bind (run row30327Orientation.signs 32 0x769464a2a6b076b0b7a074a04210a4b8649742a67496a0b5b485b085769470b364a260a2b0524052543176a074a03120421074a9a4b842a6a2b5b4854385b28570b3a083405364a260a25431825032503150b3a8b2a8a385438532858254a083b45353805340421053a8a3b54385b08554313150215053405410)) = box30327_10_gram35_run0 := by decide +kernel

private def box30327_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram35_run0.bind (run row30327Orientation.signs 29 0x769464a2a6b076b0b7a074a04210a4b8649742a67496a0b5b485b085769470b364a260a2b0524052543176a074a03120421074a9a4b842a6a2b5))).map Grid.toRows)
private def box30327_10_gram35_run32 : Option (Grid 12) := box30327_10_gram35_run32Rows.map Grid.ofRows
private theorem box30327_10_gram35_run32_eq : (box30327_10_gram35_run0.bind (run row30327Orientation.signs 29 0x769464a2a6b076b0b7a074a04210a4b8649742a67496a0b5b485b085769470b364a260a2b0524052543176a074a03120421074a9a4b842a6a2b5)) = box30327_10_gram35_run32 := by decide +kernel

private theorem box30327_10_gram35_run : box30327_10_gram34_left.bind (run row30327Orientation.signs 61 0x769464a2a6b076b0b7a074a04210a4b8649742a67496a0b5b485b085769470b364a260a2b0524052543176a074a03120421074a9a4b842a6a2b5b4854385b28570b3a083405364a260a25431825032503150b3a8b2a8a385438532858254a083b45353805340421053a8a3b54385b08554313150215053405410) = box30327_10_gram35_run32 :=
  run_from_eq row30327Orientation.signs 32 29 0x769464a2a6b076b0b7a074a04210a4b8649742a67496a0b5b485b085769470b364a260a2b0524052543176a074a03120421074a9a4b842a6a2b5b4854385b28570b3a083405364a260a25431825032503150b3a8b2a8a385438532858254a083b45353805340421053a8a3b54385b08554313150215053405410 box30327_10_gram35_run0_eq (box30327_10_gram35_run32_eq)

def box30327_10_gram35 : Tree 12 := .close 61 0x769464a2a6b076b0b7a074a04210a4b8649742a67496a0b5b485b085769470b364a260a2b0524052543176a074a03120421074a9a4b842a6a2b5b4854385b28570b3a083405364a260a25431825032503150b3a8b2a8a385438532858254a083b45353805340421053a8a3b54385b08554313150215053405410
private theorem box30327_10_gram35_checked : box30327_10_gram35.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box30327_10_gram35_run (by decide +kernel)

private def box30327_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram34_right.bind (run row30327Orientation.signs 32 0xa6424210a4b864977496b485769464a24052543176b031b074a0421074a9a4b842a6b48570b360a2b052a0524052a942543131b05340a4b842a6a2b5b485a4854385b285b2a4a2548254b04364a2b4a0438054104210b4854385b085a0854085405121505410))).map Grid.toRows)
private def box30327_10_gram36_run0 : Option (Grid 12) := box30327_10_gram36_run0Rows.map Grid.ofRows
private theorem box30327_10_gram36_run0_eq : (box30327_10_gram34_right.bind (run row30327Orientation.signs 32 0xa6424210a4b864977496b485769464a24052543176b031b074a0421074a9a4b842a6b48570b360a2b052a0524052a942543131b05340a4b842a6a2b5b485a4854385b285b2a4a2548254b04364a2b4a0438054104210b4854385b085a0854085405121505410)) = box30327_10_gram36_run0 := by decide +kernel

private def box30327_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram36_run0.bind (run row30327Orientation.signs 19 0xa6424210a4b864977496b485769464a24052543176b031b074a0421074a9a4b842a6b48570b3))).map Grid.toRows)
private def box30327_10_gram36_run32 : Option (Grid 12) := box30327_10_gram36_run32Rows.map Grid.ofRows
private theorem box30327_10_gram36_run32_eq : (box30327_10_gram36_run0.bind (run row30327Orientation.signs 19 0xa6424210a4b864977496b485769464a24052543176b031b074a0421074a9a4b842a6b48570b3)) = box30327_10_gram36_run32 := by decide +kernel

private theorem box30327_10_gram36_run : box30327_10_gram34_right.bind (run row30327Orientation.signs 51 0xa6424210a4b864977496b485769464a24052543176b031b074a0421074a9a4b842a6b48570b360a2b052a0524052a942543131b05340a4b842a6a2b5b485a4854385b285b2a4a2548254b04364a2b4a0438054104210b4854385b085a0854085405121505410) = box30327_10_gram36_run32 :=
  run_from_eq row30327Orientation.signs 32 19 0xa6424210a4b864977496b485769464a24052543176b031b074a0421074a9a4b842a6b48570b360a2b052a0524052a942543131b05340a4b842a6a2b5b485a4854385b285b2a4a2548254b04364a2b4a0438054104210b4854385b085a0854085405121505410 box30327_10_gram36_run0_eq (box30327_10_gram36_run32_eq)

def box30327_10_gram36 : Tree 12 := .close 51 0xa6424210a4b864977496b485769464a24052543176b031b074a0421074a9a4b842a6b48570b360a2b052a0524052a942543131b05340a4b842a6a2b5b485a4854385b285b2a4a2548254b04364a2b4a0438054104210b4854385b085a0854085405121505410
private theorem box30327_10_gram36_checked : box30327_10_gram36.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box30327_10_gram36_run (by decide +kernel)

def box30327_10_gram34 : Tree 12 := .split 3 0x438031808150 0 5 (150524815848985) box30327_10_gram35 box30327_10_gram36
private theorem box30327_10_gram34_checked : box30327_10_gram34.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box30327_10_gram34_run box30327_10_gram34_left_eq box30327_10_gram34_right_eq box30327_10_gram35_checked box30327_10_gram36_checked

private def box30327_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_10_gram33_right.bind (run row30327Orientation.signs 29 0x64977496769464a276b0b7a074a074a9a08470b360a2b052a4b8a2b5b485b2858254b2a1b430541082104210a185b085a0854085438081508130))).map Grid.toRows)
private def box30327_10_gram37_run0 : Option (Grid 12) := box30327_10_gram37_run0Rows.map Grid.ofRows
private theorem box30327_10_gram37_run0_eq : (box30327_10_gram33_right.bind (run row30327Orientation.signs 29 0x64977496769464a276b0b7a074a074a9a08470b360a2b052a4b8a2b5b485b2858254b2a1b430541082104210a185b085a0854085438081508130)) = box30327_10_gram37_run0 := by decide +kernel

private theorem box30327_10_gram37_run : box30327_10_gram33_right.bind (run row30327Orientation.signs 29 0x64977496769464a276b0b7a074a074a9a08470b360a2b052a4b8a2b5b485b2858254b2a1b430541082104210a185b085a0854085438081508130) = box30327_10_gram37_run0 :=
  box30327_10_gram37_run0_eq

def box30327_10_gram37 : Tree 12 := .close 29 0x64977496769464a276b0b7a074a074a9a08470b360a2b052a4b8a2b5b485b2858254b2a1b430541082104210a185b085a0854085438081508130
private theorem box30327_10_gram37_checked : box30327_10_gram37.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box30327_10_gram37_run (by decide +kernel)

def box30327_10_gram33 : Tree 12 := .split 4 0x42a6408540512150 0 8 (184920933208458) box30327_10_gram34 box30327_10_gram37
private theorem box30327_10_gram33_checked : box30327_10_gram33.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box30327_10_gram33_run box30327_10_gram33_left_eq box30327_10_gram33_right_eq box30327_10_gram34_checked box30327_10_gram37_checked

def box30327_10_gram27 : Tree 12 := .split 1 0x8130 0 5 (139059443395827) box30327_10_gram28 box30327_10_gram33
private theorem box30327_10_gram27_checked : box30327_10_gram27.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box30327_10_gram27_run box30327_10_gram27_left_eq box30327_10_gram27_right_eq box30327_10_gram28_checked box30327_10_gram33_checked

def box30327_10_gram23 : Tree 12 := .split 1 0x6052 0 8 (161990188302143) box30327_10_gram24 box30327_10_gram27
theorem box30327_10_gram23_checked : box30327_10_gram23.checkToFrom row30327Orientation.signs (fun _ => false) box30327_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box30327_10_gram23_run box30327_10_gram23_left_eq box30327_10_gram23_right_eq box30327_10_gram24_checked box30327_10_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

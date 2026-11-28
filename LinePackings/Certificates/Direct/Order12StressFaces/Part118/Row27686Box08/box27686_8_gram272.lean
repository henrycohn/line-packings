module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram271_left.bind (run row27686Orientation.signs 7 0x914092304031a9749143a4714371))).map Grid.toRows)
private def box27686_8_gram272_run0 : Option (Grid 12) := box27686_8_gram272_run0Rows.map Grid.ofRows
private theorem box27686_8_gram272_run0_eq : (box27686_8_gram271_left.bind (run row27686Orientation.signs 7 0x914092304031a9749143a4714371)) = box27686_8_gram272_run0 := by decide +kernel

private theorem box27686_8_gram272_run : box27686_8_gram271_left.bind (run row27686Orientation.signs 7 0x914092304031a9749143a4714371) = box27686_8_gram272_run0 :=
  box27686_8_gram272_run0_eq

private def box27686_8_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram272_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram272_left : Option (Grid 12) := box27686_8_gram272_leftRows.map Grid.ofRows
private theorem box27686_8_gram272_left_eq : splitChild? row27686Orientation.signs box27686_8_gram272_run0 0 0 1 10 (135120817922785) false = box27686_8_gram272_left := by decide +kernel

private def box27686_8_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram272_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram272_right : Option (Grid 12) := box27686_8_gram272_rightRows.map Grid.ofRows
private theorem box27686_8_gram272_right_eq : splitChild? row27686Orientation.signs box27686_8_gram272_run0 0 0 1 10 (135120817922785) true = box27686_8_gram272_right := by decide +kernel

private theorem box27686_8_gram273_run : box27686_8_gram272_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram272_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram272_left

private def box27686_8_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram272_left 0 0 3 7 (613663746450) false).map Grid.toRows)
private def box27686_8_gram273_left : Option (Grid 12) := box27686_8_gram273_leftRows.map Grid.ofRows
private theorem box27686_8_gram273_left_eq : splitChild? row27686Orientation.signs box27686_8_gram272_left 0 0 3 7 (613663746450) false = box27686_8_gram273_left := by decide +kernel

private def box27686_8_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram272_left 0 0 3 7 (613663746450) true).map Grid.toRows)
private def box27686_8_gram273_right : Option (Grid 12) := box27686_8_gram273_rightRows.map Grid.ofRows
private theorem box27686_8_gram273_right_eq : splitChild? row27686Orientation.signs box27686_8_gram272_left 0 0 3 7 (613663746450) true = box27686_8_gram273_right := by decide +kernel

private def box27686_8_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram273_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_8_gram274_run0 : Option (Grid 12) := box27686_8_gram274_run0Rows.map Grid.ofRows
private theorem box27686_8_gram274_run0_eq : (box27686_8_gram273_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_8_gram274_run0 := by decide +kernel

private theorem box27686_8_gram274_run : box27686_8_gram273_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_8_gram274_run0 :=
  box27686_8_gram274_run0_eq

private def box27686_8_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram274_run0 0 0 1 7 (-99956054524324) false).map Grid.toRows)
private def box27686_8_gram274_left : Option (Grid 12) := box27686_8_gram274_leftRows.map Grid.ofRows
private theorem box27686_8_gram274_left_eq : splitChild? row27686Orientation.signs box27686_8_gram274_run0 0 0 1 7 (-99956054524324) false = box27686_8_gram274_left := by decide +kernel

private def box27686_8_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram274_run0 0 0 1 7 (-99956054524324) true).map Grid.toRows)
private def box27686_8_gram274_right : Option (Grid 12) := box27686_8_gram274_rightRows.map Grid.ofRows
private theorem box27686_8_gram274_right_eq : splitChild? row27686Orientation.signs box27686_8_gram274_run0 0 0 1 7 (-99956054524324) true = box27686_8_gram274_right := by decide +kernel

private def box27686_8_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram274_left.bind (run row27686Orientation.signs 17 0xa094a0848493a983807380919871a041974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_8_gram275_run0 : Option (Grid 12) := box27686_8_gram275_run0Rows.map Grid.ofRows
private theorem box27686_8_gram275_run0_eq : (box27686_8_gram274_left.bind (run row27686Orientation.signs 17 0xa094a0848493a983807380919871a041974087a3a0739143a471a371437197417031)) = box27686_8_gram275_run0 := by decide +kernel

private theorem box27686_8_gram275_run : box27686_8_gram274_left.bind (run row27686Orientation.signs 17 0xa094a0848493a983807380919871a041974087a3a0739143a471a371437197417031) = box27686_8_gram275_run0 :=
  box27686_8_gram275_run0_eq

def box27686_8_gram275 : Tree 12 := .close 17 0xa094a0848493a983807380919871a041974087a3a0739143a471a371437197417031
private theorem box27686_8_gram275_checked : box27686_8_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram274_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram275_run (by decide +kernel)

private def box27686_8_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram274_right.bind (run row27686Orientation.signs 32 0xb253b562b352b53232a0a38752b6b265a09487a3b2a3a983b573a2735273b78153718741b398a387b794b194917475a3879384939783908398738173807387918091987184715371a04132709740843087a380a3a073914375a1a471a371437197417031))).map Grid.toRows)
private def box27686_8_gram276_run0 : Option (Grid 12) := box27686_8_gram276_run0Rows.map Grid.ofRows
private theorem box27686_8_gram276_run0_eq : (box27686_8_gram274_right.bind (run row27686Orientation.signs 32 0xb253b562b352b53232a0a38752b6b265a09487a3b2a3a983b573a2735273b78153718741b398a387b794b194917475a3879384939783908398738173807387918091987184715371a04132709740843087a380a3a073914375a1a471a371437197417031)) = box27686_8_gram276_run0 := by decide +kernel

private def box27686_8_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram276_run0.bind (run row27686Orientation.signs 18 0xb253b562b352b53232a0a38752b6b265a09487a3b2a3a983b573a2735273b78153718741))).map Grid.toRows)
private def box27686_8_gram276_run32 : Option (Grid 12) := box27686_8_gram276_run32Rows.map Grid.ofRows
private theorem box27686_8_gram276_run32_eq : (box27686_8_gram276_run0.bind (run row27686Orientation.signs 18 0xb253b562b352b53232a0a38752b6b265a09487a3b2a3a983b573a2735273b78153718741)) = box27686_8_gram276_run32 := by decide +kernel

private theorem box27686_8_gram276_run : box27686_8_gram274_right.bind (run row27686Orientation.signs 50 0xb253b562b352b53232a0a38752b6b265a09487a3b2a3a983b573a2735273b78153718741b398a387b794b194917475a3879384939783908398738173807387918091987184715371a04132709740843087a380a3a073914375a1a471a371437197417031) = box27686_8_gram276_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xb253b562b352b53232a0a38752b6b265a09487a3b2a3a983b573a2735273b78153718741b398a387b794b194917475a3879384939783908398738173807387918091987184715371a04132709740843087a380a3a073914375a1a471a371437197417031 box27686_8_gram276_run0_eq (box27686_8_gram276_run32_eq)

def box27686_8_gram276 : Tree 12 := .close 50 0xb253b562b352b53232a0a38752b6b265a09487a3b2a3a983b573a2735273b78153718741b398a387b794b194917475a3879384939783908398738173807387918091987184715371a04132709740843087a380a3a073914375a1a471a371437197417031
private theorem box27686_8_gram276_checked : box27686_8_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram274_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram276_run (by decide +kernel)

def box27686_8_gram274 : Tree 12 := .split 2 0x40314371 1 7 (-99956054524324) box27686_8_gram275 box27686_8_gram276
private theorem box27686_8_gram274_checked : box27686_8_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram273_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram274_run box27686_8_gram274_left_eq box27686_8_gram274_right_eq box27686_8_gram275_checked box27686_8_gram276_checked

private theorem box27686_8_gram277_run : box27686_8_gram273_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram273_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram273_right

private def box27686_8_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram273_right 0 0 1 7 (-99956054524324) false).map Grid.toRows)
private def box27686_8_gram277_left : Option (Grid 12) := box27686_8_gram277_leftRows.map Grid.ofRows
private theorem box27686_8_gram277_left_eq : splitChild? row27686Orientation.signs box27686_8_gram273_right 0 0 1 7 (-99956054524324) false = box27686_8_gram277_left := by decide +kernel

private def box27686_8_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram273_right 0 0 1 7 (-99956054524324) true).map Grid.toRows)
private def box27686_8_gram277_right : Option (Grid 12) := box27686_8_gram277_rightRows.map Grid.ofRows
private theorem box27686_8_gram277_right_eq : splitChild? row27686Orientation.signs box27686_8_gram273_right 0 0 1 7 (-99956054524324) true = box27686_8_gram277_right := by decide +kernel

private def box27686_8_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram277_left.bind (run row27686Orientation.signs 17 0x80a4a0948493a9839873807340319870974087a380a3a073a471a371437197417031))).map Grid.toRows)
private def box27686_8_gram278_run0 : Option (Grid 12) := box27686_8_gram278_run0Rows.map Grid.ofRows
private theorem box27686_8_gram278_run0_eq : (box27686_8_gram277_left.bind (run row27686Orientation.signs 17 0x80a4a0948493a9839873807340319870974087a380a3a073a471a371437197417031)) = box27686_8_gram278_run0 := by decide +kernel

private theorem box27686_8_gram278_run : box27686_8_gram277_left.bind (run row27686Orientation.signs 17 0x80a4a0948493a9839873807340319870974087a380a3a073a471a371437197417031) = box27686_8_gram278_run0 :=
  box27686_8_gram278_run0_eq

def box27686_8_gram278 : Tree 12 := .close 17 0x80a4a0948493a9839873807340319870974087a380a3a073a471a371437197417031
private theorem box27686_8_gram278_checked : box27686_8_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram277_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram278_run (by decide +kernel)

private def box27686_8_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram277_right.bind (run row27686Orientation.signs 32 0xa983a94040a8a38790a4a094a08487a3a983a07380918741a341a490a940a09491748493a983978380739871847140319740843087a380a3a073a471a371437197417031))).map Grid.toRows)
private def box27686_8_gram279_run0 : Option (Grid 12) := box27686_8_gram279_run0Rows.map Grid.ofRows
private theorem box27686_8_gram279_run0_eq : (box27686_8_gram277_right.bind (run row27686Orientation.signs 32 0xa983a94040a8a38790a4a094a08487a3a983a07380918741a341a490a940a09491748493a983978380739871847140319740843087a380a3a073a471a371437197417031)) = box27686_8_gram279_run0 := by decide +kernel

private def box27686_8_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram279_run0.bind (run row27686Orientation.signs 2 0xa983a940))).map Grid.toRows)
private def box27686_8_gram279_run32 : Option (Grid 12) := box27686_8_gram279_run32Rows.map Grid.ofRows
private theorem box27686_8_gram279_run32_eq : (box27686_8_gram279_run0.bind (run row27686Orientation.signs 2 0xa983a940)) = box27686_8_gram279_run32 := by decide +kernel

private theorem box27686_8_gram279_run : box27686_8_gram277_right.bind (run row27686Orientation.signs 34 0xa983a94040a8a38790a4a094a08487a3a983a07380918741a341a490a940a09491748493a983978380739871847140319740843087a380a3a073a471a371437197417031) = box27686_8_gram279_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa983a94040a8a38790a4a094a08487a3a983a07380918741a341a490a940a09491748493a983978380739871847140319740843087a380a3a073a471a371437197417031 box27686_8_gram279_run0_eq (box27686_8_gram279_run32_eq)

def box27686_8_gram279 : Tree 12 := .close 34 0xa983a94040a8a38790a4a094a08487a3a983a07380918741a341a490a940a09491748493a983978380739871847140319740843087a380a3a073a471a371437197417031
private theorem box27686_8_gram279_checked : box27686_8_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram277_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram279_run (by decide +kernel)

def box27686_8_gram277 : Tree 12 := .split 0 0x0 1 7 (-99956054524324) box27686_8_gram278 box27686_8_gram279
private theorem box27686_8_gram277_checked : box27686_8_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram273_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram277_run box27686_8_gram277_left_eq box27686_8_gram277_right_eq box27686_8_gram278_checked box27686_8_gram279_checked

def box27686_8_gram273 : Tree 12 := .split 0 0x0 3 7 (613663746450) box27686_8_gram274 box27686_8_gram277
private theorem box27686_8_gram273_checked : box27686_8_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram272_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram273_run box27686_8_gram273_left_eq box27686_8_gram273_right_eq box27686_8_gram274_checked box27686_8_gram277_checked

private theorem box27686_8_gram280_run : box27686_8_gram272_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram272_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram272_right

private def box27686_8_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram272_right 0 0 3 7 (613663746450) false).map Grid.toRows)
private def box27686_8_gram280_left : Option (Grid 12) := box27686_8_gram280_leftRows.map Grid.ofRows
private theorem box27686_8_gram280_left_eq : splitChild? row27686Orientation.signs box27686_8_gram272_right 0 0 3 7 (613663746450) false = box27686_8_gram280_left := by decide +kernel

private def box27686_8_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram272_right 0 0 3 7 (613663746450) true).map Grid.toRows)
private def box27686_8_gram280_right : Option (Grid 12) := box27686_8_gram280_rightRows.map Grid.ofRows
private theorem box27686_8_gram280_right_eq : splitChild? row27686Orientation.signs box27686_8_gram272_right 0 0 3 7 (613663746450) true = box27686_8_gram280_right := by decide +kernel

private def box27686_8_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram280_left.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_8_gram281_run0 : Option (Grid 12) := box27686_8_gram281_run0Rows.map Grid.ofRows
private theorem box27686_8_gram281_run0_eq : (box27686_8_gram280_left.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_8_gram281_run0 := by decide +kernel

private theorem box27686_8_gram281_run : box27686_8_gram280_left.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_8_gram281_run0 :=
  box27686_8_gram281_run0_eq

private def box27686_8_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram281_run0 0 0 1 7 (-99956054524324) false).map Grid.toRows)
private def box27686_8_gram281_left : Option (Grid 12) := box27686_8_gram281_leftRows.map Grid.ofRows
private theorem box27686_8_gram281_left_eq : splitChild? row27686Orientation.signs box27686_8_gram281_run0 0 0 1 7 (-99956054524324) false = box27686_8_gram281_left := by decide +kernel

private def box27686_8_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram281_run0 0 0 1 7 (-99956054524324) true).map Grid.toRows)
private def box27686_8_gram281_right : Option (Grid 12) := box27686_8_gram281_rightRows.map Grid.ofRows
private theorem box27686_8_gram281_right_eq : splitChild? row27686Orientation.signs box27686_8_gram281_run0 0 0 1 7 (-99956054524324) true = box27686_8_gram281_right := by decide +kernel

private def box27686_8_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram281_left.bind (run row27686Orientation.signs 22 0xb794b783b398879384939873917397408793987140313270a940974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_8_gram282_run0 : Option (Grid 12) := box27686_8_gram282_run0Rows.map Grid.ofRows
private theorem box27686_8_gram282_run0_eq : (box27686_8_gram281_left.bind (run row27686Orientation.signs 22 0xb794b783b398879384939873917397408793987140313270a940974087a3a0739143a471a371437197417031)) = box27686_8_gram282_run0 := by decide +kernel

private theorem box27686_8_gram282_run : box27686_8_gram281_left.bind (run row27686Orientation.signs 22 0xb794b783b398879384939873917397408793987140313270a940974087a3a0739143a471a371437197417031) = box27686_8_gram282_run0 :=
  box27686_8_gram282_run0_eq

private def box27686_8_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram282_run0 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram282_left : Option (Grid 12) := box27686_8_gram282_leftRows.map Grid.ofRows
private theorem box27686_8_gram282_left_eq : splitChild? row27686Orientation.signs box27686_8_gram282_run0 0 0 1 10 (146842405722272) false = box27686_8_gram282_left := by decide +kernel

private def box27686_8_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram282_run0 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram282_right : Option (Grid 12) := box27686_8_gram282_rightRows.map Grid.ofRows
private theorem box27686_8_gram282_right_eq : splitChild? row27686Orientation.signs box27686_8_gram282_run0 0 0 1 10 (146842405722272) true = box27686_8_gram282_right := by decide +kernel

private def box27686_8_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram282_left.bind (run row27686Orientation.signs 25 0x30a880a7a387a394a094a08487a380a38793a983a341a0417031a490a94073a884a7a09487a390a3a983a073a471a371a041))).map Grid.toRows)
private def box27686_8_gram283_run0 : Option (Grid 12) := box27686_8_gram283_run0Rows.map Grid.ofRows
private theorem box27686_8_gram283_run0_eq : (box27686_8_gram282_left.bind (run row27686Orientation.signs 25 0x30a880a7a387a394a094a08487a380a38793a983a341a0417031a490a94073a884a7a09487a390a3a983a073a471a371a041)) = box27686_8_gram283_run0 := by decide +kernel

private theorem box27686_8_gram283_run : box27686_8_gram282_left.bind (run row27686Orientation.signs 25 0x30a880a7a387a394a094a08487a380a38793a983a341a0417031a490a94073a884a7a09487a390a3a983a073a471a371a041) = box27686_8_gram283_run0 :=
  box27686_8_gram283_run0_eq

def box27686_8_gram283 : Tree 12 := .close 25 0x30a880a7a387a394a094a08487a380a38793a983a341a0417031a490a94073a884a7a09487a390a3a983a073a471a371a041
private theorem box27686_8_gram283_checked : box27686_8_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram282_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram283_run (by decide +kernel)

private def box27686_8_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram282_right.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a8b265b57382735273ba81b7815371a940b398b198b794b193978390839873a27381738073a041b37587a3b57375a1a471a371))).map Grid.toRows)
private def box27686_8_gram284_run0 : Option (Grid 12) := box27686_8_gram284_run0Rows.map Grid.ofRows
private theorem box27686_8_gram284_run0_eq : (box27686_8_gram282_right.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a8b265b57382735273ba81b7815371a940b398b198b794b193978390839873a27381738073a041b37587a3b57375a1a471a371)) = box27686_8_gram284_run0 := by decide +kernel

private theorem box27686_8_gram284_run : box27686_8_gram282_right.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a8b265b57382735273ba81b7815371a940b398b198b794b193978390839873a27381738073a041b37587a3b57375a1a471a371) = box27686_8_gram284_run0 :=
  box27686_8_gram284_run0_eq

def box27686_8_gram284 : Tree 12 := .close 32 0xb753b562b732b3a9a9b8b7a8b2a8b265b57382735273ba81b7815371a940b398b198b794b193978390839873a27381738073a041b37587a3b57375a1a471a371
private theorem box27686_8_gram284_checked : box27686_8_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram282_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram284_run (by decide +kernel)

def box27686_8_gram282 : Tree 12 := .split 22 0xb794b783b398879384939873917397408793987140313270a940974087a3a0739143a471a371437197417031 1 10 (146842405722272) box27686_8_gram283 box27686_8_gram284
private theorem box27686_8_gram282_checked : box27686_8_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram281_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram282_run box27686_8_gram282_left_eq box27686_8_gram282_right_eq box27686_8_gram283_checked box27686_8_gram284_checked

private def box27686_8_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram281_right.bind (run row27686Orientation.signs 30 0x827361a58793a6536352632060525031984097408493a27352732173807350739871847153714031327087a375a38473914375a1a371437197417031))).map Grid.toRows)
private def box27686_8_gram285_run0 : Option (Grid 12) := box27686_8_gram285_run0Rows.map Grid.ofRows
private theorem box27686_8_gram285_run0_eq : (box27686_8_gram281_right.bind (run row27686Orientation.signs 30 0x827361a58793a6536352632060525031984097408493a27352732173807350739871847153714031327087a375a38473914375a1a371437197417031)) = box27686_8_gram285_run0 := by decide +kernel

private theorem box27686_8_gram285_run : box27686_8_gram281_right.bind (run row27686Orientation.signs 30 0x827361a58793a6536352632060525031984097408493a27352732173807350739871847153714031327087a375a38473914375a1a371437197417031) = box27686_8_gram285_run0 :=
  box27686_8_gram285_run0_eq

private def box27686_8_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram285_run0 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram285_left : Option (Grid 12) := box27686_8_gram285_leftRows.map Grid.ofRows
private theorem box27686_8_gram285_left_eq : splitChild? row27686Orientation.signs box27686_8_gram285_run0 0 0 1 10 (146842405722272) false = box27686_8_gram285_left := by decide +kernel

private def box27686_8_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram285_run0 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram285_right : Option (Grid 12) := box27686_8_gram285_rightRows.map Grid.ofRows
private theorem box27686_8_gram285_right_eq : splitChild? row27686Orientation.signs box27686_8_gram285_run0 0 0 1 10 (146842405722272) true = box27686_8_gram285_right := by decide +kernel

private def box27686_8_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram285_left.bind (run row27686Orientation.signs 32 0x529696a5a6939573956263529681a621862192a0a94086b963b9b3a996b8b39861a592a39873827352739173817396a15371a041a6218621a94061a5a67587a3a98375a1a471a371a051a621))).map Grid.toRows)
private def box27686_8_gram286_run0 : Option (Grid 12) := box27686_8_gram286_run0Rows.map Grid.ofRows
private theorem box27686_8_gram286_run0_eq : (box27686_8_gram285_left.bind (run row27686Orientation.signs 32 0x529696a5a6939573956263529681a621862192a0a94086b963b9b3a996b8b39861a592a39873827352739173817396a15371a041a6218621a94061a5a67587a3a98375a1a471a371a051a621)) = box27686_8_gram286_run0 := by decide +kernel

private def box27686_8_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram286_run0.bind (run row27686Orientation.signs 6 0x529696a5a693957395626352))).map Grid.toRows)
private def box27686_8_gram286_run32 : Option (Grid 12) := box27686_8_gram286_run32Rows.map Grid.ofRows
private theorem box27686_8_gram286_run32_eq : (box27686_8_gram286_run0.bind (run row27686Orientation.signs 6 0x529696a5a693957395626352)) = box27686_8_gram286_run32 := by decide +kernel

private theorem box27686_8_gram286_run : box27686_8_gram285_left.bind (run row27686Orientation.signs 38 0x529696a5a6939573956263529681a621862192a0a94086b963b9b3a996b8b39861a592a39873827352739173817396a15371a041a6218621a94061a5a67587a3a98375a1a471a371a051a621) = box27686_8_gram286_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x529696a5a6939573956263529681a621862192a0a94086b963b9b3a996b8b39861a592a39873827352739173817396a15371a041a6218621a94061a5a67587a3a98375a1a471a371a051a621 box27686_8_gram286_run0_eq (box27686_8_gram286_run32_eq)

def box27686_8_gram286 : Tree 12 := .close 38 0x529696a5a6939573956263529681a621862192a0a94086b963b9b3a996b8b39861a592a39873827352739173817396a15371a041a6218621a94061a5a67587a3a98375a1a471a371a051a621
private theorem box27686_8_gram286_checked : box27686_8_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram285_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram286_run (by decide +kernel)

private def box27686_8_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram285_right.bind (run row27686Orientation.signs 32 0x76939673769296726372976276919671926163219140961096b861a592a397839873917376a26052a651a621862132a0a94061a587a3a983a27382735273a341a041a62161a5a67587a3a27375a1a471a371a051a621))).map Grid.toRows)
private def box27686_8_gram287_run0 : Option (Grid 12) := box27686_8_gram287_run0Rows.map Grid.ofRows
private theorem box27686_8_gram287_run0_eq : (box27686_8_gram285_right.bind (run row27686Orientation.signs 32 0x76939673769296726372976276919671926163219140961096b861a592a397839873917376a26052a651a621862132a0a94061a587a3a983a27382735273a341a041a62161a5a67587a3a27375a1a471a371a051a621)) = box27686_8_gram287_run0 := by decide +kernel

private def box27686_8_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram287_run0.bind (run row27686Orientation.signs 11 0x76939673769296726372976276919671926163219140))).map Grid.toRows)
private def box27686_8_gram287_run32 : Option (Grid 12) := box27686_8_gram287_run32Rows.map Grid.ofRows
private theorem box27686_8_gram287_run32_eq : (box27686_8_gram287_run0.bind (run row27686Orientation.signs 11 0x76939673769296726372976276919671926163219140)) = box27686_8_gram287_run32 := by decide +kernel

private theorem box27686_8_gram287_run : box27686_8_gram285_right.bind (run row27686Orientation.signs 43 0x76939673769296726372976276919671926163219140961096b861a592a397839873917376a26052a651a621862132a0a94061a587a3a983a27382735273a341a041a62161a5a67587a3a27375a1a471a371a051a621) = box27686_8_gram287_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x76939673769296726372976276919671926163219140961096b861a592a397839873917376a26052a651a621862132a0a94061a587a3a983a27382735273a341a041a62161a5a67587a3a27375a1a471a371a051a621 box27686_8_gram287_run0_eq (box27686_8_gram287_run32_eq)

def box27686_8_gram287 : Tree 12 := .close 43 0x76939673769296726372976276919671926163219140961096b861a592a397839873917376a26052a651a621862132a0a94061a587a3a983a27382735273a341a041a62161a5a67587a3a27375a1a471a371a051a621
private theorem box27686_8_gram287_checked : box27686_8_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram285_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram287_run (by decide +kernel)

def box27686_8_gram285 : Tree 12 := .split 30 0x827361a58793a6536352632060525031984097408493a27352732173807350739871847153714031327087a375a38473914375a1a371437197417031 1 10 (146842405722272) box27686_8_gram286 box27686_8_gram287
private theorem box27686_8_gram285_checked : box27686_8_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram281_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram285_run box27686_8_gram285_left_eq box27686_8_gram285_right_eq box27686_8_gram286_checked box27686_8_gram287_checked

def box27686_8_gram281 : Tree 12 := .split 2 0x87a3a371 1 7 (-99956054524324) box27686_8_gram282 box27686_8_gram285
private theorem box27686_8_gram281_checked : box27686_8_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram280_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram281_run box27686_8_gram281_left_eq box27686_8_gram281_right_eq box27686_8_gram282_checked box27686_8_gram285_checked

private theorem box27686_8_gram288_run : box27686_8_gram280_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram280_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram280_right

private def box27686_8_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram280_right 0 0 1 7 (-99956054524324) false).map Grid.toRows)
private def box27686_8_gram288_left : Option (Grid 12) := box27686_8_gram288_leftRows.map Grid.ofRows
private theorem box27686_8_gram288_left_eq : splitChild? row27686Orientation.signs box27686_8_gram280_right 0 0 1 7 (-99956054524324) false = box27686_8_gram288_left := by decide +kernel

private def box27686_8_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram280_right 0 0 1 7 (-99956054524324) true).map Grid.toRows)
private def box27686_8_gram288_right : Option (Grid 12) := box27686_8_gram288_rightRows.map Grid.ofRows
private theorem box27686_8_gram288_right_eq : splitChild? row27686Orientation.signs box27686_8_gram280_right 0 0 1 7 (-99956054524324) true = box27686_8_gram288_right := by decide +kernel

private def box27686_8_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram288_left.bind (run row27686Orientation.signs 28 0x8793b783a94097409073a05150319840974084a7879384932173807350739871537140313270974087a3914375a1a471a371437197417031))).map Grid.toRows)
private def box27686_8_gram289_run0 : Option (Grid 12) := box27686_8_gram289_run0Rows.map Grid.ofRows
private theorem box27686_8_gram289_run0_eq : (box27686_8_gram288_left.bind (run row27686Orientation.signs 28 0x8793b783a94097409073a05150319840974084a7879384932173807350739871537140313270974087a3914375a1a471a371437197417031)) = box27686_8_gram289_run0 := by decide +kernel

private theorem box27686_8_gram289_run : box27686_8_gram288_left.bind (run row27686Orientation.signs 28 0x8793b783a94097409073a05150319840974084a7879384932173807350739871537140313270974087a3914375a1a471a371437197417031) = box27686_8_gram289_run0 :=
  box27686_8_gram289_run0_eq

private def box27686_8_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram289_run0 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram289_left : Option (Grid 12) := box27686_8_gram289_leftRows.map Grid.ofRows
private theorem box27686_8_gram289_left_eq : splitChild? row27686Orientation.signs box27686_8_gram289_run0 0 0 1 10 (146842405722272) false = box27686_8_gram289_left := by decide +kernel

private def box27686_8_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram289_run0 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram289_right : Option (Grid 12) := box27686_8_gram289_rightRows.map Grid.ofRows
private theorem box27686_8_gram289_right_eq : splitChild? row27686Orientation.signs box27686_8_gram289_run0 0 0 1 10 (146842405722272) true = box27686_8_gram289_right := by decide +kernel

private def box27686_8_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram289_left.bind (run row27686Orientation.signs 11 0x807387a080a7a09490a380a3a983a471a371a051a341))).map Grid.toRows)
private def box27686_8_gram290_run0 : Option (Grid 12) := box27686_8_gram290_run0Rows.map Grid.ofRows
private theorem box27686_8_gram290_run0_eq : (box27686_8_gram289_left.bind (run row27686Orientation.signs 11 0x807387a080a7a09490a380a3a983a471a371a051a341)) = box27686_8_gram290_run0 := by decide +kernel

private theorem box27686_8_gram290_run : box27686_8_gram289_left.bind (run row27686Orientation.signs 11 0x807387a080a7a09490a380a3a983a471a371a051a341) = box27686_8_gram290_run0 :=
  box27686_8_gram290_run0_eq

def box27686_8_gram290 : Tree 12 := .close 11 0x807387a080a7a09490a380a3a983a471a371a051a341
private theorem box27686_8_gram290_checked : box27686_8_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram289_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram290_run (by decide +kernel)

private def box27686_8_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram289_right.bind (run row27686Orientation.signs 32 0xb162b132b261b3a9a9b8b2a8b1a561a5ba65b5738273b781a621b7a8b19861a5b19391738173ba32a621a9409140b39861a5b375b265b7839873b5739073a0515031a621b398b79497a387a3a9839873a27352735371a34161a5a67587a375a1a471a371))).map Grid.toRows)
private def box27686_8_gram291_run0 : Option (Grid 12) := box27686_8_gram291_run0Rows.map Grid.ofRows
private theorem box27686_8_gram291_run0_eq : (box27686_8_gram289_right.bind (run row27686Orientation.signs 32 0xb162b132b261b3a9a9b8b2a8b1a561a5ba65b5738273b781a621b7a8b19861a5b19391738173ba32a621a9409140b39861a5b375b265b7839873b5739073a0515031a621b398b79497a387a3a9839873a27352735371a34161a5a67587a375a1a471a371)) = box27686_8_gram291_run0 := by decide +kernel

private def box27686_8_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram291_run0.bind (run row27686Orientation.signs 18 0xb162b132b261b3a9a9b8b2a8b1a561a5ba65b5738273b781a621b7a8b19861a5b1939173))).map Grid.toRows)
private def box27686_8_gram291_run32 : Option (Grid 12) := box27686_8_gram291_run32Rows.map Grid.ofRows
private theorem box27686_8_gram291_run32_eq : (box27686_8_gram291_run0.bind (run row27686Orientation.signs 18 0xb162b132b261b3a9a9b8b2a8b1a561a5ba65b5738273b781a621b7a8b19861a5b1939173)) = box27686_8_gram291_run32 := by decide +kernel

private theorem box27686_8_gram291_run : box27686_8_gram289_right.bind (run row27686Orientation.signs 50 0xb162b132b261b3a9a9b8b2a8b1a561a5ba65b5738273b781a621b7a8b19861a5b19391738173ba32a621a9409140b39861a5b375b265b7839873b5739073a0515031a621b398b79497a387a3a9839873a27352735371a34161a5a67587a375a1a471a371) = box27686_8_gram291_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xb162b132b261b3a9a9b8b2a8b1a561a5ba65b5738273b781a621b7a8b19861a5b19391738173ba32a621a9409140b39861a5b375b265b7839873b5739073a0515031a621b398b79497a387a3a9839873a27352735371a34161a5a67587a375a1a471a371 box27686_8_gram291_run0_eq (box27686_8_gram291_run32_eq)

def box27686_8_gram291 : Tree 12 := .close 50 0xb162b132b261b3a9a9b8b2a8b1a561a5ba65b5738273b781a621b7a8b19861a5b19391738173ba32a621a9409140b39861a5b375b265b7839873b5739073a0515031a621b398b79497a387a3a9839873a27352735371a34161a5a67587a375a1a471a371
private theorem box27686_8_gram291_checked : box27686_8_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram289_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram291_run (by decide +kernel)

def box27686_8_gram289 : Tree 12 := .split 28 0x8793b783a94097409073a05150319840974084a7879384932173807350739871537140313270974087a3914375a1a471a371437197417031 1 10 (146842405722272) box27686_8_gram290 box27686_8_gram291
private theorem box27686_8_gram289_checked : box27686_8_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram288_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram289_run box27686_8_gram289_left_eq box27686_8_gram289_right_eq box27686_8_gram290_checked box27686_8_gram291_checked

private def box27686_8_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram288_right.bind (run row27686Orientation.signs 19 0x879398408471974087938493217380735073987140313270974087a39143a371437197417031))).map Grid.toRows)
private def box27686_8_gram292_run0 : Option (Grid 12) := box27686_8_gram292_run0Rows.map Grid.ofRows
private theorem box27686_8_gram292_run0_eq : (box27686_8_gram288_right.bind (run row27686Orientation.signs 19 0x879398408471974087938493217380735073987140313270974087a39143a371437197417031)) = box27686_8_gram292_run0 := by decide +kernel

private theorem box27686_8_gram292_run : box27686_8_gram288_right.bind (run row27686Orientation.signs 19 0x879398408471974087938493217380735073987140313270974087a39143a371437197417031) = box27686_8_gram292_run0 :=
  box27686_8_gram292_run0_eq

private def box27686_8_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram292_run0 0 0 1 10 (146842405722272) false).map Grid.toRows)
private def box27686_8_gram292_left : Option (Grid 12) := box27686_8_gram292_leftRows.map Grid.ofRows
private theorem box27686_8_gram292_left_eq : splitChild? row27686Orientation.signs box27686_8_gram292_run0 0 0 1 10 (146842405722272) false = box27686_8_gram292_left := by decide +kernel

private def box27686_8_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram292_run0 0 0 1 10 (146842405722272) true).map Grid.toRows)
private def box27686_8_gram292_right : Option (Grid 12) := box27686_8_gram292_rightRows.map Grid.ofRows
private theorem box27686_8_gram292_right_eq : splitChild? row27686Orientation.signs box27686_8_gram292_run0 0 0 1 10 (146842405722272) true = box27686_8_gram292_right := by decide +kernel

private def box27686_8_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram292_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b79292a0b398b79492a3a98397839873a27352735371a341a041a94087a375a1a471a371a051))).map Grid.toRows)
private def box27686_8_gram293_run0 : Option (Grid 12) := box27686_8_gram293_run0Rows.map Grid.ofRows
private theorem box27686_8_gram293_run0_eq : (box27686_8_gram292_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b79292a0b398b79492a3a98397839873a27352735371a341a041a94087a375a1a471a371a051)) = box27686_8_gram293_run0 := by decide +kernel

private theorem box27686_8_gram293_run : box27686_8_gram292_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b79292a0b398b79492a3a98397839873a27352735371a341a041a94087a375a1a471a371a051) = box27686_8_gram293_run0 :=
  box27686_8_gram293_run0_eq

def box27686_8_gram293 : Tree 12 := .close 22 0x52b6b2a3b573b79292a0b398b79492a3a98397839873a27352735371a341a041a94087a375a1a471a371a051
private theorem box27686_8_gram293_checked : box27686_8_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram292_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram293_run (by decide +kernel)

private def box27686_8_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram292_right.bind (run row27686Orientation.signs 32 0x76939673769296726372976276919671926196b861a576a29671a651a6218621632192a0a94061a597839873827376a2a0515031a62161a587a392a3a983a2735371a341a621a94061a5a675a27375a1a471a371a051a041))).map Grid.toRows)
private def box27686_8_gram294_run0 : Option (Grid 12) := box27686_8_gram294_run0Rows.map Grid.ofRows
private theorem box27686_8_gram294_run0_eq : (box27686_8_gram292_right.bind (run row27686Orientation.signs 32 0x76939673769296726372976276919671926196b861a576a29671a651a6218621632192a0a94061a597839873827376a2a0515031a62161a587a392a3a983a2735371a341a621a94061a5a675a27375a1a471a371a051a041)) = box27686_8_gram294_run0 := by decide +kernel

private def box27686_8_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram294_run0.bind (run row27686Orientation.signs 12 0x76939673769296726372976276919671926196b861a576a2))).map Grid.toRows)
private def box27686_8_gram294_run32 : Option (Grid 12) := box27686_8_gram294_run32Rows.map Grid.ofRows
private theorem box27686_8_gram294_run32_eq : (box27686_8_gram294_run0.bind (run row27686Orientation.signs 12 0x76939673769296726372976276919671926196b861a576a2)) = box27686_8_gram294_run32 := by decide +kernel

private theorem box27686_8_gram294_run : box27686_8_gram292_right.bind (run row27686Orientation.signs 44 0x76939673769296726372976276919671926196b861a576a29671a651a6218621632192a0a94061a597839873827376a2a0515031a62161a587a392a3a983a2735371a341a621a94061a5a675a27375a1a471a371a051a041) = box27686_8_gram294_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x76939673769296726372976276919671926196b861a576a29671a651a6218621632192a0a94061a597839873827376a2a0515031a62161a587a392a3a983a2735371a341a621a94061a5a675a27375a1a471a371a051a041 box27686_8_gram294_run0_eq (box27686_8_gram294_run32_eq)

def box27686_8_gram294 : Tree 12 := .close 44 0x76939673769296726372976276919671926196b861a576a29671a651a6218621632192a0a94061a597839873827376a2a0515031a62161a587a392a3a983a2735371a341a621a94061a5a675a27375a1a471a371a051a041
private theorem box27686_8_gram294_checked : box27686_8_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram292_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram294_run (by decide +kernel)

def box27686_8_gram292 : Tree 12 := .split 19 0x879398408471974087938493217380735073987140313270974087a39143a371437197417031 1 10 (146842405722272) box27686_8_gram293 box27686_8_gram294
private theorem box27686_8_gram292_checked : box27686_8_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram288_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram292_run box27686_8_gram292_left_eq box27686_8_gram292_right_eq box27686_8_gram293_checked box27686_8_gram294_checked

def box27686_8_gram288 : Tree 12 := .split 0 0x0 1 7 (-99956054524324) box27686_8_gram289 box27686_8_gram292
private theorem box27686_8_gram288_checked : box27686_8_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram280_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram288_run box27686_8_gram288_left_eq box27686_8_gram288_right_eq box27686_8_gram289_checked box27686_8_gram292_checked

def box27686_8_gram280 : Tree 12 := .split 0 0x0 3 7 (613663746450) box27686_8_gram281 box27686_8_gram288
private theorem box27686_8_gram280_checked : box27686_8_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram272_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram280_run box27686_8_gram280_left_eq box27686_8_gram280_right_eq box27686_8_gram281_checked box27686_8_gram288_checked

def box27686_8_gram272 : Tree 12 := .split 7 0x914092304031a9749143a4714371 1 10 (135120817922785) box27686_8_gram273 box27686_8_gram280
theorem box27686_8_gram272_checked : box27686_8_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram271_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram272_run box27686_8_gram272_left_eq box27686_8_gram272_right_eq box27686_8_gram273_checked box27686_8_gram280_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

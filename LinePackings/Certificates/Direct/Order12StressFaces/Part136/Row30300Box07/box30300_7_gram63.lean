module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box07.Bounds

/-! # Gram checks for row 30300 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram1_right.bind (run row30300Orientation.signs 3 0x85b660525061))).map Grid.toRows)
private def box30300_7_gram63_run0 : Option (Grid 12) := box30300_7_gram63_run0Rows.map Grid.ofRows
private theorem box30300_7_gram63_run0_eq : (box30300_7_gram1_right.bind (run row30300Orientation.signs 3 0x85b660525061)) = box30300_7_gram63_run0 := by decide +kernel

private theorem box30300_7_gram63_run : box30300_7_gram1_right.bind (run row30300Orientation.signs 3 0x85b660525061) = box30300_7_gram63_run0 :=
  box30300_7_gram63_run0_eq

private def box30300_7_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram63_run0 0 0 4 5 (67545793703079) false).map Grid.toRows)
private def box30300_7_gram63_left : Option (Grid 12) := box30300_7_gram63_leftRows.map Grid.ofRows
private theorem box30300_7_gram63_left_eq : splitChild? row30300Orientation.signs box30300_7_gram63_run0 0 0 4 5 (67545793703079) false = box30300_7_gram63_left := by decide +kernel

private def box30300_7_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram63_run0 0 0 4 5 (67545793703079) true).map Grid.toRows)
private def box30300_7_gram63_right : Option (Grid 12) := box30300_7_gram63_rightRows.map Grid.ofRows
private theorem box30300_7_gram63_right_eq : splitChild? row30300Orientation.signs box30300_7_gram63_run0 0 0 4 5 (67545793703079) true = box30300_7_gram63_right := by decide +kernel

private def box30300_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram63_left.bind (run row30300Orientation.signs 9 0x915454919154549191545491a94121949154))).map Grid.toRows)
private def box30300_7_gram64_run0 : Option (Grid 12) := box30300_7_gram64_run0Rows.map Grid.ofRows
private theorem box30300_7_gram64_run0_eq : (box30300_7_gram63_left.bind (run row30300Orientation.signs 9 0x915454919154549191545491a94121949154)) = box30300_7_gram64_run0 := by decide +kernel

private theorem box30300_7_gram64_run : box30300_7_gram63_left.bind (run row30300Orientation.signs 9 0x915454919154549191545491a94121949154) = box30300_7_gram64_run0 :=
  box30300_7_gram64_run0_eq

private def box30300_7_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram64_run0 0 0 5 6 (131657593941977) false).map Grid.toRows)
private def box30300_7_gram64_left : Option (Grid 12) := box30300_7_gram64_leftRows.map Grid.ofRows
private theorem box30300_7_gram64_left_eq : splitChild? row30300Orientation.signs box30300_7_gram64_run0 0 0 5 6 (131657593941977) false = box30300_7_gram64_left := by decide +kernel

private def box30300_7_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram64_run0 0 0 5 6 (131657593941977) true).map Grid.toRows)
private def box30300_7_gram64_right : Option (Grid 12) := box30300_7_gram64_rightRows.map Grid.ofRows
private theorem box30300_7_gram64_right_eq : splitChild? row30300Orientation.signs box30300_7_gram64_run0 0 0 5 6 (131657593941977) true = box30300_7_gram64_right := by decide +kernel

private def box30300_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram64_left.bind (run row30300Orientation.signs 24 0x5491a3619361316093b8915461545491b3613160a195b19461849864a95481546052b496819685649654a25491545491))).map Grid.toRows)
private def box30300_7_gram65_run0 : Option (Grid 12) := box30300_7_gram65_run0Rows.map Grid.ofRows
private theorem box30300_7_gram65_run0_eq : (box30300_7_gram64_left.bind (run row30300Orientation.signs 24 0x5491a3619361316093b8915461545491b3613160a195b19461849864a95481546052b496819685649654a25491545491)) = box30300_7_gram65_run0 := by decide +kernel

private theorem box30300_7_gram65_run : box30300_7_gram64_left.bind (run row30300Orientation.signs 24 0x5491a3619361316093b8915461545491b3613160a195b19461849864a95481546052b496819685649654a25491545491) = box30300_7_gram65_run0 :=
  box30300_7_gram65_run0_eq

private def box30300_7_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram65_run0 0 0 5 6 (118812540348338) false).map Grid.toRows)
private def box30300_7_gram65_left : Option (Grid 12) := box30300_7_gram65_leftRows.map Grid.ofRows
private theorem box30300_7_gram65_left_eq : splitChild? row30300Orientation.signs box30300_7_gram65_run0 0 0 5 6 (118812540348338) false = box30300_7_gram65_left := by decide +kernel

private def box30300_7_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram65_run0 0 0 5 6 (118812540348338) true).map Grid.toRows)
private def box30300_7_gram65_right : Option (Grid 12) := box30300_7_gram65_rightRows.map Grid.ofRows
private theorem box30300_7_gram65_right_eq : splitChild? row30300Orientation.signs box30300_7_gram65_run0 0 0 5 6 (118812540348338) true = box30300_7_gram65_right := by decide +kernel

private def box30300_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram65_left.bind (run row30300Orientation.signs 13 0x532121303120321053a832a831a6a685a2858265216585646154))).map Grid.toRows)
private def box30300_7_gram66_run0 : Option (Grid 12) := box30300_7_gram66_run0Rows.map Grid.ofRows
private theorem box30300_7_gram66_run0_eq : (box30300_7_gram65_left.bind (run row30300Orientation.signs 13 0x532121303120321053a832a831a6a685a2858265216585646154)) = box30300_7_gram66_run0 := by decide +kernel

private theorem box30300_7_gram66_run : box30300_7_gram65_left.bind (run row30300Orientation.signs 13 0x532121303120321053a832a831a6a685a2858265216585646154) = box30300_7_gram66_run0 :=
  box30300_7_gram66_run0_eq

def box30300_7_gram66 : Tree 12 := .close 13 0x532121303120321053a832a831a6a685a2858265216585646154
private theorem box30300_7_gram66_checked : box30300_7_gram66.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram65_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram66_run (by decide +kernel)

private def box30300_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram65_right.bind (run row30300Orientation.signs 32 0x9531936031606398319893b7b3a797b5b385b594ba54a3619361536190615341316075ba53a8b49643968196a6859864b5648564965461546052ba615061a651))).map Grid.toRows)
private def box30300_7_gram67_run0 : Option (Grid 12) := box30300_7_gram67_run0Rows.map Grid.ofRows
private theorem box30300_7_gram67_run0_eq : (box30300_7_gram65_right.bind (run row30300Orientation.signs 32 0x9531936031606398319893b7b3a797b5b385b594ba54a3619361536190615341316075ba53a8b49643968196a6859864b5648564965461546052ba615061a651)) = box30300_7_gram67_run0 := by decide +kernel

private theorem box30300_7_gram67_run : box30300_7_gram65_right.bind (run row30300Orientation.signs 32 0x9531936031606398319893b7b3a797b5b385b594ba54a3619361536190615341316075ba53a8b49643968196a6859864b5648564965461546052ba615061a651) = box30300_7_gram67_run0 :=
  box30300_7_gram67_run0_eq

def box30300_7_gram67 : Tree 12 := .close 32 0x9531936031606398319893b7b3a797b5b385b594ba54a3619361536190615341316075ba53a8b49643968196a6859864b5648564965461546052ba615061a651
private theorem box30300_7_gram67_checked : box30300_7_gram67.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram65_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram67_run (by decide +kernel)

def box30300_7_gram65 : Tree 12 := .split 24 0x5491a3619361316093b8915461545491b3613160a195b19461849864a95481546052b496819685649654a25491545491 5 6 (118812540348338) box30300_7_gram66 box30300_7_gram67
private theorem box30300_7_gram65_checked : box30300_7_gram65.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram64_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram65_run box30300_7_gram65_left_eq box30300_7_gram65_right_eq box30300_7_gram66_checked box30300_7_gram67_checked

private def box30300_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram64_right.bind (run row30300Orientation.signs 2 0xb4655491))).map Grid.toRows)
private def box30300_7_gram68_run0 : Option (Grid 12) := box30300_7_gram68_run0Rows.map Grid.ofRows
private theorem box30300_7_gram68_run0_eq : (box30300_7_gram64_right.bind (run row30300Orientation.signs 2 0xb4655491)) = box30300_7_gram68_run0 := by decide +kernel

private theorem box30300_7_gram68_run : box30300_7_gram64_right.bind (run row30300Orientation.signs 2 0xb4655491) = box30300_7_gram68_run0 :=
  box30300_7_gram68_run0_eq

def box30300_7_gram68 : Tree 12 := .close 2 0xb4655491
private theorem box30300_7_gram68_checked : box30300_7_gram68.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram64_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram68_run (by decide +kernel)

def box30300_7_gram64 : Tree 12 := .split 9 0x915454919154549191545491a94121949154 5 6 (131657593941977) box30300_7_gram65 box30300_7_gram68
private theorem box30300_7_gram64_checked : box30300_7_gram64.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram63_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram64_run box30300_7_gram64_left_eq box30300_7_gram64_right_eq box30300_7_gram65_checked box30300_7_gram68_checked

private def box30300_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram63_right.bind (run row30300Orientation.signs 1 0xa654))).map Grid.toRows)
private def box30300_7_gram69_run0 : Option (Grid 12) := box30300_7_gram69_run0Rows.map Grid.ofRows
private theorem box30300_7_gram69_run0_eq : (box30300_7_gram63_right.bind (run row30300Orientation.signs 1 0xa654)) = box30300_7_gram69_run0 := by decide +kernel

private theorem box30300_7_gram69_run : box30300_7_gram63_right.bind (run row30300Orientation.signs 1 0xa654) = box30300_7_gram69_run0 :=
  box30300_7_gram69_run0_eq

private def box30300_7_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram69_run0 0 0 5 6 (134823293799644) false).map Grid.toRows)
private def box30300_7_gram69_left : Option (Grid 12) := box30300_7_gram69_leftRows.map Grid.ofRows
private theorem box30300_7_gram69_left_eq : splitChild? row30300Orientation.signs box30300_7_gram69_run0 0 0 5 6 (134823293799644) false = box30300_7_gram69_left := by decide +kernel

private def box30300_7_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram69_run0 0 0 5 6 (134823293799644) true).map Grid.toRows)
private def box30300_7_gram69_right : Option (Grid 12) := box30300_7_gram69_rightRows.map Grid.ofRows
private theorem box30300_7_gram69_right_eq : splitChild? row30300Orientation.signs box30300_7_gram69_run0 0 0 5 6 (134823293799644) true = box30300_7_gram69_right := by decide +kernel

private theorem box30300_7_gram70_run : box30300_7_gram69_left.bind (run row30300Orientation.signs 0 0x0) = box30300_7_gram69_left :=
  run_from_zero row30300Orientation.signs 0 box30300_7_gram69_left

private def box30300_7_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram69_left 0 0 4 5 (90745389818228) false).map Grid.toRows)
private def box30300_7_gram70_left : Option (Grid 12) := box30300_7_gram70_leftRows.map Grid.ofRows
private theorem box30300_7_gram70_left_eq : splitChild? row30300Orientation.signs box30300_7_gram69_left 0 0 4 5 (90745389818228) false = box30300_7_gram70_left := by decide +kernel

private def box30300_7_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram69_left 0 0 4 5 (90745389818228) true).map Grid.toRows)
private def box30300_7_gram70_right : Option (Grid 12) := box30300_7_gram70_rightRows.map Grid.ofRows
private theorem box30300_7_gram70_right_eq : splitChild? row30300Orientation.signs box30300_7_gram69_left 0 0 4 5 (90745389818228) true = box30300_7_gram70_right := by decide +kernel

private def box30300_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram70_left.bind (run row30300Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box30300_7_gram71_run0 : Option (Grid 12) := box30300_7_gram71_run0Rows.map Grid.ofRows
private theorem box30300_7_gram71_run0_eq : (box30300_7_gram70_left.bind (run row30300Orientation.signs 2 0x21949154)) = box30300_7_gram71_run0 := by decide +kernel

private theorem box30300_7_gram71_run : box30300_7_gram70_left.bind (run row30300Orientation.signs 2 0x21949154) = box30300_7_gram71_run0 :=
  box30300_7_gram71_run0_eq

private def box30300_7_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram71_run0 0 0 5 6 (120395390277172) false).map Grid.toRows)
private def box30300_7_gram71_left : Option (Grid 12) := box30300_7_gram71_leftRows.map Grid.ofRows
private theorem box30300_7_gram71_left_eq : splitChild? row30300Orientation.signs box30300_7_gram71_run0 0 0 5 6 (120395390277172) false = box30300_7_gram71_left := by decide +kernel

private def box30300_7_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram71_run0 0 0 5 6 (120395390277172) true).map Grid.toRows)
private def box30300_7_gram71_right : Option (Grid 12) := box30300_7_gram71_rightRows.map Grid.ofRows
private theorem box30300_7_gram71_right_eq : splitChild? row30300Orientation.signs box30300_7_gram71_run0 0 0 5 6 (120395390277172) true = box30300_7_gram71_right := by decide +kernel

private def box30300_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram71_left.bind (run row30300Orientation.signs 3 0x312021542165))).map Grid.toRows)
private def box30300_7_gram72_run0 : Option (Grid 12) := box30300_7_gram72_run0Rows.map Grid.ofRows
private theorem box30300_7_gram72_run0_eq : (box30300_7_gram71_left.bind (run row30300Orientation.signs 3 0x312021542165)) = box30300_7_gram72_run0 := by decide +kernel

private theorem box30300_7_gram72_run : box30300_7_gram71_left.bind (run row30300Orientation.signs 3 0x312021542165) = box30300_7_gram72_run0 :=
  box30300_7_gram72_run0_eq

private def box30300_7_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram72_run0 0 0 4 5 (79145591760653) false).map Grid.toRows)
private def box30300_7_gram72_left : Option (Grid 12) := box30300_7_gram72_leftRows.map Grid.ofRows
private theorem box30300_7_gram72_left_eq : splitChild? row30300Orientation.signs box30300_7_gram72_run0 0 0 4 5 (79145591760653) false = box30300_7_gram72_left := by decide +kernel

private def box30300_7_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram72_run0 0 0 4 5 (79145591760653) true).map Grid.toRows)
private def box30300_7_gram72_right : Option (Grid 12) := box30300_7_gram72_rightRows.map Grid.ofRows
private theorem box30300_7_gram72_right_eq : splitChild? row30300Orientation.signs box30300_7_gram72_run0 0 0 4 5 (79145591760653) true = box30300_7_gram72_right := by decide +kernel

private def box30300_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram72_left.bind (run row30300Orientation.signs 14 0xa361316096b86184986460528196a195a9548154a941856496549154))).map Grid.toRows)
private def box30300_7_gram73_run0 : Option (Grid 12) := box30300_7_gram73_run0Rows.map Grid.ofRows
private theorem box30300_7_gram73_run0_eq : (box30300_7_gram72_left.bind (run row30300Orientation.signs 14 0xa361316096b86184986460528196a195a9548154a941856496549154)) = box30300_7_gram73_run0 := by decide +kernel

private theorem box30300_7_gram73_run : box30300_7_gram72_left.bind (run row30300Orientation.signs 14 0xa361316096b86184986460528196a195a9548154a941856496549154) = box30300_7_gram73_run0 :=
  box30300_7_gram73_run0_eq

private def box30300_7_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram73_run0 0 0 5 6 (113181438515936) false).map Grid.toRows)
private def box30300_7_gram73_left : Option (Grid 12) := box30300_7_gram73_leftRows.map Grid.ofRows
private theorem box30300_7_gram73_left_eq : splitChild? row30300Orientation.signs box30300_7_gram73_run0 0 0 5 6 (113181438515936) false = box30300_7_gram73_left := by decide +kernel

private def box30300_7_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram73_run0 0 0 5 6 (113181438515936) true).map Grid.toRows)
private def box30300_7_gram73_right : Option (Grid 12) := box30300_7_gram73_rightRows.map Grid.ofRows
private theorem box30300_7_gram73_right_eq : splitChild? row30300Orientation.signs box30300_7_gram73_run0 0 0 5 6 (113181438515936) true = box30300_7_gram73_right := by decide +kernel

private def box30300_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram73_left.bind (run row30300Orientation.signs 27 0x205150312130312032653165635253613120321063a853a832a8a2653165a2545362a3613160321053a831a6a6858265216585646154))).map Grid.toRows)
private def box30300_7_gram74_run0 : Option (Grid 12) := box30300_7_gram74_run0Rows.map Grid.ofRows
private theorem box30300_7_gram74_run0_eq : (box30300_7_gram73_left.bind (run row30300Orientation.signs 27 0x205150312130312032653165635253613120321063a853a832a8a2653165a2545362a3613160321053a831a6a6858265216585646154)) = box30300_7_gram74_run0 := by decide +kernel

private theorem box30300_7_gram74_run : box30300_7_gram73_left.bind (run row30300Orientation.signs 27 0x205150312130312032653165635253613120321063a853a832a8a2653165a2545362a3613160321053a831a6a6858265216585646154) = box30300_7_gram74_run0 :=
  box30300_7_gram74_run0_eq

def box30300_7_gram74 : Tree 12 := .close 27 0x205150312130312032653165635253613120321063a853a832a8a2653165a2545362a3613160321053a831a6a6858265216585646154
private theorem box30300_7_gram74_checked : box30300_7_gram74.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram73_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram74_run (by decide +kernel)

private def box30300_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram73_right.bind (run row30300Orientation.signs 22 0x316553a85398b594b19461546052a36193615061316093b8a685b4656194ba6498648564a654965460525061))).map Grid.toRows)
private def box30300_7_gram75_run0 : Option (Grid 12) := box30300_7_gram75_run0Rows.map Grid.ofRows
private theorem box30300_7_gram75_run0_eq : (box30300_7_gram73_right.bind (run row30300Orientation.signs 22 0x316553a85398b594b19461546052a36193615061316093b8a685b4656194ba6498648564a654965460525061)) = box30300_7_gram75_run0 := by decide +kernel

private theorem box30300_7_gram75_run : box30300_7_gram73_right.bind (run row30300Orientation.signs 22 0x316553a85398b594b19461546052a36193615061316093b8a685b4656194ba6498648564a654965460525061) = box30300_7_gram75_run0 :=
  box30300_7_gram75_run0_eq

private def box30300_7_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram75_run0 0 0 4 5 (73345692731866) false).map Grid.toRows)
private def box30300_7_gram75_left : Option (Grid 12) := box30300_7_gram75_leftRows.map Grid.ofRows
private theorem box30300_7_gram75_left_eq : splitChild? row30300Orientation.signs box30300_7_gram75_run0 0 0 4 5 (73345692731866) false = box30300_7_gram75_left := by decide +kernel

private def box30300_7_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram75_run0 0 0 4 5 (73345692731866) true).map Grid.toRows)
private def box30300_7_gram75_right : Option (Grid 12) := box30300_7_gram75_rightRows.map Grid.ofRows
private theorem box30300_7_gram75_right_eq : splitChild? row30300Orientation.signs box30300_7_gram75_run0 0 0 4 5 (73345692731866) true = box30300_7_gram75_right := by decide +kernel

private def box30300_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram75_left.bind (run row30300Orientation.signs 20 0x532121303120321053a832a8a3b731a6a195ba85a685a285826521658564a954a2546154b3613160))).map Grid.toRows)
private def box30300_7_gram76_run0 : Option (Grid 12) := box30300_7_gram76_run0Rows.map Grid.ofRows
private theorem box30300_7_gram76_run0_eq : (box30300_7_gram75_left.bind (run row30300Orientation.signs 20 0x532121303120321053a832a8a3b731a6a195ba85a685a285826521658564a954a2546154b3613160)) = box30300_7_gram76_run0 := by decide +kernel

private theorem box30300_7_gram76_run : box30300_7_gram75_left.bind (run row30300Orientation.signs 20 0x532121303120321053a832a8a3b731a6a195ba85a685a285826521658564a954a2546154b3613160) = box30300_7_gram76_run0 :=
  box30300_7_gram76_run0_eq

def box30300_7_gram76 : Tree 12 := .close 20 0x532121303120321053a832a8a3b731a6a195ba85a685a285826521658564a954a2546154b3613160
private theorem box30300_7_gram76_checked : box30300_7_gram76.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram75_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram76_run (by decide +kernel)

private def box30300_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram75_right.bind (run row30300Orientation.signs 32 0x95313120329893b7b3a797b5b385316575a4b594925474a34382ba61a361936153613160321075ba63a853a8a195a685b4657465a3654365826542653265316521659864b5648564a954a6549654915461546052536150613160))).map Grid.toRows)
private def box30300_7_gram77_run0 : Option (Grid 12) := box30300_7_gram77_run0Rows.map Grid.ofRows
private theorem box30300_7_gram77_run0_eq : (box30300_7_gram75_right.bind (run row30300Orientation.signs 32 0x95313120329893b7b3a797b5b385316575a4b594925474a34382ba61a361936153613160321075ba63a853a8a195a685b4657465a3654365826542653265316521659864b5648564a954a6549654915461546052536150613160)) = box30300_7_gram77_run0 := by decide +kernel

private def box30300_7_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram77_run0.bind (run row30300Orientation.signs 13 0x95313120329893b7b3a797b5b385316575a4b594925474a34382))).map Grid.toRows)
private def box30300_7_gram77_run32 : Option (Grid 12) := box30300_7_gram77_run32Rows.map Grid.ofRows
private theorem box30300_7_gram77_run32_eq : (box30300_7_gram77_run0.bind (run row30300Orientation.signs 13 0x95313120329893b7b3a797b5b385316575a4b594925474a34382)) = box30300_7_gram77_run32 := by decide +kernel

private theorem box30300_7_gram77_run : box30300_7_gram75_right.bind (run row30300Orientation.signs 45 0x95313120329893b7b3a797b5b385316575a4b594925474a34382ba61a361936153613160321075ba63a853a8a195a685b4657465a3654365826542653265316521659864b5648564a954a6549654915461546052536150613160) = box30300_7_gram77_run32 :=
  run_from_eq row30300Orientation.signs 32 13 0x95313120329893b7b3a797b5b385316575a4b594925474a34382ba61a361936153613160321075ba63a853a8a195a685b4657465a3654365826542653265316521659864b5648564a954a6549654915461546052536150613160 box30300_7_gram77_run0_eq (box30300_7_gram77_run32_eq)

def box30300_7_gram77 : Tree 12 := .close 45 0x95313120329893b7b3a797b5b385316575a4b594925474a34382ba61a361936153613160321075ba63a853a8a195a685b4657465a3654365826542653265316521659864b5648564a954a6549654915461546052536150613160
private theorem box30300_7_gram77_checked : box30300_7_gram77.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram75_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram77_run (by decide +kernel)

def box30300_7_gram75 : Tree 12 := .split 22 0x316553a85398b594b19461546052a36193615061316093b8a685b4656194ba6498648564a654965460525061 4 5 (73345692731866) box30300_7_gram76 box30300_7_gram77
private theorem box30300_7_gram75_checked : box30300_7_gram75.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram73_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram75_run box30300_7_gram75_left_eq box30300_7_gram75_right_eq box30300_7_gram76_checked box30300_7_gram77_checked

def box30300_7_gram73 : Tree 12 := .split 14 0xa361316096b86184986460528196a195a9548154a941856496549154 5 6 (113181438515936) box30300_7_gram74 box30300_7_gram75
private theorem box30300_7_gram73_checked : box30300_7_gram73.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram72_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram73_run box30300_7_gram73_left_eq box30300_7_gram73_right_eq box30300_7_gram74_checked box30300_7_gram75_checked

private def box30300_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram72_right.bind (run row30300Orientation.signs 22 0x93b8a6b1b361a3613160a195b1946184b8649864a954a9418196b286b46582658564a6549654a25491548154))).map Grid.toRows)
private def box30300_7_gram78_run0 : Option (Grid 12) := box30300_7_gram78_run0Rows.map Grid.ofRows
private theorem box30300_7_gram78_run0_eq : (box30300_7_gram72_right.bind (run row30300Orientation.signs 22 0x93b8a6b1b361a3613160a195b1946184b8649864a954a9418196b286b46582658564a6549654a25491548154)) = box30300_7_gram78_run0 := by decide +kernel

private theorem box30300_7_gram78_run : box30300_7_gram72_right.bind (run row30300Orientation.signs 22 0x93b8a6b1b361a3613160a195b1946184b8649864a954a9418196b286b46582658564a6549654a25491548154) = box30300_7_gram78_run0 :=
  box30300_7_gram78_run0_eq

private def box30300_7_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram78_run0 0 0 5 6 (113181438515936) false).map Grid.toRows)
private def box30300_7_gram78_left : Option (Grid 12) := box30300_7_gram78_leftRows.map Grid.ofRows
private theorem box30300_7_gram78_left_eq : splitChild? row30300Orientation.signs box30300_7_gram78_run0 0 0 5 6 (113181438515936) false = box30300_7_gram78_left := by decide +kernel

private def box30300_7_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram78_run0 0 0 5 6 (113181438515936) true).map Grid.toRows)
private def box30300_7_gram78_right : Option (Grid 12) := box30300_7_gram78_rightRows.map Grid.ofRows
private theorem box30300_7_gram78_right_eq : splitChild? row30300Orientation.signs box30300_7_gram78_run0 0 0 5 6 (113181438515936) true = box30300_7_gram78_right := by decide +kernel

private def box30300_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram78_left.bind (run row30300Orientation.signs 9 0xa36193613160605261848154b16585645061))).map Grid.toRows)
private def box30300_7_gram79_run0 : Option (Grid 12) := box30300_7_gram79_run0Rows.map Grid.ofRows
private theorem box30300_7_gram79_run0_eq : (box30300_7_gram78_left.bind (run row30300Orientation.signs 9 0xa36193613160605261848154b16585645061)) = box30300_7_gram79_run0 := by decide +kernel

private theorem box30300_7_gram79_run : box30300_7_gram78_left.bind (run row30300Orientation.signs 9 0xa36193613160605261848154b16585645061) = box30300_7_gram79_run0 :=
  box30300_7_gram79_run0_eq

private def box30300_7_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram79_run0 0 0 4 5 (84945490789440) false).map Grid.toRows)
private def box30300_7_gram79_left : Option (Grid 12) := box30300_7_gram79_leftRows.map Grid.ofRows
private theorem box30300_7_gram79_left_eq : splitChild? row30300Orientation.signs box30300_7_gram79_run0 0 0 4 5 (84945490789440) false = box30300_7_gram79_left := by decide +kernel

private def box30300_7_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram79_run0 0 0 4 5 (84945490789440) true).map Grid.toRows)
private def box30300_7_gram79_right : Option (Grid 12) := box30300_7_gram79_rightRows.map Grid.ofRows
private theorem box30300_7_gram79_right_eq : splitChild? row30300Orientation.signs box30300_7_gram79_run0 0 0 4 5 (84945490789440) true = box30300_7_gram79_right := by decide +kernel

private def box30300_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram79_left.bind (run row30300Orientation.signs 27 0xa65353626352a342a43243513120321063a853a832a843854365a2653165a3615361316053a8539831a6a68582654265216585646154))).map Grid.toRows)
private def box30300_7_gram80_run0 : Option (Grid 12) := box30300_7_gram80_run0Rows.map Grid.ofRows
private theorem box30300_7_gram80_run0_eq : (box30300_7_gram79_left.bind (run row30300Orientation.signs 27 0xa65353626352a342a43243513120321063a853a832a843854365a2653165a3615361316053a8539831a6a68582654265216585646154)) = box30300_7_gram80_run0 := by decide +kernel

private theorem box30300_7_gram80_run : box30300_7_gram79_left.bind (run row30300Orientation.signs 27 0xa65353626352a342a43243513120321063a853a832a843854365a2653165a3615361316053a8539831a6a68582654265216585646154) = box30300_7_gram80_run0 :=
  box30300_7_gram80_run0_eq

def box30300_7_gram80 : Tree 12 := .close 27 0xa65353626352a342a43243513120321063a853a832a843854365a2653165a3615361316053a8539831a6a68582654265216585646154
private theorem box30300_7_gram80_checked : box30300_7_gram80.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram79_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram80_run (by decide +kernel)

private def box30300_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram79_right.bind (run row30300Orientation.signs 32 0x96313120329893b7b3a73196a395b38553a4986443825362973293613290316096b863a872a893b7b3a7319697b5b38575a4986492546052a6b1a361936153619061506190515341316075ba87b996b863a853a893a772b642b697b57465b265216575a4b594b1946184b8649864815443926052a6b1ba61a361936150613160a195b46574658265b19461848564a954a6549654a254925491548154))).map Grid.toRows)
private def box30300_7_gram81_run0 : Option (Grid 12) := box30300_7_gram81_run0Rows.map Grid.ofRows
private theorem box30300_7_gram81_run0_eq : (box30300_7_gram79_right.bind (run row30300Orientation.signs 32 0x96313120329893b7b3a73196a395b38553a4986443825362973293613290316096b863a872a893b7b3a7319697b5b38575a4986492546052a6b1a361936153619061506190515341316075ba87b996b863a853a893a772b642b697b57465b265216575a4b594b1946184b8649864815443926052a6b1ba61a361936150613160a195b46574658265b19461848564a954a6549654a254925491548154)) = box30300_7_gram81_run0 := by decide +kernel

private def box30300_7_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram81_run0.bind (run row30300Orientation.signs 32 0x96313120329893b7b3a73196a395b38553a4986443825362973293613290316096b863a872a893b7b3a7319697b5b38575a4986492546052a6b1a361936153619061506190515341316075ba87b996b863a853a893a772b642b697b5))).map Grid.toRows)
private def box30300_7_gram81_run32 : Option (Grid 12) := box30300_7_gram81_run32Rows.map Grid.ofRows
private theorem box30300_7_gram81_run32_eq : (box30300_7_gram81_run0.bind (run row30300Orientation.signs 32 0x96313120329893b7b3a73196a395b38553a4986443825362973293613290316096b863a872a893b7b3a7319697b5b38575a4986492546052a6b1a361936153619061506190515341316075ba87b996b863a853a893a772b642b697b5)) = box30300_7_gram81_run32 := by decide +kernel

private def box30300_7_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram81_run32.bind (run row30300Orientation.signs 14 0x96313120329893b7b3a73196a395b38553a498644382536297329361))).map Grid.toRows)
private def box30300_7_gram81_run64 : Option (Grid 12) := box30300_7_gram81_run64Rows.map Grid.ofRows
private theorem box30300_7_gram81_run64_eq : (box30300_7_gram81_run32.bind (run row30300Orientation.signs 14 0x96313120329893b7b3a73196a395b38553a498644382536297329361)) = box30300_7_gram81_run64 := by decide +kernel

private theorem box30300_7_gram81_run : box30300_7_gram79_right.bind (run row30300Orientation.signs 78 0x96313120329893b7b3a73196a395b38553a4986443825362973293613290316096b863a872a893b7b3a7319697b5b38575a4986492546052a6b1a361936153619061506190515341316075ba87b996b863a853a893a772b642b697b57465b265216575a4b594b1946184b8649864815443926052a6b1ba61a361936150613160a195b46574658265b19461848564a954a6549654a254925491548154) = box30300_7_gram81_run64 :=
  run_from_eq row30300Orientation.signs 32 46 0x96313120329893b7b3a73196a395b38553a4986443825362973293613290316096b863a872a893b7b3a7319697b5b38575a4986492546052a6b1a361936153619061506190515341316075ba87b996b863a853a893a772b642b697b57465b265216575a4b594b1946184b8649864815443926052a6b1ba61a361936150613160a195b46574658265b19461848564a954a6549654a254925491548154 box30300_7_gram81_run0_eq (run_from_eq row30300Orientation.signs 32 14 0x96313120329893b7b3a73196a395b38553a4986443825362973293613290316096b863a872a893b7b3a7319697b5b38575a4986492546052a6b1a361936153619061506190515341316075ba87b996b863a853a893a772b642b697b5 box30300_7_gram81_run32_eq (box30300_7_gram81_run64_eq))

def box30300_7_gram81 : Tree 12 := .close 78 0x96313120329893b7b3a73196a395b38553a4986443825362973293613290316096b863a872a893b7b3a7319697b5b38575a4986492546052a6b1a361936153619061506190515341316075ba87b996b863a853a893a772b642b697b57465b265216575a4b594b1946184b8649864815443926052a6b1ba61a361936150613160a195b46574658265b19461848564a954a6549654a254925491548154
private theorem box30300_7_gram81_checked : box30300_7_gram81.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram79_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram81_run (by decide +kernel)

def box30300_7_gram79 : Tree 12 := .split 9 0xa36193613160605261848154b16585645061 4 5 (84945490789440) box30300_7_gram80 box30300_7_gram81
private theorem box30300_7_gram79_checked : box30300_7_gram79.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram78_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram79_run box30300_7_gram79_left_eq box30300_7_gram79_right_eq box30300_7_gram80_checked box30300_7_gram81_checked

private def box30300_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram78_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7a395b38598645362973293613290316096b872a893b7b3a797b5b3853265316575a49864925490636052a361536190615061316075ba87b996b863a853a8539893b772b642b697b5a685b3857465b2658265216575a46184b86498648154ba61b361a36193619051316075ba96b853a885b6b586ba65b865b46574658564a65496546052b5615061))).map Grid.toRows)
private def box30300_7_gram82_run0 : Option (Grid 12) := box30300_7_gram82_run0Rows.map Grid.ofRows
private theorem box30300_7_gram82_run0_eq : (box30300_7_gram78_right.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7a395b38598645362973293613290316096b872a893b7b3a797b5b3853265316575a49864925490636052a361536190615061316075ba87b996b863a853a8539893b772b642b697b5a685b3857465b2658265216575a46184b86498648154ba61b361a36193619051316075ba96b853a885b6b586ba65b865b46574658564a65496546052b5615061)) = box30300_7_gram82_run0 := by decide +kernel

private def box30300_7_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram82_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7a395b38598645362973293613290316096b872a893b7b3a797b5b3853265316575a49864925490636052a361536190615061316075ba87b996b863a853a8539893b772b642b697b5))).map Grid.toRows)
private def box30300_7_gram82_run32 : Option (Grid 12) := box30300_7_gram82_run32Rows.map Grid.ofRows
private theorem box30300_7_gram82_run32_eq : (box30300_7_gram82_run0.bind (run row30300Orientation.signs 32 0x32103298319893b7b3a7a395b38598645362973293613290316096b872a893b7b3a797b5b3853265316575a49864925490636052a361536190615061316075ba87b996b863a853a8539893b772b642b697b5)) = box30300_7_gram82_run32 := by decide +kernel

private def box30300_7_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram82_run32.bind (run row30300Orientation.signs 9 0x32103298319893b7b3a7a395b38598645362))).map Grid.toRows)
private def box30300_7_gram82_run64 : Option (Grid 12) := box30300_7_gram82_run64Rows.map Grid.ofRows
private theorem box30300_7_gram82_run64_eq : (box30300_7_gram82_run32.bind (run row30300Orientation.signs 9 0x32103298319893b7b3a7a395b38598645362)) = box30300_7_gram82_run64 := by decide +kernel

private theorem box30300_7_gram82_run : box30300_7_gram78_right.bind (run row30300Orientation.signs 73 0x32103298319893b7b3a7a395b38598645362973293613290316096b872a893b7b3a797b5b3853265316575a49864925490636052a361536190615061316075ba87b996b863a853a8539893b772b642b697b5a685b3857465b2658265216575a46184b86498648154ba61b361a36193619051316075ba96b853a885b6b586ba65b865b46574658564a65496546052b5615061) = box30300_7_gram82_run64 :=
  run_from_eq row30300Orientation.signs 32 41 0x32103298319893b7b3a7a395b38598645362973293613290316096b872a893b7b3a797b5b3853265316575a49864925490636052a361536190615061316075ba87b996b863a853a8539893b772b642b697b5a685b3857465b2658265216575a46184b86498648154ba61b361a36193619051316075ba96b853a885b6b586ba65b865b46574658564a65496546052b5615061 box30300_7_gram82_run0_eq (run_from_eq row30300Orientation.signs 32 9 0x32103298319893b7b3a7a395b38598645362973293613290316096b872a893b7b3a797b5b3853265316575a49864925490636052a361536190615061316075ba87b996b863a853a8539893b772b642b697b5 box30300_7_gram82_run32_eq (box30300_7_gram82_run64_eq))

def box30300_7_gram82 : Tree 12 := .close 73 0x32103298319893b7b3a7a395b38598645362973293613290316096b872a893b7b3a797b5b3853265316575a49864925490636052a361536190615061316075ba87b996b863a853a8539893b772b642b697b5a685b3857465b2658265216575a46184b86498648154ba61b361a36193619051316075ba96b853a885b6b586ba65b865b46574658564a65496546052b5615061
private theorem box30300_7_gram82_checked : box30300_7_gram82.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram78_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram82_run (by decide +kernel)

def box30300_7_gram78 : Tree 12 := .split 22 0x93b8a6b1b361a3613160a195b1946184b8649864a954a9418196b286b46582658564a6549654a25491548154 5 6 (113181438515936) box30300_7_gram79 box30300_7_gram82
private theorem box30300_7_gram78_checked : box30300_7_gram78.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram72_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram78_run box30300_7_gram78_left_eq box30300_7_gram78_right_eq box30300_7_gram79_checked box30300_7_gram82_checked

def box30300_7_gram72 : Tree 12 := .split 3 0x312021542165 4 5 (79145591760653) box30300_7_gram73 box30300_7_gram78
private theorem box30300_7_gram72_checked : box30300_7_gram72.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram71_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram72_run box30300_7_gram72_left_eq box30300_7_gram72_right_eq box30300_7_gram73_checked box30300_7_gram78_checked

private def box30300_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram71_right.bind (run row30300Orientation.signs 32 0x93b7b3a797b5a36575b35362b3613290316093b7b3a73195a365906353626052b361906132909360316093b7b3a7906350636052b361a3619061316093b7b3a797b531b56184906350636052b561b361a3615341316075bab3a781966184506343926052ba61b561a361936150615341316096b863a853a88196a68561849864856496549154815443926052a36193615061316096b893b85486a685b1946184b8649864815485b68196b465b1658564a654965460525061))).map Grid.toRows)
private def box30300_7_gram83_run0 : Option (Grid 12) := box30300_7_gram83_run0Rows.map Grid.ofRows
private theorem box30300_7_gram83_run0_eq : (box30300_7_gram71_right.bind (run row30300Orientation.signs 32 0x93b7b3a797b5a36575b35362b3613290316093b7b3a73195a365906353626052b361906132909360316093b7b3a7906350636052b361a3619061316093b7b3a797b531b56184906350636052b561b361a3615341316075bab3a781966184506343926052ba61b561a361936150615341316096b863a853a88196a68561849864856496549154815443926052a36193615061316096b893b85486a685b1946184b8649864815485b68196b465b1658564a654965460525061)) = box30300_7_gram83_run0 := by decide +kernel

private def box30300_7_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram83_run0.bind (run row30300Orientation.signs 32 0x93b7b3a797b5a36575b35362b3613290316093b7b3a73195a365906353626052b361906132909360316093b7b3a7906350636052b361a3619061316093b7b3a797b531b56184906350636052b561b361a3615341316075bab3a781966184506343926052ba61b561a361936150615341316096b863a853a8))).map Grid.toRows)
private def box30300_7_gram83_run32 : Option (Grid 12) := box30300_7_gram83_run32Rows.map Grid.ofRows
private theorem box30300_7_gram83_run32_eq : (box30300_7_gram83_run0.bind (run row30300Orientation.signs 32 0x93b7b3a797b5a36575b35362b3613290316093b7b3a73195a365906353626052b361906132909360316093b7b3a7906350636052b361a3619061316093b7b3a797b531b56184906350636052b561b361a3615341316075bab3a781966184506343926052ba61b561a361936150615341316096b863a853a8)) = box30300_7_gram83_run32 := by decide +kernel

private def box30300_7_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram83_run32.bind (run row30300Orientation.signs 28 0x93b7b3a797b5a36575b35362b3613290316093b7b3a73195a365906353626052b361906132909360316093b7b3a7906350636052b361a361))).map Grid.toRows)
private def box30300_7_gram83_run64 : Option (Grid 12) := box30300_7_gram83_run64Rows.map Grid.ofRows
private theorem box30300_7_gram83_run64_eq : (box30300_7_gram83_run32.bind (run row30300Orientation.signs 28 0x93b7b3a797b5a36575b35362b3613290316093b7b3a73195a365906353626052b361906132909360316093b7b3a7906350636052b361a361)) = box30300_7_gram83_run64 := by decide +kernel

private theorem box30300_7_gram83_run : box30300_7_gram71_right.bind (run row30300Orientation.signs 92 0x93b7b3a797b5a36575b35362b3613290316093b7b3a73195a365906353626052b361906132909360316093b7b3a7906350636052b361a3619061316093b7b3a797b531b56184906350636052b561b361a3615341316075bab3a781966184506343926052ba61b561a361936150615341316096b863a853a88196a68561849864856496549154815443926052a36193615061316096b893b85486a685b1946184b8649864815485b68196b465b1658564a654965460525061) = box30300_7_gram83_run64 :=
  run_from_eq row30300Orientation.signs 32 60 0x93b7b3a797b5a36575b35362b3613290316093b7b3a73195a365906353626052b361906132909360316093b7b3a7906350636052b361a3619061316093b7b3a797b531b56184906350636052b561b361a3615341316075bab3a781966184506343926052ba61b561a361936150615341316096b863a853a88196a68561849864856496549154815443926052a36193615061316096b893b85486a685b1946184b8649864815485b68196b465b1658564a654965460525061 box30300_7_gram83_run0_eq (run_from_eq row30300Orientation.signs 32 28 0x93b7b3a797b5a36575b35362b3613290316093b7b3a73195a365906353626052b361906132909360316093b7b3a7906350636052b361a3619061316093b7b3a797b531b56184906350636052b561b361a3615341316075bab3a781966184506343926052ba61b561a361936150615341316096b863a853a8 box30300_7_gram83_run32_eq (box30300_7_gram83_run64_eq))

def box30300_7_gram83 : Tree 12 := .close 92 0x93b7b3a797b5a36575b35362b3613290316093b7b3a73195a365906353626052b361906132909360316093b7b3a7906350636052b361a3619061316093b7b3a797b531b56184906350636052b561b361a3615341316075bab3a781966184506343926052ba61b561a361936150615341316096b863a853a88196a68561849864856496549154815443926052a36193615061316096b893b85486a685b1946184b8649864815485b68196b465b1658564a654965460525061
private theorem box30300_7_gram83_checked : box30300_7_gram83.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram71_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram83_run (by decide +kernel)

def box30300_7_gram71 : Tree 12 := .split 2 0x21949154 5 6 (120395390277172) box30300_7_gram72 box30300_7_gram83
private theorem box30300_7_gram71_checked : box30300_7_gram71.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram70_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram71_run box30300_7_gram71_left_eq box30300_7_gram71_right_eq box30300_7_gram72_checked box30300_7_gram83_checked

private def box30300_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram70_right.bind (run row30300Orientation.signs 32 0x93b73196b37697b5b385746571b475a4536276a1321074b993b73196b37697b5b385746571b475a45362321074b963a893b721b63196a986b37697b5746575a461849864a6b176a1b29893b78196b37697b5a1b5746571b476a1ba6175a4b361316075ba74b996b863a853a8319697b5a1b5746571b475a4618498646052a6b1ba61a3615061316075ba74b963a893b7819697b5a1b5746575a4a6b1ba61b361a361316075ba96b863a8a1b5746575a4618498646052a6b896b893b88196ba8681b5b385b285746575a4b594b194b8649864a376b465746582658564a654965491545342))).map Grid.toRows)
private def box30300_7_gram84_run0 : Option (Grid 12) := box30300_7_gram84_run0Rows.map Grid.ofRows
private theorem box30300_7_gram84_run0_eq : (box30300_7_gram70_right.bind (run row30300Orientation.signs 32 0x93b73196b37697b5b385746571b475a4536276a1321074b993b73196b37697b5b385746571b475a45362321074b963a893b721b63196a986b37697b5746575a461849864a6b176a1b29893b78196b37697b5a1b5746571b476a1ba6175a4b361316075ba74b996b863a853a8319697b5a1b5746571b475a4618498646052a6b1ba61a3615061316075ba74b963a893b7819697b5a1b5746575a4a6b1ba61b361a361316075ba96b863a8a1b5746575a4618498646052a6b896b893b88196ba8681b5b385b285746575a4b594b194b8649864a376b465746582658564a654965491545342)) = box30300_7_gram84_run0 := by decide +kernel

private def box30300_7_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram84_run0.bind (run row30300Orientation.signs 32 0x93b73196b37697b5b385746571b475a4536276a1321074b993b73196b37697b5b385746571b475a45362321074b963a893b721b63196a986b37697b5746575a461849864a6b176a1b29893b78196b37697b5a1b5746571b476a1ba6175a4b361316075ba74b996b863a853a8319697b5a1b5746571b475a4618498646052a6b1ba61a3615061316075ba74b963a893b7819697b5a1b5746575a4a6b1ba61b361a3613160))).map Grid.toRows)
private def box30300_7_gram84_run32 : Option (Grid 12) := box30300_7_gram84_run32Rows.map Grid.ofRows
private theorem box30300_7_gram84_run32_eq : (box30300_7_gram84_run0.bind (run row30300Orientation.signs 32 0x93b73196b37697b5b385746571b475a4536276a1321074b993b73196b37697b5b385746571b475a45362321074b963a893b721b63196a986b37697b5746575a461849864a6b176a1b29893b78196b37697b5a1b5746571b476a1ba6175a4b361316075ba74b996b863a853a8319697b5a1b5746571b475a4618498646052a6b1ba61a3615061316075ba74b963a893b7819697b5a1b5746575a4a6b1ba61b361a3613160)) = box30300_7_gram84_run32 := by decide +kernel

private def box30300_7_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram84_run32.bind (run row30300Orientation.signs 32 0x93b73196b37697b5b385746571b475a4536276a1321074b993b73196b37697b5b385746571b475a45362321074b963a893b721b63196a986b37697b5746575a461849864a6b176a1b29893b78196b37697b5a1b5746571b476a1ba6175a4b361316075ba))).map Grid.toRows)
private def box30300_7_gram84_run64 : Option (Grid 12) := box30300_7_gram84_run64Rows.map Grid.ofRows
private theorem box30300_7_gram84_run64_eq : (box30300_7_gram84_run32.bind (run row30300Orientation.signs 32 0x93b73196b37697b5b385746571b475a4536276a1321074b993b73196b37697b5b385746571b475a45362321074b963a893b721b63196a986b37697b5746575a461849864a6b176a1b29893b78196b37697b5a1b5746571b476a1ba6175a4b361316075ba)) = box30300_7_gram84_run64 := by decide +kernel

private def box30300_7_gram84_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram84_run64.bind (run row30300Orientation.signs 18 0x93b73196b37697b5b385746571b475a4536276a1321074b993b73196b37697b5b3857465))).map Grid.toRows)
private def box30300_7_gram84_run96 : Option (Grid 12) := box30300_7_gram84_run96Rows.map Grid.ofRows
private theorem box30300_7_gram84_run96_eq : (box30300_7_gram84_run64.bind (run row30300Orientation.signs 18 0x93b73196b37697b5b385746571b475a4536276a1321074b993b73196b37697b5b3857465)) = box30300_7_gram84_run96 := by decide +kernel

private theorem box30300_7_gram84_run : box30300_7_gram70_right.bind (run row30300Orientation.signs 114 0x93b73196b37697b5b385746571b475a4536276a1321074b993b73196b37697b5b385746571b475a45362321074b963a893b721b63196a986b37697b5746575a461849864a6b176a1b29893b78196b37697b5a1b5746571b476a1ba6175a4b361316075ba74b996b863a853a8319697b5a1b5746571b475a4618498646052a6b1ba61a3615061316075ba74b963a893b7819697b5a1b5746575a4a6b1ba61b361a361316075ba96b863a8a1b5746575a4618498646052a6b896b893b88196ba8681b5b385b285746575a4b594b194b8649864a376b465746582658564a654965491545342) = box30300_7_gram84_run96 :=
  run_from_eq row30300Orientation.signs 32 82 0x93b73196b37697b5b385746571b475a4536276a1321074b993b73196b37697b5b385746571b475a45362321074b963a893b721b63196a986b37697b5746575a461849864a6b176a1b29893b78196b37697b5a1b5746571b476a1ba6175a4b361316075ba74b996b863a853a8319697b5a1b5746571b475a4618498646052a6b1ba61a3615061316075ba74b963a893b7819697b5a1b5746575a4a6b1ba61b361a361316075ba96b863a8a1b5746575a4618498646052a6b896b893b88196ba8681b5b385b285746575a4b594b194b8649864a376b465746582658564a654965491545342 box30300_7_gram84_run0_eq (run_from_eq row30300Orientation.signs 32 50 0x93b73196b37697b5b385746571b475a4536276a1321074b993b73196b37697b5b385746571b475a45362321074b963a893b721b63196a986b37697b5746575a461849864a6b176a1b29893b78196b37697b5a1b5746571b476a1ba6175a4b361316075ba74b996b863a853a8319697b5a1b5746571b475a4618498646052a6b1ba61a3615061316075ba74b963a893b7819697b5a1b5746575a4a6b1ba61b361a3613160 box30300_7_gram84_run32_eq (run_from_eq row30300Orientation.signs 32 18 0x93b73196b37697b5b385746571b475a4536276a1321074b993b73196b37697b5b385746571b475a45362321074b963a893b721b63196a986b37697b5746575a461849864a6b176a1b29893b78196b37697b5a1b5746571b476a1ba6175a4b361316075ba box30300_7_gram84_run64_eq (box30300_7_gram84_run96_eq)))

private def box30300_7_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram84_run96 0 0 5 6 (120395390277172) false).map Grid.toRows)
private def box30300_7_gram84_left : Option (Grid 12) := box30300_7_gram84_leftRows.map Grid.ofRows
private theorem box30300_7_gram84_left_eq : splitChild? row30300Orientation.signs box30300_7_gram84_run96 0 0 5 6 (120395390277172) false = box30300_7_gram84_left := by decide +kernel

private def box30300_7_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_7_gram84_run96 0 0 5 6 (120395390277172) true).map Grid.toRows)
private def box30300_7_gram84_right : Option (Grid 12) := box30300_7_gram84_rightRows.map Grid.ofRows
private theorem box30300_7_gram84_right_eq : splitChild? row30300Orientation.signs box30300_7_gram84_run96 0 0 5 6 (120395390277172) true = box30300_7_gram84_right := by decide +kernel

private def box30300_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram84_left.bind (run row30300Orientation.signs 32 0x93b7b3a7a3959785b3859385b59498648564a9549654758387535362321075ba87b996b863a8539893b7b3a73196548697b5b385a365216575a4b5946184986485649654915481545362a6b19361321075ba53a893b73196b5865486b37697b581b5b3857465b165216575a48564536276a13210))).map Grid.toRows)
private def box30300_7_gram85_run0 : Option (Grid 12) := box30300_7_gram85_run0Rows.map Grid.ofRows
private theorem box30300_7_gram85_run0_eq : (box30300_7_gram84_left.bind (run row30300Orientation.signs 32 0x93b7b3a7a3959785b3859385b59498648564a9549654758387535362321075ba87b996b863a8539893b7b3a73196548697b5b385a365216575a4b5946184986485649654915481545362a6b19361321075ba53a893b73196b5865486b37697b581b5b3857465b165216575a48564536276a13210)) = box30300_7_gram85_run0 := by decide +kernel

private def box30300_7_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram85_run0.bind (run row30300Orientation.signs 26 0x93b7b3a7a3959785b3859385b59498648564a9549654758387535362321075ba87b996b863a8539893b7b3a73196548697b5b385))).map Grid.toRows)
private def box30300_7_gram85_run32 : Option (Grid 12) := box30300_7_gram85_run32Rows.map Grid.ofRows
private theorem box30300_7_gram85_run32_eq : (box30300_7_gram85_run0.bind (run row30300Orientation.signs 26 0x93b7b3a7a3959785b3859385b59498648564a9549654758387535362321075ba87b996b863a8539893b7b3a73196548697b5b385)) = box30300_7_gram85_run32 := by decide +kernel

private theorem box30300_7_gram85_run : box30300_7_gram84_left.bind (run row30300Orientation.signs 58 0x93b7b3a7a3959785b3859385b59498648564a9549654758387535362321075ba87b996b863a8539893b7b3a73196548697b5b385a365216575a4b5946184986485649654915481545362a6b19361321075ba53a893b73196b5865486b37697b581b5b3857465b165216575a48564536276a13210) = box30300_7_gram85_run32 :=
  run_from_eq row30300Orientation.signs 32 26 0x93b7b3a7a3959785b3859385b59498648564a9549654758387535362321075ba87b996b863a8539893b7b3a73196548697b5b385a365216575a4b5946184986485649654915481545362a6b19361321075ba53a893b73196b5865486b37697b581b5b3857465b165216575a48564536276a13210 box30300_7_gram85_run0_eq (box30300_7_gram85_run32_eq)

def box30300_7_gram85 : Tree 12 := .close 58 0x93b7b3a7a3959785b3859385b59498648564a9549654758387535362321075ba87b996b863a8539893b7b3a73196548697b5b385a365216575a4b5946184986485649654915481545362a6b19361321075ba53a893b73196b5865486b37697b581b5b3857465b165216575a48564536276a13210
private theorem box30300_7_gram85_checked : box30300_7_gram85.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram84_left = true :=
  Tree.checkToFrom_close_eq box30300_7_gram85_run (by decide +kernel)

private def box30300_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram84_right.bind (run row30300Orientation.signs 1 0x6054))).map Grid.toRows)
private def box30300_7_gram86_run0 : Option (Grid 12) := box30300_7_gram86_run0Rows.map Grid.ofRows
private theorem box30300_7_gram86_run0_eq : (box30300_7_gram84_right.bind (run row30300Orientation.signs 1 0x6054)) = box30300_7_gram86_run0 := by decide +kernel

private theorem box30300_7_gram86_run : box30300_7_gram84_right.bind (run row30300Orientation.signs 1 0x6054) = box30300_7_gram86_run0 :=
  box30300_7_gram86_run0_eq

def box30300_7_gram86 : Tree 12 := .close 1 0x6054
private theorem box30300_7_gram86_checked : box30300_7_gram86.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram84_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram86_run (by decide +kernel)

def box30300_7_gram84 : Tree 12 := .split 114 0x93b73196b37697b5b385746571b475a4536276a1321074b993b73196b37697b5b385746571b475a45362321074b963a893b721b63196a986b37697b5746575a461849864a6b176a1b29893b78196b37697b5a1b5746571b476a1ba6175a4b361316075ba74b996b863a853a8319697b5a1b5746571b475a4618498646052a6b1ba61a3615061316075ba74b963a893b7819697b5a1b5746575a4a6b1ba61b361a361316075ba96b863a8a1b5746575a4618498646052a6b896b893b88196ba8681b5b385b285746575a4b594b194b8649864a376b465746582658564a654965491545342 5 6 (120395390277172) box30300_7_gram85 box30300_7_gram86
private theorem box30300_7_gram84_checked : box30300_7_gram84.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram70_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram84_run box30300_7_gram84_left_eq box30300_7_gram84_right_eq box30300_7_gram85_checked box30300_7_gram86_checked

def box30300_7_gram70 : Tree 12 := .split 0 0x0 4 5 (90745389818228) box30300_7_gram71 box30300_7_gram84
private theorem box30300_7_gram70_checked : box30300_7_gram70.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram69_left = true :=
  Tree.checkToFrom_split_eq box30300_7_gram70_run box30300_7_gram70_left_eq box30300_7_gram70_right_eq box30300_7_gram71_checked box30300_7_gram84_checked

private def box30300_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_7_gram69_right.bind (run row30300Orientation.signs 1 0xb465))).map Grid.toRows)
private def box30300_7_gram87_run0 : Option (Grid 12) := box30300_7_gram87_run0Rows.map Grid.ofRows
private theorem box30300_7_gram87_run0_eq : (box30300_7_gram69_right.bind (run row30300Orientation.signs 1 0xb465)) = box30300_7_gram87_run0 := by decide +kernel

private theorem box30300_7_gram87_run : box30300_7_gram69_right.bind (run row30300Orientation.signs 1 0xb465) = box30300_7_gram87_run0 :=
  box30300_7_gram87_run0_eq

def box30300_7_gram87 : Tree 12 := .close 1 0xb465
private theorem box30300_7_gram87_checked : box30300_7_gram87.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram69_right = true :=
  Tree.checkToFrom_close_eq box30300_7_gram87_run (by decide +kernel)

def box30300_7_gram69 : Tree 12 := .split 1 0xa654 5 6 (134823293799644) box30300_7_gram70 box30300_7_gram87
private theorem box30300_7_gram69_checked : box30300_7_gram69.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram63_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram69_run box30300_7_gram69_left_eq box30300_7_gram69_right_eq box30300_7_gram70_checked box30300_7_gram87_checked

def box30300_7_gram63 : Tree 12 := .split 3 0x85b660525061 4 5 (67545793703079) box30300_7_gram64 box30300_7_gram69
theorem box30300_7_gram63_checked : box30300_7_gram63.checkToFrom row30300Orientation.signs (fun _ => false) box30300_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30300_7_gram63_run box30300_7_gram63_left_eq box30300_7_gram63_right_eq box30300_7_gram64_checked box30300_7_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

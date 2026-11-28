module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram237_left.bind (run row27686Orientation.signs 8 0x914092304031a9749143a47143719741))).map Grid.toRows)
private def box27686_5_gram238_run0 : Option (Grid 12) := box27686_5_gram238_run0Rows.map Grid.ofRows
private theorem box27686_5_gram238_run0_eq : (box27686_5_gram237_left.bind (run row27686Orientation.signs 8 0x914092304031a9749143a47143719741)) = box27686_5_gram238_run0 := by decide +kernel

private theorem box27686_5_gram238_run : box27686_5_gram237_left.bind (run row27686Orientation.signs 8 0x914092304031a9749143a47143719741) = box27686_5_gram238_run0 :=
  box27686_5_gram238_run0_eq

private def box27686_5_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram238_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram238_left : Option (Grid 12) := box27686_5_gram238_leftRows.map Grid.ofRows
private theorem box27686_5_gram238_left_eq : splitChild? row27686Orientation.signs box27686_5_gram238_run0 0 0 1 10 (134169114948800) false = box27686_5_gram238_left := by decide +kernel

private def box27686_5_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram238_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram238_right : Option (Grid 12) := box27686_5_gram238_rightRows.map Grid.ofRows
private theorem box27686_5_gram238_right_eq : splitChild? row27686Orientation.signs box27686_5_gram238_run0 0 0 1 10 (134169114948800) true = box27686_5_gram238_right := by decide +kernel

private theorem box27686_5_gram239_run : box27686_5_gram238_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram238_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram238_left

private def box27686_5_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram238_left 0 0 3 7 (-634304358320) false).map Grid.toRows)
private def box27686_5_gram239_left : Option (Grid 12) := box27686_5_gram239_leftRows.map Grid.ofRows
private theorem box27686_5_gram239_left_eq : splitChild? row27686Orientation.signs box27686_5_gram238_left 0 0 3 7 (-634304358320) false = box27686_5_gram239_left := by decide +kernel

private def box27686_5_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram238_left 0 0 3 7 (-634304358320) true).map Grid.toRows)
private def box27686_5_gram239_right : Option (Grid 12) := box27686_5_gram239_rightRows.map Grid.ofRows
private theorem box27686_5_gram239_right_eq : splitChild? row27686Orientation.signs box27686_5_gram238_left 0 0 3 7 (-634304358320) true = box27686_5_gram239_right := by decide +kernel

private def box27686_5_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram239_left.bind (run row27686Orientation.signs 8 0x97409741403187a39143a37143717031))).map Grid.toRows)
private def box27686_5_gram240_run0 : Option (Grid 12) := box27686_5_gram240_run0Rows.map Grid.ofRows
private theorem box27686_5_gram240_run0_eq : (box27686_5_gram239_left.bind (run row27686Orientation.signs 8 0x97409741403187a39143a37143717031)) = box27686_5_gram240_run0 := by decide +kernel

private theorem box27686_5_gram240_run : box27686_5_gram239_left.bind (run row27686Orientation.signs 8 0x97409741403187a39143a37143717031) = box27686_5_gram240_run0 :=
  box27686_5_gram240_run0_eq

private def box27686_5_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram240_run0 0 0 1 7 (-98805576993545) false).map Grid.toRows)
private def box27686_5_gram240_left : Option (Grid 12) := box27686_5_gram240_leftRows.map Grid.ofRows
private theorem box27686_5_gram240_left_eq : splitChild? row27686Orientation.signs box27686_5_gram240_run0 0 0 1 7 (-98805576993545) false = box27686_5_gram240_left := by decide +kernel

private def box27686_5_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram240_run0 0 0 1 7 (-98805576993545) true).map Grid.toRows)
private def box27686_5_gram240_right : Option (Grid 12) := box27686_5_gram240_rightRows.map Grid.ofRows
private theorem box27686_5_gram240_right_eq : splitChild? row27686Orientation.signs box27686_5_gram240_run0 0 0 1 7 (-98805576993545) true = box27686_5_gram240_right := by decide +kernel

private def box27686_5_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram240_left.bind (run row27686Orientation.signs 16 0xa08484939873807380919871a09487a3a983a07391439871a471a37143717031))).map Grid.toRows)
private def box27686_5_gram241_run0 : Option (Grid 12) := box27686_5_gram241_run0Rows.map Grid.ofRows
private theorem box27686_5_gram241_run0_eq : (box27686_5_gram240_left.bind (run row27686Orientation.signs 16 0xa08484939873807380919871a09487a3a983a07391439871a471a37143717031)) = box27686_5_gram241_run0 := by decide +kernel

private theorem box27686_5_gram241_run : box27686_5_gram240_left.bind (run row27686Orientation.signs 16 0xa08484939873807380919871a09487a3a983a07391439871a471a37143717031) = box27686_5_gram241_run0 :=
  box27686_5_gram241_run0_eq

def box27686_5_gram241 : Tree 12 := .close 16 0xa08484939873807380919871a09487a3a983a07391439871a471a37143717031
private theorem box27686_5_gram241_checked : box27686_5_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram240_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram241_run (by decide +kernel)

private def box27686_5_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram240_right.bind (run row27686Orientation.signs 19 0x40a880a4a0948493a9838073809198718471a041403184a787a39143a072a471a37143717031))).map Grid.toRows)
private def box27686_5_gram242_run0 : Option (Grid 12) := box27686_5_gram242_run0Rows.map Grid.ofRows
private theorem box27686_5_gram242_run0_eq : (box27686_5_gram240_right.bind (run row27686Orientation.signs 19 0x40a880a4a0948493a9838073809198718471a041403184a787a39143a072a471a37143717031)) = box27686_5_gram242_run0 := by decide +kernel

private theorem box27686_5_gram242_run : box27686_5_gram240_right.bind (run row27686Orientation.signs 19 0x40a880a4a0948493a9838073809198718471a041403184a787a39143a072a471a37143717031) = box27686_5_gram242_run0 :=
  box27686_5_gram242_run0_eq

def box27686_5_gram242 : Tree 12 := .close 19 0x40a880a4a0948493a9838073809198718471a041403184a787a39143a072a471a37143717031
private theorem box27686_5_gram242_checked : box27686_5_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram240_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram242_run (by decide +kernel)

def box27686_5_gram240 : Tree 12 := .split 8 0x97409741403187a39143a37143717031 1 7 (-98805576993545) box27686_5_gram241 box27686_5_gram242
private theorem box27686_5_gram240_checked : box27686_5_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram239_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram240_run box27686_5_gram240_left_eq box27686_5_gram240_right_eq box27686_5_gram241_checked box27686_5_gram242_checked

private def box27686_5_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram239_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_5_gram243_run0 : Option (Grid 12) := box27686_5_gram243_run0Rows.map Grid.ofRows
private theorem box27686_5_gram243_run0_eq : (box27686_5_gram239_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_5_gram243_run0 := by decide +kernel

private theorem box27686_5_gram243_run : box27686_5_gram239_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_5_gram243_run0 :=
  box27686_5_gram243_run0_eq

private def box27686_5_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram243_run0 0 0 1 7 (-98805576993545) false).map Grid.toRows)
private def box27686_5_gram243_left : Option (Grid 12) := box27686_5_gram243_leftRows.map Grid.ofRows
private theorem box27686_5_gram243_left_eq : splitChild? row27686Orientation.signs box27686_5_gram243_run0 0 0 1 7 (-98805576993545) false = box27686_5_gram243_left := by decide +kernel

private def box27686_5_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram243_run0 0 0 1 7 (-98805576993545) true).map Grid.toRows)
private def box27686_5_gram243_right : Option (Grid 12) := box27686_5_gram243_rightRows.map Grid.ofRows
private theorem box27686_5_gram243_right_eq : splitChild? row27686Orientation.signs box27686_5_gram243_run0 0 0 1 7 (-98805576993545) true = box27686_5_gram243_right := by decide +kernel

private def box27686_5_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram243_left.bind (run row27686Orientation.signs 18 0xa094a0848493a9838073809198718471974087a38473a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_5_gram244_run0 : Option (Grid 12) := box27686_5_gram244_run0Rows.map Grid.ofRows
private theorem box27686_5_gram244_run0_eq : (box27686_5_gram243_left.bind (run row27686Orientation.signs 18 0xa094a0848493a9838073809198718471974087a38473a0739143a471a371437197417031)) = box27686_5_gram244_run0 := by decide +kernel

private theorem box27686_5_gram244_run : box27686_5_gram243_left.bind (run row27686Orientation.signs 18 0xa094a0848493a9838073809198718471974087a38473a0739143a471a371437197417031) = box27686_5_gram244_run0 :=
  box27686_5_gram244_run0_eq

def box27686_5_gram244 : Tree 12 := .close 18 0xa094a0848493a9838073809198718471974087a38473a0739143a471a371437197417031
private theorem box27686_5_gram244_checked : box27686_5_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram243_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram244_run (by decide +kernel)

private def box27686_5_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram243_right.bind (run row27686Orientation.signs 19 0x40a8a09880a7a09487938493a983987380739871a940974087a3a073a471a371437197417031))).map Grid.toRows)
private def box27686_5_gram245_run0 : Option (Grid 12) := box27686_5_gram245_run0Rows.map Grid.ofRows
private theorem box27686_5_gram245_run0_eq : (box27686_5_gram243_right.bind (run row27686Orientation.signs 19 0x40a8a09880a7a09487938493a983987380739871a940974087a3a073a471a371437197417031)) = box27686_5_gram245_run0 := by decide +kernel

private theorem box27686_5_gram245_run : box27686_5_gram243_right.bind (run row27686Orientation.signs 19 0x40a8a09880a7a09487938493a983987380739871a940974087a3a073a471a371437197417031) = box27686_5_gram245_run0 :=
  box27686_5_gram245_run0_eq

def box27686_5_gram245 : Tree 12 := .close 19 0x40a8a09880a7a09487938493a983987380739871a940974087a3a073a471a371437197417031
private theorem box27686_5_gram245_checked : box27686_5_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram243_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram245_run (by decide +kernel)

def box27686_5_gram243 : Tree 12 := .split 2 0x87a3a371 1 7 (-98805576993545) box27686_5_gram244 box27686_5_gram245
private theorem box27686_5_gram243_checked : box27686_5_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram239_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram243_run box27686_5_gram243_left_eq box27686_5_gram243_right_eq box27686_5_gram244_checked box27686_5_gram245_checked

def box27686_5_gram239 : Tree 12 := .split 0 0x0 3 7 (-634304358320) box27686_5_gram240 box27686_5_gram243
private theorem box27686_5_gram239_checked : box27686_5_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram238_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram239_run box27686_5_gram239_left_eq box27686_5_gram239_right_eq box27686_5_gram240_checked box27686_5_gram243_checked

private theorem box27686_5_gram246_run : box27686_5_gram238_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram238_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram238_right

private def box27686_5_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram238_right 0 0 3 7 (-634304358320) false).map Grid.toRows)
private def box27686_5_gram246_left : Option (Grid 12) := box27686_5_gram246_leftRows.map Grid.ofRows
private theorem box27686_5_gram246_left_eq : splitChild? row27686Orientation.signs box27686_5_gram238_right 0 0 3 7 (-634304358320) false = box27686_5_gram246_left := by decide +kernel

private def box27686_5_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram238_right 0 0 3 7 (-634304358320) true).map Grid.toRows)
private def box27686_5_gram246_right : Option (Grid 12) := box27686_5_gram246_rightRows.map Grid.ofRows
private theorem box27686_5_gram246_right_eq : splitChild? row27686Orientation.signs box27686_5_gram238_right 0 0 3 7 (-634304358320) true = box27686_5_gram246_right := by decide +kernel

private def box27686_5_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram246_left.bind (run row27686Orientation.signs 11 0x8793987197409741403187a375a39143a37143717031))).map Grid.toRows)
private def box27686_5_gram247_run0 : Option (Grid 12) := box27686_5_gram247_run0Rows.map Grid.ofRows
private theorem box27686_5_gram247_run0_eq : (box27686_5_gram246_left.bind (run row27686Orientation.signs 11 0x8793987197409741403187a375a39143a37143717031)) = box27686_5_gram247_run0 := by decide +kernel

private theorem box27686_5_gram247_run : box27686_5_gram246_left.bind (run row27686Orientation.signs 11 0x8793987197409741403187a375a39143a37143717031) = box27686_5_gram247_run0 :=
  box27686_5_gram247_run0_eq

private def box27686_5_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram247_run0 0 0 1 10 (145956960933885) false).map Grid.toRows)
private def box27686_5_gram247_left : Option (Grid 12) := box27686_5_gram247_leftRows.map Grid.ofRows
private theorem box27686_5_gram247_left_eq : splitChild? row27686Orientation.signs box27686_5_gram247_run0 0 0 1 10 (145956960933885) false = box27686_5_gram247_left := by decide +kernel

private def box27686_5_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram247_run0 0 0 1 10 (145956960933885) true).map Grid.toRows)
private def box27686_5_gram247_right : Option (Grid 12) := box27686_5_gram247_rightRows.map Grid.ofRows
private theorem box27686_5_gram247_right_eq : splitChild? row27686Orientation.signs box27686_5_gram247_run0 0 0 1 10 (145956960933885) true = box27686_5_gram247_right := by decide +kernel

private def box27686_5_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram247_left.bind (run row27686Orientation.signs 16 0x9840849380738471a940984087a384938471a341a04184a787a3a471a371a051))).map Grid.toRows)
private def box27686_5_gram248_run0 : Option (Grid 12) := box27686_5_gram248_run0Rows.map Grid.ofRows
private theorem box27686_5_gram248_run0_eq : (box27686_5_gram247_left.bind (run row27686Orientation.signs 16 0x9840849380738471a940984087a384938471a341a04184a787a3a471a371a051)) = box27686_5_gram248_run0 := by decide +kernel

private theorem box27686_5_gram248_run : box27686_5_gram247_left.bind (run row27686Orientation.signs 16 0x9840849380738471a940984087a384938471a341a04184a787a3a471a371a051) = box27686_5_gram248_run0 :=
  box27686_5_gram248_run0_eq

private def box27686_5_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram248_run0 0 0 1 7 (-98805576993545) false).map Grid.toRows)
private def box27686_5_gram248_left : Option (Grid 12) := box27686_5_gram248_leftRows.map Grid.ofRows
private theorem box27686_5_gram248_left_eq : splitChild? row27686Orientation.signs box27686_5_gram248_run0 0 0 1 7 (-98805576993545) false = box27686_5_gram248_left := by decide +kernel

private def box27686_5_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram248_run0 0 0 1 7 (-98805576993545) true).map Grid.toRows)
private def box27686_5_gram248_right : Option (Grid 12) := box27686_5_gram248_rightRows.map Grid.ofRows
private theorem box27686_5_gram248_right_eq : splitChild? row27686Orientation.signs box27686_5_gram248_run0 0 0 1 7 (-98805576993545) true = box27686_5_gram248_right := by decide +kernel

private def box27686_5_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram248_left.bind (run row27686Orientation.signs 15 0x40a940a8a094a08490a380a38493a983a0738073a4718471a37143718741))).map Grid.toRows)
private def box27686_5_gram249_run0 : Option (Grid 12) := box27686_5_gram249_run0Rows.map Grid.ofRows
private theorem box27686_5_gram249_run0_eq : (box27686_5_gram248_left.bind (run row27686Orientation.signs 15 0x40a940a8a094a08490a380a38493a983a0738073a4718471a37143718741)) = box27686_5_gram249_run0 := by decide +kernel

private theorem box27686_5_gram249_run : box27686_5_gram248_left.bind (run row27686Orientation.signs 15 0x40a940a8a094a08490a380a38493a983a0738073a4718471a37143718741) = box27686_5_gram249_run0 :=
  box27686_5_gram249_run0_eq

def box27686_5_gram249 : Tree 12 := .close 15 0x40a940a8a094a08490a380a38493a983a0738073a4718471a37143718741
private theorem box27686_5_gram249_checked : box27686_5_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram248_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram249_run (by decide +kernel)

private def box27686_5_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram248_right.bind (run row27686Orientation.signs 19 0x52b6b2a3b5735273b7929740b398b79475a392a3a98397839873a273327087a3a37153717031))).map Grid.toRows)
private def box27686_5_gram250_run0 : Option (Grid 12) := box27686_5_gram250_run0Rows.map Grid.ofRows
private theorem box27686_5_gram250_run0_eq : (box27686_5_gram248_right.bind (run row27686Orientation.signs 19 0x52b6b2a3b5735273b7929740b398b79475a392a3a98397839873a273327087a3a37153717031)) = box27686_5_gram250_run0 := by decide +kernel

private theorem box27686_5_gram250_run : box27686_5_gram248_right.bind (run row27686Orientation.signs 19 0x52b6b2a3b5735273b7929740b398b79475a392a3a98397839873a273327087a3a37153717031) = box27686_5_gram250_run0 :=
  box27686_5_gram250_run0_eq

def box27686_5_gram250 : Tree 12 := .close 19 0x52b6b2a3b5735273b7929740b398b79475a392a3a98397839873a273327087a3a37153717031
private theorem box27686_5_gram250_checked : box27686_5_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram248_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram250_run (by decide +kernel)

def box27686_5_gram248 : Tree 12 := .split 16 0x9840849380738471a940984087a384938471a341a04184a787a3a471a371a051 1 7 (-98805576993545) box27686_5_gram249 box27686_5_gram250
private theorem box27686_5_gram248_checked : box27686_5_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram247_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram248_run box27686_5_gram248_left_eq box27686_5_gram248_right_eq box27686_5_gram249_checked box27686_5_gram250_checked

private def box27686_5_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram247_right.bind (run row27686Orientation.signs 10 0x984080a384938471a04184a787a375a1a471a371))).map Grid.toRows)
private def box27686_5_gram251_run0 : Option (Grid 12) := box27686_5_gram251_run0Rows.map Grid.ofRows
private theorem box27686_5_gram251_run0_eq : (box27686_5_gram247_right.bind (run row27686Orientation.signs 10 0x984080a384938471a04184a787a375a1a471a371)) = box27686_5_gram251_run0 := by decide +kernel

private theorem box27686_5_gram251_run : box27686_5_gram247_right.bind (run row27686Orientation.signs 10 0x984080a384938471a04184a787a375a1a471a371) = box27686_5_gram251_run0 :=
  box27686_5_gram251_run0_eq

private def box27686_5_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram251_run0 0 0 1 7 (-98805576993545) false).map Grid.toRows)
private def box27686_5_gram251_left : Option (Grid 12) := box27686_5_gram251_leftRows.map Grid.ofRows
private theorem box27686_5_gram251_left_eq : splitChild? row27686Orientation.signs box27686_5_gram251_run0 0 0 1 7 (-98805576993545) false = box27686_5_gram251_left := by decide +kernel

private def box27686_5_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram251_run0 0 0 1 7 (-98805576993545) true).map Grid.toRows)
private def box27686_5_gram251_right : Option (Grid 12) := box27686_5_gram251_rightRows.map Grid.ofRows
private theorem box27686_5_gram251_right_eq : splitChild? row27686Orientation.signs box27686_5_gram251_run0 0 0 1 7 (-98805576993545) true = box27686_5_gram251_right := by decide +kernel

private def box27686_5_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram251_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b57352735371b398b79497a3a983b7839873a2738741a3413270a940974087a38493a07375a1a471a3717031))).map Grid.toRows)
private def box27686_5_gram252_run0 : Option (Grid 12) := box27686_5_gram252_run0Rows.map Grid.ofRows
private theorem box27686_5_gram252_run0_eq : (box27686_5_gram251_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b57352735371b398b79497a3a983b7839873a2738741a3413270a940974087a38493a07375a1a471a3717031)) = box27686_5_gram252_run0 := by decide +kernel

private theorem box27686_5_gram252_run : box27686_5_gram251_left.bind (run row27686Orientation.signs 24 0x52b6b2a3b57352735371b398b79497a3a983b7839873a2738741a3413270a940974087a38493a07375a1a471a3717031) = box27686_5_gram252_run0 :=
  box27686_5_gram252_run0_eq

def box27686_5_gram252 : Tree 12 := .close 24 0x52b6b2a3b57352735371b398b79497a3a983b7839873a2738741a3413270a940974087a38493a07375a1a471a3717031
private theorem box27686_5_gram252_checked : box27686_5_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram251_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram252_run (by decide +kernel)

private def box27686_5_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram251_right.bind (run row27686Orientation.signs 32 0x70627691609196b861a5a675a621862161a59783987382732173a653635232a087a38793a2735273917363725371a051a341a0415041503140313270974075a375a154a1a471537143717031))).map Grid.toRows)
private def box27686_5_gram253_run0 : Option (Grid 12) := box27686_5_gram253_run0Rows.map Grid.ofRows
private theorem box27686_5_gram253_run0_eq : (box27686_5_gram251_right.bind (run row27686Orientation.signs 32 0x70627691609196b861a5a675a621862161a59783987382732173a653635232a087a38793a2735273917363725371a051a341a0415041503140313270974075a375a154a1a471537143717031)) = box27686_5_gram253_run0 := by decide +kernel

private def box27686_5_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram253_run0.bind (run row27686Orientation.signs 6 0x70627691609196b861a5a675))).map Grid.toRows)
private def box27686_5_gram253_run32 : Option (Grid 12) := box27686_5_gram253_run32Rows.map Grid.ofRows
private theorem box27686_5_gram253_run32_eq : (box27686_5_gram253_run0.bind (run row27686Orientation.signs 6 0x70627691609196b861a5a675)) = box27686_5_gram253_run32 := by decide +kernel

private theorem box27686_5_gram253_run : box27686_5_gram251_right.bind (run row27686Orientation.signs 38 0x70627691609196b861a5a675a621862161a59783987382732173a653635232a087a38793a2735273917363725371a051a341a0415041503140313270974075a375a154a1a471537143717031) = box27686_5_gram253_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x70627691609196b861a5a675a621862161a59783987382732173a653635232a087a38793a2735273917363725371a051a341a0415041503140313270974075a375a154a1a471537143717031 box27686_5_gram253_run0_eq (box27686_5_gram253_run32_eq)

def box27686_5_gram253 : Tree 12 := .close 38 0x70627691609196b861a5a675a621862161a59783987382732173a653635232a087a38793a2735273917363725371a051a341a0415041503140313270974075a375a154a1a471537143717031
private theorem box27686_5_gram253_checked : box27686_5_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram251_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram253_run (by decide +kernel)

def box27686_5_gram251 : Tree 12 := .split 10 0x984080a384938471a04184a787a375a1a471a371 1 7 (-98805576993545) box27686_5_gram252 box27686_5_gram253
private theorem box27686_5_gram251_checked : box27686_5_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram247_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram251_run box27686_5_gram251_left_eq box27686_5_gram251_right_eq box27686_5_gram252_checked box27686_5_gram253_checked

def box27686_5_gram247 : Tree 12 := .split 11 0x8793987197409741403187a375a39143a37143717031 1 10 (145956960933885) box27686_5_gram248 box27686_5_gram251
private theorem box27686_5_gram247_checked : box27686_5_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram246_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram247_run box27686_5_gram247_left_eq box27686_5_gram247_right_eq box27686_5_gram248_checked box27686_5_gram251_checked

private def box27686_5_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram246_right.bind (run row27686Orientation.signs 1 0x5073))).map Grid.toRows)
private def box27686_5_gram254_run0 : Option (Grid 12) := box27686_5_gram254_run0Rows.map Grid.ofRows
private theorem box27686_5_gram254_run0_eq : (box27686_5_gram246_right.bind (run row27686Orientation.signs 1 0x5073)) = box27686_5_gram254_run0 := by decide +kernel

private theorem box27686_5_gram254_run : box27686_5_gram246_right.bind (run row27686Orientation.signs 1 0x5073) = box27686_5_gram254_run0 :=
  box27686_5_gram254_run0_eq

private def box27686_5_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram254_run0 0 0 1 10 (145956960933885) false).map Grid.toRows)
private def box27686_5_gram254_left : Option (Grid 12) := box27686_5_gram254_leftRows.map Grid.ofRows
private theorem box27686_5_gram254_left_eq : splitChild? row27686Orientation.signs box27686_5_gram254_run0 0 0 1 10 (145956960933885) false = box27686_5_gram254_left := by decide +kernel

private def box27686_5_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram254_run0 0 0 1 10 (145956960933885) true).map Grid.toRows)
private def box27686_5_gram254_right : Option (Grid 12) := box27686_5_gram254_rightRows.map Grid.ofRows
private theorem box27686_5_gram254_right_eq : splitChild? row27686Orientation.signs box27686_5_gram254_run0 0 0 1 10 (145956960933885) true = box27686_5_gram254_right := by decide +kernel

private theorem box27686_5_gram255_run : box27686_5_gram254_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram254_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram254_left

private def box27686_5_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram254_left 0 0 1 7 (-98805576993545) false).map Grid.toRows)
private def box27686_5_gram255_left : Option (Grid 12) := box27686_5_gram255_leftRows.map Grid.ofRows
private theorem box27686_5_gram255_left_eq : splitChild? row27686Orientation.signs box27686_5_gram254_left 0 0 1 7 (-98805576993545) false = box27686_5_gram255_left := by decide +kernel

private def box27686_5_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram254_left 0 0 1 7 (-98805576993545) true).map Grid.toRows)
private def box27686_5_gram255_right : Option (Grid 12) := box27686_5_gram255_rightRows.map Grid.ofRows
private theorem box27686_5_gram255_right_eq : splitChild? row27686Orientation.signs box27686_5_gram254_left 0 0 1 7 (-98805576993545) true = box27686_5_gram255_right := by decide +kernel

private def box27686_5_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram255_left.bind (run row27686Orientation.signs 13 0xa094a9839871a051a341a041974087a3a471a371437197417031))).map Grid.toRows)
private def box27686_5_gram256_run0 : Option (Grid 12) := box27686_5_gram256_run0Rows.map Grid.ofRows
private theorem box27686_5_gram256_run0_eq : (box27686_5_gram255_left.bind (run row27686Orientation.signs 13 0xa094a9839871a051a341a041974087a3a471a371437197417031)) = box27686_5_gram256_run0 := by decide +kernel

private theorem box27686_5_gram256_run : box27686_5_gram255_left.bind (run row27686Orientation.signs 13 0xa094a9839871a051a341a041974087a3a471a371437197417031) = box27686_5_gram256_run0 :=
  box27686_5_gram256_run0_eq

def box27686_5_gram256 : Tree 12 := .close 13 0xa094a9839871a051a341a041974087a3a471a371437197417031
private theorem box27686_5_gram256_checked : box27686_5_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram255_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram256_run (by decide +kernel)

private def box27686_5_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram255_right.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273b781b398b1948793987391738173987132709740b79487a375a1a37197417031))).map Grid.toRows)
private def box27686_5_gram257_run0 : Option (Grid 12) := box27686_5_gram257_run0Rows.map Grid.ofRows
private theorem box27686_5_gram257_run0_eq : (box27686_5_gram255_right.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273b781b398b1948793987391738173987132709740b79487a375a1a37197417031)) = box27686_5_gram257_run0 := by decide +kernel

private theorem box27686_5_gram257_run : box27686_5_gram255_right.bind (run row27686Orientation.signs 21 0x52b6b2a3b573a2735273b781b398b1948793987391738173987132709740b79487a375a1a37197417031) = box27686_5_gram257_run0 :=
  box27686_5_gram257_run0_eq

def box27686_5_gram257 : Tree 12 := .close 21 0x52b6b2a3b573a2735273b781b398b1948793987391738173987132709740b79487a375a1a37197417031
private theorem box27686_5_gram257_checked : box27686_5_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram255_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram257_run (by decide +kernel)

def box27686_5_gram255 : Tree 12 := .split 0 0x0 1 7 (-98805576993545) box27686_5_gram256 box27686_5_gram257
private theorem box27686_5_gram255_checked : box27686_5_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram254_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram255_run box27686_5_gram255_left_eq box27686_5_gram255_right_eq box27686_5_gram256_checked box27686_5_gram257_checked

private def box27686_5_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram254_right.bind (run row27686Orientation.signs 10 0x84a798a387a3a341a94087a175a1a471a051a041))).map Grid.toRows)
private def box27686_5_gram258_run0 : Option (Grid 12) := box27686_5_gram258_run0Rows.map Grid.ofRows
private theorem box27686_5_gram258_run0_eq : (box27686_5_gram254_right.bind (run row27686Orientation.signs 10 0x84a798a387a3a341a94087a175a1a471a051a041)) = box27686_5_gram258_run0 := by decide +kernel

private theorem box27686_5_gram258_run : box27686_5_gram254_right.bind (run row27686Orientation.signs 10 0x84a798a387a3a341a94087a175a1a471a051a041) = box27686_5_gram258_run0 :=
  box27686_5_gram258_run0_eq

private def box27686_5_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram258_run0 0 0 1 7 (-98805576993545) false).map Grid.toRows)
private def box27686_5_gram258_left : Option (Grid 12) := box27686_5_gram258_leftRows.map Grid.ofRows
private theorem box27686_5_gram258_left_eq : splitChild? row27686Orientation.signs box27686_5_gram258_run0 0 0 1 7 (-98805576993545) false = box27686_5_gram258_left := by decide +kernel

private def box27686_5_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram258_run0 0 0 1 7 (-98805576993545) true).map Grid.toRows)
private def box27686_5_gram258_right : Option (Grid 12) := box27686_5_gram258_rightRows.map Grid.ofRows
private theorem box27686_5_gram258_right_eq : splitChild? row27686Orientation.signs box27686_5_gram258_run0 0 0 1 7 (-98805576993545) true = box27686_5_gram258_right := by decide +kernel

private def box27686_5_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram258_left.bind (run row27686Orientation.signs 32 0xb7a3ba73b753b732b3a9b265b783b573b79292a0a9409740b398b79497a392a390a38793a9839873a27352735371a051a3415031403132709840974087a384938073507375a1a4718471a3715371437197417031))).map Grid.toRows)
private def box27686_5_gram259_run0 : Option (Grid 12) := box27686_5_gram259_run0Rows.map Grid.ofRows
private theorem box27686_5_gram259_run0_eq : (box27686_5_gram258_left.bind (run row27686Orientation.signs 32 0xb7a3ba73b753b732b3a9b265b783b573b79292a0a9409740b398b79497a392a390a38793a9839873a27352735371a051a3415031403132709840974087a384938073507375a1a4718471a3715371437197417031)) = box27686_5_gram259_run0 := by decide +kernel

private def box27686_5_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram259_run0.bind (run row27686Orientation.signs 10 0xb7a3ba73b753b732b3a9b265b783b573b79292a0))).map Grid.toRows)
private def box27686_5_gram259_run32 : Option (Grid 12) := box27686_5_gram259_run32Rows.map Grid.ofRows
private theorem box27686_5_gram259_run32_eq : (box27686_5_gram259_run0.bind (run row27686Orientation.signs 10 0xb7a3ba73b753b732b3a9b265b783b573b79292a0)) = box27686_5_gram259_run32 := by decide +kernel

private theorem box27686_5_gram259_run : box27686_5_gram258_left.bind (run row27686Orientation.signs 42 0xb7a3ba73b753b732b3a9b265b783b573b79292a0a9409740b398b79497a392a390a38793a9839873a27352735371a051a3415031403132709840974087a384938073507375a1a4718471a3715371437197417031) = box27686_5_gram259_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb7a3ba73b753b732b3a9b265b783b573b79292a0a9409740b398b79497a392a390a38793a9839873a27352735371a051a3415031403132709840974087a384938073507375a1a4718471a3715371437197417031 box27686_5_gram259_run0_eq (box27686_5_gram259_run32_eq)

def box27686_5_gram259 : Tree 12 := .close 42 0xb7a3ba73b753b732b3a9b265b783b573b79292a0a9409740b398b79497a392a390a38793a9839873a27352735371a051a3415031403132709840974087a384938073507375a1a4718471a3715371437197417031
private theorem box27686_5_gram259_checked : box27686_5_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram258_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram259_run (by decide +kernel)

private def box27686_5_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram258_right.bind (run row27686Orientation.signs 32 0x76a3a6937693967376929672637297627691967192a096b861a590a376a2a0515031a621862161a597a392a3a98398738273a621a94098409740914087a390a387938493a983a27321735371a341a041403132709840974084a761a5a675849380735073914387a175a1a471a3716371437197417031))).map Grid.toRows)
private def box27686_5_gram260_run0 : Option (Grid 12) := box27686_5_gram260_run0Rows.map Grid.ofRows
private theorem box27686_5_gram260_run0_eq : (box27686_5_gram258_right.bind (run row27686Orientation.signs 32 0x76a3a6937693967376929672637297627691967192a096b861a590a376a2a0515031a621862161a597a392a3a98398738273a621a94098409740914087a390a387938493a983a27321735371a341a041403132709840974084a761a5a675849380735073914387a175a1a471a3716371437197417031)) = box27686_5_gram260_run0 := by decide +kernel

private def box27686_5_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram260_run0.bind (run row27686Orientation.signs 27 0x76a3a6937693967376929672637297627691967192a096b861a590a376a2a0515031a621862161a597a392a3a98398738273a621a940))).map Grid.toRows)
private def box27686_5_gram260_run32 : Option (Grid 12) := box27686_5_gram260_run32Rows.map Grid.ofRows
private theorem box27686_5_gram260_run32_eq : (box27686_5_gram260_run0.bind (run row27686Orientation.signs 27 0x76a3a6937693967376929672637297627691967192a096b861a590a376a2a0515031a621862161a597a392a3a98398738273a621a940)) = box27686_5_gram260_run32 := by decide +kernel

private theorem box27686_5_gram260_run : box27686_5_gram258_right.bind (run row27686Orientation.signs 59 0x76a3a6937693967376929672637297627691967192a096b861a590a376a2a0515031a621862161a597a392a3a98398738273a621a94098409740914087a390a387938493a983a27321735371a341a041403132709840974084a761a5a675849380735073914387a175a1a471a3716371437197417031) = box27686_5_gram260_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x76a3a6937693967376929672637297627691967192a096b861a590a376a2a0515031a621862161a597a392a3a98398738273a621a94098409740914087a390a387938493a983a27321735371a341a041403132709840974084a761a5a675849380735073914387a175a1a471a3716371437197417031 box27686_5_gram260_run0_eq (box27686_5_gram260_run32_eq)

def box27686_5_gram260 : Tree 12 := .close 59 0x76a3a6937693967376929672637297627691967192a096b861a590a376a2a0515031a621862161a597a392a3a98398738273a621a94098409740914087a390a387938493a983a27321735371a341a041403132709840974084a761a5a675849380735073914387a175a1a471a3716371437197417031
private theorem box27686_5_gram260_checked : box27686_5_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram258_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram260_run (by decide +kernel)

def box27686_5_gram258 : Tree 12 := .split 10 0x84a798a387a3a341a94087a175a1a471a051a041 1 7 (-98805576993545) box27686_5_gram259 box27686_5_gram260
private theorem box27686_5_gram258_checked : box27686_5_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram254_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram258_run box27686_5_gram258_left_eq box27686_5_gram258_right_eq box27686_5_gram259_checked box27686_5_gram260_checked

def box27686_5_gram254 : Tree 12 := .split 1 0x5073 1 10 (145956960933885) box27686_5_gram255 box27686_5_gram258
private theorem box27686_5_gram254_checked : box27686_5_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram246_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram254_run box27686_5_gram254_left_eq box27686_5_gram254_right_eq box27686_5_gram255_checked box27686_5_gram258_checked

def box27686_5_gram246 : Tree 12 := .split 0 0x0 3 7 (-634304358320) box27686_5_gram247 box27686_5_gram254
private theorem box27686_5_gram246_checked : box27686_5_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram238_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram246_run box27686_5_gram246_left_eq box27686_5_gram246_right_eq box27686_5_gram247_checked box27686_5_gram254_checked

def box27686_5_gram238 : Tree 12 := .split 8 0x914092304031a9749143a47143719741 1 10 (134169114948800) box27686_5_gram239 box27686_5_gram246
theorem box27686_5_gram238_checked : box27686_5_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram237_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram238_run box27686_5_gram238_left_eq box27686_5_gram238_right_eq box27686_5_gram239_checked box27686_5_gram246_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

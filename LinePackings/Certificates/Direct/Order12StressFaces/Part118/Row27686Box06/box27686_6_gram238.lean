module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram237_left.bind (run row27686Orientation.signs 7 0x91404031a9749143a47143719741))).map Grid.toRows)
private def box27686_6_gram238_run0 : Option (Grid 12) := box27686_6_gram238_run0Rows.map Grid.ofRows
private theorem box27686_6_gram238_run0_eq : (box27686_6_gram237_left.bind (run row27686Orientation.signs 7 0x91404031a9749143a47143719741)) = box27686_6_gram238_run0 := by decide +kernel

private theorem box27686_6_gram238_run : box27686_6_gram237_left.bind (run row27686Orientation.signs 7 0x91404031a9749143a47143719741) = box27686_6_gram238_run0 :=
  box27686_6_gram238_run0_eq

private def box27686_6_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram238_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram238_left : Option (Grid 12) := box27686_6_gram238_leftRows.map Grid.ofRows
private theorem box27686_6_gram238_left_eq : splitChild? row27686Orientation.signs box27686_6_gram238_run0 0 0 1 10 (134486167441727) false = box27686_6_gram238_left := by decide +kernel

private def box27686_6_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram238_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram238_right : Option (Grid 12) := box27686_6_gram238_rightRows.map Grid.ofRows
private theorem box27686_6_gram238_right_eq : splitChild? row27686Orientation.signs box27686_6_gram238_run0 0 0 1 10 (134486167441727) true = box27686_6_gram238_right := by decide +kernel

private def box27686_6_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram238_left.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_6_gram239_run0 : Option (Grid 12) := box27686_6_gram239_run0Rows.map Grid.ofRows
private theorem box27686_6_gram239_run0_eq : (box27686_6_gram238_left.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_6_gram239_run0 := by decide +kernel

private theorem box27686_6_gram239_run : box27686_6_gram238_left.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_6_gram239_run0 :=
  box27686_6_gram239_run0_eq

private def box27686_6_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram239_run0 0 0 3 7 (-219439702473) false).map Grid.toRows)
private def box27686_6_gram239_left : Option (Grid 12) := box27686_6_gram239_leftRows.map Grid.ofRows
private theorem box27686_6_gram239_left_eq : splitChild? row27686Orientation.signs box27686_6_gram239_run0 0 0 3 7 (-219439702473) false = box27686_6_gram239_left := by decide +kernel

private def box27686_6_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram239_run0 0 0 3 7 (-219439702473) true).map Grid.toRows)
private def box27686_6_gram239_right : Option (Grid 12) := box27686_6_gram239_rightRows.map Grid.ofRows
private theorem box27686_6_gram239_right_eq : splitChild? row27686Orientation.signs box27686_6_gram239_run0 0 0 3 7 (-219439702473) true = box27686_6_gram239_right := by decide +kernel

private def box27686_6_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram239_left.bind (run row27686Orientation.signs 8 0x974097419140403187a3914343717031))).map Grid.toRows)
private def box27686_6_gram240_run0 : Option (Grid 12) := box27686_6_gram240_run0Rows.map Grid.ofRows
private theorem box27686_6_gram240_run0_eq : (box27686_6_gram239_left.bind (run row27686Orientation.signs 8 0x974097419140403187a3914343717031)) = box27686_6_gram240_run0 := by decide +kernel

private theorem box27686_6_gram240_run : box27686_6_gram239_left.bind (run row27686Orientation.signs 8 0x974097419140403187a3914343717031) = box27686_6_gram240_run0 :=
  box27686_6_gram240_run0_eq

private def box27686_6_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram240_run0 0 0 1 7 (-99188796756202) false).map Grid.toRows)
private def box27686_6_gram240_left : Option (Grid 12) := box27686_6_gram240_leftRows.map Grid.ofRows
private theorem box27686_6_gram240_left_eq : splitChild? row27686Orientation.signs box27686_6_gram240_run0 0 0 1 7 (-99188796756202) false = box27686_6_gram240_left := by decide +kernel

private def box27686_6_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram240_run0 0 0 1 7 (-99188796756202) true).map Grid.toRows)
private def box27686_6_gram240_right : Option (Grid 12) := box27686_6_gram240_rightRows.map Grid.ofRows
private theorem box27686_6_gram240_right_eq : splitChild? row27686Orientation.signs box27686_6_gram240_run0 0 0 1 7 (-99188796756202) true = box27686_6_gram240_right := by decide +kernel

private def box27686_6_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram240_left.bind (run row27686Orientation.signs 15 0xa094a0848493a983987380738091987187a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_6_gram241_run0 : Option (Grid 12) := box27686_6_gram241_run0Rows.map Grid.ofRows
private theorem box27686_6_gram241_run0_eq : (box27686_6_gram240_left.bind (run row27686Orientation.signs 15 0xa094a0848493a983987380738091987187a3a0739143a471a37143717031)) = box27686_6_gram241_run0 := by decide +kernel

private theorem box27686_6_gram241_run : box27686_6_gram240_left.bind (run row27686Orientation.signs 15 0xa094a0848493a983987380738091987187a3a0739143a471a37143717031) = box27686_6_gram241_run0 :=
  box27686_6_gram241_run0_eq

def box27686_6_gram241 : Tree 12 := .close 15 0xa094a0848493a983987380738091987187a3a0739143a471a37143717031
private theorem box27686_6_gram241_checked : box27686_6_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram240_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram241_run (by decide +kernel)

private def box27686_6_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram240_right.bind (run row27686Orientation.signs 32 0xa084a083807387a180918471a3717031a490a940914073a8a094917487938493a98397839083987381738073809198718741a0414031974084a787a3879384939143a0729871a471a37143717031))).map Grid.toRows)
private def box27686_6_gram242_run0 : Option (Grid 12) := box27686_6_gram242_run0Rows.map Grid.ofRows
private theorem box27686_6_gram242_run0_eq : (box27686_6_gram240_right.bind (run row27686Orientation.signs 32 0xa084a083807387a180918471a3717031a490a940914073a8a094917487938493a98397839083987381738073809198718741a0414031974084a787a3879384939143a0729871a471a37143717031)) = box27686_6_gram242_run0 := by decide +kernel

private def box27686_6_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram242_run0.bind (run row27686Orientation.signs 7 0xa084a083807387a180918471a371))).map Grid.toRows)
private def box27686_6_gram242_run32 : Option (Grid 12) := box27686_6_gram242_run32Rows.map Grid.ofRows
private theorem box27686_6_gram242_run32_eq : (box27686_6_gram242_run0.bind (run row27686Orientation.signs 7 0xa084a083807387a180918471a371)) = box27686_6_gram242_run32 := by decide +kernel

private theorem box27686_6_gram242_run : box27686_6_gram240_right.bind (run row27686Orientation.signs 39 0xa084a083807387a180918471a3717031a490a940914073a8a094917487938493a98397839083987381738073809198718741a0414031974084a787a3879384939143a0729871a471a37143717031) = box27686_6_gram242_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa084a083807387a180918471a3717031a490a940914073a8a094917487938493a98397839083987381738073809198718741a0414031974084a787a3879384939143a0729871a471a37143717031 box27686_6_gram242_run0_eq (box27686_6_gram242_run32_eq)

def box27686_6_gram242 : Tree 12 := .close 39 0xa084a083807387a180918471a3717031a490a940914073a8a094917487938493a98397839083987381738073809198718741a0414031974084a787a3879384939143a0729871a471a37143717031
private theorem box27686_6_gram242_checked : box27686_6_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram240_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram242_run (by decide +kernel)

def box27686_6_gram240 : Tree 12 := .split 8 0x974097419140403187a3914343717031 1 7 (-99188796756202) box27686_6_gram241 box27686_6_gram242
private theorem box27686_6_gram240_checked : box27686_6_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram239_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram240_run box27686_6_gram240_left_eq box27686_6_gram240_right_eq box27686_6_gram241_checked box27686_6_gram242_checked

private def box27686_6_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram239_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_6_gram243_run0 : Option (Grid 12) := box27686_6_gram243_run0Rows.map Grid.ofRows
private theorem box27686_6_gram243_run0_eq : (box27686_6_gram239_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_6_gram243_run0 := by decide +kernel

private theorem box27686_6_gram243_run : box27686_6_gram239_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_6_gram243_run0 :=
  box27686_6_gram243_run0_eq

private def box27686_6_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram243_run0 0 0 1 7 (-99188796756202) false).map Grid.toRows)
private def box27686_6_gram243_left : Option (Grid 12) := box27686_6_gram243_leftRows.map Grid.ofRows
private theorem box27686_6_gram243_left_eq : splitChild? row27686Orientation.signs box27686_6_gram243_run0 0 0 1 7 (-99188796756202) false = box27686_6_gram243_left := by decide +kernel

private def box27686_6_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram243_run0 0 0 1 7 (-99188796756202) true).map Grid.toRows)
private def box27686_6_gram243_right : Option (Grid 12) := box27686_6_gram243_rightRows.map Grid.ofRows
private theorem box27686_6_gram243_right_eq : splitChild? row27686Orientation.signs box27686_6_gram243_run0 0 0 1 7 (-99188796756202) true = box27686_6_gram243_right := by decide +kernel

private def box27686_6_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram243_left.bind (run row27686Orientation.signs 18 0xa094a0848493a9838073809198718471974087a38473a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_6_gram244_run0 : Option (Grid 12) := box27686_6_gram244_run0Rows.map Grid.ofRows
private theorem box27686_6_gram244_run0_eq : (box27686_6_gram243_left.bind (run row27686Orientation.signs 18 0xa094a0848493a9838073809198718471974087a38473a0739143a471a371437197417031)) = box27686_6_gram244_run0 := by decide +kernel

private theorem box27686_6_gram244_run : box27686_6_gram243_left.bind (run row27686Orientation.signs 18 0xa094a0848493a9838073809198718471974087a38473a0739143a471a371437197417031) = box27686_6_gram244_run0 :=
  box27686_6_gram244_run0_eq

def box27686_6_gram244 : Tree 12 := .close 18 0xa094a0848493a9838073809198718471974087a38473a0739143a471a371437197417031
private theorem box27686_6_gram244_checked : box27686_6_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram243_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram244_run (by decide +kernel)

private def box27686_6_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram243_right.bind (run row27686Orientation.signs 29 0xa0848493a0838091431040a8a09880a7a094917487938493a983978398738073987184714031a940974087a38473a073a471a371437197417031))).map Grid.toRows)
private def box27686_6_gram245_run0 : Option (Grid 12) := box27686_6_gram245_run0Rows.map Grid.ofRows
private theorem box27686_6_gram245_run0_eq : (box27686_6_gram243_right.bind (run row27686Orientation.signs 29 0xa0848493a0838091431040a8a09880a7a094917487938493a983978398738073987184714031a940974087a38473a073a471a371437197417031)) = box27686_6_gram245_run0 := by decide +kernel

private theorem box27686_6_gram245_run : box27686_6_gram243_right.bind (run row27686Orientation.signs 29 0xa0848493a0838091431040a8a09880a7a094917487938493a983978398738073987184714031a940974087a38473a073a471a371437197417031) = box27686_6_gram245_run0 :=
  box27686_6_gram245_run0_eq

def box27686_6_gram245 : Tree 12 := .close 29 0xa0848493a0838091431040a8a09880a7a094917487938493a983978398738073987184714031a940974087a38473a073a471a371437197417031
private theorem box27686_6_gram245_checked : box27686_6_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram243_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram245_run (by decide +kernel)

def box27686_6_gram243 : Tree 12 := .split 2 0x87a3a371 1 7 (-99188796756202) box27686_6_gram244 box27686_6_gram245
private theorem box27686_6_gram243_checked : box27686_6_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram239_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram243_run box27686_6_gram243_left_eq box27686_6_gram243_right_eq box27686_6_gram244_checked box27686_6_gram245_checked

def box27686_6_gram239 : Tree 12 := .split 2 0xa341a471 3 7 (-219439702473) box27686_6_gram240 box27686_6_gram243
private theorem box27686_6_gram239_checked : box27686_6_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram238_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram239_run box27686_6_gram239_left_eq box27686_6_gram239_right_eq box27686_6_gram240_checked box27686_6_gram243_checked

private theorem box27686_6_gram246_run : box27686_6_gram238_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram238_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram238_right

private def box27686_6_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram238_right 0 0 3 7 (-219439702473) false).map Grid.toRows)
private def box27686_6_gram246_left : Option (Grid 12) := box27686_6_gram246_leftRows.map Grid.ofRows
private theorem box27686_6_gram246_left_eq : splitChild? row27686Orientation.signs box27686_6_gram238_right 0 0 3 7 (-219439702473) false = box27686_6_gram246_left := by decide +kernel

private def box27686_6_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram238_right 0 0 3 7 (-219439702473) true).map Grid.toRows)
private def box27686_6_gram246_right : Option (Grid 12) := box27686_6_gram246_rightRows.map Grid.ofRows
private theorem box27686_6_gram246_right_eq : splitChild? row27686Orientation.signs box27686_6_gram238_right 0 0 3 7 (-219439702473) true = box27686_6_gram246_right := by decide +kernel

private def box27686_6_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram246_left.bind (run row27686Orientation.signs 3 0x974187a3a371))).map Grid.toRows)
private def box27686_6_gram247_run0 : Option (Grid 12) := box27686_6_gram247_run0Rows.map Grid.ofRows
private theorem box27686_6_gram247_run0_eq : (box27686_6_gram246_left.bind (run row27686Orientation.signs 3 0x974187a3a371)) = box27686_6_gram247_run0 := by decide +kernel

private theorem box27686_6_gram247_run : box27686_6_gram246_left.bind (run row27686Orientation.signs 3 0x974187a3a371) = box27686_6_gram247_run0 :=
  box27686_6_gram247_run0_eq

private def box27686_6_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram247_run0 0 0 1 7 (-99188796756202) false).map Grid.toRows)
private def box27686_6_gram247_left : Option (Grid 12) := box27686_6_gram247_leftRows.map Grid.ofRows
private theorem box27686_6_gram247_left_eq : splitChild? row27686Orientation.signs box27686_6_gram247_run0 0 0 1 7 (-99188796756202) false = box27686_6_gram247_left := by decide +kernel

private def box27686_6_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram247_run0 0 0 1 7 (-99188796756202) true).map Grid.toRows)
private def box27686_6_gram247_right : Option (Grid 12) := box27686_6_gram247_rightRows.map Grid.ofRows
private theorem box27686_6_gram247_right_eq : splitChild? row27686Orientation.signs box27686_6_gram247_run0 0 0 1 7 (-99188796756202) true = box27686_6_gram247_right := by decide +kernel

private def box27686_6_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram247_left.bind (run row27686Orientation.signs 29 0xb794a9409740b78390838091b3988793987391735371a051974075a38493807350739871537140313270974087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_6_gram248_run0 : Option (Grid 12) := box27686_6_gram248_run0Rows.map Grid.ofRows
private theorem box27686_6_gram248_run0_eq : (box27686_6_gram247_left.bind (run row27686Orientation.signs 29 0xb794a9409740b78390838091b3988793987391735371a051974075a38493807350739871537140313270974087a3914375a1a471a37143717031)) = box27686_6_gram248_run0 := by decide +kernel

private theorem box27686_6_gram248_run : box27686_6_gram247_left.bind (run row27686Orientation.signs 29 0xb794a9409740b78390838091b3988793987391735371a051974075a38493807350739871537140313270974087a3914375a1a471a37143717031) = box27686_6_gram248_run0 :=
  box27686_6_gram248_run0_eq

private def box27686_6_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram248_run0 0 0 1 10 (146251957670235) false).map Grid.toRows)
private def box27686_6_gram248_left : Option (Grid 12) := box27686_6_gram248_leftRows.map Grid.ofRows
private theorem box27686_6_gram248_left_eq : splitChild? row27686Orientation.signs box27686_6_gram248_run0 0 0 1 10 (146251957670235) false = box27686_6_gram248_left := by decide +kernel

private def box27686_6_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram248_run0 0 0 1 10 (146251957670235) true).map Grid.toRows)
private def box27686_6_gram248_right : Option (Grid 12) := box27686_6_gram248_rightRows.map Grid.ofRows
private theorem box27686_6_gram248_right_eq : splitChild? row27686Orientation.signs box27686_6_gram248_run0 0 0 1 10 (146251957670235) true = box27686_6_gram248_right := by decide +kernel

private def box27686_6_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram248_left.bind (run row27686Orientation.signs 12 0x807387a17031813073a880a7a09480a3a983a471a371a041))).map Grid.toRows)
private def box27686_6_gram249_run0 : Option (Grid 12) := box27686_6_gram249_run0Rows.map Grid.ofRows
private theorem box27686_6_gram249_run0_eq : (box27686_6_gram248_left.bind (run row27686Orientation.signs 12 0x807387a17031813073a880a7a09480a3a983a471a371a041)) = box27686_6_gram249_run0 := by decide +kernel

private theorem box27686_6_gram249_run : box27686_6_gram248_left.bind (run row27686Orientation.signs 12 0x807387a17031813073a880a7a09480a3a983a471a371a041) = box27686_6_gram249_run0 :=
  box27686_6_gram249_run0_eq

def box27686_6_gram249 : Tree 12 := .close 12 0x807387a17031813073a880a7a09480a3a983a471a371a041
private theorem box27686_6_gram249_checked : box27686_6_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram248_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram249_run (by decide +kernel)

private def box27686_6_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram248_right.bind (run row27686Orientation.signs 32 0xb253b562b532b3a9a9b8b2a8b265b584ba93b493a98385738273ba328571a341a94084a7b375b265b79497a387a3a983b573a273527375a154a1a471a371a051))).map Grid.toRows)
private def box27686_6_gram250_run0 : Option (Grid 12) := box27686_6_gram250_run0Rows.map Grid.ofRows
private theorem box27686_6_gram250_run0_eq : (box27686_6_gram248_right.bind (run row27686Orientation.signs 32 0xb253b562b532b3a9a9b8b2a8b265b584ba93b493a98385738273ba328571a341a94084a7b375b265b79497a387a3a983b573a273527375a154a1a471a371a051)) = box27686_6_gram250_run0 := by decide +kernel

private theorem box27686_6_gram250_run : box27686_6_gram248_right.bind (run row27686Orientation.signs 32 0xb253b562b532b3a9a9b8b2a8b265b584ba93b493a98385738273ba328571a341a94084a7b375b265b79497a387a3a983b573a273527375a154a1a471a371a051) = box27686_6_gram250_run0 :=
  box27686_6_gram250_run0_eq

def box27686_6_gram250 : Tree 12 := .close 32 0xb253b562b532b3a9a9b8b2a8b265b584ba93b493a98385738273ba328571a341a94084a7b375b265b79497a387a3a983b573a273527375a154a1a471a371a051
private theorem box27686_6_gram250_checked : box27686_6_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram248_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram250_run (by decide +kernel)

def box27686_6_gram248 : Tree 12 := .split 29 0xb794a9409740b78390838091b3988793987391735371a051974075a38493807350739871537140313270974087a3914375a1a471a37143717031 1 10 (146251957670235) box27686_6_gram249 box27686_6_gram250
private theorem box27686_6_gram248_checked : box27686_6_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram247_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram248_run box27686_6_gram248_left_eq box27686_6_gram248_right_eq box27686_6_gram249_checked box27686_6_gram250_checked

private def box27686_6_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram247_right.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58273a621a9409740914061a587939283908398739173a6536352a05180415041503197406320849352736052547153715041984075a38493a27352732173807398718471503140313270974087a3847375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_6_gram251_run0 : Option (Grid 12) := box27686_6_gram251_run0Rows.map Grid.ofRows
private theorem box27686_6_gram251_run0_eq : (box27686_6_gram247_right.bind (run row27686Orientation.signs 32 0x61a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58273a621a9409740914061a587939283908398739173a6536352a05180415041503197406320849352736052547153715041984075a38493a27352732173807398718471503140313270974087a3847375a1a471a3716371537143717031)) = box27686_6_gram251_run0 := by decide +kernel

private def box27686_6_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram251_run0.bind (run row27686Orientation.signs 31 0x61a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58273a621a9409740914061a587939283908398739173a6536352a0518041))).map Grid.toRows)
private def box27686_6_gram251_run32 : Option (Grid 12) := box27686_6_gram251_run32Rows.map Grid.ofRows
private theorem box27686_6_gram251_run32_eq : (box27686_6_gram251_run0.bind (run row27686Orientation.signs 31 0x61a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58273a621a9409740914061a587939283908398739173a6536352a0518041)) = box27686_6_gram251_run32 := by decide +kernel

private theorem box27686_6_gram251_run : box27686_6_gram247_right.bind (run row27686Orientation.signs 63 0x61a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58273a621a9409740914061a587939283908398739173a6536352a05180415041503197406320849352736052547153715041984075a38493a27352732173807398718471503140313270974087a3847375a1a471a3716371537143717031) = box27686_6_gram251_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x61a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58273a621a9409740914061a587939283908398739173a6536352a05180415041503197406320849352736052547153715041984075a38493a27352732173807398718471503140313270974087a3847375a1a471a3716371537143717031 box27686_6_gram251_run0_eq (box27686_6_gram251_run32_eq)

private def box27686_6_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram251_run32 0 0 1 10 (146251957670235) false).map Grid.toRows)
private def box27686_6_gram251_left : Option (Grid 12) := box27686_6_gram251_leftRows.map Grid.ofRows
private theorem box27686_6_gram251_left_eq : splitChild? row27686Orientation.signs box27686_6_gram251_run32 0 0 1 10 (146251957670235) false = box27686_6_gram251_left := by decide +kernel

private def box27686_6_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram251_run32 0 0 1 10 (146251957670235) true).map Grid.toRows)
private def box27686_6_gram251_right : Option (Grid 12) := box27686_6_gram251_rightRows.map Grid.ofRows
private theorem box27686_6_gram251_right_eq : splitChild? row27686Orientation.signs box27686_6_gram251_run32 0 0 1 10 (146251957670235) true = box27686_6_gram251_right := by decide +kernel

private def box27686_6_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram251_left.bind (run row27686Orientation.signs 16 0x769396737692967263727691967196b861a5917497a392a3a983a371a6218621))).map Grid.toRows)
private def box27686_6_gram252_run0 : Option (Grid 12) := box27686_6_gram252_run0Rows.map Grid.ofRows
private theorem box27686_6_gram252_run0_eq : (box27686_6_gram251_left.bind (run row27686Orientation.signs 16 0x769396737692967263727691967196b861a5917497a392a3a983a371a6218621)) = box27686_6_gram252_run0 := by decide +kernel

private theorem box27686_6_gram252_run : box27686_6_gram251_left.bind (run row27686Orientation.signs 16 0x769396737692967263727691967196b861a5917497a392a3a983a371a6218621) = box27686_6_gram252_run0 :=
  box27686_6_gram252_run0_eq

def box27686_6_gram252 : Tree 12 := .close 16 0x769396737692967263727691967196b861a5917497a392a3a983a371a6218621
private theorem box27686_6_gram252_checked : box27686_6_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram251_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram252_run (by decide +kernel)

private def box27686_6_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram251_right.bind (run row27686Orientation.signs 32 0x9762769192619140961096b861a5a67592a3a9839783908398732173807360727691a621862132a0a94086b996b861a5a67587a3a27375a19671a371a051a041a6218621))).map Grid.toRows)
private def box27686_6_gram253_run0 : Option (Grid 12) := box27686_6_gram253_run0Rows.map Grid.ofRows
private theorem box27686_6_gram253_run0_eq : (box27686_6_gram251_right.bind (run row27686Orientation.signs 32 0x9762769192619140961096b861a5a67592a3a9839783908398732173807360727691a621862132a0a94086b996b861a5a67587a3a27375a19671a371a051a041a6218621)) = box27686_6_gram253_run0 := by decide +kernel

private def box27686_6_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram253_run0.bind (run row27686Orientation.signs 2 0x97627691))).map Grid.toRows)
private def box27686_6_gram253_run32 : Option (Grid 12) := box27686_6_gram253_run32Rows.map Grid.ofRows
private theorem box27686_6_gram253_run32_eq : (box27686_6_gram253_run0.bind (run row27686Orientation.signs 2 0x97627691)) = box27686_6_gram253_run32 := by decide +kernel

private theorem box27686_6_gram253_run : box27686_6_gram251_right.bind (run row27686Orientation.signs 34 0x9762769192619140961096b861a5a67592a3a9839783908398732173807360727691a621862132a0a94086b996b861a5a67587a3a27375a19671a371a051a041a6218621) = box27686_6_gram253_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x9762769192619140961096b861a5a67592a3a9839783908398732173807360727691a621862132a0a94086b996b861a5a67587a3a27375a19671a371a051a041a6218621 box27686_6_gram253_run0_eq (box27686_6_gram253_run32_eq)

def box27686_6_gram253 : Tree 12 := .close 34 0x9762769192619140961096b861a5a67592a3a9839783908398732173807360727691a621862132a0a94086b996b861a5a67587a3a27375a19671a371a051a041a6218621
private theorem box27686_6_gram253_checked : box27686_6_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram251_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram253_run (by decide +kernel)

def box27686_6_gram251 : Tree 12 := .split 63 0x61a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a58273a621a9409740914061a587939283908398739173a6536352a05180415041503197406320849352736052547153715041984075a38493a27352732173807398718471503140313270974087a3847375a1a471a3716371537143717031 1 10 (146251957670235) box27686_6_gram252 box27686_6_gram253
private theorem box27686_6_gram251_checked : box27686_6_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram247_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram251_run box27686_6_gram251_left_eq box27686_6_gram251_right_eq box27686_6_gram252_checked box27686_6_gram253_checked

def box27686_6_gram247 : Tree 12 := .split 3 0x974187a3a371 1 7 (-99188796756202) box27686_6_gram248 box27686_6_gram251
private theorem box27686_6_gram247_checked : box27686_6_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram246_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram247_run box27686_6_gram247_left_eq box27686_6_gram247_right_eq box27686_6_gram248_checked box27686_6_gram251_checked

private theorem box27686_6_gram254_run : box27686_6_gram246_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram246_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram246_right

private def box27686_6_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram246_right 0 0 1 7 (-99188796756202) false).map Grid.toRows)
private def box27686_6_gram254_left : Option (Grid 12) := box27686_6_gram254_leftRows.map Grid.ofRows
private theorem box27686_6_gram254_left_eq : splitChild? row27686Orientation.signs box27686_6_gram246_right 0 0 1 7 (-99188796756202) false = box27686_6_gram254_left := by decide +kernel

private def box27686_6_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram246_right 0 0 1 7 (-99188796756202) true).map Grid.toRows)
private def box27686_6_gram254_right : Option (Grid 12) := box27686_6_gram254_rightRows.map Grid.ofRows
private theorem box27686_6_gram254_right_eq : splitChild? row27686Orientation.signs box27686_6_gram246_right 0 0 1 7 (-99188796756202) true = box27686_6_gram254_right := by decide +kernel

private def box27686_6_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram254_left.bind (run row27686Orientation.signs 24 0xb783a940b39887939873a0519840974084a787938493927380735073987140313270974087a3a471a371437197417031))).map Grid.toRows)
private def box27686_6_gram255_run0 : Option (Grid 12) := box27686_6_gram255_run0Rows.map Grid.ofRows
private theorem box27686_6_gram255_run0_eq : (box27686_6_gram254_left.bind (run row27686Orientation.signs 24 0xb783a940b39887939873a0519840974084a787938493927380735073987140313270974087a3a471a371437197417031)) = box27686_6_gram255_run0 := by decide +kernel

private theorem box27686_6_gram255_run : box27686_6_gram254_left.bind (run row27686Orientation.signs 24 0xb783a940b39887939873a0519840974084a787938493927380735073987140313270974087a3a471a371437197417031) = box27686_6_gram255_run0 :=
  box27686_6_gram255_run0_eq

private def box27686_6_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram255_run0 0 0 1 10 (146251957670235) false).map Grid.toRows)
private def box27686_6_gram255_left : Option (Grid 12) := box27686_6_gram255_leftRows.map Grid.ofRows
private theorem box27686_6_gram255_left_eq : splitChild? row27686Orientation.signs box27686_6_gram255_run0 0 0 1 10 (146251957670235) false = box27686_6_gram255_left := by decide +kernel

private def box27686_6_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram255_run0 0 0 1 10 (146251957670235) true).map Grid.toRows)
private def box27686_6_gram255_right : Option (Grid 12) := box27686_6_gram255_rightRows.map Grid.ofRows
private theorem box27686_6_gram255_right_eq : splitChild? row27686Orientation.signs box27686_6_gram255_run0 0 0 1 10 (146251957670235) true = box27686_6_gram255_right := by decide +kernel

private def box27686_6_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram255_left.bind (run row27686Orientation.signs 8 0x30a7a387a09487a3a983a471a371a341))).map Grid.toRows)
private def box27686_6_gram256_run0 : Option (Grid 12) := box27686_6_gram256_run0Rows.map Grid.ofRows
private theorem box27686_6_gram256_run0_eq : (box27686_6_gram255_left.bind (run row27686Orientation.signs 8 0x30a7a387a09487a3a983a471a371a341)) = box27686_6_gram256_run0 := by decide +kernel

private theorem box27686_6_gram256_run : box27686_6_gram255_left.bind (run row27686Orientation.signs 8 0x30a7a387a09487a3a983a471a371a341) = box27686_6_gram256_run0 :=
  box27686_6_gram256_run0_eq

def box27686_6_gram256 : Tree 12 := .close 8 0x30a7a387a09487a3a983a471a371a341
private theorem box27686_6_gram256_checked : box27686_6_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram255_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram256_run (by decide +kernel)

private def box27686_6_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram255_right.bind (run row27686Orientation.signs 32 0xb253b562b532b3a9a9b8b2a852b6b375b265b2a3b5738273b792ba3292a0a940b398b265b79497a387a392a390a3a9839873b573a27352735371a341a041a9409740b79497a387a390a3a98375a1a471a371a051a041))).map Grid.toRows)
private def box27686_6_gram257_run0 : Option (Grid 12) := box27686_6_gram257_run0Rows.map Grid.ofRows
private theorem box27686_6_gram257_run0_eq : (box27686_6_gram255_right.bind (run row27686Orientation.signs 32 0xb253b562b532b3a9a9b8b2a852b6b375b265b2a3b5738273b792ba3292a0a940b398b265b79497a387a392a390a3a9839873b573a27352735371a341a041a9409740b79497a387a390a3a98375a1a471a371a051a041)) = box27686_6_gram257_run0 := by decide +kernel

private def box27686_6_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram257_run0.bind (run row27686Orientation.signs 11 0xb253b562b532b3a9a9b8b2a852b6b375b265b2a3b573))).map Grid.toRows)
private def box27686_6_gram257_run32 : Option (Grid 12) := box27686_6_gram257_run32Rows.map Grid.ofRows
private theorem box27686_6_gram257_run32_eq : (box27686_6_gram257_run0.bind (run row27686Orientation.signs 11 0xb253b562b532b3a9a9b8b2a852b6b375b265b2a3b573)) = box27686_6_gram257_run32 := by decide +kernel

private theorem box27686_6_gram257_run : box27686_6_gram255_right.bind (run row27686Orientation.signs 43 0xb253b562b532b3a9a9b8b2a852b6b375b265b2a3b5738273b792ba3292a0a940b398b265b79497a387a392a390a3a9839873b573a27352735371a341a041a9409740b79497a387a390a3a98375a1a471a371a051a041) = box27686_6_gram257_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb253b562b532b3a9a9b8b2a852b6b375b265b2a3b5738273b792ba3292a0a940b398b265b79497a387a392a390a3a9839873b573a27352735371a341a041a9409740b79497a387a390a3a98375a1a471a371a051a041 box27686_6_gram257_run0_eq (box27686_6_gram257_run32_eq)

def box27686_6_gram257 : Tree 12 := .close 43 0xb253b562b532b3a9a9b8b2a852b6b375b265b2a3b5738273b792ba3292a0a940b398b265b79497a387a392a390a3a9839873b573a27352735371a341a041a9409740b79497a387a390a3a98375a1a471a371a051a041
private theorem box27686_6_gram257_checked : box27686_6_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram255_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram257_run (by decide +kernel)

def box27686_6_gram255 : Tree 12 := .split 24 0xb783a940b39887939873a0519840974084a787938493927380735073987140313270974087a3a471a371437197417031 1 10 (146251957670235) box27686_6_gram256 box27686_6_gram257
private theorem box27686_6_gram255_checked : box27686_6_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram254_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram255_run box27686_6_gram255_left_eq box27686_6_gram255_right_eq box27686_6_gram256_checked box27686_6_gram257_checked

private def box27686_6_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram254_right.bind (run row27686Orientation.signs 18 0x8793984084a78793849321738073987140313270974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_6_gram258_run0 : Option (Grid 12) := box27686_6_gram258_run0Rows.map Grid.ofRows
private theorem box27686_6_gram258_run0_eq : (box27686_6_gram254_right.bind (run row27686Orientation.signs 18 0x8793984084a78793849321738073987140313270974087a39143a471a371437197417031)) = box27686_6_gram258_run0 := by decide +kernel

private theorem box27686_6_gram258_run : box27686_6_gram254_right.bind (run row27686Orientation.signs 18 0x8793984084a78793849321738073987140313270974087a39143a471a371437197417031) = box27686_6_gram258_run0 :=
  box27686_6_gram258_run0_eq

private def box27686_6_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram258_run0 0 0 1 10 (146251957670235) false).map Grid.toRows)
private def box27686_6_gram258_left : Option (Grid 12) := box27686_6_gram258_leftRows.map Grid.ofRows
private theorem box27686_6_gram258_left_eq : splitChild? row27686Orientation.signs box27686_6_gram258_run0 0 0 1 10 (146251957670235) false = box27686_6_gram258_left := by decide +kernel

private def box27686_6_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram258_run0 0 0 1 10 (146251957670235) true).map Grid.toRows)
private def box27686_6_gram258_right : Option (Grid 12) := box27686_6_gram258_rightRows.map Grid.ofRows
private theorem box27686_6_gram258_right_eq : splitChild? row27686Orientation.signs box27686_6_gram258_run0 0 0 1 10 (146251957670235) true = box27686_6_gram258_right := by decide +kernel

private def box27686_6_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram258_left.bind (run row27686Orientation.signs 12 0x52b6b2a3b573b398b794b7839873a27387a3527375a1a371))).map Grid.toRows)
private def box27686_6_gram259_run0 : Option (Grid 12) := box27686_6_gram259_run0Rows.map Grid.ofRows
private theorem box27686_6_gram259_run0_eq : (box27686_6_gram258_left.bind (run row27686Orientation.signs 12 0x52b6b2a3b573b398b794b7839873a27387a3527375a1a371)) = box27686_6_gram259_run0 := by decide +kernel

private theorem box27686_6_gram259_run : box27686_6_gram258_left.bind (run row27686Orientation.signs 12 0x52b6b2a3b573b398b794b7839873a27387a3527375a1a371) = box27686_6_gram259_run0 :=
  box27686_6_gram259_run0_eq

def box27686_6_gram259 : Tree 12 := .close 12 0x52b6b2a3b573b398b794b7839873a27387a3527375a1a371
private theorem box27686_6_gram259_checked : box27686_6_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram258_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram259_run (by decide +kernel)

private def box27686_6_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram258_right.bind (run row27686Orientation.signs 30 0x869196819861862186b996b898b661a598739671a651a6218621974061a59783827376a2a62161a587a3a273a341a62161a5a675a27375a1a471a371))).map Grid.toRows)
private def box27686_6_gram260_run0 : Option (Grid 12) := box27686_6_gram260_run0Rows.map Grid.ofRows
private theorem box27686_6_gram260_run0_eq : (box27686_6_gram258_right.bind (run row27686Orientation.signs 30 0x869196819861862186b996b898b661a598739671a651a6218621974061a59783827376a2a62161a587a3a273a341a62161a5a675a27375a1a471a371)) = box27686_6_gram260_run0 := by decide +kernel

private theorem box27686_6_gram260_run : box27686_6_gram258_right.bind (run row27686Orientation.signs 30 0x869196819861862186b996b898b661a598739671a651a6218621974061a59783827376a2a62161a587a3a273a341a62161a5a675a27375a1a471a371) = box27686_6_gram260_run0 :=
  box27686_6_gram260_run0_eq

def box27686_6_gram260 : Tree 12 := .close 30 0x869196819861862186b996b898b661a598739671a651a6218621974061a59783827376a2a62161a587a3a273a341a62161a5a675a27375a1a471a371
private theorem box27686_6_gram260_checked : box27686_6_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram258_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram260_run (by decide +kernel)

def box27686_6_gram258 : Tree 12 := .split 18 0x8793984084a78793849321738073987140313270974087a39143a471a371437197417031 1 10 (146251957670235) box27686_6_gram259 box27686_6_gram260
private theorem box27686_6_gram258_checked : box27686_6_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram254_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram258_run box27686_6_gram258_left_eq box27686_6_gram258_right_eq box27686_6_gram259_checked box27686_6_gram260_checked

def box27686_6_gram254 : Tree 12 := .split 0 0x0 1 7 (-99188796756202) box27686_6_gram255 box27686_6_gram258
private theorem box27686_6_gram254_checked : box27686_6_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram246_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram254_run box27686_6_gram254_left_eq box27686_6_gram254_right_eq box27686_6_gram255_checked box27686_6_gram258_checked

def box27686_6_gram246 : Tree 12 := .split 0 0x0 3 7 (-219439702473) box27686_6_gram247 box27686_6_gram254
private theorem box27686_6_gram246_checked : box27686_6_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram238_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram246_run box27686_6_gram246_left_eq box27686_6_gram246_right_eq box27686_6_gram247_checked box27686_6_gram254_checked

def box27686_6_gram238 : Tree 12 := .split 7 0x91404031a9749143a47143719741 1 10 (134486167441727) box27686_6_gram239 box27686_6_gram246
theorem box27686_6_gram238_checked : box27686_6_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram237_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram238_run box27686_6_gram238_left_eq box27686_6_gram238_right_eq box27686_6_gram239_checked box27686_6_gram246_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

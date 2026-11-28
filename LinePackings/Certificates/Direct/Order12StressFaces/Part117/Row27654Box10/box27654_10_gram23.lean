module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box10.Bounds

/-! # Gram checks for row 27654 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram1_right.bind (run row27654Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27654_10_gram23_run0 : Option (Grid 12) := box27654_10_gram23_run0Rows.map Grid.ofRows
private theorem box27654_10_gram23_run0_eq : (box27654_10_gram1_right.bind (run row27654Orientation.signs 2 0x95415471)) = box27654_10_gram23_run0 := by decide +kernel

private theorem box27654_10_gram23_run : box27654_10_gram1_right.bind (run row27654Orientation.signs 2 0x95415471) = box27654_10_gram23_run0 :=
  box27654_10_gram23_run0_eq

private def box27654_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram23_run0 0 0 0 7 (74336069449233) false).map Grid.toRows)
private def box27654_10_gram23_left : Option (Grid 12) := box27654_10_gram23_leftRows.map Grid.ofRows
private theorem box27654_10_gram23_left_eq : splitChild? row27654Orientation.signs box27654_10_gram23_run0 0 0 0 7 (74336069449233) false = box27654_10_gram23_left := by decide +kernel

private def box27654_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram23_run0 0 0 0 7 (74336069449233) true).map Grid.toRows)
private def box27654_10_gram23_right : Option (Grid 12) := box27654_10_gram23_rightRows.map Grid.ofRows
private theorem box27654_10_gram23_right_eq : splitChild? row27654Orientation.signs box27654_10_gram23_run0 0 0 0 7 (74336069449233) true = box27654_10_gram23_right := by decide +kernel

private def box27654_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram23_left.bind (run row27654Orientation.signs 13 0x874184907180847081709830872080718720871084b780728720))).map Grid.toRows)
private def box27654_10_gram24_run0 : Option (Grid 12) := box27654_10_gram24_run0Rows.map Grid.ofRows
private theorem box27654_10_gram24_run0_eq : (box27654_10_gram23_left.bind (run row27654Orientation.signs 13 0x874184907180847081709830872080718720871084b780728720)) = box27654_10_gram24_run0 := by decide +kernel

private theorem box27654_10_gram24_run : box27654_10_gram23_left.bind (run row27654Orientation.signs 13 0x874184907180847081709830872080718720871084b780728720) = box27654_10_gram24_run0 :=
  box27654_10_gram24_run0_eq

def box27654_10_gram24 : Tree 12 := .close 13 0x874184907180847081709830872080718720871084b780728720
private theorem box27654_10_gram24_checked : box27654_10_gram24.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram24_run (by decide +kernel)

private theorem box27654_10_gram25_run : box27654_10_gram23_right.bind (run row27654Orientation.signs 0 0x0) = box27654_10_gram23_right :=
  run_from_zero row27654Orientation.signs 0 box27654_10_gram23_right

private def box27654_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram23_right 0 0 1 7 (-61520626331366) false).map Grid.toRows)
private def box27654_10_gram25_left : Option (Grid 12) := box27654_10_gram25_leftRows.map Grid.ofRows
private theorem box27654_10_gram25_left_eq : splitChild? row27654Orientation.signs box27654_10_gram23_right 0 0 1 7 (-61520626331366) false = box27654_10_gram25_left := by decide +kernel

private def box27654_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram23_right 0 0 1 7 (-61520626331366) true).map Grid.toRows)
private def box27654_10_gram25_right : Option (Grid 12) := box27654_10_gram25_rightRows.map Grid.ofRows
private theorem box27654_10_gram25_right_eq : splitChild? row27654Orientation.signs box27654_10_gram23_right 0 0 1 7 (-61520626331366) true = box27654_10_gram25_right := by decide +kernel

private theorem box27654_10_gram26_run : box27654_10_gram25_left.bind (run row27654Orientation.signs 0 0x0) = box27654_10_gram25_left :=
  run_from_zero row27654Orientation.signs 0 box27654_10_gram25_left

private def box27654_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram25_left 0 0 0 7 (95720255504726) false).map Grid.toRows)
private def box27654_10_gram26_left : Option (Grid 12) := box27654_10_gram26_leftRows.map Grid.ofRows
private theorem box27654_10_gram26_left_eq : splitChild? row27654Orientation.signs box27654_10_gram25_left 0 0 0 7 (95720255504726) false = box27654_10_gram26_left := by decide +kernel

private def box27654_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram25_left 0 0 0 7 (95720255504726) true).map Grid.toRows)
private def box27654_10_gram26_right : Option (Grid 12) := box27654_10_gram26_rightRows.map Grid.ofRows
private theorem box27654_10_gram26_right_eq : splitChild? row27654Orientation.signs box27654_10_gram25_left 0 0 0 7 (95720255504726) true = box27654_10_gram26_right := by decide +kernel

private def box27654_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram26_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27654_10_gram27_run0 : Option (Grid 12) := box27654_10_gram27_run0Rows.map Grid.ofRows
private theorem box27654_10_gram27_run0_eq : (box27654_10_gram26_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_10_gram27_run0 := by decide +kernel

private theorem box27654_10_gram27_run : box27654_10_gram26_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_10_gram27_run0 :=
  box27654_10_gram27_run0_eq

private def box27654_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram27_run0 0 0 1 7 (-80078080064924) false).map Grid.toRows)
private def box27654_10_gram27_left : Option (Grid 12) := box27654_10_gram27_leftRows.map Grid.ofRows
private theorem box27654_10_gram27_left_eq : splitChild? row27654Orientation.signs box27654_10_gram27_run0 0 0 1 7 (-80078080064924) false = box27654_10_gram27_left := by decide +kernel

private def box27654_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram27_run0 0 0 1 7 (-80078080064924) true).map Grid.toRows)
private def box27654_10_gram27_right : Option (Grid 12) := box27654_10_gram27_rightRows.map Grid.ofRows
private theorem box27654_10_gram27_right_eq : splitChild? row27654Orientation.signs box27654_10_gram27_run0 0 0 1 7 (-80078080064924) true = box27654_10_gram27_right := by decide +kernel

private def box27654_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram27_left.bind (run row27654Orientation.signs 17 0xb07280728790b2878072879098708720b97480728790974097419140b07454714071))).map Grid.toRows)
private def box27654_10_gram28_run0 : Option (Grid 12) := box27654_10_gram28_run0Rows.map Grid.ofRows
private theorem box27654_10_gram28_run0_eq : (box27654_10_gram27_left.bind (run row27654Orientation.signs 17 0xb07280728790b2878072879098708720b97480728790974097419140b07454714071)) = box27654_10_gram28_run0 := by decide +kernel

private theorem box27654_10_gram28_run : box27654_10_gram27_left.bind (run row27654Orientation.signs 17 0xb07280728790b2878072879098708720b97480728790974097419140b07454714071) = box27654_10_gram28_run0 :=
  box27654_10_gram28_run0_eq

private def box27654_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram28_run0 0 0 0 7 (85028162476979) false).map Grid.toRows)
private def box27654_10_gram28_left : Option (Grid 12) := box27654_10_gram28_leftRows.map Grid.ofRows
private theorem box27654_10_gram28_left_eq : splitChild? row27654Orientation.signs box27654_10_gram28_run0 0 0 0 7 (85028162476979) false = box27654_10_gram28_left := by decide +kernel

private def box27654_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram28_run0 0 0 0 7 (85028162476979) true).map Grid.toRows)
private def box27654_10_gram28_right : Option (Grid 12) := box27654_10_gram28_rightRows.map Grid.ofRows
private theorem box27654_10_gram28_right_eq : splitChild? row27654Orientation.signs box27654_10_gram28_run0 0 0 0 7 (85028162476979) true = box27654_10_gram28_right := by decide +kernel

private def box27654_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram28_left.bind (run row27654Orientation.signs 12 0x80b4b084b072849098708470b28780724071879097408720))).map Grid.toRows)
private def box27654_10_gram29_run0 : Option (Grid 12) := box27654_10_gram29_run0Rows.map Grid.ofRows
private theorem box27654_10_gram29_run0_eq : (box27654_10_gram28_left.bind (run row27654Orientation.signs 12 0x80b4b084b072849098708470b28780724071879097408720)) = box27654_10_gram29_run0 := by decide +kernel

private theorem box27654_10_gram29_run : box27654_10_gram28_left.bind (run row27654Orientation.signs 12 0x80b4b084b072849098708470b28780724071879097408720) = box27654_10_gram29_run0 :=
  box27654_10_gram29_run0_eq

def box27654_10_gram29 : Tree 12 := .close 12 0x80b4b084b072849098708470b28780724071879097408720
private theorem box27654_10_gram29_checked : box27654_10_gram29.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram29_run (by decide +kernel)

private def box27654_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram28_right.bind (run row27654Orientation.signs 31 0x80b7b0848072847585718721879084909870872085b7b576217485938072879098704270974095408720b6a942b7b07450748072847140718790b9409740))).map Grid.toRows)
private def box27654_10_gram30_run0 : Option (Grid 12) := box27654_10_gram30_run0Rows.map Grid.ofRows
private theorem box27654_10_gram30_run0_eq : (box27654_10_gram28_right.bind (run row27654Orientation.signs 31 0x80b7b0848072847585718721879084909870872085b7b576217485938072879098704270974095408720b6a942b7b07450748072847140718790b9409740)) = box27654_10_gram30_run0 := by decide +kernel

private theorem box27654_10_gram30_run : box27654_10_gram28_right.bind (run row27654Orientation.signs 31 0x80b7b0848072847585718721879084909870872085b7b576217485938072879098704270974095408720b6a942b7b07450748072847140718790b9409740) = box27654_10_gram30_run0 :=
  box27654_10_gram30_run0_eq

def box27654_10_gram30 : Tree 12 := .close 31 0x80b7b0848072847585718721879084909870872085b7b576217485938072879098704270974095408720b6a942b7b07450748072847140718790b9409740
private theorem box27654_10_gram30_checked : box27654_10_gram30.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram30_run (by decide +kernel)

def box27654_10_gram28 : Tree 12 := .split 17 0xb07280728790b2878072879098708720b97480728790974097419140b07454714071 0 7 (85028162476979) box27654_10_gram29 box27654_10_gram30
private theorem box27654_10_gram28_checked : box27654_10_gram28.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram28_run box27654_10_gram28_left_eq box27654_10_gram28_right_eq box27654_10_gram29_checked box27654_10_gram30_checked

private def box27654_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram27_right.bind (run row27654Orientation.signs 16 0x80b7b08484708490987097409730872087107310b07480728471407173518710))).map Grid.toRows)
private def box27654_10_gram31_run0 : Option (Grid 12) := box27654_10_gram31_run0Rows.map Grid.ofRows
private theorem box27654_10_gram31_run0_eq : (box27654_10_gram27_right.bind (run row27654Orientation.signs 16 0x80b7b08484708490987097409730872087107310b07480728471407173518710)) = box27654_10_gram31_run0 := by decide +kernel

private theorem box27654_10_gram31_run : box27654_10_gram27_right.bind (run row27654Orientation.signs 16 0x80b7b08484708490987097409730872087107310b07480728471407173518710) = box27654_10_gram31_run0 :=
  box27654_10_gram31_run0_eq

def box27654_10_gram31 : Tree 12 := .close 16 0x80b7b08484708490987097409730872087107310b07480728471407173518710
private theorem box27654_10_gram31_checked : box27654_10_gram31.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram31_run (by decide +kernel)

def box27654_10_gram27 : Tree 12 := .split 1 0x8072 1 7 (-80078080064924) box27654_10_gram28 box27654_10_gram31
private theorem box27654_10_gram27_checked : box27654_10_gram27.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram27_run box27654_10_gram27_left_eq box27654_10_gram27_right_eq box27654_10_gram28_checked box27654_10_gram31_checked

private theorem box27654_10_gram32_run : box27654_10_gram26_right.bind (run row27654Orientation.signs 0 0x0) = box27654_10_gram26_right :=
  run_from_zero row27654Orientation.signs 0 box27654_10_gram26_right

private def box27654_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram26_right 0 0 1 7 (-80078080064924) false).map Grid.toRows)
private def box27654_10_gram32_left : Option (Grid 12) := box27654_10_gram32_leftRows.map Grid.ofRows
private theorem box27654_10_gram32_left_eq : splitChild? row27654Orientation.signs box27654_10_gram26_right 0 0 1 7 (-80078080064924) false = box27654_10_gram32_left := by decide +kernel

private def box27654_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram26_right 0 0 1 7 (-80078080064924) true).map Grid.toRows)
private def box27654_10_gram32_right : Option (Grid 12) := box27654_10_gram32_rightRows.map Grid.ofRows
private theorem box27654_10_gram32_right_eq : splitChild? row27654Orientation.signs box27654_10_gram26_right 0 0 1 7 (-80078080064924) true = box27654_10_gram32_right := by decide +kernel

private theorem box27654_10_gram33_run : box27654_10_gram32_left.bind (run row27654Orientation.signs 0 0x0) = box27654_10_gram32_left :=
  run_from_zero row27654Orientation.signs 0 box27654_10_gram32_left

private def box27654_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram32_left 0 0 0 7 (106412348532473) false).map Grid.toRows)
private def box27654_10_gram33_left : Option (Grid 12) := box27654_10_gram33_leftRows.map Grid.ofRows
private theorem box27654_10_gram33_left_eq : splitChild? row27654Orientation.signs box27654_10_gram32_left 0 0 0 7 (106412348532473) false = box27654_10_gram33_left := by decide +kernel

private def box27654_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram32_left 0 0 0 7 (106412348532473) true).map Grid.toRows)
private def box27654_10_gram33_right : Option (Grid 12) := box27654_10_gram33_rightRows.map Grid.ofRows
private theorem box27654_10_gram33_right_eq : splitChild? row27654Orientation.signs box27654_10_gram32_left 0 0 0 7 (106412348532473) true = box27654_10_gram33_right := by decide +kernel

private def box27654_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram33_left.bind (run row27654Orientation.signs 6 0xb07242b7b287807287212170))).map Grid.toRows)
private def box27654_10_gram34_run0 : Option (Grid 12) := box27654_10_gram34_run0Rows.map Grid.ofRows
private theorem box27654_10_gram34_run0_eq : (box27654_10_gram33_left.bind (run row27654Orientation.signs 6 0xb07242b7b287807287212170)) = box27654_10_gram34_run0 := by decide +kernel

private theorem box27654_10_gram34_run : box27654_10_gram33_left.bind (run row27654Orientation.signs 6 0xb07242b7b287807287212170) = box27654_10_gram34_run0 :=
  box27654_10_gram34_run0_eq

private def box27654_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram34_run0 0 0 1 7 (-89356806931703) false).map Grid.toRows)
private def box27654_10_gram34_left : Option (Grid 12) := box27654_10_gram34_leftRows.map Grid.ofRows
private theorem box27654_10_gram34_left_eq : splitChild? row27654Orientation.signs box27654_10_gram34_run0 0 0 1 7 (-89356806931703) false = box27654_10_gram34_left := by decide +kernel

private def box27654_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram34_run0 0 0 1 7 (-89356806931703) true).map Grid.toRows)
private def box27654_10_gram34_right : Option (Grid 12) := box27654_10_gram34_rightRows.map Grid.ofRows
private theorem box27654_10_gram34_right_eq : splitChild? row27654Orientation.signs box27654_10_gram34_run0 0 0 1 7 (-89356806931703) true = box27654_10_gram34_right := by decide +kernel

private def box27654_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram34_left.bind (run row27654Orientation.signs 5 0x73414350954054715071))).map Grid.toRows)
private def box27654_10_gram35_run0 : Option (Grid 12) := box27654_10_gram35_run0Rows.map Grid.ofRows
private theorem box27654_10_gram35_run0_eq : (box27654_10_gram34_left.bind (run row27654Orientation.signs 5 0x73414350954054715071)) = box27654_10_gram35_run0 := by decide +kernel

private theorem box27654_10_gram35_run : box27654_10_gram34_left.bind (run row27654Orientation.signs 5 0x73414350954054715071) = box27654_10_gram35_run0 :=
  box27654_10_gram35_run0_eq

private def box27654_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram35_run0 0 0 0 7 (101066302018599) false).map Grid.toRows)
private def box27654_10_gram35_left : Option (Grid 12) := box27654_10_gram35_leftRows.map Grid.ofRows
private theorem box27654_10_gram35_left_eq : splitChild? row27654Orientation.signs box27654_10_gram35_run0 0 0 0 7 (101066302018599) false = box27654_10_gram35_left := by decide +kernel

private def box27654_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram35_run0 0 0 0 7 (101066302018599) true).map Grid.toRows)
private def box27654_10_gram35_right : Option (Grid 12) := box27654_10_gram35_rightRows.map Grid.ofRows
private theorem box27654_10_gram35_right_eq : splitChild? row27654Orientation.signs box27654_10_gram35_run0 0 0 0 7 (101066302018599) true = box27654_10_gram35_right := by decide +kernel

private def box27654_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram35_left.bind (run row27654Orientation.signs 1 0xb540))).map Grid.toRows)
private def box27654_10_gram36_run0 : Option (Grid 12) := box27654_10_gram36_run0Rows.map Grid.ofRows
private theorem box27654_10_gram36_run0_eq : (box27654_10_gram35_left.bind (run row27654Orientation.signs 1 0xb540)) = box27654_10_gram36_run0 := by decide +kernel

private theorem box27654_10_gram36_run : box27654_10_gram35_left.bind (run row27654Orientation.signs 1 0xb540) = box27654_10_gram36_run0 :=
  box27654_10_gram36_run0_eq

private def box27654_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram36_run0 0 0 1 7 (-93996170365092) false).map Grid.toRows)
private def box27654_10_gram36_left : Option (Grid 12) := box27654_10_gram36_leftRows.map Grid.ofRows
private theorem box27654_10_gram36_left_eq : splitChild? row27654Orientation.signs box27654_10_gram36_run0 0 0 1 7 (-93996170365092) false = box27654_10_gram36_left := by decide +kernel

private def box27654_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram36_run0 0 0 1 7 (-93996170365092) true).map Grid.toRows)
private def box27654_10_gram36_right : Option (Grid 12) := box27654_10_gram36_rightRows.map Grid.ofRows
private theorem box27654_10_gram36_right_eq : splitChild? row27654Orientation.signs box27654_10_gram36_run0 0 0 1 7 (-93996170365092) true = box27654_10_gram36_right := by decide +kernel

private def box27654_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram36_left.bind (run row27654Orientation.signs 23 0xa095a0b4b084849398739053b071a451734153419870974095404310b17597535471437150714071872121707310))).map Grid.toRows)
private def box27654_10_gram37_run0 : Option (Grid 12) := box27654_10_gram37_run0Rows.map Grid.ofRows
private theorem box27654_10_gram37_run0_eq : (box27654_10_gram36_left.bind (run row27654Orientation.signs 23 0xa095a0b4b084849398739053b071a451734153419870974095404310b17597535471437150714071872121707310)) = box27654_10_gram37_run0 := by decide +kernel

private theorem box27654_10_gram37_run : box27654_10_gram36_left.bind (run row27654Orientation.signs 23 0xa095a0b4b084849398739053b071a451734153419870974095404310b17597535471437150714071872121707310) = box27654_10_gram37_run0 :=
  box27654_10_gram37_run0_eq

def box27654_10_gram37 : Tree 12 := .close 23 0xa095a0b4b084849398739053b071a451734153419870974095404310b17597535471437150714071872121707310
private theorem box27654_10_gram37_checked : box27654_10_gram37.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram36_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram37_run (by decide +kernel)

private def box27654_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram36_right.bind (run row27654Orientation.signs 19 0x20a5a095a0b4b084507484939573985285328432803243715071407192703270974097307310))).map Grid.toRows)
private def box27654_10_gram38_run0 : Option (Grid 12) := box27654_10_gram38_run0Rows.map Grid.ofRows
private theorem box27654_10_gram38_run0_eq : (box27654_10_gram36_right.bind (run row27654Orientation.signs 19 0x20a5a095a0b4b084507484939573985285328432803243715071407192703270974097307310)) = box27654_10_gram38_run0 := by decide +kernel

private theorem box27654_10_gram38_run : box27654_10_gram36_right.bind (run row27654Orientation.signs 19 0x20a5a095a0b4b084507484939573985285328432803243715071407192703270974097307310) = box27654_10_gram38_run0 :=
  box27654_10_gram38_run0_eq

def box27654_10_gram38 : Tree 12 := .close 19 0x20a5a095a0b4b084507484939573985285328432803243715071407192703270974097307310
private theorem box27654_10_gram38_checked : box27654_10_gram38.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram38_run (by decide +kernel)

def box27654_10_gram36 : Tree 12 := .split 1 0xb540 1 7 (-93996170365092) box27654_10_gram37 box27654_10_gram38
private theorem box27654_10_gram36_checked : box27654_10_gram36.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram36_run box27654_10_gram36_left_eq box27654_10_gram36_right_eq box27654_10_gram37_checked box27654_10_gram38_checked

private def box27654_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram35_right.bind (run row27654Orientation.signs 12 0xa052a2959253b54095409053534195404371507132707310))).map Grid.toRows)
private def box27654_10_gram39_run0 : Option (Grid 12) := box27654_10_gram39_run0Rows.map Grid.ofRows
private theorem box27654_10_gram39_run0_eq : (box27654_10_gram35_right.bind (run row27654Orientation.signs 12 0xa052a2959253b54095409053534195404371507132707310)) = box27654_10_gram39_run0 := by decide +kernel

private theorem box27654_10_gram39_run : box27654_10_gram35_right.bind (run row27654Orientation.signs 12 0xa052a2959253b54095409053534195404371507132707310) = box27654_10_gram39_run0 :=
  box27654_10_gram39_run0_eq

private def box27654_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram39_run0 0 0 1 7 (-93996170365092) false).map Grid.toRows)
private def box27654_10_gram39_left : Option (Grid 12) := box27654_10_gram39_leftRows.map Grid.ofRows
private theorem box27654_10_gram39_left_eq : splitChild? row27654Orientation.signs box27654_10_gram39_run0 0 0 1 7 (-93996170365092) false = box27654_10_gram39_left := by decide +kernel

private def box27654_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram39_run0 0 0 1 7 (-93996170365092) true).map Grid.toRows)
private def box27654_10_gram39_right : Option (Grid 12) := box27654_10_gram39_rightRows.map Grid.ofRows
private theorem box27654_10_gram39_right_eq : splitChild? row27654Orientation.signs box27654_10_gram39_run0 0 0 1 7 (-93996170365092) true = box27654_10_gram39_right := by decide +kernel

private def box27654_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram39_left.bind (run row27654Orientation.signs 18 0x10baa095b0848493985285328471b07132709540b1758432547143715071872121707310))).map Grid.toRows)
private def box27654_10_gram40_run0 : Option (Grid 12) := box27654_10_gram40_run0Rows.map Grid.ofRows
private theorem box27654_10_gram40_run0_eq : (box27654_10_gram39_left.bind (run row27654Orientation.signs 18 0x10baa095b0848493985285328471b07132709540b1758432547143715071872121707310)) = box27654_10_gram40_run0 := by decide +kernel

private theorem box27654_10_gram40_run : box27654_10_gram39_left.bind (run row27654Orientation.signs 18 0x10baa095b0848493985285328471b07132709540b1758432547143715071872121707310) = box27654_10_gram40_run0 :=
  box27654_10_gram40_run0_eq

def box27654_10_gram40 : Tree 12 := .close 18 0x10baa095b0848493985285328471b07132709540b1758432547143715071872121707310
private theorem box27654_10_gram40_checked : box27654_10_gram40.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram40_run (by decide +kernel)

private def box27654_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram39_right.bind (run row27654Orientation.signs 32 0xb09880b7b9a580b4b0a4b08484938072b071a4518741b54198b084b0b170a170b940b0a9a095b175b9748493b98390539852b35285328432b0715341927032709740b5409540b175975390535471437150717341))).map Grid.toRows)
private def box27654_10_gram41_run0 : Option (Grid 12) := box27654_10_gram41_run0Rows.map Grid.ofRows
private theorem box27654_10_gram41_run0_eq : (box27654_10_gram39_right.bind (run row27654Orientation.signs 32 0xb09880b7b9a580b4b0a4b08484938072b071a4518741b54198b084b0b170a170b940b0a9a095b175b9748493b98390539852b35285328432b0715341927032709740b5409540b175975390535471437150717341)) = box27654_10_gram41_run0 := by decide +kernel

private def box27654_10_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram41_run0.bind (run row27654Orientation.signs 10 0xb09880b7b9a580b4b0a4b08484938072b071a451))).map Grid.toRows)
private def box27654_10_gram41_run32 : Option (Grid 12) := box27654_10_gram41_run32Rows.map Grid.ofRows
private theorem box27654_10_gram41_run32_eq : (box27654_10_gram41_run0.bind (run row27654Orientation.signs 10 0xb09880b7b9a580b4b0a4b08484938072b071a451)) = box27654_10_gram41_run32 := by decide +kernel

private theorem box27654_10_gram41_run : box27654_10_gram39_right.bind (run row27654Orientation.signs 42 0xb09880b7b9a580b4b0a4b08484938072b071a4518741b54198b084b0b170a170b940b0a9a095b175b9748493b98390539852b35285328432b0715341927032709740b5409540b175975390535471437150717341) = box27654_10_gram41_run32 :=
  run_from_eq row27654Orientation.signs 32 10 0xb09880b7b9a580b4b0a4b08484938072b071a4518741b54198b084b0b170a170b940b0a9a095b175b9748493b98390539852b35285328432b0715341927032709740b5409540b175975390535471437150717341 box27654_10_gram41_run0_eq (box27654_10_gram41_run32_eq)

def box27654_10_gram41 : Tree 12 := .close 42 0xb09880b7b9a580b4b0a4b08484938072b071a4518741b54198b084b0b170a170b940b0a9a095b175b9748493b98390539852b35285328432b0715341927032709740b5409540b175975390535471437150717341
private theorem box27654_10_gram41_checked : box27654_10_gram41.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram41_run (by decide +kernel)

def box27654_10_gram39 : Tree 12 := .split 12 0xa052a2959253b54095409053534195404371507132707310 1 7 (-93996170365092) box27654_10_gram40 box27654_10_gram41
private theorem box27654_10_gram39_checked : box27654_10_gram39.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box27654_10_gram39_run box27654_10_gram39_left_eq box27654_10_gram39_right_eq box27654_10_gram40_checked box27654_10_gram41_checked

def box27654_10_gram35 : Tree 12 := .split 5 0x73414350954054715071 0 7 (101066302018599) box27654_10_gram36 box27654_10_gram39
private theorem box27654_10_gram35_checked : box27654_10_gram35.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram35_run box27654_10_gram35_left_eq box27654_10_gram35_right_eq box27654_10_gram36_checked box27654_10_gram39_checked

private def box27654_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram34_right.bind (run row27654Orientation.signs 32 0x87b2b2818270217087308130213080b7b287b08484938073b1728432987143718721879098703270974073102174974173414270435091404310b174b0745074547150714071))).map Grid.toRows)
private def box27654_10_gram42_run0 : Option (Grid 12) := box27654_10_gram42_run0Rows.map Grid.ofRows
private theorem box27654_10_gram42_run0_eq : (box27654_10_gram34_right.bind (run row27654Orientation.signs 32 0x87b2b2818270217087308130213080b7b287b08484938073b1728432987143718721879098703270974073102174974173414270435091404310b174b0745074547150714071)) = box27654_10_gram42_run0 := by decide +kernel

private def box27654_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram42_run0.bind (run row27654Orientation.signs 3 0x87b2b2818270))).map Grid.toRows)
private def box27654_10_gram42_run32 : Option (Grid 12) := box27654_10_gram42_run32Rows.map Grid.ofRows
private theorem box27654_10_gram42_run32_eq : (box27654_10_gram42_run0.bind (run row27654Orientation.signs 3 0x87b2b2818270)) = box27654_10_gram42_run32 := by decide +kernel

private theorem box27654_10_gram42_run : box27654_10_gram34_right.bind (run row27654Orientation.signs 35 0x87b2b2818270217087308130213080b7b287b08484938073b1728432987143718721879098703270974073102174974173414270435091404310b174b0745074547150714071) = box27654_10_gram42_run32 :=
  run_from_eq row27654Orientation.signs 32 3 0x87b2b2818270217087308130213080b7b287b08484938073b1728432987143718721879098703270974073102174974173414270435091404310b174b0745074547150714071 box27654_10_gram42_run0_eq (box27654_10_gram42_run32_eq)

def box27654_10_gram42 : Tree 12 := .close 35 0x87b2b2818270217087308130213080b7b287b08484938073b1728432987143718721879098703270974073102174974173414270435091404310b174b0745074547150714071
private theorem box27654_10_gram42_checked : box27654_10_gram42.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram42_run (by decide +kernel)

def box27654_10_gram34 : Tree 12 := .split 6 0xb07242b7b287807287212170 1 7 (-89356806931703) box27654_10_gram35 box27654_10_gram42
private theorem box27654_10_gram34_checked : box27654_10_gram34.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram34_run box27654_10_gram34_left_eq box27654_10_gram34_right_eq box27654_10_gram35_checked box27654_10_gram42_checked

private def box27654_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram33_right.bind (run row27654Orientation.signs 5 0xb072b287b07487212170))).map Grid.toRows)
private def box27654_10_gram43_run0 : Option (Grid 12) := box27654_10_gram43_run0Rows.map Grid.ofRows
private theorem box27654_10_gram43_run0_eq : (box27654_10_gram33_right.bind (run row27654Orientation.signs 5 0xb072b287b07487212170)) = box27654_10_gram43_run0 := by decide +kernel

private theorem box27654_10_gram43_run : box27654_10_gram33_right.bind (run row27654Orientation.signs 5 0xb072b287b07487212170) = box27654_10_gram43_run0 :=
  box27654_10_gram43_run0_eq

private def box27654_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram43_run0 0 0 1 7 (-89356806931703) false).map Grid.toRows)
private def box27654_10_gram43_left : Option (Grid 12) := box27654_10_gram43_leftRows.map Grid.ofRows
private theorem box27654_10_gram43_left_eq : splitChild? row27654Orientation.signs box27654_10_gram43_run0 0 0 1 7 (-89356806931703) false = box27654_10_gram43_left := by decide +kernel

private def box27654_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram43_run0 0 0 1 7 (-89356806931703) true).map Grid.toRows)
private def box27654_10_gram43_right : Option (Grid 12) := box27654_10_gram43_rightRows.map Grid.ofRows
private theorem box27654_10_gram43_right_eq : splitChild? row27654Orientation.signs box27654_10_gram43_run0 0 0 1 7 (-89356806931703) true = box27654_10_gram43_right := by decide +kernel

private def box27654_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram43_left.bind (run row27654Orientation.signs 32 0x541050a940a950b7a475a7b4a0b4b071a751a451a490a170b5409540b0a9a495a095b175a0b4b98390539852b352b071b5409540b1759053b072a451534132704350b5409540b287547150718721852121707310))).map Grid.toRows)
private def box27654_10_gram44_run0 : Option (Grid 12) := box27654_10_gram44_run0Rows.map Grid.ofRows
private theorem box27654_10_gram44_run0_eq : (box27654_10_gram43_left.bind (run row27654Orientation.signs 32 0x541050a940a950b7a475a7b4a0b4b071a751a451a490a170b5409540b0a9a495a095b175a0b4b98390539852b352b071b5409540b1759053b072a451534132704350b5409540b287547150718721852121707310)) = box27654_10_gram44_run0 := by decide +kernel

private def box27654_10_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram44_run0.bind (run row27654Orientation.signs 10 0x541050a940a950b7a475a7b4a0b4b071a751a451))).map Grid.toRows)
private def box27654_10_gram44_run32 : Option (Grid 12) := box27654_10_gram44_run32Rows.map Grid.ofRows
private theorem box27654_10_gram44_run32_eq : (box27654_10_gram44_run0.bind (run row27654Orientation.signs 10 0x541050a940a950b7a475a7b4a0b4b071a751a451)) = box27654_10_gram44_run32 := by decide +kernel

private theorem box27654_10_gram44_run : box27654_10_gram43_left.bind (run row27654Orientation.signs 42 0x541050a940a950b7a475a7b4a0b4b071a751a451a490a170b5409540b0a9a495a095b175a0b4b98390539852b352b071b5409540b1759053b072a451534132704350b5409540b287547150718721852121707310) = box27654_10_gram44_run32 :=
  run_from_eq row27654Orientation.signs 32 10 0x541050a940a950b7a475a7b4a0b4b071a751a451a490a170b5409540b0a9a495a095b175a0b4b98390539852b352b071b5409540b1759053b072a451534132704350b5409540b287547150718721852121707310 box27654_10_gram44_run0_eq (box27654_10_gram44_run32_eq)

def box27654_10_gram44 : Tree 12 := .close 42 0x541050a940a950b7a475a7b4a0b4b071a751a451a490a170b5409540b0a9a495a095b175a0b4b98390539852b352b071b5409540b1759053b072a451534132704350b5409540b287547150718721852121707310
private theorem box27654_10_gram44_checked : box27654_10_gram44.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram43_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram44_run (by decide +kernel)

private def box27654_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram43_right.bind (run row27654Orientation.signs 5 0x53414350954054715071))).map Grid.toRows)
private def box27654_10_gram45_run0 : Option (Grid 12) := box27654_10_gram45_run0Rows.map Grid.ofRows
private theorem box27654_10_gram45_run0_eq : (box27654_10_gram43_right.bind (run row27654Orientation.signs 5 0x53414350954054715071)) = box27654_10_gram45_run0 := by decide +kernel

private theorem box27654_10_gram45_run : box27654_10_gram43_right.bind (run row27654Orientation.signs 5 0x53414350954054715071) = box27654_10_gram45_run0 :=
  box27654_10_gram45_run0_eq

private def box27654_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram45_run0 0 0 0 7 (111758395046346) false).map Grid.toRows)
private def box27654_10_gram45_left : Option (Grid 12) := box27654_10_gram45_leftRows.map Grid.ofRows
private theorem box27654_10_gram45_left_eq : splitChild? row27654Orientation.signs box27654_10_gram45_run0 0 0 0 7 (111758395046346) false = box27654_10_gram45_left := by decide +kernel

private def box27654_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram45_run0 0 0 0 7 (111758395046346) true).map Grid.toRows)
private def box27654_10_gram45_right : Option (Grid 12) := box27654_10_gram45_rightRows.map Grid.ofRows
private theorem box27654_10_gram45_right_eq : splitChild? row27654Orientation.signs box27654_10_gram45_run0 0 0 0 7 (111758395046346) true = box27654_10_gram45_right := by decide +kernel

private def box27654_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram45_left.bind (run row27654Orientation.signs 4 0xb072b28787212170))).map Grid.toRows)
private def box27654_10_gram46_run0 : Option (Grid 12) := box27654_10_gram46_run0Rows.map Grid.ofRows
private theorem box27654_10_gram46_run0_eq : (box27654_10_gram45_left.bind (run row27654Orientation.signs 4 0xb072b28787212170)) = box27654_10_gram46_run0 := by decide +kernel

private theorem box27654_10_gram46_run : box27654_10_gram45_left.bind (run row27654Orientation.signs 4 0xb072b28787212170) = box27654_10_gram46_run0 :=
  box27654_10_gram46_run0_eq

private def box27654_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram46_run0 0 0 1 7 (-84717443498314) false).map Grid.toRows)
private def box27654_10_gram46_left : Option (Grid 12) := box27654_10_gram46_leftRows.map Grid.ofRows
private theorem box27654_10_gram46_left_eq : splitChild? row27654Orientation.signs box27654_10_gram46_run0 0 0 1 7 (-84717443498314) false = box27654_10_gram46_left := by decide +kernel

private def box27654_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram46_run0 0 0 1 7 (-84717443498314) true).map Grid.toRows)
private def box27654_10_gram46_right : Option (Grid 12) := box27654_10_gram46_rightRows.map Grid.ofRows
private theorem box27654_10_gram46_right_eq : splitChild? row27654Orientation.signs box27654_10_gram46_run0 0 0 1 7 (-84717443498314) true = box27654_10_gram46_right := by decide +kernel

private def box27654_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram46_left.bind (run row27654Orientation.signs 32 0xa953a34195a0a490a3509540a310531050a940a950b7a095a475a175a7b4a0b4b0a49053b571b071a751a451b541a490b170a1509540b0a5a495a095b17590535341b5409540905354714371507173417310))).map Grid.toRows)
private def box27654_10_gram47_run0 : Option (Grid 12) := box27654_10_gram47_run0Rows.map Grid.ofRows
private theorem box27654_10_gram47_run0_eq : (box27654_10_gram46_left.bind (run row27654Orientation.signs 32 0xa953a34195a0a490a3509540a310531050a940a950b7a095a475a175a7b4a0b4b0a49053b571b071a751a451b541a490b170a1509540b0a5a495a095b17590535341b5409540905354714371507173417310)) = box27654_10_gram47_run0 := by decide +kernel

private def box27654_10_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram47_run0.bind (run row27654Orientation.signs 9 0xa953a34195a0a490a3509540a310531050a9))).map Grid.toRows)
private def box27654_10_gram47_run32 : Option (Grid 12) := box27654_10_gram47_run32Rows.map Grid.ofRows
private theorem box27654_10_gram47_run32_eq : (box27654_10_gram47_run0.bind (run row27654Orientation.signs 9 0xa953a34195a0a490a3509540a310531050a9)) = box27654_10_gram47_run32 := by decide +kernel

private theorem box27654_10_gram47_run : box27654_10_gram46_left.bind (run row27654Orientation.signs 41 0xa953a34195a0a490a3509540a310531050a940a950b7a095a475a175a7b4a0b4b0a49053b571b071a751a451b541a490b170a1509540b0a5a495a095b17590535341b5409540905354714371507173417310) = box27654_10_gram47_run32 :=
  run_from_eq row27654Orientation.signs 32 9 0xa953a34195a0a490a3509540a310531050a940a950b7a095a475a175a7b4a0b4b0a49053b571b071a751a451b541a490b170a1509540b0a5a495a095b17590535341b5409540905354714371507173417310 box27654_10_gram47_run0_eq (box27654_10_gram47_run32_eq)

def box27654_10_gram47 : Tree 12 := .close 41 0xa953a34195a0a490a3509540a310531050a940a950b7a095a475a175a7b4a0b4b0a49053b571b071a751a451b541a490b170a1509540b0a5a495a095b17590535341b5409540905354714371507173417310
private theorem box27654_10_gram47_checked : box27654_10_gram47.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram47_run (by decide +kernel)

private def box27654_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram46_right.bind (run row27654Orientation.signs 27 0x10baa095b071507150b7b175b0a4a451a150b540b0a5a095a0529540a29592539053b071534132704350b5409540b174547150717341))).map Grid.toRows)
private def box27654_10_gram48_run0 : Option (Grid 12) := box27654_10_gram48_run0Rows.map Grid.ofRows
private theorem box27654_10_gram48_run0_eq : (box27654_10_gram46_right.bind (run row27654Orientation.signs 27 0x10baa095b071507150b7b175b0a4a451a150b540b0a5a095a0529540a29592539053b071534132704350b5409540b174547150717341)) = box27654_10_gram48_run0 := by decide +kernel

private theorem box27654_10_gram48_run : box27654_10_gram46_right.bind (run row27654Orientation.signs 27 0x10baa095b071507150b7b175b0a4a451a150b540b0a5a095a0529540a29592539053b071534132704350b5409540b174547150717341) = box27654_10_gram48_run0 :=
  box27654_10_gram48_run0_eq

def box27654_10_gram48 : Tree 12 := .close 27 0x10baa095b071507150b7b175b0a4a451a150b540b0a5a095a0529540a29592539053b071534132704350b5409540b174547150717341
private theorem box27654_10_gram48_checked : box27654_10_gram48.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram48_run (by decide +kernel)

def box27654_10_gram46 : Tree 12 := .split 4 0xb072b28787212170 1 7 (-84717443498314) box27654_10_gram47 box27654_10_gram48
private theorem box27654_10_gram46_checked : box27654_10_gram46.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram46_run box27654_10_gram46_left_eq box27654_10_gram46_right_eq box27654_10_gram47_checked box27654_10_gram48_checked

private def box27654_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram45_right.bind (run row27654Orientation.signs 32 0xb983b382985282b1b32195a0b27032502150b9409540b930b310531085ba50a940a950b7a0b4b0a4b071a451a170b175a175a7b4a451a490a470b170a150b5409540b0a5a0959053a0529540a29592539053a8b2327095409053734153414350954050717310))).map Grid.toRows)
private def box27654_10_gram49_run0 : Option (Grid 12) := box27654_10_gram49_run0Rows.map Grid.ofRows
private theorem box27654_10_gram49_run0_eq : (box27654_10_gram45_right.bind (run row27654Orientation.signs 32 0xb983b382985282b1b32195a0b27032502150b9409540b930b310531085ba50a940a950b7a0b4b0a4b071a451a170b175a175a7b4a451a490a470b170a150b5409540b0a5a0959053a0529540a29592539053a8b2327095409053734153414350954050717310)) = box27654_10_gram49_run0 := by decide +kernel

private def box27654_10_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram49_run0.bind (run row27654Orientation.signs 19 0xb983b382985282b1b32195a0b27032502150b9409540b930b310531085ba50a940a950b7a0b4))).map Grid.toRows)
private def box27654_10_gram49_run32 : Option (Grid 12) := box27654_10_gram49_run32Rows.map Grid.ofRows
private theorem box27654_10_gram49_run32_eq : (box27654_10_gram49_run0.bind (run row27654Orientation.signs 19 0xb983b382985282b1b32195a0b27032502150b9409540b930b310531085ba50a940a950b7a0b4)) = box27654_10_gram49_run32 := by decide +kernel

private theorem box27654_10_gram49_run : box27654_10_gram45_right.bind (run row27654Orientation.signs 51 0xb983b382985282b1b32195a0b27032502150b9409540b930b310531085ba50a940a950b7a0b4b0a4b071a451a170b175a175a7b4a451a490a470b170a150b5409540b0a5a0959053a0529540a29592539053a8b2327095409053734153414350954050717310) = box27654_10_gram49_run32 :=
  run_from_eq row27654Orientation.signs 32 19 0xb983b382985282b1b32195a0b27032502150b9409540b930b310531085ba50a940a950b7a0b4b0a4b071a451a170b175a175a7b4a451a490a470b170a150b5409540b0a5a0959053a0529540a29592539053a8b2327095409053734153414350954050717310 box27654_10_gram49_run0_eq (box27654_10_gram49_run32_eq)

def box27654_10_gram49 : Tree 12 := .close 51 0xb983b382985282b1b32195a0b27032502150b9409540b930b310531085ba50a940a950b7a0b4b0a4b071a451a170b175a175a7b4a451a490a470b170a150b5409540b0a5a0959053a0529540a29592539053a8b2327095409053734153414350954050717310
private theorem box27654_10_gram49_checked : box27654_10_gram49.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram49_run (by decide +kernel)

def box27654_10_gram45 : Tree 12 := .split 5 0x53414350954054715071 0 7 (111758395046346) box27654_10_gram46 box27654_10_gram49
private theorem box27654_10_gram45_checked : box27654_10_gram45.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram43_right = true :=
  Tree.checkToFrom_split_eq box27654_10_gram45_run box27654_10_gram45_left_eq box27654_10_gram45_right_eq box27654_10_gram46_checked box27654_10_gram49_checked

def box27654_10_gram43 : Tree 12 := .split 5 0xb072b287b07487212170 1 7 (-89356806931703) box27654_10_gram44 box27654_10_gram45
private theorem box27654_10_gram43_checked : box27654_10_gram43.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram33_right = true :=
  Tree.checkToFrom_split_eq box27654_10_gram43_run box27654_10_gram43_left_eq box27654_10_gram43_right_eq box27654_10_gram44_checked box27654_10_gram45_checked

def box27654_10_gram33 : Tree 12 := .split 0 0x0 0 7 (106412348532473) box27654_10_gram34 box27654_10_gram43
private theorem box27654_10_gram33_checked : box27654_10_gram33.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram33_run box27654_10_gram33_left_eq box27654_10_gram33_right_eq box27654_10_gram34_checked box27654_10_gram43_checked

private def box27654_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram32_right.bind (run row27654Orientation.signs 6 0x87212150b174547150717351))).map Grid.toRows)
private def box27654_10_gram50_run0 : Option (Grid 12) := box27654_10_gram50_run0Rows.map Grid.ofRows
private theorem box27654_10_gram50_run0_eq : (box27654_10_gram32_right.bind (run row27654Orientation.signs 6 0x87212150b174547150717351)) = box27654_10_gram50_run0 := by decide +kernel

private theorem box27654_10_gram50_run : box27654_10_gram32_right.bind (run row27654Orientation.signs 6 0x87212150b174547150717351) = box27654_10_gram50_run0 :=
  box27654_10_gram50_run0_eq

private def box27654_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram50_run0 0 0 0 7 (106412348532473) false).map Grid.toRows)
private def box27654_10_gram50_left : Option (Grid 12) := box27654_10_gram50_leftRows.map Grid.ofRows
private theorem box27654_10_gram50_left_eq : splitChild? row27654Orientation.signs box27654_10_gram50_run0 0 0 0 7 (106412348532473) false = box27654_10_gram50_left := by decide +kernel

private def box27654_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram50_run0 0 0 0 7 (106412348532473) true).map Grid.toRows)
private def box27654_10_gram50_right : Option (Grid 12) := box27654_10_gram50_rightRows.map Grid.ofRows
private theorem box27654_10_gram50_right_eq : splitChild? row27654Orientation.signs box27654_10_gram50_run0 0 0 0 7 (106412348532473) true = box27654_10_gram50_right := by decide +kernel

private def box27654_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram50_left.bind (run row27654Orientation.signs 12 0x97402174b072974142704350914042b7b287b07450744071))).map Grid.toRows)
private def box27654_10_gram51_run0 : Option (Grid 12) := box27654_10_gram51_run0Rows.map Grid.ofRows
private theorem box27654_10_gram51_run0_eq : (box27654_10_gram50_left.bind (run row27654Orientation.signs 12 0x97402174b072974142704350914042b7b287b07450744071)) = box27654_10_gram51_run0 := by decide +kernel

private theorem box27654_10_gram51_run : box27654_10_gram50_left.bind (run row27654Orientation.signs 12 0x97402174b072974142704350914042b7b287b07450744071) = box27654_10_gram51_run0 :=
  box27654_10_gram51_run0_eq

private def box27654_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram51_run0 0 0 1 7 (-70799353198145) false).map Grid.toRows)
private def box27654_10_gram51_left : Option (Grid 12) := box27654_10_gram51_leftRows.map Grid.ofRows
private theorem box27654_10_gram51_left_eq : splitChild? row27654Orientation.signs box27654_10_gram51_run0 0 0 1 7 (-70799353198145) false = box27654_10_gram51_left := by decide +kernel

private def box27654_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram51_run0 0 0 1 7 (-70799353198145) true).map Grid.toRows)
private def box27654_10_gram51_right : Option (Grid 12) := box27654_10_gram51_rightRows.map Grid.ofRows
private theorem box27654_10_gram51_right_eq : splitChild? row27654Orientation.signs box27654_10_gram51_run0 0 0 1 7 (-70799353198145) true = box27654_10_gram51_right := by decide +kernel

private def box27654_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram51_left.bind (run row27654Orientation.signs 15 0x823080b7b084b07484938073843298714371407187213270917087307310))).map Grid.toRows)
private def box27654_10_gram52_run0 : Option (Grid 12) := box27654_10_gram52_run0Rows.map Grid.ofRows
private theorem box27654_10_gram52_run0_eq : (box27654_10_gram51_left.bind (run row27654Orientation.signs 15 0x823080b7b084b07484938073843298714371407187213270917087307310)) = box27654_10_gram52_run0 := by decide +kernel

private theorem box27654_10_gram52_run : box27654_10_gram51_left.bind (run row27654Orientation.signs 15 0x823080b7b084b07484938073843298714371407187213270917087307310) = box27654_10_gram52_run0 :=
  box27654_10_gram52_run0_eq

def box27654_10_gram52 : Tree 12 := .close 15 0x823080b7b084b07484938073843298714371407187213270917087307310
private theorem box27654_10_gram52_checked : box27654_10_gram52.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram51_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram52_run (by decide +kernel)

private def box27654_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram51_right.bind (run row27654Orientation.signs 12 0x80b48493b07380739871437140718721b370917021707310))).map Grid.toRows)
private def box27654_10_gram53_run0 : Option (Grid 12) := box27654_10_gram53_run0Rows.map Grid.ofRows
private theorem box27654_10_gram53_run0_eq : (box27654_10_gram51_right.bind (run row27654Orientation.signs 12 0x80b48493b07380739871437140718721b370917021707310)) = box27654_10_gram53_run0 := by decide +kernel

private theorem box27654_10_gram53_run : box27654_10_gram51_right.bind (run row27654Orientation.signs 12 0x80b48493b07380739871437140718721b370917021707310) = box27654_10_gram53_run0 :=
  box27654_10_gram53_run0_eq

def box27654_10_gram53 : Tree 12 := .close 12 0x80b48493b07380739871437140718721b370917021707310
private theorem box27654_10_gram53_checked : box27654_10_gram53.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram51_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram53_run (by decide +kernel)

def box27654_10_gram51 : Tree 12 := .split 12 0x97402174b072974142704350914042b7b287b07450744071 1 7 (-70799353198145) box27654_10_gram52 box27654_10_gram53
private theorem box27654_10_gram51_checked : box27654_10_gram51.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram51_run box27654_10_gram51_left_eq box27654_10_gram51_right_eq box27654_10_gram52_checked box27654_10_gram53_checked

private def box27654_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram50_right.bind (run row27654Orientation.signs 2 0x42b7b287))).map Grid.toRows)
private def box27654_10_gram54_run0 : Option (Grid 12) := box27654_10_gram54_run0Rows.map Grid.ofRows
private theorem box27654_10_gram54_run0_eq : (box27654_10_gram50_right.bind (run row27654Orientation.signs 2 0x42b7b287)) = box27654_10_gram54_run0 := by decide +kernel

private theorem box27654_10_gram54_run : box27654_10_gram50_right.bind (run row27654Orientation.signs 2 0x42b7b287) = box27654_10_gram54_run0 :=
  box27654_10_gram54_run0_eq

private def box27654_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram54_run0 0 0 1 7 (-70799353198145) false).map Grid.toRows)
private def box27654_10_gram54_left : Option (Grid 12) := box27654_10_gram54_leftRows.map Grid.ofRows
private theorem box27654_10_gram54_left_eq : splitChild? row27654Orientation.signs box27654_10_gram54_run0 0 0 1 7 (-70799353198145) false = box27654_10_gram54_left := by decide +kernel

private def box27654_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram54_run0 0 0 1 7 (-70799353198145) true).map Grid.toRows)
private def box27654_10_gram54_right : Option (Grid 12) := box27654_10_gram54_rightRows.map Grid.ofRows
private theorem box27654_10_gram54_right_eq : splitChild? row27654Orientation.signs box27654_10_gram54_run0 0 0 1 7 (-70799353198145) true = box27654_10_gram54_right := by decide +kernel

private def box27654_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram54_left.bind (run row27654Orientation.signs 1 0x5071))).map Grid.toRows)
private def box27654_10_gram55_run0 : Option (Grid 12) := box27654_10_gram55_run0Rows.map Grid.ofRows
private theorem box27654_10_gram55_run0_eq : (box27654_10_gram54_left.bind (run row27654Orientation.signs 1 0x5071)) = box27654_10_gram55_run0 := by decide +kernel

private theorem box27654_10_gram55_run : box27654_10_gram54_left.bind (run row27654Orientation.signs 1 0x5071) = box27654_10_gram55_run0 :=
  box27654_10_gram55_run0_eq

private def box27654_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram55_run0 0 0 0 7 (111758395046346) false).map Grid.toRows)
private def box27654_10_gram55_left : Option (Grid 12) := box27654_10_gram55_leftRows.map Grid.ofRows
private theorem box27654_10_gram55_left_eq : splitChild? row27654Orientation.signs box27654_10_gram55_run0 0 0 0 7 (111758395046346) false = box27654_10_gram55_left := by decide +kernel

private def box27654_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram55_run0 0 0 0 7 (111758395046346) true).map Grid.toRows)
private def box27654_10_gram55_right : Option (Grid 12) := box27654_10_gram55_rightRows.map Grid.ofRows
private theorem box27654_10_gram55_right_eq : splitChild? row27654Orientation.signs box27654_10_gram55_run0 0 0 0 7 (111758395046346) true = box27654_10_gram55_right := by decide +kernel

private def box27654_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram55_left.bind (run row27654Orientation.signs 32 0xb0848493807387b14371984187b084b0b1707310b0a5a095849390539852a0525071734185218421427043502150b540954091404310b0745074b07280724071))).map Grid.toRows)
private def box27654_10_gram56_run0 : Option (Grid 12) := box27654_10_gram56_run0Rows.map Grid.ofRows
private theorem box27654_10_gram56_run0_eq : (box27654_10_gram55_left.bind (run row27654Orientation.signs 32 0xb0848493807387b14371984187b084b0b1707310b0a5a095849390539852a0525071734185218421427043502150b540954091404310b0745074b07280724071)) = box27654_10_gram56_run0 := by decide +kernel

private theorem box27654_10_gram56_run : box27654_10_gram55_left.bind (run row27654Orientation.signs 32 0xb0848493807387b14371984187b084b0b1707310b0a5a095849390539852a0525071734185218421427043502150b540954091404310b0745074b07280724071) = box27654_10_gram56_run0 :=
  box27654_10_gram56_run0_eq

def box27654_10_gram56 : Tree 12 := .close 32 0xb0848493807387b14371984187b084b0b1707310b0a5a095849390539852a0525071734185218421427043502150b540954091404310b0745074b07280724071
private theorem box27654_10_gram56_checked : box27654_10_gram56.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram55_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram56_run (by decide +kernel)

private theorem box27654_10_gram57_run : box27654_10_gram55_right.bind (run row27654Orientation.signs 0 0x0) = box27654_10_gram55_right :=
  run_from_zero row27654Orientation.signs 0 box27654_10_gram55_right

private def box27654_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram55_right 0 0 1 7 (-75438716631535) false).map Grid.toRows)
private def box27654_10_gram57_left : Option (Grid 12) := box27654_10_gram57_leftRows.map Grid.ofRows
private theorem box27654_10_gram57_left_eq : splitChild? row27654Orientation.signs box27654_10_gram55_right 0 0 1 7 (-75438716631535) false = box27654_10_gram57_left := by decide +kernel

private def box27654_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_10_gram55_right 0 0 1 7 (-75438716631535) true).map Grid.toRows)
private def box27654_10_gram57_right : Option (Grid 12) := box27654_10_gram57_rightRows.map Grid.ofRows
private theorem box27654_10_gram57_right_eq : splitChild? row27654Orientation.signs box27654_10_gram55_right 0 0 1 7 (-75438716631535) true = box27654_10_gram57_right := by decide +kernel

private def box27654_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram57_left.bind (run row27654Orientation.signs 32 0x80b4b0a480948493905380538052847143715071a45195a0a4904350a15085ba50b7a0958475a175a7b4a0b4b0a48593985287b1a871b071a751a4515341a490b1704350a150b540954085b784b750b7a095b175a175a7b4a0b4b0a487b1a451a490b170a150b5409540b0a5a09592539053a05232709540a495a29592539053b54095409053b07273415341435095405471b0715071872132707310))).map Grid.toRows)
private def box27654_10_gram58_run0 : Option (Grid 12) := box27654_10_gram58_run0Rows.map Grid.ofRows
private theorem box27654_10_gram58_run0_eq : (box27654_10_gram57_left.bind (run row27654Orientation.signs 32 0x80b4b0a480948493905380538052847143715071a45195a0a4904350a15085ba50b7a0958475a175a7b4a0b4b0a48593985287b1a871b071a751a4515341a490b1704350a150b540954085b784b750b7a095b175a175a7b4a0b4b0a487b1a451a490b170a150b5409540b0a5a09592539053a05232709540a495a29592539053b54095409053b07273415341435095405471b0715071872132707310)) = box27654_10_gram58_run0 := by decide +kernel

private def box27654_10_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram58_run0.bind (run row27654Orientation.signs 32 0x80b4b0a480948493905380538052847143715071a45195a0a4904350a15085ba50b7a0958475a175a7b4a0b4b0a48593985287b1a871b071a751a4515341a490b1704350a150b540954085b784b750b7a095b175a175a7b4a0b4b0a4))).map Grid.toRows)
private def box27654_10_gram58_run32 : Option (Grid 12) := box27654_10_gram58_run32Rows.map Grid.ofRows
private theorem box27654_10_gram58_run32_eq : (box27654_10_gram58_run0.bind (run row27654Orientation.signs 32 0x80b4b0a480948493905380538052847143715071a45195a0a4904350a15085ba50b7a0958475a175a7b4a0b4b0a48593985287b1a871b071a751a4515341a490b1704350a150b540954085b784b750b7a095b175a175a7b4a0b4b0a4)) = box27654_10_gram58_run32 := by decide +kernel

private def box27654_10_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram58_run32.bind (run row27654Orientation.signs 14 0x80b4b0a480948493905380538052847143715071a45195a0a4904350))).map Grid.toRows)
private def box27654_10_gram58_run64 : Option (Grid 12) := box27654_10_gram58_run64Rows.map Grid.ofRows
private theorem box27654_10_gram58_run64_eq : (box27654_10_gram58_run32.bind (run row27654Orientation.signs 14 0x80b4b0a480948493905380538052847143715071a45195a0a4904350)) = box27654_10_gram58_run64 := by decide +kernel

private theorem box27654_10_gram58_run : box27654_10_gram57_left.bind (run row27654Orientation.signs 78 0x80b4b0a480948493905380538052847143715071a45195a0a4904350a15085ba50b7a0958475a175a7b4a0b4b0a48593985287b1a871b071a751a4515341a490b1704350a150b540954085b784b750b7a095b175a175a7b4a0b4b0a487b1a451a490b170a150b5409540b0a5a09592539053a05232709540a495a29592539053b54095409053b07273415341435095405471b0715071872132707310) = box27654_10_gram58_run64 :=
  run_from_eq row27654Orientation.signs 32 46 0x80b4b0a480948493905380538052847143715071a45195a0a4904350a15085ba50b7a0958475a175a7b4a0b4b0a48593985287b1a871b071a751a4515341a490b1704350a150b540954085b784b750b7a095b175a175a7b4a0b4b0a487b1a451a490b170a150b5409540b0a5a09592539053a05232709540a495a29592539053b54095409053b07273415341435095405471b0715071872132707310 box27654_10_gram58_run0_eq (run_from_eq row27654Orientation.signs 32 14 0x80b4b0a480948493905380538052847143715071a45195a0a4904350a15085ba50b7a0958475a175a7b4a0b4b0a48593985287b1a871b071a751a4515341a490b1704350a150b540954085b784b750b7a095b175a175a7b4a0b4b0a4 box27654_10_gram58_run32_eq (box27654_10_gram58_run64_eq))

def box27654_10_gram58 : Tree 12 := .close 78 0x80b4b0a480948493905380538052847143715071a45195a0a4904350a15085ba50b7a0958475a175a7b4a0b4b0a48593985287b1a871b071a751a4515341a490b1704350a150b540954085b784b750b7a095b175a175a7b4a0b4b0a487b1a451a490b170a150b5409540b0a5a09592539053a05232709540a495a29592539053b54095409053b07273415341435095405471b0715071872132707310
private theorem box27654_10_gram58_checked : box27654_10_gram58.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram57_left = true :=
  Tree.checkToFrom_close_eq box27654_10_gram58_run (by decide +kernel)

private def box27654_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram57_right.bind (run row27654Orientation.signs 26 0xa095a0b4b08484939053b0729852a05284324371b271527142715071852173218021217043503250215095405074547150714071))).map Grid.toRows)
private def box27654_10_gram59_run0 : Option (Grid 12) := box27654_10_gram59_run0Rows.map Grid.ofRows
private theorem box27654_10_gram59_run0_eq : (box27654_10_gram57_right.bind (run row27654Orientation.signs 26 0xa095a0b4b08484939053b0729852a05284324371b271527142715071852173218021217043503250215095405074547150714071)) = box27654_10_gram59_run0 := by decide +kernel

private theorem box27654_10_gram59_run : box27654_10_gram57_right.bind (run row27654Orientation.signs 26 0xa095a0b4b08484939053b0729852a05284324371b271527142715071852173218021217043503250215095405074547150714071) = box27654_10_gram59_run0 :=
  box27654_10_gram59_run0_eq

def box27654_10_gram59 : Tree 12 := .close 26 0xa095a0b4b08484939053b0729852a05284324371b271527142715071852173218021217043503250215095405074547150714071
private theorem box27654_10_gram59_checked : box27654_10_gram59.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram57_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram59_run (by decide +kernel)

def box27654_10_gram57 : Tree 12 := .split 0 0x0 1 7 (-75438716631535) box27654_10_gram58 box27654_10_gram59
private theorem box27654_10_gram57_checked : box27654_10_gram57.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram55_right = true :=
  Tree.checkToFrom_split_eq box27654_10_gram57_run box27654_10_gram57_left_eq box27654_10_gram57_right_eq box27654_10_gram58_checked box27654_10_gram59_checked

def box27654_10_gram55 : Tree 12 := .split 1 0x5071 0 7 (111758395046346) box27654_10_gram56 box27654_10_gram57
private theorem box27654_10_gram55_checked : box27654_10_gram55.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram55_run box27654_10_gram55_left_eq box27654_10_gram55_right_eq box27654_10_gram56_checked box27654_10_gram57_checked

private def box27654_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram54_right.bind (run row27654Orientation.signs 22 0x80b780b4b084b0748493b0738073983284324371407192703270435097409730873073107154547150717351))).map Grid.toRows)
private def box27654_10_gram60_run0 : Option (Grid 12) := box27654_10_gram60_run0Rows.map Grid.ofRows
private theorem box27654_10_gram60_run0_eq : (box27654_10_gram54_right.bind (run row27654Orientation.signs 22 0x80b780b4b084b0748493b0738073983284324371407192703270435097409730873073107154547150717351)) = box27654_10_gram60_run0 := by decide +kernel

private theorem box27654_10_gram60_run : box27654_10_gram54_right.bind (run row27654Orientation.signs 22 0x80b780b4b084b0748493b0738073983284324371407192703270435097409730873073107154547150717351) = box27654_10_gram60_run0 :=
  box27654_10_gram60_run0_eq

def box27654_10_gram60 : Tree 12 := .close 22 0x80b780b4b084b0748493b0738073983284324371407192703270435097409730873073107154547150717351
private theorem box27654_10_gram60_checked : box27654_10_gram60.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram54_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram60_run (by decide +kernel)

def box27654_10_gram54 : Tree 12 := .split 2 0x42b7b287 1 7 (-70799353198145) box27654_10_gram55 box27654_10_gram60
private theorem box27654_10_gram54_checked : box27654_10_gram54.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram50_right = true :=
  Tree.checkToFrom_split_eq box27654_10_gram54_run box27654_10_gram54_left_eq box27654_10_gram54_right_eq box27654_10_gram55_checked box27654_10_gram60_checked

def box27654_10_gram50 : Tree 12 := .split 6 0x87212150b174547150717351 0 7 (106412348532473) box27654_10_gram51 box27654_10_gram54
private theorem box27654_10_gram50_checked : box27654_10_gram50.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box27654_10_gram50_run box27654_10_gram50_left_eq box27654_10_gram50_right_eq box27654_10_gram51_checked box27654_10_gram54_checked

def box27654_10_gram32 : Tree 12 := .split 0 0x0 1 7 (-80078080064924) box27654_10_gram33 box27654_10_gram50
private theorem box27654_10_gram32_checked : box27654_10_gram32.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box27654_10_gram32_run box27654_10_gram32_left_eq box27654_10_gram32_right_eq box27654_10_gram33_checked box27654_10_gram50_checked

def box27654_10_gram26 : Tree 12 := .split 0 0x0 0 7 (95720255504726) box27654_10_gram27 box27654_10_gram32
private theorem box27654_10_gram26_checked : box27654_10_gram26.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box27654_10_gram26_run box27654_10_gram26_left_eq box27654_10_gram26_right_eq box27654_10_gram27_checked box27654_10_gram32_checked

private def box27654_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_10_gram25_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_10_gram61_run0 : Option (Grid 12) := box27654_10_gram61_run0Rows.map Grid.ofRows
private theorem box27654_10_gram61_run0_eq : (box27654_10_gram25_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_10_gram61_run0 := by decide +kernel

private theorem box27654_10_gram61_run : box27654_10_gram25_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_10_gram61_run0 :=
  box27654_10_gram61_run0_eq

def box27654_10_gram61 : Tree 12 := .close 1 0x5471
private theorem box27654_10_gram61_checked : box27654_10_gram61.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box27654_10_gram61_run (by decide +kernel)

def box27654_10_gram25 : Tree 12 := .split 0 0x0 1 7 (-61520626331366) box27654_10_gram26 box27654_10_gram61
private theorem box27654_10_gram25_checked : box27654_10_gram25.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box27654_10_gram25_run box27654_10_gram25_left_eq box27654_10_gram25_right_eq box27654_10_gram26_checked box27654_10_gram61_checked

def box27654_10_gram23 : Tree 12 := .split 2 0x95415471 0 7 (74336069449233) box27654_10_gram24 box27654_10_gram25
theorem box27654_10_gram23_checked : box27654_10_gram23.checkToFrom row27654Orientation.signs (fun _ => false) box27654_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27654_10_gram23_run box27654_10_gram23_left_eq box27654_10_gram23_right_eq box27654_10_gram24_checked box27654_10_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

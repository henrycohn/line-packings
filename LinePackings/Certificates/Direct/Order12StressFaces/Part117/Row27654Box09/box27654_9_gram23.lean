module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box09.Bounds

/-! # Gram checks for row 27654 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_9_gram23_run : box27654_9_gram1_right.bind (run row27654Orientation.signs 0 0x0) = box27654_9_gram1_right :=
  run_from_zero row27654Orientation.signs 0 box27654_9_gram1_right

private def box27654_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram1_right 0 0 0 7 (72883719129266) false).map Grid.toRows)
private def box27654_9_gram23_left : Option (Grid 12) := box27654_9_gram23_leftRows.map Grid.ofRows
private theorem box27654_9_gram23_left_eq : splitChild? row27654Orientation.signs box27654_9_gram1_right 0 0 0 7 (72883719129266) false = box27654_9_gram23_left := by decide +kernel

private def box27654_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram1_right 0 0 0 7 (72883719129266) true).map Grid.toRows)
private def box27654_9_gram23_right : Option (Grid 12) := box27654_9_gram23_rightRows.map Grid.ofRows
private theorem box27654_9_gram23_right_eq : splitChild? row27654Orientation.signs box27654_9_gram1_right 0 0 0 7 (72883719129266) true = box27654_9_gram23_right := by decide +kernel

private def box27654_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram23_left.bind (run row27654Orientation.signs 18 0x80b4b084b082b0724081807184909870847087208710b287807287908490987097408720))).map Grid.toRows)
private def box27654_9_gram24_run0 : Option (Grid 12) := box27654_9_gram24_run0Rows.map Grid.ofRows
private theorem box27654_9_gram24_run0_eq : (box27654_9_gram23_left.bind (run row27654Orientation.signs 18 0x80b4b084b082b0724081807184909870847087208710b287807287908490987097408720)) = box27654_9_gram24_run0 := by decide +kernel

private theorem box27654_9_gram24_run : box27654_9_gram23_left.bind (run row27654Orientation.signs 18 0x80b4b084b082b0724081807184909870847087208710b287807287908490987097408720) = box27654_9_gram24_run0 :=
  box27654_9_gram24_run0_eq

def box27654_9_gram24 : Tree 12 := .close 18 0x80b4b084b082b0724081807184909870847087208710b287807287908490987097408720
private theorem box27654_9_gram24_checked : box27654_9_gram24.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram24_run (by decide +kernel)

private theorem box27654_9_gram25_run : box27654_9_gram23_right.bind (run row27654Orientation.signs 0 0x0) = box27654_9_gram23_right :=
  run_from_zero row27654Orientation.signs 0 box27654_9_gram23_right

private def box27654_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram23_right 0 0 1 7 (-61211255911231) false).map Grid.toRows)
private def box27654_9_gram25_left : Option (Grid 12) := box27654_9_gram25_leftRows.map Grid.ofRows
private theorem box27654_9_gram25_left_eq : splitChild? row27654Orientation.signs box27654_9_gram23_right 0 0 1 7 (-61211255911231) false = box27654_9_gram25_left := by decide +kernel

private def box27654_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram23_right 0 0 1 7 (-61211255911231) true).map Grid.toRows)
private def box27654_9_gram25_right : Option (Grid 12) := box27654_9_gram25_rightRows.map Grid.ofRows
private theorem box27654_9_gram25_right_eq : splitChild? row27654Orientation.signs box27654_9_gram23_right 0 0 1 7 (-61211255911231) true = box27654_9_gram25_right := by decide +kernel

private theorem box27654_9_gram26_run : box27654_9_gram25_left.bind (run row27654Orientation.signs 0 0x0) = box27654_9_gram25_left :=
  run_from_zero row27654Orientation.signs 0 box27654_9_gram25_left

private def box27654_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram25_left 0 0 0 7 (94655923203470) false).map Grid.toRows)
private def box27654_9_gram26_left : Option (Grid 12) := box27654_9_gram26_leftRows.map Grid.ofRows
private theorem box27654_9_gram26_left_eq : splitChild? row27654Orientation.signs box27654_9_gram25_left 0 0 0 7 (94655923203470) false = box27654_9_gram26_left := by decide +kernel

private def box27654_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram25_left 0 0 0 7 (94655923203470) true).map Grid.toRows)
private def box27654_9_gram26_right : Option (Grid 12) := box27654_9_gram26_rightRows.map Grid.ofRows
private theorem box27654_9_gram26_right_eq : splitChild? row27654Orientation.signs box27654_9_gram25_left 0 0 0 7 (94655923203470) true = box27654_9_gram26_right := by decide +kernel

private def box27654_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram26_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27654_9_gram27_run0 : Option (Grid 12) := box27654_9_gram27_run0Rows.map Grid.ofRows
private theorem box27654_9_gram27_run0_eq : (box27654_9_gram26_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_9_gram27_run0 := by decide +kernel

private theorem box27654_9_gram27_run : box27654_9_gram26_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_9_gram27_run0 :=
  box27654_9_gram27_run0_eq

private def box27654_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram27_run0 0 0 1 7 (-80158180435889) false).map Grid.toRows)
private def box27654_9_gram27_left : Option (Grid 12) := box27654_9_gram27_leftRows.map Grid.ofRows
private theorem box27654_9_gram27_left_eq : splitChild? row27654Orientation.signs box27654_9_gram27_run0 0 0 1 7 (-80158180435889) false = box27654_9_gram27_left := by decide +kernel

private def box27654_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram27_run0 0 0 1 7 (-80158180435889) true).map Grid.toRows)
private def box27654_9_gram27_right : Option (Grid 12) := box27654_9_gram27_rightRows.map Grid.ofRows
private theorem box27654_9_gram27_right_eq : splitChild? row27654Orientation.signs box27654_9_gram27_run0 0 0 1 7 (-80158180435889) true = box27654_9_gram27_right := by decide +kernel

private def box27654_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram27_left.bind (run row27654Orientation.signs 21 0x807287909870872080728790987073828072879080728790987087208072879097409741914084714071))).map Grid.toRows)
private def box27654_9_gram28_run0 : Option (Grid 12) := box27654_9_gram28_run0Rows.map Grid.ofRows
private theorem box27654_9_gram28_run0_eq : (box27654_9_gram27_left.bind (run row27654Orientation.signs 21 0x807287909870872080728790987073828072879080728790987087208072879097409741914084714071)) = box27654_9_gram28_run0 := by decide +kernel

private theorem box27654_9_gram28_run : box27654_9_gram27_left.bind (run row27654Orientation.signs 21 0x807287909870872080728790987073828072879080728790987087208072879097409741914084714071) = box27654_9_gram28_run0 :=
  box27654_9_gram28_run0_eq

private def box27654_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram28_run0 0 0 0 7 (83769821166368) false).map Grid.toRows)
private def box27654_9_gram28_left : Option (Grid 12) := box27654_9_gram28_leftRows.map Grid.ofRows
private theorem box27654_9_gram28_left_eq : splitChild? row27654Orientation.signs box27654_9_gram28_run0 0 0 0 7 (83769821166368) false = box27654_9_gram28_left := by decide +kernel

private def box27654_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram28_run0 0 0 0 7 (83769821166368) true).map Grid.toRows)
private def box27654_9_gram28_right : Option (Grid 12) := box27654_9_gram28_rightRows.map Grid.ofRows
private theorem box27654_9_gram28_right_eq : splitChild? row27654Orientation.signs box27654_9_gram28_run0 0 0 0 7 (83769821166368) true = box27654_9_gram28_right := by decide +kernel

private def box27654_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram28_left.bind (run row27654Orientation.signs 11 0x80b7b084b07480734071849098709740872087107310))).map Grid.toRows)
private def box27654_9_gram29_run0 : Option (Grid 12) := box27654_9_gram29_run0Rows.map Grid.ofRows
private theorem box27654_9_gram29_run0_eq : (box27654_9_gram28_left.bind (run row27654Orientation.signs 11 0x80b7b084b07480734071849098709740872087107310)) = box27654_9_gram29_run0 := by decide +kernel

private theorem box27654_9_gram29_run : box27654_9_gram28_left.bind (run row27654Orientation.signs 11 0x80b7b084b07480734071849098709740872087107310) = box27654_9_gram29_run0 :=
  box27654_9_gram29_run0_eq

def box27654_9_gram29 : Tree 12 := .close 11 0x80b7b084b07480734071849098709740872087107310
private theorem box27654_9_gram29_checked : box27654_9_gram29.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram29_run (by decide +kernel)

private def box27654_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram28_right.bind (run row27654Orientation.signs 12 0x80b7b08484708790849098708720807287909740b0744071))).map Grid.toRows)
private def box27654_9_gram30_run0 : Option (Grid 12) := box27654_9_gram30_run0Rows.map Grid.ofRows
private theorem box27654_9_gram30_run0_eq : (box27654_9_gram28_right.bind (run row27654Orientation.signs 12 0x80b7b08484708790849098708720807287909740b0744071)) = box27654_9_gram30_run0 := by decide +kernel

private theorem box27654_9_gram30_run : box27654_9_gram28_right.bind (run row27654Orientation.signs 12 0x80b7b08484708790849098708720807287909740b0744071) = box27654_9_gram30_run0 :=
  box27654_9_gram30_run0_eq

def box27654_9_gram30 : Tree 12 := .close 12 0x80b7b08484708790849098708720807287909740b0744071
private theorem box27654_9_gram30_checked : box27654_9_gram30.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram30_run (by decide +kernel)

def box27654_9_gram28 : Tree 12 := .split 21 0x807287909870872080728790987073828072879080728790987087208072879097409741914084714071 0 7 (83769821166368) box27654_9_gram29 box27654_9_gram30
private theorem box27654_9_gram28_checked : box27654_9_gram28.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram27_left = true :=
  Tree.checkToFrom_split_eq box27654_9_gram28_run box27654_9_gram28_left_eq box27654_9_gram28_right_eq box27654_9_gram29_checked box27654_9_gram30_checked

private def box27654_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram27_right.bind (run row27654Orientation.signs 23 0x80b4b0734081807184b0849098708470b3708720b0738071849098709740973087207310b0747382807240718710))).map Grid.toRows)
private def box27654_9_gram31_run0 : Option (Grid 12) := box27654_9_gram31_run0Rows.map Grid.ofRows
private theorem box27654_9_gram31_run0_eq : (box27654_9_gram27_right.bind (run row27654Orientation.signs 23 0x80b4b0734081807184b0849098708470b3708720b0738071849098709740973087207310b0747382807240718710)) = box27654_9_gram31_run0 := by decide +kernel

private theorem box27654_9_gram31_run : box27654_9_gram27_right.bind (run row27654Orientation.signs 23 0x80b4b0734081807184b0849098708470b3708720b0738071849098709740973087207310b0747382807240718710) = box27654_9_gram31_run0 :=
  box27654_9_gram31_run0_eq

def box27654_9_gram31 : Tree 12 := .close 23 0x80b4b0734081807184b0849098708470b3708720b0738071849098709740973087207310b0747382807240718710
private theorem box27654_9_gram31_checked : box27654_9_gram31.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram31_run (by decide +kernel)

def box27654_9_gram27 : Tree 12 := .split 1 0x8072 1 7 (-80158180435889) box27654_9_gram28 box27654_9_gram31
private theorem box27654_9_gram27_checked : box27654_9_gram27.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box27654_9_gram27_run box27654_9_gram27_left_eq box27654_9_gram27_right_eq box27654_9_gram28_checked box27654_9_gram31_checked

private theorem box27654_9_gram32_run : box27654_9_gram26_right.bind (run row27654Orientation.signs 0 0x0) = box27654_9_gram26_right :=
  run_from_zero row27654Orientation.signs 0 box27654_9_gram26_right

private def box27654_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram26_right 0 0 1 7 (-80158180435889) false).map Grid.toRows)
private def box27654_9_gram32_left : Option (Grid 12) := box27654_9_gram32_leftRows.map Grid.ofRows
private theorem box27654_9_gram32_left_eq : splitChild? row27654Orientation.signs box27654_9_gram26_right 0 0 1 7 (-80158180435889) false = box27654_9_gram32_left := by decide +kernel

private def box27654_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram26_right 0 0 1 7 (-80158180435889) true).map Grid.toRows)
private def box27654_9_gram32_right : Option (Grid 12) := box27654_9_gram32_rightRows.map Grid.ofRows
private theorem box27654_9_gram32_right_eq : splitChild? row27654Orientation.signs box27654_9_gram26_right 0 0 1 7 (-80158180435889) true = box27654_9_gram32_right := by decide +kernel

private theorem box27654_9_gram33_run : box27654_9_gram32_left.bind (run row27654Orientation.signs 0 0x0) = box27654_9_gram32_left :=
  run_from_zero row27654Orientation.signs 0 box27654_9_gram32_left

private def box27654_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram32_left 0 0 0 7 (105542025240572) false).map Grid.toRows)
private def box27654_9_gram33_left : Option (Grid 12) := box27654_9_gram33_leftRows.map Grid.ofRows
private theorem box27654_9_gram33_left_eq : splitChild? row27654Orientation.signs box27654_9_gram32_left 0 0 0 7 (105542025240572) false = box27654_9_gram33_left := by decide +kernel

private def box27654_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram32_left 0 0 0 7 (105542025240572) true).map Grid.toRows)
private def box27654_9_gram33_right : Option (Grid 12) := box27654_9_gram33_rightRows.map Grid.ofRows
private theorem box27654_9_gram33_right_eq : splitChild? row27654Orientation.signs box27654_9_gram32_left 0 0 0 7 (105542025240572) true = box27654_9_gram33_right := by decide +kernel

private def box27654_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram33_left.bind (run row27654Orientation.signs 3 0x42b7b2878072))).map Grid.toRows)
private def box27654_9_gram34_run0 : Option (Grid 12) := box27654_9_gram34_run0Rows.map Grid.ofRows
private theorem box27654_9_gram34_run0_eq : (box27654_9_gram33_left.bind (run row27654Orientation.signs 3 0x42b7b2878072)) = box27654_9_gram34_run0 := by decide +kernel

private theorem box27654_9_gram34_run : box27654_9_gram33_left.bind (run row27654Orientation.signs 3 0x42b7b2878072) = box27654_9_gram34_run0 :=
  box27654_9_gram34_run0_eq

private def box27654_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram34_run0 0 0 1 7 (-89631642698218) false).map Grid.toRows)
private def box27654_9_gram34_left : Option (Grid 12) := box27654_9_gram34_leftRows.map Grid.ofRows
private theorem box27654_9_gram34_left_eq : splitChild? row27654Orientation.signs box27654_9_gram34_run0 0 0 1 7 (-89631642698218) false = box27654_9_gram34_left := by decide +kernel

private def box27654_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram34_run0 0 0 1 7 (-89631642698218) true).map Grid.toRows)
private def box27654_9_gram34_right : Option (Grid 12) := box27654_9_gram34_rightRows.map Grid.ofRows
private theorem box27654_9_gram34_right_eq : splitChild? row27654Orientation.signs box27654_9_gram34_run0 0 0 1 7 (-89631642698218) true = box27654_9_gram34_right := by decide +kernel

private def box27654_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram34_left.bind (run row27654Orientation.signs 4 0xa475547150719741))).map Grid.toRows)
private def box27654_9_gram35_run0 : Option (Grid 12) := box27654_9_gram35_run0Rows.map Grid.ofRows
private theorem box27654_9_gram35_run0_eq : (box27654_9_gram34_left.bind (run row27654Orientation.signs 4 0xa475547150719741)) = box27654_9_gram35_run0 := by decide +kernel

private theorem box27654_9_gram35_run : box27654_9_gram34_left.bind (run row27654Orientation.signs 4 0xa475547150719741) = box27654_9_gram35_run0 :=
  box27654_9_gram35_run0_eq

private def box27654_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram35_run0 0 0 0 7 (100098974222021) false).map Grid.toRows)
private def box27654_9_gram35_left : Option (Grid 12) := box27654_9_gram35_leftRows.map Grid.ofRows
private theorem box27654_9_gram35_left_eq : splitChild? row27654Orientation.signs box27654_9_gram35_run0 0 0 0 7 (100098974222021) false = box27654_9_gram35_left := by decide +kernel

private def box27654_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram35_run0 0 0 0 7 (100098974222021) true).map Grid.toRows)
private def box27654_9_gram35_right : Option (Grid 12) := box27654_9_gram35_rightRows.map Grid.ofRows
private theorem box27654_9_gram35_right_eq : splitChild? row27654Orientation.signs box27654_9_gram35_run0 0 0 0 7 (100098974222021) true = box27654_9_gram35_right := by decide +kernel

private def box27654_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram35_left.bind (run row27654Orientation.signs 32 0xa095a0b4b084849380739053958298528471437152715341872121708450731085b7a097217485934371734153418421879098709270427043509740b540954043105074b07280724071872121707310))).map Grid.toRows)
private def box27654_9_gram36_run0 : Option (Grid 12) := box27654_9_gram36_run0Rows.map Grid.ofRows
private theorem box27654_9_gram36_run0_eq : (box27654_9_gram35_left.bind (run row27654Orientation.signs 32 0xa095a0b4b084849380739053958298528471437152715341872121708450731085b7a097217485934371734153418421879098709270427043509740b540954043105074b07280724071872121707310)) = box27654_9_gram36_run0 := by decide +kernel

private def box27654_9_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram36_run0.bind (run row27654Orientation.signs 8 0xa095a0b4b08484938073905395829852))).map Grid.toRows)
private def box27654_9_gram36_run32 : Option (Grid 12) := box27654_9_gram36_run32Rows.map Grid.ofRows
private theorem box27654_9_gram36_run32_eq : (box27654_9_gram36_run0.bind (run row27654Orientation.signs 8 0xa095a0b4b08484938073905395829852)) = box27654_9_gram36_run32 := by decide +kernel

private theorem box27654_9_gram36_run : box27654_9_gram35_left.bind (run row27654Orientation.signs 40 0xa095a0b4b084849380739053958298528471437152715341872121708450731085b7a097217485934371734153418421879098709270427043509740b540954043105074b07280724071872121707310) = box27654_9_gram36_run32 :=
  run_from_eq row27654Orientation.signs 32 8 0xa095a0b4b084849380739053958298528471437152715341872121708450731085b7a097217485934371734153418421879098709270427043509740b540954043105074b07280724071872121707310 box27654_9_gram36_run0_eq (box27654_9_gram36_run32_eq)

def box27654_9_gram36 : Tree 12 := .close 40 0xa095a0b4b084849380739053958298528471437152715341872121708450731085b7a097217485934371734153418421879098709270427043509740b540954043105074b07280724071872121707310
private theorem box27654_9_gram36_checked : box27654_9_gram36.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram36_run (by decide +kernel)

private def box27654_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram35_right.bind (run row27654Orientation.signs 17 0xb175b9749740b540954097539053b0727341534143509540b2875071872121707310))).map Grid.toRows)
private def box27654_9_gram37_run0 : Option (Grid 12) := box27654_9_gram37_run0Rows.map Grid.ofRows
private theorem box27654_9_gram37_run0_eq : (box27654_9_gram35_right.bind (run row27654Orientation.signs 17 0xb175b9749740b540954097539053b0727341534143509540b2875071872121707310)) = box27654_9_gram37_run0 := by decide +kernel

private theorem box27654_9_gram37_run : box27654_9_gram35_right.bind (run row27654Orientation.signs 17 0xb175b9749740b540954097539053b0727341534143509540b2875071872121707310) = box27654_9_gram37_run0 :=
  box27654_9_gram37_run0_eq

private def box27654_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram37_run0 0 0 1 7 (-94368373829383) false).map Grid.toRows)
private def box27654_9_gram37_left : Option (Grid 12) := box27654_9_gram37_leftRows.map Grid.ofRows
private theorem box27654_9_gram37_left_eq : splitChild? row27654Orientation.signs box27654_9_gram37_run0 0 0 1 7 (-94368373829383) false = box27654_9_gram37_left := by decide +kernel

private def box27654_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram37_run0 0 0 1 7 (-94368373829383) true).map Grid.toRows)
private def box27654_9_gram37_right : Option (Grid 12) := box27654_9_gram37_rightRows.map Grid.ofRows
private theorem box27654_9_gram37_right_eq : splitChild? row27654Orientation.signs box27654_9_gram37_run0 0 0 1 7 (-94368373829383) true = box27654_9_gram37_right := by decide +kernel

private def box27654_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram37_left.bind (run row27654Orientation.signs 29 0x954095ba50a990b850b7b9a5b0a5a095a0b4b98390539852b3528532a45153414031b97092703270b5409540905354714371b071507173417310))).map Grid.toRows)
private def box27654_9_gram38_run0 : Option (Grid 12) := box27654_9_gram38_run0Rows.map Grid.ofRows
private theorem box27654_9_gram38_run0_eq : (box27654_9_gram37_left.bind (run row27654Orientation.signs 29 0x954095ba50a990b850b7b9a5b0a5a095a0b4b98390539852b3528532a45153414031b97092703270b5409540905354714371b071507173417310)) = box27654_9_gram38_run0 := by decide +kernel

private theorem box27654_9_gram38_run : box27654_9_gram37_left.bind (run row27654Orientation.signs 29 0x954095ba50a990b850b7b9a5b0a5a095a0b4b98390539852b3528532a45153414031b97092703270b5409540905354714371b071507173417310) = box27654_9_gram38_run0 :=
  box27654_9_gram38_run0_eq

def box27654_9_gram38 : Tree 12 := .close 29 0x954095ba50a990b850b7b9a5b0a5a095a0b4b98390539852b3528532a45153414031b97092703270b5409540905354714371b071507173417310
private theorem box27654_9_gram38_checked : box27654_9_gram38.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram38_run (by decide +kernel)

private def box27654_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram37_right.bind (run row27654Orientation.signs 32 0x80b4b0a48094b0848073905387b1a45184b0b170a170b0a9a095b0719540a097b1758493b98390539852b35285328432927032709740b5409540905354714371b07150717341))).map Grid.toRows)
private def box27654_9_gram39_run0 : Option (Grid 12) := box27654_9_gram39_run0Rows.map Grid.ofRows
private theorem box27654_9_gram39_run0_eq : (box27654_9_gram37_right.bind (run row27654Orientation.signs 32 0x80b4b0a48094b0848073905387b1a45184b0b170a170b0a9a095b0719540a097b1758493b98390539852b35285328432927032709740b5409540905354714371b07150717341)) = box27654_9_gram39_run0 := by decide +kernel

private def box27654_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram39_run0.bind (run row27654Orientation.signs 3 0x80b4b0a48094))).map Grid.toRows)
private def box27654_9_gram39_run32 : Option (Grid 12) := box27654_9_gram39_run32Rows.map Grid.ofRows
private theorem box27654_9_gram39_run32_eq : (box27654_9_gram39_run0.bind (run row27654Orientation.signs 3 0x80b4b0a48094)) = box27654_9_gram39_run32 := by decide +kernel

private theorem box27654_9_gram39_run : box27654_9_gram37_right.bind (run row27654Orientation.signs 35 0x80b4b0a48094b0848073905387b1a45184b0b170a170b0a9a095b0719540a097b1758493b98390539852b35285328432927032709740b5409540905354714371b07150717341) = box27654_9_gram39_run32 :=
  run_from_eq row27654Orientation.signs 32 3 0x80b4b0a48094b0848073905387b1a45184b0b170a170b0a9a095b0719540a097b1758493b98390539852b35285328432927032709740b5409540905354714371b07150717341 box27654_9_gram39_run0_eq (box27654_9_gram39_run32_eq)

def box27654_9_gram39 : Tree 12 := .close 35 0x80b4b0a48094b0848073905387b1a45184b0b170a170b0a9a095b0719540a097b1758493b98390539852b35285328432927032709740b5409540905354714371b07150717341
private theorem box27654_9_gram39_checked : box27654_9_gram39.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram39_run (by decide +kernel)

def box27654_9_gram37 : Tree 12 := .split 17 0xb175b9749740b540954097539053b0727341534143509540b2875071872121707310 1 7 (-94368373829383) box27654_9_gram38 box27654_9_gram39
private theorem box27654_9_gram37_checked : box27654_9_gram37.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram37_run box27654_9_gram37_left_eq box27654_9_gram37_right_eq box27654_9_gram38_checked box27654_9_gram39_checked

def box27654_9_gram35 : Tree 12 := .split 4 0xa475547150719741 0 7 (100098974222021) box27654_9_gram36 box27654_9_gram37
private theorem box27654_9_gram35_checked : box27654_9_gram35.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box27654_9_gram35_run box27654_9_gram35_left_eq box27654_9_gram35_right_eq box27654_9_gram36_checked box27654_9_gram37_checked

private def box27654_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram34_right.bind (run row27654Orientation.signs 28 0x823080b7b0848493b073807398528432437152718721852132702170731021749253734153414270435095404310b0745074547150714071))).map Grid.toRows)
private def box27654_9_gram40_run0 : Option (Grid 12) := box27654_9_gram40_run0Rows.map Grid.ofRows
private theorem box27654_9_gram40_run0_eq : (box27654_9_gram34_right.bind (run row27654Orientation.signs 28 0x823080b7b0848493b073807398528432437152718721852132702170731021749253734153414270435095404310b0745074547150714071)) = box27654_9_gram40_run0 := by decide +kernel

private theorem box27654_9_gram40_run : box27654_9_gram34_right.bind (run row27654Orientation.signs 28 0x823080b7b0848493b073807398528432437152718721852132702170731021749253734153414270435095404310b0745074547150714071) = box27654_9_gram40_run0 :=
  box27654_9_gram40_run0_eq

def box27654_9_gram40 : Tree 12 := .close 28 0x823080b7b0848493b073807398528432437152718721852132702170731021749253734153414270435095404310b0745074547150714071
private theorem box27654_9_gram40_checked : box27654_9_gram40.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram40_run (by decide +kernel)

def box27654_9_gram34 : Tree 12 := .split 3 0x42b7b2878072 1 7 (-89631642698218) box27654_9_gram35 box27654_9_gram40
private theorem box27654_9_gram34_checked : box27654_9_gram34.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box27654_9_gram34_run box27654_9_gram34_left_eq box27654_9_gram34_right_eq box27654_9_gram35_checked box27654_9_gram40_checked

private theorem box27654_9_gram41_run : box27654_9_gram33_right.bind (run row27654Orientation.signs 0 0x0) = box27654_9_gram33_right :=
  run_from_zero row27654Orientation.signs 0 box27654_9_gram33_right

private def box27654_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram33_right 0 0 1 7 (-89631642698218) false).map Grid.toRows)
private def box27654_9_gram41_left : Option (Grid 12) := box27654_9_gram41_leftRows.map Grid.ofRows
private theorem box27654_9_gram41_left_eq : splitChild? row27654Orientation.signs box27654_9_gram33_right 0 0 1 7 (-89631642698218) false = box27654_9_gram41_left := by decide +kernel

private def box27654_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram33_right 0 0 1 7 (-89631642698218) true).map Grid.toRows)
private def box27654_9_gram41_right : Option (Grid 12) := box27654_9_gram41_rightRows.map Grid.ofRows
private theorem box27654_9_gram41_right_eq : splitChild? row27654Orientation.signs box27654_9_gram33_right 0 0 1 7 (-89631642698218) true = box27654_9_gram41_right := by decide +kernel

private def box27654_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram41_left.bind (run row27654Orientation.signs 32 0x40b880b4b0a4a094849380729852a4518741854184b0a490a4709270a17097409540b0a9a095b9839753925390539852b352a052b0719540a295b1758493905398528532843292703270b5409540975392539053b0724371734153414350954042b7b28754715071872121707310))).map Grid.toRows)
private def box27654_9_gram42_run0 : Option (Grid 12) := box27654_9_gram42_run0Rows.map Grid.ofRows
private theorem box27654_9_gram42_run0_eq : (box27654_9_gram41_left.bind (run row27654Orientation.signs 32 0x40b880b4b0a4a094849380729852a4518741854184b0a490a4709270a17097409540b0a9a095b9839753925390539852b352a052b0719540a295b1758493905398528532843292703270b5409540975392539053b0724371734153414350954042b7b28754715071872121707310)) = box27654_9_gram42_run0 := by decide +kernel

private def box27654_9_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram42_run0.bind (run row27654Orientation.signs 23 0x40b880b4b0a4a094849380729852a4518741854184b0a490a4709270a17097409540b0a9a095b983975392539053))).map Grid.toRows)
private def box27654_9_gram42_run32 : Option (Grid 12) := box27654_9_gram42_run32Rows.map Grid.ofRows
private theorem box27654_9_gram42_run32_eq : (box27654_9_gram42_run0.bind (run row27654Orientation.signs 23 0x40b880b4b0a4a094849380729852a4518741854184b0a490a4709270a17097409540b0a9a095b983975392539053)) = box27654_9_gram42_run32 := by decide +kernel

private theorem box27654_9_gram42_run : box27654_9_gram41_left.bind (run row27654Orientation.signs 55 0x40b880b4b0a4a094849380729852a4518741854184b0a490a4709270a17097409540b0a9a095b9839753925390539852b352a052b0719540a295b1758493905398528532843292703270b5409540975392539053b0724371734153414350954042b7b28754715071872121707310) = box27654_9_gram42_run32 :=
  run_from_eq row27654Orientation.signs 32 23 0x40b880b4b0a4a094849380729852a4518741854184b0a490a4709270a17097409540b0a9a095b9839753925390539852b352a052b0719540a295b1758493905398528532843292703270b5409540975392539053b0724371734153414350954042b7b28754715071872121707310 box27654_9_gram42_run0_eq (box27654_9_gram42_run32_eq)

def box27654_9_gram42 : Tree 12 := .close 55 0x40b880b4b0a4a094849380729852a4518741854184b0a490a4709270a17097409540b0a9a095b9839753925390539852b352a052b0719540a295b1758493905398528532843292703270b5409540975392539053b0724371734153414350954042b7b28754715071872121707310
private theorem box27654_9_gram42_checked : box27654_9_gram42.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram42_run (by decide +kernel)

private def box27654_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram41_right.bind (run row27654Orientation.signs 4 0x4350b17454715071))).map Grid.toRows)
private def box27654_9_gram43_run0 : Option (Grid 12) := box27654_9_gram43_run0Rows.map Grid.ofRows
private theorem box27654_9_gram43_run0_eq : (box27654_9_gram41_right.bind (run row27654Orientation.signs 4 0x4350b17454715071)) = box27654_9_gram43_run0 := by decide +kernel

private theorem box27654_9_gram43_run : box27654_9_gram41_right.bind (run row27654Orientation.signs 4 0x4350b17454715071) = box27654_9_gram43_run0 :=
  box27654_9_gram43_run0_eq

private def box27654_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram43_run0 0 0 0 7 (110985076259123) false).map Grid.toRows)
private def box27654_9_gram43_left : Option (Grid 12) := box27654_9_gram43_leftRows.map Grid.ofRows
private theorem box27654_9_gram43_left_eq : splitChild? row27654Orientation.signs box27654_9_gram43_run0 0 0 0 7 (110985076259123) false = box27654_9_gram43_left := by decide +kernel

private def box27654_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram43_run0 0 0 0 7 (110985076259123) true).map Grid.toRows)
private def box27654_9_gram43_right : Option (Grid 12) := box27654_9_gram43_rightRows.map Grid.ofRows
private theorem box27654_9_gram43_right_eq : splitChild? row27654Orientation.signs box27654_9_gram43_run0 0 0 0 7 (110985076259123) true = box27654_9_gram43_right := by decide +kernel

private theorem box27654_9_gram44_run : box27654_9_gram43_left.bind (run row27654Orientation.signs 0 0x0) = box27654_9_gram43_left :=
  run_from_zero row27654Orientation.signs 0 box27654_9_gram43_left

private def box27654_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram43_left 0 0 1 7 (-84894911567054) false).map Grid.toRows)
private def box27654_9_gram44_left : Option (Grid 12) := box27654_9_gram44_leftRows.map Grid.ofRows
private theorem box27654_9_gram44_left_eq : splitChild? row27654Orientation.signs box27654_9_gram43_left 0 0 1 7 (-84894911567054) false = box27654_9_gram44_left := by decide +kernel

private def box27654_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram43_left 0 0 1 7 (-84894911567054) true).map Grid.toRows)
private def box27654_9_gram44_right : Option (Grid 12) := box27654_9_gram44_rightRows.map Grid.ofRows
private theorem box27654_9_gram44_right_eq : splitChild? row27654Orientation.signs box27654_9_gram43_left 0 0 1 7 (-84894911567054) true = box27654_9_gram44_right := by decide +kernel

private def box27654_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram44_left.bind (run row27654Orientation.signs 30 0x74a5a795a475a7b497a4a753a751a451a490a370a1509740a310a0959053a1529540a495a29597539253905373415341954054714371507173417310))).map Grid.toRows)
private def box27654_9_gram45_run0 : Option (Grid 12) := box27654_9_gram45_run0Rows.map Grid.ofRows
private theorem box27654_9_gram45_run0_eq : (box27654_9_gram44_left.bind (run row27654Orientation.signs 30 0x74a5a795a475a7b497a4a753a751a451a490a370a1509740a310a0959053a1529540a495a29597539253905373415341954054714371507173417310)) = box27654_9_gram45_run0 := by decide +kernel

private theorem box27654_9_gram45_run : box27654_9_gram44_left.bind (run row27654Orientation.signs 30 0x74a5a795a475a7b497a4a753a751a451a490a370a1509740a310a0959053a1529540a495a29597539253905373415341954054714371507173417310) = box27654_9_gram45_run0 :=
  box27654_9_gram45_run0_eq

def box27654_9_gram45 : Tree 12 := .close 30 0x74a5a795a475a7b497a4a753a751a451a490a370a1509740a310a0959053a1529540a495a29597539253905373415341954054714371507173417310
private theorem box27654_9_gram45_checked : box27654_9_gram45.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram45_run (by decide +kernel)

private def box27654_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram44_right.bind (run row27654Orientation.signs 27 0xa095a0b4b0848493a0528052843298718571507187218590427032704350425021509740954091404310b07450745071407197417341))).map Grid.toRows)
private def box27654_9_gram46_run0 : Option (Grid 12) := box27654_9_gram46_run0Rows.map Grid.ofRows
private theorem box27654_9_gram46_run0_eq : (box27654_9_gram44_right.bind (run row27654Orientation.signs 27 0xa095a0b4b0848493a0528052843298718571507187218590427032704350425021509740954091404310b07450745071407197417341)) = box27654_9_gram46_run0 := by decide +kernel

private theorem box27654_9_gram46_run : box27654_9_gram44_right.bind (run row27654Orientation.signs 27 0xa095a0b4b0848493a0528052843298718571507187218590427032704350425021509740954091404310b07450745071407197417341) = box27654_9_gram46_run0 :=
  box27654_9_gram46_run0_eq

def box27654_9_gram46 : Tree 12 := .close 27 0xa095a0b4b0848493a0528052843298718571507187218590427032704350425021509740954091404310b07450745071407197417341
private theorem box27654_9_gram46_checked : box27654_9_gram46.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram46_run (by decide +kernel)

def box27654_9_gram44 : Tree 12 := .split 0 0x0 1 7 (-84894911567054) box27654_9_gram45 box27654_9_gram46
private theorem box27654_9_gram44_checked : box27654_9_gram44.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box27654_9_gram44_run box27654_9_gram44_left_eq box27654_9_gram44_right_eq box27654_9_gram45_checked box27654_9_gram46_checked

private def box27654_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram43_right.bind (run row27654Orientation.signs 28 0xb983a0529540a29592539053985295409053b35285323270b540954092539053b072734153414350954042b7b28750718721327021707310))).map Grid.toRows)
private def box27654_9_gram47_run0 : Option (Grid 12) := box27654_9_gram47_run0Rows.map Grid.ofRows
private theorem box27654_9_gram47_run0_eq : (box27654_9_gram43_right.bind (run row27654Orientation.signs 28 0xb983a0529540a29592539053985295409053b35285323270b540954092539053b072734153414350954042b7b28750718721327021707310)) = box27654_9_gram47_run0 := by decide +kernel

private theorem box27654_9_gram47_run : box27654_9_gram43_right.bind (run row27654Orientation.signs 28 0xb983a0529540a29592539053985295409053b35285323270b540954092539053b072734153414350954042b7b28750718721327021707310) = box27654_9_gram47_run0 :=
  box27654_9_gram47_run0_eq

private def box27654_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram47_run0 0 0 1 7 (-84894911567054) false).map Grid.toRows)
private def box27654_9_gram47_left : Option (Grid 12) := box27654_9_gram47_leftRows.map Grid.ofRows
private theorem box27654_9_gram47_left_eq : splitChild? row27654Orientation.signs box27654_9_gram47_run0 0 0 1 7 (-84894911567054) false = box27654_9_gram47_left := by decide +kernel

private def box27654_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram47_run0 0 0 1 7 (-84894911567054) true).map Grid.toRows)
private def box27654_9_gram47_right : Option (Grid 12) := box27654_9_gram47_rightRows.map Grid.ofRows
private theorem box27654_9_gram47_right_eq : splitChild? row27654Orientation.signs box27654_9_gram47_run0 0 0 1 7 (-84894911567054) true = box27654_9_gram47_right := by decide +kernel

private def box27654_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram47_left.bind (run row27654Orientation.signs 32 0xa431a490a340431040a940b8a095a475a175a7b4a0b4b0a4a094849390539852853284b1a751a4515341403184b0a4903270b170a170a4509540b0a9a0959053843254714371b071507173417310))).map Grid.toRows)
private def box27654_9_gram48_run0 : Option (Grid 12) := box27654_9_gram48_run0Rows.map Grid.ofRows
private theorem box27654_9_gram48_run0_eq : (box27654_9_gram47_left.bind (run row27654Orientation.signs 32 0xa431a490a340431040a940b8a095a475a175a7b4a0b4b0a4a094849390539852853284b1a751a4515341403184b0a4903270b170a170a4509540b0a9a0959053843254714371b071507173417310)) = box27654_9_gram48_run0 := by decide +kernel

private def box27654_9_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram48_run0.bind (run row27654Orientation.signs 7 0xa431a490a340431040a940b8a095))).map Grid.toRows)
private def box27654_9_gram48_run32 : Option (Grid 12) := box27654_9_gram48_run32Rows.map Grid.ofRows
private theorem box27654_9_gram48_run32_eq : (box27654_9_gram48_run0.bind (run row27654Orientation.signs 7 0xa431a490a340431040a940b8a095)) = box27654_9_gram48_run32 := by decide +kernel

private theorem box27654_9_gram48_run : box27654_9_gram47_left.bind (run row27654Orientation.signs 39 0xa431a490a340431040a940b8a095a475a175a7b4a0b4b0a4a094849390539852853284b1a751a4515341403184b0a4903270b170a170a4509540b0a9a0959053843254714371b071507173417310) = box27654_9_gram48_run32 :=
  run_from_eq row27654Orientation.signs 32 7 0xa431a490a340431040a940b8a095a475a175a7b4a0b4b0a4a094849390539852853284b1a751a4515341403184b0a4903270b170a170a4509540b0a9a0959053843254714371b071507173417310 box27654_9_gram48_run0_eq (box27654_9_gram48_run32_eq)

def box27654_9_gram48 : Tree 12 := .close 39 0xa431a490a340431040a940b8a095a475a175a7b4a0b4b0a4a094849390539852853284b1a751a4515341403184b0a4903270b170a170a4509540b0a9a0959053843254714371b071507173417310
private theorem box27654_9_gram48_checked : box27654_9_gram48.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram48_run (by decide +kernel)

private def box27654_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram47_right.bind (run row27654Orientation.signs 32 0x819491748174915495a384939783a95387b184b1a371a751984184b0a370b170a1709540a310b0a950b791a5a095b175a175a7b48493b98390539852b35285328432b071a4515341a490b2703270a450a150b5409540b0a9a095b174905354714371b07150717341))).map Grid.toRows)
private def box27654_9_gram49_run0 : Option (Grid 12) := box27654_9_gram49_run0Rows.map Grid.ofRows
private theorem box27654_9_gram49_run0_eq : (box27654_9_gram47_right.bind (run row27654Orientation.signs 32 0x819491748174915495a384939783a95387b184b1a371a751984184b0a370b170a1709540a310b0a950b791a5a095b175a175a7b48493b98390539852b35285328432b071a4515341a490b2703270a450a150b5409540b0a9a095b174905354714371b07150717341)) = box27654_9_gram49_run0 := by decide +kernel

private def box27654_9_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram49_run0.bind (run row27654Orientation.signs 20 0x819491748174915495a384939783a95387b184b1a371a751984184b0a370b170a1709540a310b0a9))).map Grid.toRows)
private def box27654_9_gram49_run32 : Option (Grid 12) := box27654_9_gram49_run32Rows.map Grid.ofRows
private theorem box27654_9_gram49_run32_eq : (box27654_9_gram49_run0.bind (run row27654Orientation.signs 20 0x819491748174915495a384939783a95387b184b1a371a751984184b0a370b170a1709540a310b0a9)) = box27654_9_gram49_run32 := by decide +kernel

private theorem box27654_9_gram49_run : box27654_9_gram47_right.bind (run row27654Orientation.signs 52 0x819491748174915495a384939783a95387b184b1a371a751984184b0a370b170a1709540a310b0a950b791a5a095b175a175a7b48493b98390539852b35285328432b071a4515341a490b2703270a450a150b5409540b0a9a095b174905354714371b07150717341) = box27654_9_gram49_run32 :=
  run_from_eq row27654Orientation.signs 32 20 0x819491748174915495a384939783a95387b184b1a371a751984184b0a370b170a1709540a310b0a950b791a5a095b175a175a7b48493b98390539852b35285328432b071a4515341a490b2703270a450a150b5409540b0a9a095b174905354714371b07150717341 box27654_9_gram49_run0_eq (box27654_9_gram49_run32_eq)

def box27654_9_gram49 : Tree 12 := .close 52 0x819491748174915495a384939783a95387b184b1a371a751984184b0a370b170a1709540a310b0a950b791a5a095b175a175a7b48493b98390539852b35285328432b071a4515341a490b2703270a450a150b5409540b0a9a095b174905354714371b07150717341
private theorem box27654_9_gram49_checked : box27654_9_gram49.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram49_run (by decide +kernel)

def box27654_9_gram47 : Tree 12 := .split 28 0xb983a0529540a29592539053985295409053b35285323270b540954092539053b072734153414350954042b7b28750718721327021707310 1 7 (-84894911567054) box27654_9_gram48 box27654_9_gram49
private theorem box27654_9_gram47_checked : box27654_9_gram47.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram43_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram47_run box27654_9_gram47_left_eq box27654_9_gram47_right_eq box27654_9_gram48_checked box27654_9_gram49_checked

def box27654_9_gram43 : Tree 12 := .split 4 0x4350b17454715071 0 7 (110985076259123) box27654_9_gram44 box27654_9_gram47
private theorem box27654_9_gram43_checked : box27654_9_gram43.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram41_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram43_run box27654_9_gram43_left_eq box27654_9_gram43_right_eq box27654_9_gram44_checked box27654_9_gram47_checked

def box27654_9_gram41 : Tree 12 := .split 0 0x0 1 7 (-89631642698218) box27654_9_gram42 box27654_9_gram43
private theorem box27654_9_gram41_checked : box27654_9_gram41.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram33_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram41_run box27654_9_gram41_left_eq box27654_9_gram41_right_eq box27654_9_gram42_checked box27654_9_gram43_checked

def box27654_9_gram33 : Tree 12 := .split 0 0x0 0 7 (105542025240572) box27654_9_gram34 box27654_9_gram41
private theorem box27654_9_gram33_checked : box27654_9_gram33.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram32_left = true :=
  Tree.checkToFrom_split_eq box27654_9_gram33_run box27654_9_gram33_left_eq box27654_9_gram33_right_eq box27654_9_gram34_checked box27654_9_gram41_checked

private def box27654_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram32_right.bind (run row27654Orientation.signs 1 0xb174))).map Grid.toRows)
private def box27654_9_gram50_run0 : Option (Grid 12) := box27654_9_gram50_run0Rows.map Grid.ofRows
private theorem box27654_9_gram50_run0_eq : (box27654_9_gram32_right.bind (run row27654Orientation.signs 1 0xb174)) = box27654_9_gram50_run0 := by decide +kernel

private theorem box27654_9_gram50_run : box27654_9_gram32_right.bind (run row27654Orientation.signs 1 0xb174) = box27654_9_gram50_run0 :=
  box27654_9_gram50_run0_eq

private def box27654_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram50_run0 0 0 0 7 (105542025240572) false).map Grid.toRows)
private def box27654_9_gram50_left : Option (Grid 12) := box27654_9_gram50_leftRows.map Grid.ofRows
private theorem box27654_9_gram50_left_eq : splitChild? row27654Orientation.signs box27654_9_gram50_run0 0 0 0 7 (105542025240572) false = box27654_9_gram50_left := by decide +kernel

private def box27654_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram50_run0 0 0 0 7 (105542025240572) true).map Grid.toRows)
private def box27654_9_gram50_right : Option (Grid 12) := box27654_9_gram50_rightRows.map Grid.ofRows
private theorem box27654_9_gram50_right_eq : splitChild? row27654Orientation.signs box27654_9_gram50_run0 0 0 0 7 (105542025240572) true = box27654_9_gram50_right := by decide +kernel

private def box27654_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram50_left.bind (run row27654Orientation.signs 23 0x80b780b4b084b072b28184909870b287b172847187218421802121709740217497414270914042b7b28740718720))).map Grid.toRows)
private def box27654_9_gram51_run0 : Option (Grid 12) := box27654_9_gram51_run0Rows.map Grid.ofRows
private theorem box27654_9_gram51_run0_eq : (box27654_9_gram50_left.bind (run row27654Orientation.signs 23 0x80b780b4b084b072b28184909870b287b172847187218421802121709740217497414270914042b7b28740718720)) = box27654_9_gram51_run0 := by decide +kernel

private theorem box27654_9_gram51_run : box27654_9_gram50_left.bind (run row27654Orientation.signs 23 0x80b780b4b084b072b28184909870b287b172847187218421802121709740217497414270914042b7b28740718720) = box27654_9_gram51_run0 :=
  box27654_9_gram51_run0_eq

def box27654_9_gram51 : Tree 12 := .close 23 0x80b780b4b084b072b28184909870b287b172847187218421802121709740217497414270914042b7b28740718720
private theorem box27654_9_gram51_checked : box27654_9_gram51.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram50_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram51_run (by decide +kernel)

private def box27654_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram50_right.bind (run row27654Orientation.signs 2 0x42b7b287))).map Grid.toRows)
private def box27654_9_gram52_run0 : Option (Grid 12) := box27654_9_gram52_run0Rows.map Grid.ofRows
private theorem box27654_9_gram52_run0_eq : (box27654_9_gram50_right.bind (run row27654Orientation.signs 2 0x42b7b287)) = box27654_9_gram52_run0 := by decide +kernel

private theorem box27654_9_gram52_run : box27654_9_gram50_right.bind (run row27654Orientation.signs 2 0x42b7b287) = box27654_9_gram52_run0 :=
  box27654_9_gram52_run0_eq

private def box27654_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram52_run0 0 0 1 7 (-70684718173560) false).map Grid.toRows)
private def box27654_9_gram52_left : Option (Grid 12) := box27654_9_gram52_leftRows.map Grid.ofRows
private theorem box27654_9_gram52_left_eq : splitChild? row27654Orientation.signs box27654_9_gram52_run0 0 0 1 7 (-70684718173560) false = box27654_9_gram52_left := by decide +kernel

private def box27654_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram52_run0 0 0 1 7 (-70684718173560) true).map Grid.toRows)
private def box27654_9_gram52_right : Option (Grid 12) := box27654_9_gram52_rightRows.map Grid.ofRows
private theorem box27654_9_gram52_right_eq : splitChild? row27654Orientation.signs box27654_9_gram52_run0 0 0 1 7 (-70684718173560) true = box27654_9_gram52_right := by decide +kernel

private def box27654_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram52_left.bind (run row27654Orientation.signs 2 0x54715071))).map Grid.toRows)
private def box27654_9_gram53_run0 : Option (Grid 12) := box27654_9_gram53_run0Rows.map Grid.ofRows
private theorem box27654_9_gram53_run0_eq : (box27654_9_gram52_left.bind (run row27654Orientation.signs 2 0x54715071)) = box27654_9_gram53_run0 := by decide +kernel

private theorem box27654_9_gram53_run : box27654_9_gram52_left.bind (run row27654Orientation.signs 2 0x54715071) = box27654_9_gram53_run0 :=
  box27654_9_gram53_run0_eq

private def box27654_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram53_run0 0 0 0 7 (110985076259123) false).map Grid.toRows)
private def box27654_9_gram53_left : Option (Grid 12) := box27654_9_gram53_leftRows.map Grid.ofRows
private theorem box27654_9_gram53_left_eq : splitChild? row27654Orientation.signs box27654_9_gram53_run0 0 0 0 7 (110985076259123) false = box27654_9_gram53_left := by decide +kernel

private def box27654_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram53_run0 0 0 0 7 (110985076259123) true).map Grid.toRows)
private def box27654_9_gram53_right : Option (Grid 12) := box27654_9_gram53_rightRows.map Grid.ofRows
private theorem box27654_9_gram53_right_eq : splitChild? row27654Orientation.signs box27654_9_gram53_run0 0 0 0 7 (110985076259123) true = box27654_9_gram53_right := by decide +kernel

private def box27654_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram53_left.bind (run row27654Orientation.signs 32 0xb0848493807343719841872184b07310b0a5a0952174849390539852a05250717341534185218421427043502150b540954091404310b0745074b07280724071))).map Grid.toRows)
private def box27654_9_gram54_run0 : Option (Grid 12) := box27654_9_gram54_run0Rows.map Grid.ofRows
private theorem box27654_9_gram54_run0_eq : (box27654_9_gram53_left.bind (run row27654Orientation.signs 32 0xb0848493807343719841872184b07310b0a5a0952174849390539852a05250717341534185218421427043502150b540954091404310b0745074b07280724071)) = box27654_9_gram54_run0 := by decide +kernel

private theorem box27654_9_gram54_run : box27654_9_gram53_left.bind (run row27654Orientation.signs 32 0xb0848493807343719841872184b07310b0a5a0952174849390539852a05250717341534185218421427043502150b540954091404310b0745074b07280724071) = box27654_9_gram54_run0 :=
  box27654_9_gram54_run0_eq

def box27654_9_gram54 : Tree 12 := .close 32 0xb0848493807343719841872184b07310b0a5a0952174849390539852a05250717341534185218421427043502150b540954091404310b0745074b07280724071
private theorem box27654_9_gram54_checked : box27654_9_gram54.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram53_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram54_run (by decide +kernel)

private def box27654_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram53_right.bind (run row27654Orientation.signs 2 0x95405071))).map Grid.toRows)
private def box27654_9_gram55_run0 : Option (Grid 12) := box27654_9_gram55_run0Rows.map Grid.ofRows
private theorem box27654_9_gram55_run0_eq : (box27654_9_gram53_right.bind (run row27654Orientation.signs 2 0x95405071)) = box27654_9_gram55_run0 := by decide +kernel

private theorem box27654_9_gram55_run : box27654_9_gram53_right.bind (run row27654Orientation.signs 2 0x95405071) = box27654_9_gram55_run0 :=
  box27654_9_gram55_run0_eq

private def box27654_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram55_run0 0 0 1 7 (-75421449304725) false).map Grid.toRows)
private def box27654_9_gram55_left : Option (Grid 12) := box27654_9_gram55_leftRows.map Grid.ofRows
private theorem box27654_9_gram55_left_eq : splitChild? row27654Orientation.signs box27654_9_gram55_run0 0 0 1 7 (-75421449304725) false = box27654_9_gram55_left := by decide +kernel

private def box27654_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_9_gram55_run0 0 0 1 7 (-75421449304725) true).map Grid.toRows)
private def box27654_9_gram55_right : Option (Grid 12) := box27654_9_gram55_rightRows.map Grid.ofRows
private theorem box27654_9_gram55_right_eq : splitChild? row27654Orientation.signs box27654_9_gram55_run0 0 0 1 7 (-75421449304725) true = box27654_9_gram55_right := by decide +kernel

private def box27654_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram55_left.bind (run row27654Orientation.signs 32 0x10baa095b071507150b7b175b0a4a451a490a150b540b0a5a0959053b5a2a0529540a495a2959253905353413270435095409053734153414350954090535471b07150717310))).map Grid.toRows)
private def box27654_9_gram56_run0 : Option (Grid 12) := box27654_9_gram56_run0Rows.map Grid.ofRows
private theorem box27654_9_gram56_run0_eq : (box27654_9_gram55_left.bind (run row27654Orientation.signs 32 0x10baa095b071507150b7b175b0a4a451a490a150b540b0a5a0959053b5a2a0529540a495a2959253905353413270435095409053734153414350954090535471b07150717310)) = box27654_9_gram56_run0 := by decide +kernel

private def box27654_9_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram56_run0.bind (run row27654Orientation.signs 3 0x10baa095b071))).map Grid.toRows)
private def box27654_9_gram56_run32 : Option (Grid 12) := box27654_9_gram56_run32Rows.map Grid.ofRows
private theorem box27654_9_gram56_run32_eq : (box27654_9_gram56_run0.bind (run row27654Orientation.signs 3 0x10baa095b071)) = box27654_9_gram56_run32 := by decide +kernel

private theorem box27654_9_gram56_run : box27654_9_gram55_left.bind (run row27654Orientation.signs 35 0x10baa095b071507150b7b175b0a4a451a490a150b540b0a5a0959053b5a2a0529540a495a2959253905353413270435095409053734153414350954090535471b07150717310) = box27654_9_gram56_run32 :=
  run_from_eq row27654Orientation.signs 32 3 0x10baa095b071507150b7b175b0a4a451a490a150b540b0a5a0959053b5a2a0529540a495a2959253905353413270435095409053734153414350954090535471b07150717310 box27654_9_gram56_run0_eq (box27654_9_gram56_run32_eq)

def box27654_9_gram56 : Tree 12 := .close 35 0x10baa095b071507150b7b175b0a4a451a490a150b540b0a5a0959053b5a2a0529540a495a2959253905353413270435095409053734153414350954090535471b07150717310
private theorem box27654_9_gram56_checked : box27654_9_gram56.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram55_left = true :=
  Tree.checkToFrom_close_eq box27654_9_gram56_run (by decide +kernel)

private def box27654_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram55_right.bind (run row27654Orientation.signs 21 0xa095a0b4b08484939053985285218421a0218021427021704350215095404310a475b074507454714071))).map Grid.toRows)
private def box27654_9_gram57_run0 : Option (Grid 12) := box27654_9_gram57_run0Rows.map Grid.ofRows
private theorem box27654_9_gram57_run0_eq : (box27654_9_gram55_right.bind (run row27654Orientation.signs 21 0xa095a0b4b08484939053985285218421a0218021427021704350215095404310a475b074507454714071)) = box27654_9_gram57_run0 := by decide +kernel

private theorem box27654_9_gram57_run : box27654_9_gram55_right.bind (run row27654Orientation.signs 21 0xa095a0b4b08484939053985285218421a0218021427021704350215095404310a475b074507454714071) = box27654_9_gram57_run0 :=
  box27654_9_gram57_run0_eq

def box27654_9_gram57 : Tree 12 := .close 21 0xa095a0b4b08484939053985285218421a0218021427021704350215095404310a475b074507454714071
private theorem box27654_9_gram57_checked : box27654_9_gram57.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram55_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram57_run (by decide +kernel)

def box27654_9_gram55 : Tree 12 := .split 2 0x95405071 1 7 (-75421449304725) box27654_9_gram56 box27654_9_gram57
private theorem box27654_9_gram55_checked : box27654_9_gram55.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram53_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram55_run box27654_9_gram55_left_eq box27654_9_gram55_right_eq box27654_9_gram56_checked box27654_9_gram57_checked

def box27654_9_gram53 : Tree 12 := .split 2 0x54715071 0 7 (110985076259123) box27654_9_gram54 box27654_9_gram55
private theorem box27654_9_gram53_checked : box27654_9_gram53.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram52_left = true :=
  Tree.checkToFrom_split_eq box27654_9_gram53_run box27654_9_gram53_left_eq box27654_9_gram53_right_eq box27654_9_gram54_checked box27654_9_gram55_checked

private def box27654_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram52_right.bind (run row27654Orientation.signs 27 0xa095a0b4b084b07484939852a0528532843280324371507192704270327043509740954097307310a475507471545471507140717351))).map Grid.toRows)
private def box27654_9_gram58_run0 : Option (Grid 12) := box27654_9_gram58_run0Rows.map Grid.ofRows
private theorem box27654_9_gram58_run0_eq : (box27654_9_gram52_right.bind (run row27654Orientation.signs 27 0xa095a0b4b084b07484939852a0528532843280324371507192704270327043509740954097307310a475507471545471507140717351)) = box27654_9_gram58_run0 := by decide +kernel

private theorem box27654_9_gram58_run : box27654_9_gram52_right.bind (run row27654Orientation.signs 27 0xa095a0b4b084b07484939852a0528532843280324371507192704270327043509740954097307310a475507471545471507140717351) = box27654_9_gram58_run0 :=
  box27654_9_gram58_run0_eq

def box27654_9_gram58 : Tree 12 := .close 27 0xa095a0b4b084b07484939852a0528532843280324371507192704270327043509740954097307310a475507471545471507140717351
private theorem box27654_9_gram58_checked : box27654_9_gram58.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram58_run (by decide +kernel)

def box27654_9_gram52 : Tree 12 := .split 2 0x42b7b287 1 7 (-70684718173560) box27654_9_gram53 box27654_9_gram58
private theorem box27654_9_gram52_checked : box27654_9_gram52.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram50_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram52_run box27654_9_gram52_left_eq box27654_9_gram52_right_eq box27654_9_gram53_checked box27654_9_gram58_checked

def box27654_9_gram50 : Tree 12 := .split 1 0xb174 0 7 (105542025240572) box27654_9_gram51 box27654_9_gram52
private theorem box27654_9_gram50_checked : box27654_9_gram50.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram32_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram50_run box27654_9_gram50_left_eq box27654_9_gram50_right_eq box27654_9_gram51_checked box27654_9_gram52_checked

def box27654_9_gram32 : Tree 12 := .split 0 0x0 1 7 (-80158180435889) box27654_9_gram33 box27654_9_gram50
private theorem box27654_9_gram32_checked : box27654_9_gram32.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram32_run box27654_9_gram32_left_eq box27654_9_gram32_right_eq box27654_9_gram33_checked box27654_9_gram50_checked

def box27654_9_gram26 : Tree 12 := .split 0 0x0 0 7 (94655923203470) box27654_9_gram27 box27654_9_gram32
private theorem box27654_9_gram26_checked : box27654_9_gram26.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box27654_9_gram26_run box27654_9_gram26_left_eq box27654_9_gram26_right_eq box27654_9_gram27_checked box27654_9_gram32_checked

private def box27654_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_9_gram25_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_9_gram59_run0 : Option (Grid 12) := box27654_9_gram59_run0Rows.map Grid.ofRows
private theorem box27654_9_gram59_run0_eq : (box27654_9_gram25_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_9_gram59_run0 := by decide +kernel

private theorem box27654_9_gram59_run : box27654_9_gram25_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_9_gram59_run0 :=
  box27654_9_gram59_run0_eq

def box27654_9_gram59 : Tree 12 := .close 1 0x5471
private theorem box27654_9_gram59_checked : box27654_9_gram59.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box27654_9_gram59_run (by decide +kernel)

def box27654_9_gram25 : Tree 12 := .split 0 0x0 1 7 (-61211255911231) box27654_9_gram26 box27654_9_gram59
private theorem box27654_9_gram25_checked : box27654_9_gram25.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram25_run box27654_9_gram25_left_eq box27654_9_gram25_right_eq box27654_9_gram26_checked box27654_9_gram59_checked

def box27654_9_gram23 : Tree 12 := .split 0 0x0 0 7 (72883719129266) box27654_9_gram24 box27654_9_gram25
theorem box27654_9_gram23_checked : box27654_9_gram23.checkToFrom row27654Orientation.signs (fun _ => false) box27654_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27654_9_gram23_run box27654_9_gram23_left_eq box27654_9_gram23_right_eq box27654_9_gram24_checked box27654_9_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

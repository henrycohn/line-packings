module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.Bounds

/-! # Gram checks for row 27679 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_4_gram24_run : box27679_4_gram14_right.bind (run row27679Orientation.signs 0 0x0) = box27679_4_gram14_right :=
  run_from_zero row27679Orientation.signs 0 box27679_4_gram14_right

private def box27679_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram14_right 0 0 3 4 (144928142135798) false).map Grid.toRows)
private def box27679_4_gram24_left : Option (Grid 12) := box27679_4_gram24_leftRows.map Grid.ofRows
private theorem box27679_4_gram24_left_eq : splitChild? row27679Orientation.signs box27679_4_gram14_right 0 0 3 4 (144928142135798) false = box27679_4_gram24_left := by decide +kernel

private def box27679_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram14_right 0 0 3 4 (144928142135798) true).map Grid.toRows)
private def box27679_4_gram24_right : Option (Grid 12) := box27679_4_gram24_rightRows.map Grid.ofRows
private theorem box27679_4_gram24_right_eq : splitChild? row27679Orientation.signs box27679_4_gram14_right 0 0 3 4 (144928142135798) true = box27679_4_gram24_right := by decide +kernel

private def box27679_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram24_left.bind (run row27679Orientation.signs 6 0xb08390438043754154314031))).map Grid.toRows)
private def box27679_4_gram25_run0 : Option (Grid 12) := box27679_4_gram25_run0Rows.map Grid.ofRows
private theorem box27679_4_gram25_run0_eq : (box27679_4_gram24_left.bind (run row27679Orientation.signs 6 0xb08390438043754154314031)) = box27679_4_gram25_run0 := by decide +kernel

private theorem box27679_4_gram25_run : box27679_4_gram24_left.bind (run row27679Orientation.signs 6 0xb08390438043754154314031) = box27679_4_gram25_run0 :=
  box27679_4_gram25_run0_eq

private def box27679_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram25_run0 0 0 1 7 (-111392238559118) false).map Grid.toRows)
private def box27679_4_gram25_left : Option (Grid 12) := box27679_4_gram25_leftRows.map Grid.ofRows
private theorem box27679_4_gram25_left_eq : splitChild? row27679Orientation.signs box27679_4_gram25_run0 0 0 1 7 (-111392238559118) false = box27679_4_gram25_left := by decide +kernel

private def box27679_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram25_run0 0 0 1 7 (-111392238559118) true).map Grid.toRows)
private def box27679_4_gram25_right : Option (Grid 12) := box27679_4_gram25_rightRows.map Grid.ofRows
private theorem box27679_4_gram25_right_eq : splitChild? row27679Orientation.signs box27679_4_gram25_run0 0 0 1 7 (-111392238559118) true = box27679_4_gram25_right := by decide +kernel

private def box27679_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram25_left.bind (run row27679Orientation.signs 32 0x5341a821213032108273a132547121303210a38775635341a821213032108273a1325471974021303210a397a387756353417031a82197402130547182713271754173417041))).map Grid.toRows)
private def box27679_4_gram26_run0 : Option (Grid 12) := box27679_4_gram26_run0Rows.map Grid.ofRows
private theorem box27679_4_gram26_run0_eq : (box27679_4_gram25_left.bind (run row27679Orientation.signs 32 0x5341a821213032108273a132547121303210a38775635341a821213032108273a1325471974021303210a397a387756353417031a82197402130547182713271754173417041)) = box27679_4_gram26_run0 := by decide +kernel

private def box27679_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram26_run0.bind (run row27679Orientation.signs 3 0x5341a8212130))).map Grid.toRows)
private def box27679_4_gram26_run32 : Option (Grid 12) := box27679_4_gram26_run32Rows.map Grid.ofRows
private theorem box27679_4_gram26_run32_eq : (box27679_4_gram26_run0.bind (run row27679Orientation.signs 3 0x5341a8212130)) = box27679_4_gram26_run32 := by decide +kernel

private theorem box27679_4_gram26_run : box27679_4_gram25_left.bind (run row27679Orientation.signs 35 0x5341a821213032108273a132547121303210a38775635341a821213032108273a1325471974021303210a397a387756353417031a82197402130547182713271754173417041) = box27679_4_gram26_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0x5341a821213032108273a132547121303210a38775635341a821213032108273a1325471974021303210a397a387756353417031a82197402130547182713271754173417041 box27679_4_gram26_run0_eq (box27679_4_gram26_run32_eq)

private def box27679_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram26_run32 0 0 3 4 (134810322046235) false).map Grid.toRows)
private def box27679_4_gram26_left : Option (Grid 12) := box27679_4_gram26_leftRows.map Grid.ofRows
private theorem box27679_4_gram26_left_eq : splitChild? row27679Orientation.signs box27679_4_gram26_run32 0 0 3 4 (134810322046235) false = box27679_4_gram26_left := by decide +kernel

private def box27679_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram26_run32 0 0 3 4 (134810322046235) true).map Grid.toRows)
private def box27679_4_gram26_right : Option (Grid 12) := box27679_4_gram26_rightRows.map Grid.ofRows
private theorem box27679_4_gram26_right_eq : splitChild? row27679Orientation.signs box27679_4_gram26_run32 0 0 3 4 (134810322046235) true = box27679_4_gram26_right := by decide +kernel

private def box27679_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram26_left.bind (run row27679Orientation.signs 13 0x75a3a321213053a7a397a387a175756332717541734153415431))).map Grid.toRows)
private def box27679_4_gram27_run0 : Option (Grid 12) := box27679_4_gram27_run0Rows.map Grid.ofRows
private theorem box27679_4_gram27_run0_eq : (box27679_4_gram26_left.bind (run row27679Orientation.signs 13 0x75a3a321213053a7a397a387a175756332717541734153415431)) = box27679_4_gram27_run0 := by decide +kernel

private theorem box27679_4_gram27_run : box27679_4_gram26_left.bind (run row27679Orientation.signs 13 0x75a3a321213053a7a397a387a175756332717541734153415431) = box27679_4_gram27_run0 :=
  box27679_4_gram27_run0_eq

def box27679_4_gram27 : Tree 12 := .close 13 0x75a3a321213053a7a397a387a175756332717541734153415431
private theorem box27679_4_gram27_checked : box27679_4_gram27.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram27_run (by decide +kernel)

private def box27679_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram26_right.bind (run row27679Orientation.signs 32 0xb7a1b791b78197819741983181b991b8b19881a7a897b1a5a975a175a17475a381939873a4539571547198409740b540a397a387b084a4738073756398439143904380437341704150414031))).map Grid.toRows)
private def box27679_4_gram28_run0 : Option (Grid 12) := box27679_4_gram28_run0Rows.map Grid.ofRows
private theorem box27679_4_gram28_run0_eq : (box27679_4_gram26_right.bind (run row27679Orientation.signs 32 0xb7a1b791b78197819741983181b991b8b19881a7a897b1a5a975a175a17475a381939873a4539571547198409740b540a397a387b084a4738073756398439143904380437341704150414031)) = box27679_4_gram28_run0 := by decide +kernel

private def box27679_4_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram28_run0.bind (run row27679Orientation.signs 6 0xb7a1b791b781978197419831))).map Grid.toRows)
private def box27679_4_gram28_run32 : Option (Grid 12) := box27679_4_gram28_run32Rows.map Grid.ofRows
private theorem box27679_4_gram28_run32_eq : (box27679_4_gram28_run0.bind (run row27679Orientation.signs 6 0xb7a1b791b781978197419831)) = box27679_4_gram28_run32 := by decide +kernel

private theorem box27679_4_gram28_run : box27679_4_gram26_right.bind (run row27679Orientation.signs 38 0xb7a1b791b78197819741983181b991b8b19881a7a897b1a5a975a175a17475a381939873a4539571547198409740b540a397a387b084a4738073756398439143904380437341704150414031) = box27679_4_gram28_run32 :=
  run_from_eq row27679Orientation.signs 32 6 0xb7a1b791b78197819741983181b991b8b19881a7a897b1a5a975a175a17475a381939873a4539571547198409740b540a397a387b084a4738073756398439143904380437341704150414031 box27679_4_gram28_run0_eq (box27679_4_gram28_run32_eq)

def box27679_4_gram28 : Tree 12 := .close 38 0xb7a1b791b78197819741983181b991b8b19881a7a897b1a5a975a175a17475a381939873a4539571547198409740b540a397a387b084a4738073756398439143904380437341704150414031
private theorem box27679_4_gram28_checked : box27679_4_gram28.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram28_run (by decide +kernel)

def box27679_4_gram26 : Tree 12 := .split 35 0x5341a821213032108273a132547121303210a38775635341a821213032108273a1325471974021303210a397a387756353417031a82197402130547182713271754173417041 3 4 (134810322046235) box27679_4_gram27 box27679_4_gram28
private theorem box27679_4_gram26_checked : box27679_4_gram26.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram26_run box27679_4_gram26_left_eq box27679_4_gram26_right_eq box27679_4_gram27_checked box27679_4_gram28_checked

private def box27679_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram25_right.bind (run row27679Orientation.signs 6 0x703198409740807373417041))).map Grid.toRows)
private def box27679_4_gram29_run0 : Option (Grid 12) := box27679_4_gram29_run0Rows.map Grid.ofRows
private theorem box27679_4_gram29_run0_eq : (box27679_4_gram25_right.bind (run row27679Orientation.signs 6 0x703198409740807373417041)) = box27679_4_gram29_run0 := by decide +kernel

private theorem box27679_4_gram29_run : box27679_4_gram25_right.bind (run row27679Orientation.signs 6 0x703198409740807373417041) = box27679_4_gram29_run0 :=
  box27679_4_gram29_run0_eq

private def box27679_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram29_run0 0 0 3 4 (134810322046235) false).map Grid.toRows)
private def box27679_4_gram29_left : Option (Grid 12) := box27679_4_gram29_leftRows.map Grid.ofRows
private theorem box27679_4_gram29_left_eq : splitChild? row27679Orientation.signs box27679_4_gram29_run0 0 0 3 4 (134810322046235) false = box27679_4_gram29_left := by decide +kernel

private def box27679_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram29_run0 0 0 3 4 (134810322046235) true).map Grid.toRows)
private def box27679_4_gram29_right : Option (Grid 12) := box27679_4_gram29_rightRows.map Grid.ofRows
private theorem box27679_4_gram29_right_eq : splitChild? row27679Orientation.signs box27679_4_gram29_run0 0 0 3 4 (134810322046235) true = box27679_4_gram29_right := by decide +kernel

private def box27679_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram29_left.bind (run row27679Orientation.signs 25 0xa175a17475a3a4535481534185a7a397a38784715471a8212130321081939873827321737563984391433271754173415431))).map Grid.toRows)
private def box27679_4_gram30_run0 : Option (Grid 12) := box27679_4_gram30_run0Rows.map Grid.ofRows
private theorem box27679_4_gram30_run0_eq : (box27679_4_gram29_left.bind (run row27679Orientation.signs 25 0xa175a17475a3a4535481534185a7a397a38784715471a8212130321081939873827321737563984391433271754173415431)) = box27679_4_gram30_run0 := by decide +kernel

private theorem box27679_4_gram30_run : box27679_4_gram29_left.bind (run row27679Orientation.signs 25 0xa175a17475a3a4535481534185a7a397a38784715471a8212130321081939873827321737563984391433271754173415431) = box27679_4_gram30_run0 :=
  box27679_4_gram30_run0_eq

def box27679_4_gram30 : Tree 12 := .close 25 0xa175a17475a3a4535481534185a7a397a38784715471a8212130321081939873827321737563984391433271754173415431
private theorem box27679_4_gram30_checked : box27679_4_gram30.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram30_run (by decide +kernel)

private def box27679_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram29_right.bind (run row27679Orientation.signs 32 0x81748493819398b1b1a5a175a17475a3a453b571547175baa387b543b7818471b398a897a397b184b1938193987384715471984097408173807398439143734170414031))).map Grid.toRows)
private def box27679_4_gram31_run0 : Option (Grid 12) := box27679_4_gram31_run0Rows.map Grid.ofRows
private theorem box27679_4_gram31_run0_eq : (box27679_4_gram29_right.bind (run row27679Orientation.signs 32 0x81748493819398b1b1a5a175a17475a3a453b571547175baa387b543b7818471b398a897a397b184b1938193987384715471984097408173807398439143734170414031)) = box27679_4_gram31_run0 := by decide +kernel

private def box27679_4_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram31_run0.bind (run row27679Orientation.signs 2 0x81748493))).map Grid.toRows)
private def box27679_4_gram31_run32 : Option (Grid 12) := box27679_4_gram31_run32Rows.map Grid.ofRows
private theorem box27679_4_gram31_run32_eq : (box27679_4_gram31_run0.bind (run row27679Orientation.signs 2 0x81748493)) = box27679_4_gram31_run32 := by decide +kernel

private theorem box27679_4_gram31_run : box27679_4_gram29_right.bind (run row27679Orientation.signs 34 0x81748493819398b1b1a5a175a17475a3a453b571547175baa387b543b7818471b398a897a397b184b1938193987384715471984097408173807398439143734170414031) = box27679_4_gram31_run32 :=
  run_from_eq row27679Orientation.signs 32 2 0x81748493819398b1b1a5a175a17475a3a453b571547175baa387b543b7818471b398a897a397b184b1938193987384715471984097408173807398439143734170414031 box27679_4_gram31_run0_eq (box27679_4_gram31_run32_eq)

def box27679_4_gram31 : Tree 12 := .close 34 0x81748493819398b1b1a5a175a17475a3a453b571547175baa387b543b7818471b398a897a397b184b1938193987384715471984097408173807398439143734170414031
private theorem box27679_4_gram31_checked : box27679_4_gram31.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram31_run (by decide +kernel)

def box27679_4_gram29 : Tree 12 := .split 6 0x703198409740807373417041 3 4 (134810322046235) box27679_4_gram30 box27679_4_gram31
private theorem box27679_4_gram29_checked : box27679_4_gram29.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram29_run box27679_4_gram29_left_eq box27679_4_gram29_right_eq box27679_4_gram30_checked box27679_4_gram31_checked

def box27679_4_gram25 : Tree 12 := .split 6 0xb08390438043754154314031 1 7 (-111392238559118) box27679_4_gram26 box27679_4_gram29
private theorem box27679_4_gram25_checked : box27679_4_gram25.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram25_run box27679_4_gram25_left_eq box27679_4_gram25_right_eq box27679_4_gram26_checked box27679_4_gram29_checked

private def box27679_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram24_right.bind (run row27679Orientation.signs 3 0xb38490434031))).map Grid.toRows)
private def box27679_4_gram32_run0 : Option (Grid 12) := box27679_4_gram32_run0Rows.map Grid.ofRows
private theorem box27679_4_gram32_run0_eq : (box27679_4_gram24_right.bind (run row27679Orientation.signs 3 0xb38490434031)) = box27679_4_gram32_run0 := by decide +kernel

private theorem box27679_4_gram32_run : box27679_4_gram24_right.bind (run row27679Orientation.signs 3 0xb38490434031) = box27679_4_gram32_run0 :=
  box27679_4_gram32_run0_eq

private def box27679_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram32_run0 0 0 1 7 (-111392238559118) false).map Grid.toRows)
private def box27679_4_gram32_left : Option (Grid 12) := box27679_4_gram32_leftRows.map Grid.ofRows
private theorem box27679_4_gram32_left_eq : splitChild? row27679Orientation.signs box27679_4_gram32_run0 0 0 1 7 (-111392238559118) false = box27679_4_gram32_left := by decide +kernel

private def box27679_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram32_run0 0 0 1 7 (-111392238559118) true).map Grid.toRows)
private def box27679_4_gram32_right : Option (Grid 12) := box27679_4_gram32_rightRows.map Grid.ofRows
private theorem box27679_4_gram32_right_eq : splitChild? row27679Orientation.signs box27679_4_gram32_run0 0 0 1 7 (-111392238559118) true = box27679_4_gram32_right := by decide +kernel

private def box27679_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram32_left.bind (run row27679Orientation.signs 6 0x327097405471827173417041))).map Grid.toRows)
private def box27679_4_gram33_run0 : Option (Grid 12) := box27679_4_gram33_run0Rows.map Grid.ofRows
private theorem box27679_4_gram33_run0_eq : (box27679_4_gram32_left.bind (run row27679Orientation.signs 6 0x327097405471827173417041)) = box27679_4_gram33_run0 := by decide +kernel

private theorem box27679_4_gram33_run : box27679_4_gram32_left.bind (run row27679Orientation.signs 6 0x327097405471827173417041) = box27679_4_gram33_run0 :=
  box27679_4_gram33_run0_eq

private def box27679_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram33_run0 0 0 3 4 (155045962225361) false).map Grid.toRows)
private def box27679_4_gram33_left : Option (Grid 12) := box27679_4_gram33_leftRows.map Grid.ofRows
private theorem box27679_4_gram33_left_eq : splitChild? row27679Orientation.signs box27679_4_gram33_run0 0 0 3 4 (155045962225361) false = box27679_4_gram33_left := by decide +kernel

private def box27679_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram33_run0 0 0 3 4 (155045962225361) true).map Grid.toRows)
private def box27679_4_gram33_right : Option (Grid 12) := box27679_4_gram33_rightRows.map Grid.ofRows
private theorem box27679_4_gram33_right_eq : splitChild? row27679Orientation.signs box27679_4_gram33_run0 0 0 3 4 (155045962225361) true = box27679_4_gram33_right := by decide +kernel

private def box27679_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram33_left.bind (run row27679Orientation.signs 32 0xa0b9a097a975b084b054a05475a3a4539571a471547153717541a3415431a9b0b490a94075ba53a7a387a087a475a175a174a854a354b054a05475a3a453a4715471a0515341a321b540854075ba85a7a387a175b084a174217475a3a453b54350435471a821b490427075baa397a387b084b79382732173b543a13254714231a821b490327097408130213075baa397a387b084b793b08382738073b543914390438043327175417341704154314031))).map Grid.toRows)
private def box27679_4_gram34_run0 : Option (Grid 12) := box27679_4_gram34_run0Rows.map Grid.ofRows
private theorem box27679_4_gram34_run0_eq : (box27679_4_gram33_left.bind (run row27679Orientation.signs 32 0xa0b9a097a975b084b054a05475a3a4539571a471547153717541a3415431a9b0b490a94075ba53a7a387a087a475a175a174a854a354b054a05475a3a453a4715471a0515341a321b540854075ba85a7a387a175b084a174217475a3a453b54350435471a821b490427075baa397a387b084b79382732173b543a13254714231a821b490327097408130213075baa397a387b084b793b08382738073b543914390438043327175417341704154314031)) = box27679_4_gram34_run0 := by decide +kernel

private def box27679_4_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram34_run0.bind (run row27679Orientation.signs 32 0xa0b9a097a975b084b054a05475a3a4539571a471547153717541a3415431a9b0b490a94075ba53a7a387a087a475a175a174a854a354b054a05475a3a453a4715471a0515341a321b540854075ba85a7a387a175b084a174217475a3a453b54350435471a821b490427075baa397a387))).map Grid.toRows)
private def box27679_4_gram34_run32 : Option (Grid 12) := box27679_4_gram34_run32Rows.map Grid.ofRows
private theorem box27679_4_gram34_run32_eq : (box27679_4_gram34_run0.bind (run row27679Orientation.signs 32 0xa0b9a097a975b084b054a05475a3a4539571a471547153717541a3415431a9b0b490a94075ba53a7a387a087a475a175a174a854a354b054a05475a3a453a4715471a0515341a321b540854075ba85a7a387a175b084a174217475a3a453b54350435471a821b490427075baa397a387)) = box27679_4_gram34_run32 := by decide +kernel

private def box27679_4_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram34_run32.bind (run row27679Orientation.signs 24 0xa0b9a097a975b084b054a05475a3a4539571a471547153717541a3415431a9b0b490a94075ba53a7a387a087a475a175))).map Grid.toRows)
private def box27679_4_gram34_run64 : Option (Grid 12) := box27679_4_gram34_run64Rows.map Grid.ofRows
private theorem box27679_4_gram34_run64_eq : (box27679_4_gram34_run32.bind (run row27679Orientation.signs 24 0xa0b9a097a975b084b054a05475a3a4539571a471547153717541a3415431a9b0b490a94075ba53a7a387a087a475a175)) = box27679_4_gram34_run64 := by decide +kernel

private theorem box27679_4_gram34_run : box27679_4_gram33_left.bind (run row27679Orientation.signs 88 0xa0b9a097a975b084b054a05475a3a4539571a471547153717541a3415431a9b0b490a94075ba53a7a387a087a475a175a174a854a354b054a05475a3a453a4715471a0515341a321b540854075ba85a7a387a175b084a174217475a3a453b54350435471a821b490427075baa397a387b084b79382732173b543a13254714231a821b490327097408130213075baa397a387b084b793b08382738073b543914390438043327175417341704154314031) = box27679_4_gram34_run64 :=
  run_from_eq row27679Orientation.signs 32 56 0xa0b9a097a975b084b054a05475a3a4539571a471547153717541a3415431a9b0b490a94075ba53a7a387a087a475a175a174a854a354b054a05475a3a453a4715471a0515341a321b540854075ba85a7a387a175b084a174217475a3a453b54350435471a821b490427075baa397a387b084b79382732173b543a13254714231a821b490327097408130213075baa397a387b084b793b08382738073b543914390438043327175417341704154314031 box27679_4_gram34_run0_eq (run_from_eq row27679Orientation.signs 32 24 0xa0b9a097a975b084b054a05475a3a4539571a471547153717541a3415431a9b0b490a94075ba53a7a387a087a475a175a174a854a354b054a05475a3a453a4715471a0515341a321b540854075ba85a7a387a175b084a174217475a3a453b54350435471a821b490427075baa397a387 box27679_4_gram34_run32_eq (box27679_4_gram34_run64_eq))

def box27679_4_gram34 : Tree 12 := .close 88 0xa0b9a097a975b084b054a05475a3a4539571a471547153717541a3415431a9b0b490a94075ba53a7a387a087a475a175a174a854a354b054a05475a3a453a4715471a0515341a321b540854075ba85a7a387a175b084a174217475a3a453b54350435471a821b490427075baa397a387b084b79382732173b543a13254714231a821b490327097408130213075baa397a387b084b793b08382738073b543914390438043327175417341704154314031
private theorem box27679_4_gram34_checked : box27679_4_gram34.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram33_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram34_run (by decide +kernel)

private def box27679_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram33_right.bind (run row27679Orientation.signs 32 0x75ba63977563765376325471534150415431b54075ba63977563765376325471534150415431b54075ba6397756376537632547153415041b54075ba6397756376537632547153415041b54075ba6397b0847563763254715041b490b54075ba6397a175b0847563763254715041b54075ba76535471b54075ba54715041b490b54075bab5435471504175bab0842174b5435471b490427075ba4297b084b793b4909270327097409140b384b084b083b5439143904380437341704154314031))).map Grid.toRows)
private def box27679_4_gram35_run0 : Option (Grid 12) := box27679_4_gram35_run0Rows.map Grid.ofRows
private theorem box27679_4_gram35_run0_eq : (box27679_4_gram33_right.bind (run row27679Orientation.signs 32 0x75ba63977563765376325471534150415431b54075ba63977563765376325471534150415431b54075ba6397756376537632547153415041b54075ba6397756376537632547153415041b54075ba6397b0847563763254715041b490b54075ba6397a175b0847563763254715041b54075ba76535471b54075ba54715041b490b54075bab5435471504175bab0842174b5435471b490427075ba4297b084b793b4909270327097409140b384b084b083b5439143904380437341704154314031)) = box27679_4_gram35_run0 := by decide +kernel

private def box27679_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram35_run0.bind (run row27679Orientation.signs 32 0x75ba63977563765376325471534150415431b54075ba63977563765376325471534150415431b54075ba6397756376537632547153415041b54075ba6397756376537632547153415041b54075ba6397b0847563763254715041b490b54075ba6397a175b0847563763254715041b54075ba76535471b54075ba54715041b490))).map Grid.toRows)
private def box27679_4_gram35_run32 : Option (Grid 12) := box27679_4_gram35_run32Rows.map Grid.ofRows
private theorem box27679_4_gram35_run32_eq : (box27679_4_gram35_run0.bind (run row27679Orientation.signs 32 0x75ba63977563765376325471534150415431b54075ba63977563765376325471534150415431b54075ba6397756376537632547153415041b54075ba6397756376537632547153415041b54075ba6397b0847563763254715041b490b54075ba6397a175b0847563763254715041b54075ba76535471b54075ba54715041b490)) = box27679_4_gram35_run32 := by decide +kernel

private def box27679_4_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram35_run32.bind (run row27679Orientation.signs 32 0x75ba63977563765376325471534150415431b54075ba63977563765376325471534150415431b54075ba6397756376537632547153415041b54075ba63977563))).map Grid.toRows)
private def box27679_4_gram35_run64 : Option (Grid 12) := box27679_4_gram35_run64Rows.map Grid.ofRows
private theorem box27679_4_gram35_run64_eq : (box27679_4_gram35_run32.bind (run row27679Orientation.signs 32 0x75ba63977563765376325471534150415431b54075ba63977563765376325471534150415431b54075ba6397756376537632547153415041b54075ba63977563)) = box27679_4_gram35_run64 := by decide +kernel

private theorem box27679_4_gram35_run : box27679_4_gram33_right.bind (run row27679Orientation.signs 96 0x75ba63977563765376325471534150415431b54075ba63977563765376325471534150415431b54075ba6397756376537632547153415041b54075ba6397756376537632547153415041b54075ba6397b0847563763254715041b490b54075ba6397a175b0847563763254715041b54075ba76535471b54075ba54715041b490b54075bab5435471504175bab0842174b5435471b490427075ba4297b084b793b4909270327097409140b384b084b083b5439143904380437341704154314031) = box27679_4_gram35_run64 :=
  run_from_eq row27679Orientation.signs 32 64 0x75ba63977563765376325471534150415431b54075ba63977563765376325471534150415431b54075ba6397756376537632547153415041b54075ba6397756376537632547153415041b54075ba6397b0847563763254715041b490b54075ba6397a175b0847563763254715041b54075ba76535471b54075ba54715041b490b54075bab5435471504175bab0842174b5435471b490427075ba4297b084b793b4909270327097409140b384b084b083b5439143904380437341704154314031 box27679_4_gram35_run0_eq (run_from_eq row27679Orientation.signs 32 32 0x75ba63977563765376325471534150415431b54075ba63977563765376325471534150415431b54075ba6397756376537632547153415041b54075ba6397756376537632547153415041b54075ba6397b0847563763254715041b490b54075ba6397a175b0847563763254715041b54075ba76535471b54075ba54715041b490 box27679_4_gram35_run32_eq (box27679_4_gram35_run64_eq))

private def box27679_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram35_run64 0 0 1 7 (-116585977371963) false).map Grid.toRows)
private def box27679_4_gram35_left : Option (Grid 12) := box27679_4_gram35_leftRows.map Grid.ofRows
private theorem box27679_4_gram35_left_eq : splitChild? row27679Orientation.signs box27679_4_gram35_run64 0 0 1 7 (-116585977371963) false = box27679_4_gram35_left := by decide +kernel

private def box27679_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram35_run64 0 0 1 7 (-116585977371963) true).map Grid.toRows)
private def box27679_4_gram35_right : Option (Grid 12) := box27679_4_gram35_rightRows.map Grid.ofRows
private theorem box27679_4_gram35_right_eq : splitChild? row27679Orientation.signs box27679_4_gram35_run64 0 0 1 7 (-116585977371963) true = box27679_4_gram35_right := by decide +kernel

private def box27679_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram35_left.bind (run row27679Orientation.signs 18 0x735275ba5296b7935273927032709740b540b084b0548073957154713271734170417531))).map Grid.toRows)
private def box27679_4_gram36_run0 : Option (Grid 12) := box27679_4_gram36_run0Rows.map Grid.ofRows
private theorem box27679_4_gram36_run0_eq : (box27679_4_gram35_left.bind (run row27679Orientation.signs 18 0x735275ba5296b7935273927032709740b540b084b0548073957154713271734170417531)) = box27679_4_gram36_run0 := by decide +kernel

private theorem box27679_4_gram36_run : box27679_4_gram35_left.bind (run row27679Orientation.signs 18 0x735275ba5296b7935273927032709740b540b084b0548073957154713271734170417531) = box27679_4_gram36_run0 :=
  box27679_4_gram36_run0_eq

def box27679_4_gram36 : Tree 12 := .close 18 0x735275ba5296b7935273927032709740b540b084b0548073957154713271734170417531
private theorem box27679_4_gram36_checked : box27679_4_gram36.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram36_run (by decide +kernel)

private def box27679_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram35_right.bind (run row27679Orientation.signs 32 0x75323251523175bab5a753a7a38775965296a375a3652174a854a354b793a673a4737563765376329571a4715471537154319270427032709740b540854075ba85a7a3976397a3877596a175b084b79380737563765376329571847154715371327197417341704150415431a821b540))).map Grid.toRows)
private def box27679_4_gram37_run0 : Option (Grid 12) := box27679_4_gram37_run0Rows.map Grid.ofRows
private theorem box27679_4_gram37_run0_eq : (box27679_4_gram35_right.bind (run row27679Orientation.signs 32 0x75323251523175bab5a753a7a38775965296a375a3652174a854a354b793a673a4737563765376329571a4715471537154319270427032709740b540854075ba85a7a3976397a3877596a175b084b79380737563765376329571847154715371327197417341704150415431a821b540)) = box27679_4_gram37_run0 := by decide +kernel

private def box27679_4_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram37_run0.bind (run row27679Orientation.signs 24 0x75323251523175bab5a753a7a38775965296a375a3652174a854a354b793a673a4737563765376329571a47154715371))).map Grid.toRows)
private def box27679_4_gram37_run32 : Option (Grid 12) := box27679_4_gram37_run32Rows.map Grid.ofRows
private theorem box27679_4_gram37_run32_eq : (box27679_4_gram37_run0.bind (run row27679Orientation.signs 24 0x75323251523175bab5a753a7a38775965296a375a3652174a854a354b793a673a4737563765376329571a47154715371)) = box27679_4_gram37_run32 := by decide +kernel

private theorem box27679_4_gram37_run : box27679_4_gram35_right.bind (run row27679Orientation.signs 56 0x75323251523175bab5a753a7a38775965296a375a3652174a854a354b793a673a4737563765376329571a4715471537154319270427032709740b540854075ba85a7a3976397a3877596a175b084b79380737563765376329571847154715371327197417341704150415431a821b540) = box27679_4_gram37_run32 :=
  run_from_eq row27679Orientation.signs 32 24 0x75323251523175bab5a753a7a38775965296a375a3652174a854a354b793a673a4737563765376329571a4715471537154319270427032709740b540854075ba85a7a3976397a3877596a175b084b79380737563765376329571847154715371327197417341704150415431a821b540 box27679_4_gram37_run0_eq (box27679_4_gram37_run32_eq)

def box27679_4_gram37 : Tree 12 := .close 56 0x75323251523175bab5a753a7a38775965296a375a3652174a854a354b793a673a4737563765376329571a4715471537154319270427032709740b540854075ba85a7a3976397a3877596a175b084b79380737563765376329571847154715371327197417341704150415431a821b540
private theorem box27679_4_gram37_checked : box27679_4_gram37.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram35_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram37_run (by decide +kernel)

def box27679_4_gram35 : Tree 12 := .split 96 0x75ba63977563765376325471534150415431b54075ba63977563765376325471534150415431b54075ba6397756376537632547153415041b54075ba6397756376537632547153415041b54075ba6397b0847563763254715041b490b54075ba6397a175b0847563763254715041b54075ba76535471b54075ba54715041b490b54075bab5435471504175bab0842174b5435471b490427075ba4297b084b793b4909270327097409140b384b084b083b5439143904380437341704154314031 1 7 (-116585977371963) box27679_4_gram36 box27679_4_gram37
private theorem box27679_4_gram35_checked : box27679_4_gram35.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram33_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram35_run box27679_4_gram35_left_eq box27679_4_gram35_right_eq box27679_4_gram36_checked box27679_4_gram37_checked

def box27679_4_gram33 : Tree 12 := .split 6 0x327097405471827173417041 3 4 (155045962225361) box27679_4_gram34 box27679_4_gram35
private theorem box27679_4_gram33_checked : box27679_4_gram33.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram32_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram33_run box27679_4_gram33_left_eq box27679_4_gram33_right_eq box27679_4_gram34_checked box27679_4_gram35_checked

private def box27679_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram32_right.bind (run row27679Orientation.signs 5 0x76533270547173417041))).map Grid.toRows)
private def box27679_4_gram38_run0 : Option (Grid 12) := box27679_4_gram38_run0Rows.map Grid.ofRows
private theorem box27679_4_gram38_run0_eq : (box27679_4_gram32_right.bind (run row27679Orientation.signs 5 0x76533270547173417041)) = box27679_4_gram38_run0 := by decide +kernel

private theorem box27679_4_gram38_run : box27679_4_gram32_right.bind (run row27679Orientation.signs 5 0x76533270547173417041) = box27679_4_gram38_run0 :=
  box27679_4_gram38_run0_eq

private def box27679_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram38_run0 0 0 3 4 (155045962225361) false).map Grid.toRows)
private def box27679_4_gram38_left : Option (Grid 12) := box27679_4_gram38_leftRows.map Grid.ofRows
private theorem box27679_4_gram38_left_eq : splitChild? row27679Orientation.signs box27679_4_gram38_run0 0 0 3 4 (155045962225361) false = box27679_4_gram38_left := by decide +kernel

private def box27679_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram38_run0 0 0 3 4 (155045962225361) true).map Grid.toRows)
private def box27679_4_gram38_right : Option (Grid 12) := box27679_4_gram38_rightRows.map Grid.ofRows
private theorem box27679_4_gram38_right_eq : splitChild? row27679Orientation.signs box27679_4_gram38_run0 0 0 3 4 (155045962225361) true = box27679_4_gram38_right := by decide +kernel

private def box27679_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram38_left.bind (run row27679Orientation.signs 32 0x32a7a29692a532a5a965527475a3a673a653a3525471a3715341a9b0a387a287a0875296a175b084a354b05475a3a8719571a4715471a851a051b490854085a7a387a187a175b084a854a354b05475a3a453a47154717541534150415431b490854085a7a387a187b084a854a354b05475a3a453a47154717541534150415431854085a7a387a187a854a35475a3a453a471547153415041b490854085a7a174b05475a35273a453b54350435471a38775a3a821b490a387b0842174a132a8214270a397a38782732173763284714231a8219270327097409140b0838273817321738073756391439043804375417341704154314031))).map Grid.toRows)
private def box27679_4_gram39_run0 : Option (Grid 12) := box27679_4_gram39_run0Rows.map Grid.ofRows
private theorem box27679_4_gram39_run0_eq : (box27679_4_gram38_left.bind (run row27679Orientation.signs 32 0x32a7a29692a532a5a965527475a3a673a653a3525471a3715341a9b0a387a287a0875296a175b084a354b05475a3a8719571a4715471a851a051b490854085a7a387a187a175b084a854a354b05475a3a453a47154717541534150415431b490854085a7a387a187b084a854a354b05475a3a453a47154717541534150415431854085a7a387a187a854a35475a3a453a471547153415041b490854085a7a174b05475a35273a453b54350435471a38775a3a821b490a387b0842174a132a8214270a397a38782732173763284714231a8219270327097409140b0838273817321738073756391439043804375417341704154314031)) = box27679_4_gram39_run0 := by decide +kernel

private def box27679_4_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram39_run0.bind (run row27679Orientation.signs 32 0x32a7a29692a532a5a965527475a3a673a653a3525471a3715341a9b0a387a287a0875296a175b084a354b05475a3a8719571a4715471a851a051b490854085a7a387a187a175b084a854a354b05475a3a453a47154717541534150415431b490854085a7a387a187b084a854a354b05475a3a453a47154717541534150415431854085a7a387a187a854a35475a3a453a471547153415041b490854085a7a174b05475a35273a453b54350435471a38775a3a821b490))).map Grid.toRows)
private def box27679_4_gram39_run32 : Option (Grid 12) := box27679_4_gram39_run32Rows.map Grid.ofRows
private theorem box27679_4_gram39_run32_eq : (box27679_4_gram39_run0.bind (run row27679Orientation.signs 32 0x32a7a29692a532a5a965527475a3a673a653a3525471a3715341a9b0a387a287a0875296a175b084a354b05475a3a8719571a4715471a851a051b490854085a7a387a187a175b084a854a354b05475a3a453a47154717541534150415431b490854085a7a387a187b084a854a354b05475a3a453a47154717541534150415431854085a7a387a187a854a35475a3a453a471547153415041b490854085a7a174b05475a35273a453b54350435471a38775a3a821b490)) = box27679_4_gram39_run32 := by decide +kernel

private def box27679_4_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram39_run32.bind (run row27679Orientation.signs 32 0x32a7a29692a532a5a965527475a3a673a653a3525471a3715341a9b0a387a287a0875296a175b084a354b05475a3a8719571a4715471a851a051b490854085a7a387a187a175b084a854a354b05475a3a453a47154717541534150415431b490854085a7a387a187b084a854a354b05475a3a453a471))).map Grid.toRows)
private def box27679_4_gram39_run64 : Option (Grid 12) := box27679_4_gram39_run64Rows.map Grid.ofRows
private theorem box27679_4_gram39_run64_eq : (box27679_4_gram39_run32.bind (run row27679Orientation.signs 32 0x32a7a29692a532a5a965527475a3a673a653a3525471a3715341a9b0a387a287a0875296a175b084a354b05475a3a8719571a4715471a851a051b490854085a7a387a187a175b084a854a354b05475a3a453a47154717541534150415431b490854085a7a387a187b084a854a354b05475a3a453a471)) = box27679_4_gram39_run64 := by decide +kernel

private def box27679_4_gram39_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram39_run64.bind (run row27679Orientation.signs 27 0x32a7a29692a532a5a965527475a3a673a653a3525471a3715341a9b0a387a287a0875296a175b084a354b05475a3a8719571a4715471))).map Grid.toRows)
private def box27679_4_gram39_run96 : Option (Grid 12) := box27679_4_gram39_run96Rows.map Grid.ofRows
private theorem box27679_4_gram39_run96_eq : (box27679_4_gram39_run64.bind (run row27679Orientation.signs 27 0x32a7a29692a532a5a965527475a3a673a653a3525471a3715341a9b0a387a287a0875296a175b084a354b05475a3a8719571a4715471)) = box27679_4_gram39_run96 := by decide +kernel

private theorem box27679_4_gram39_run : box27679_4_gram38_left.bind (run row27679Orientation.signs 123 0x32a7a29692a532a5a965527475a3a673a653a3525471a3715341a9b0a387a287a0875296a175b084a354b05475a3a8719571a4715471a851a051b490854085a7a387a187a175b084a854a354b05475a3a453a47154717541534150415431b490854085a7a387a187b084a854a354b05475a3a453a47154717541534150415431854085a7a387a187a854a35475a3a453a471547153415041b490854085a7a174b05475a35273a453b54350435471a38775a3a821b490a387b0842174a132a8214270a397a38782732173763284714231a8219270327097409140b0838273817321738073756391439043804375417341704154314031) = box27679_4_gram39_run96 :=
  run_from_eq row27679Orientation.signs 32 91 0x32a7a29692a532a5a965527475a3a673a653a3525471a3715341a9b0a387a287a0875296a175b084a354b05475a3a8719571a4715471a851a051b490854085a7a387a187a175b084a854a354b05475a3a453a47154717541534150415431b490854085a7a387a187b084a854a354b05475a3a453a47154717541534150415431854085a7a387a187a854a35475a3a453a471547153415041b490854085a7a174b05475a35273a453b54350435471a38775a3a821b490a387b0842174a132a8214270a397a38782732173763284714231a8219270327097409140b0838273817321738073756391439043804375417341704154314031 box27679_4_gram39_run0_eq (run_from_eq row27679Orientation.signs 32 59 0x32a7a29692a532a5a965527475a3a673a653a3525471a3715341a9b0a387a287a0875296a175b084a354b05475a3a8719571a4715471a851a051b490854085a7a387a187a175b084a854a354b05475a3a453a47154717541534150415431b490854085a7a387a187b084a854a354b05475a3a453a47154717541534150415431854085a7a387a187a854a35475a3a453a471547153415041b490854085a7a174b05475a35273a453b54350435471a38775a3a821b490 box27679_4_gram39_run32_eq (run_from_eq row27679Orientation.signs 32 27 0x32a7a29692a532a5a965527475a3a673a653a3525471a3715341a9b0a387a287a0875296a175b084a354b05475a3a8719571a4715471a851a051b490854085a7a387a187a175b084a854a354b05475a3a453a47154717541534150415431b490854085a7a387a187b084a854a354b05475a3a453a471 box27679_4_gram39_run64_eq (box27679_4_gram39_run96_eq)))

def box27679_4_gram39 : Tree 12 := .close 123 0x32a7a29692a532a5a965527475a3a673a653a3525471a3715341a9b0a387a287a0875296a175b084a354b05475a3a8719571a4715471a851a051b490854085a7a387a187a175b084a854a354b05475a3a453a47154717541534150415431b490854085a7a387a187b084a854a354b05475a3a453a47154717541534150415431854085a7a387a187a854a35475a3a453a471547153415041b490854085a7a174b05475a35273a453b54350435471a38775a3a821b490a387b0842174a132a8214270a397a38782732173763284714231a8219270327097409140b0838273817321738073756391439043804375417341704154314031
private theorem box27679_4_gram39_checked : box27679_4_gram39.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram39_run (by decide +kernel)

private def box27679_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram38_right.bind (run row27679Orientation.signs 32 0x75325041a1325471a38775a3a821b49075baa387b084b543a1325471a821b49075baa397b084827321735263b543b790b490327097409140a387b384b084b083914390438043734170414031))).map Grid.toRows)
private def box27679_4_gram40_run0 : Option (Grid 12) := box27679_4_gram40_run0Rows.map Grid.ofRows
private theorem box27679_4_gram40_run0_eq : (box27679_4_gram38_right.bind (run row27679Orientation.signs 32 0x75325041a1325471a38775a3a821b49075baa387b084b543a1325471a821b49075baa397b084827321735263b543b790b490327097409140a387b384b084b083914390438043734170414031)) = box27679_4_gram40_run0 := by decide +kernel

private def box27679_4_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram40_run0.bind (run row27679Orientation.signs 6 0x75325041a1325471a38775a3))).map Grid.toRows)
private def box27679_4_gram40_run32 : Option (Grid 12) := box27679_4_gram40_run32Rows.map Grid.ofRows
private theorem box27679_4_gram40_run32_eq : (box27679_4_gram40_run0.bind (run row27679Orientation.signs 6 0x75325041a1325471a38775a3)) = box27679_4_gram40_run32 := by decide +kernel

private theorem box27679_4_gram40_run : box27679_4_gram38_right.bind (run row27679Orientation.signs 38 0x75325041a1325471a38775a3a821b49075baa387b084b543a1325471a821b49075baa397b084827321735263b543b790b490327097409140a387b384b084b083914390438043734170414031) = box27679_4_gram40_run32 :=
  run_from_eq row27679Orientation.signs 32 6 0x75325041a1325471a38775a3a821b49075baa387b084b543a1325471a821b49075baa397b084827321735263b543b790b490327097409140a387b384b084b083914390438043734170414031 box27679_4_gram40_run0_eq (box27679_4_gram40_run32_eq)

private def box27679_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram40_run32 0 0 1 7 (-106198499746273) false).map Grid.toRows)
private def box27679_4_gram40_left : Option (Grid 12) := box27679_4_gram40_leftRows.map Grid.ofRows
private theorem box27679_4_gram40_left_eq : splitChild? row27679Orientation.signs box27679_4_gram40_run32 0 0 1 7 (-106198499746273) false = box27679_4_gram40_left := by decide +kernel

private def box27679_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram40_run32 0 0 1 7 (-106198499746273) true).map Grid.toRows)
private def box27679_4_gram40_right : Option (Grid 12) := box27679_4_gram40_rightRows.map Grid.ofRows
private theorem box27679_4_gram40_right_eq : splitChild? row27679Orientation.signs box27679_4_gram40_run32 0 0 1 7 (-106198499746273) true = box27679_4_gram40_right := by decide +kernel

private def box27679_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram40_left.bind (run row27679Orientation.signs 32 0x976575a3a35276327532957153715271a32175ba6397a38775965296a175b7932173756376329571a821927032709740b5406397b08475a382738173217380737632847154718271974173417041))).map Grid.toRows)
private def box27679_4_gram41_run0 : Option (Grid 12) := box27679_4_gram41_run0Rows.map Grid.ofRows
private theorem box27679_4_gram41_run0_eq : (box27679_4_gram40_left.bind (run row27679Orientation.signs 32 0x976575a3a35276327532957153715271a32175ba6397a38775965296a175b7932173756376329571a821927032709740b5406397b08475a382738173217380737632847154718271974173417041)) = box27679_4_gram41_run0 := by decide +kernel

private def box27679_4_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram41_run0.bind (run row27679Orientation.signs 7 0x976575a3a3527632753295715371))).map Grid.toRows)
private def box27679_4_gram41_run32 : Option (Grid 12) := box27679_4_gram41_run32Rows.map Grid.ofRows
private theorem box27679_4_gram41_run32_eq : (box27679_4_gram41_run0.bind (run row27679Orientation.signs 7 0x976575a3a3527632753295715371)) = box27679_4_gram41_run32 := by decide +kernel

private theorem box27679_4_gram41_run : box27679_4_gram40_left.bind (run row27679Orientation.signs 39 0x976575a3a35276327532957153715271a32175ba6397a38775965296a175b7932173756376329571a821927032709740b5406397b08475a382738173217380737632847154718271974173417041) = box27679_4_gram41_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0x976575a3a35276327532957153715271a32175ba6397a38775965296a175b7932173756376329571a821927032709740b5406397b08475a382738173217380737632847154718271974173417041 box27679_4_gram41_run0_eq (box27679_4_gram41_run32_eq)

def box27679_4_gram41 : Tree 12 := .close 39 0x976575a3a35276327532957153715271a32175ba6397a38775965296a175b7932173756376329571a821927032709740b5406397b08475a382738173217380737632847154718271974173417041
private theorem box27679_4_gram41_checked : box27679_4_gram41.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram40_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram41_run (by decide +kernel)

private def box27679_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram40_right.bind (run row27679Orientation.signs 25 0x716575a3a3527632a32163976197a3875296a17575a32173756376329571a821927032709740827381732173974173417041))).map Grid.toRows)
private def box27679_4_gram42_run0 : Option (Grid 12) := box27679_4_gram42_run0Rows.map Grid.ofRows
private theorem box27679_4_gram42_run0_eq : (box27679_4_gram40_right.bind (run row27679Orientation.signs 25 0x716575a3a3527632a32163976197a3875296a17575a32173756376329571a821927032709740827381732173974173417041)) = box27679_4_gram42_run0 := by decide +kernel

private theorem box27679_4_gram42_run : box27679_4_gram40_right.bind (run row27679Orientation.signs 25 0x716575a3a3527632a32163976197a3875296a17575a32173756376329571a821927032709740827381732173974173417041) = box27679_4_gram42_run0 :=
  box27679_4_gram42_run0_eq

def box27679_4_gram42 : Tree 12 := .close 25 0x716575a3a3527632a32163976197a3875296a17575a32173756376329571a821927032709740827381732173974173417041
private theorem box27679_4_gram42_checked : box27679_4_gram42.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram40_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram42_run (by decide +kernel)

def box27679_4_gram40 : Tree 12 := .split 38 0x75325041a1325471a38775a3a821b49075baa387b084b543a1325471a821b49075baa397b084827321735263b543b790b490327097409140a387b384b084b083914390438043734170414031 1 7 (-106198499746273) box27679_4_gram41 box27679_4_gram42
private theorem box27679_4_gram40_checked : box27679_4_gram40.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram38_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram40_run box27679_4_gram40_left_eq box27679_4_gram40_right_eq box27679_4_gram41_checked box27679_4_gram42_checked

def box27679_4_gram38 : Tree 12 := .split 5 0x76533270547173417041 3 4 (155045962225361) box27679_4_gram39 box27679_4_gram40
private theorem box27679_4_gram38_checked : box27679_4_gram38.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram32_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram38_run box27679_4_gram38_left_eq box27679_4_gram38_right_eq box27679_4_gram39_checked box27679_4_gram40_checked

def box27679_4_gram32 : Tree 12 := .split 3 0xb38490434031 1 7 (-111392238559118) box27679_4_gram33 box27679_4_gram38
private theorem box27679_4_gram32_checked : box27679_4_gram32.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram24_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram32_run box27679_4_gram32_left_eq box27679_4_gram32_right_eq box27679_4_gram33_checked box27679_4_gram38_checked

def box27679_4_gram24 : Tree 12 := .split 0 0x0 3 4 (144928142135798) box27679_4_gram25 box27679_4_gram32
theorem box27679_4_gram24_checked : box27679_4_gram24.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram24_run box27679_4_gram24_left_eq box27679_4_gram24_right_eq box27679_4_gram25_checked box27679_4_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

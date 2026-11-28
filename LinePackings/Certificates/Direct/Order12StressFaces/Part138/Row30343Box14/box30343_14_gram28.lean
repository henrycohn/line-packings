module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box14.Bounds

/-! # Gram checks for row 30343 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_14_gram28_run : box30343_14_gram0_right.bind (run row30343Orientation.signs 0 0x0) = box30343_14_gram0_right :=
  run_from_zero row30343Orientation.signs 0 box30343_14_gram0_right

private def box30343_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram0_right 0 0 1 7 (-40374376134351) false).map Grid.toRows)
private def box30343_14_gram28_left : Option (Grid 12) := box30343_14_gram28_leftRows.map Grid.ofRows
private theorem box30343_14_gram28_left_eq : splitChild? row30343Orientation.signs box30343_14_gram0_right 0 0 1 7 (-40374376134351) false = box30343_14_gram28_left := by decide +kernel

private def box30343_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram0_right 0 0 1 7 (-40374376134351) true).map Grid.toRows)
private def box30343_14_gram28_right : Option (Grid 12) := box30343_14_gram28_rightRows.map Grid.ofRows
private theorem box30343_14_gram28_right_eq : splitChild? row30343Orientation.signs box30343_14_gram0_right 0 0 1 7 (-40374376134351) true = box30343_14_gram28_right := by decide +kernel

private theorem box30343_14_gram29_run : box30343_14_gram28_left.bind (run row30343Orientation.signs 0 0x0) = box30343_14_gram28_left :=
  run_from_zero row30343Orientation.signs 0 box30343_14_gram28_left

private def box30343_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram28_left 0 0 4 7 (-73149055251517) false).map Grid.toRows)
private def box30343_14_gram29_left : Option (Grid 12) := box30343_14_gram29_leftRows.map Grid.ofRows
private theorem box30343_14_gram29_left_eq : splitChild? row30343Orientation.signs box30343_14_gram28_left 0 0 4 7 (-73149055251517) false = box30343_14_gram29_left := by decide +kernel

private def box30343_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram28_left 0 0 4 7 (-73149055251517) true).map Grid.toRows)
private def box30343_14_gram29_right : Option (Grid 12) := box30343_14_gram29_rightRows.map Grid.ofRows
private theorem box30343_14_gram29_right_eq : splitChild? row30343Orientation.signs box30343_14_gram28_left 0 0 4 7 (-73149055251517) true = box30343_14_gram29_right := by decide +kernel

private def box30343_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram29_left.bind (run row30343Orientation.signs 19 0x319797b49184b174a04174baa9b843b84397a8b475b481b471b481a461a4ba74b374b174a174))).map Grid.toRows)
private def box30343_14_gram30_run0 : Option (Grid 12) := box30343_14_gram30_run0Rows.map Grid.ofRows
private theorem box30343_14_gram30_run0_eq : (box30343_14_gram29_left.bind (run row30343Orientation.signs 19 0x319797b49184b174a04174baa9b843b84397a8b475b481b471b481a461a4ba74b374b174a174)) = box30343_14_gram30_run0 := by decide +kernel

private theorem box30343_14_gram30_run : box30343_14_gram29_left.bind (run row30343Orientation.signs 19 0x319797b49184b174a04174baa9b843b84397a8b475b481b471b481a461a4ba74b374b174a174) = box30343_14_gram30_run0 :=
  box30343_14_gram30_run0_eq

private def box30343_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram30_run0 0 0 1 7 (-68795301580784) false).map Grid.toRows)
private def box30343_14_gram30_left : Option (Grid 12) := box30343_14_gram30_leftRows.map Grid.ofRows
private theorem box30343_14_gram30_left_eq : splitChild? row30343Orientation.signs box30343_14_gram30_run0 0 0 1 7 (-68795301580784) false = box30343_14_gram30_left := by decide +kernel

private def box30343_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram30_run0 0 0 1 7 (-68795301580784) true).map Grid.toRows)
private def box30343_14_gram30_right : Option (Grid 12) := box30343_14_gram30_rightRows.map Grid.ofRows
private theorem box30343_14_gram30_right_eq : splitChild? row30343Orientation.signs box30343_14_gram30_run0 0 0 1 7 (-68795301580784) true = box30343_14_gram30_right := by decide +kernel

private def box30343_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram30_left.bind (run row30343Orientation.signs 15 0x74baa8949184ba7454b174baa9b481b4ba74b17474baba74725190414031))).map Grid.toRows)
private def box30343_14_gram31_run0 : Option (Grid 12) := box30343_14_gram31_run0Rows.map Grid.ofRows
private theorem box30343_14_gram31_run0_eq : (box30343_14_gram30_left.bind (run row30343Orientation.signs 15 0x74baa8949184ba7454b174baa9b481b4ba74b17474baba74725190414031)) = box30343_14_gram31_run0 := by decide +kernel

private theorem box30343_14_gram31_run : box30343_14_gram30_left.bind (run row30343Orientation.signs 15 0x74baa8949184ba7454b174baa9b481b4ba74b17474baba74725190414031) = box30343_14_gram31_run0 :=
  box30343_14_gram31_run0_eq

private def box30343_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram31_run0 0 0 4 7 (-86311399983385) false).map Grid.toRows)
private def box30343_14_gram31_left : Option (Grid 12) := box30343_14_gram31_leftRows.map Grid.ofRows
private theorem box30343_14_gram31_left_eq : splitChild? row30343Orientation.signs box30343_14_gram31_run0 0 0 4 7 (-86311399983385) false = box30343_14_gram31_left := by decide +kernel

private def box30343_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram31_run0 0 0 4 7 (-86311399983385) true).map Grid.toRows)
private def box30343_14_gram31_right : Option (Grid 12) := box30343_14_gram31_rightRows.map Grid.ofRows
private theorem box30343_14_gram31_right_eq : splitChild? row30343Orientation.signs box30343_14_gram31_run0 0 0 4 7 (-86311399983385) true = box30343_14_gram31_right := by decide +kernel

private def box30343_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram31_left.bind (run row30343Orientation.signs 29 0xa09690526052a0b160b1b09150419031403161a993b843b8b6a865a831979587b38792a6a9b4a8b497b487b4a5b495b491a4ba74b174a174b074))).map Grid.toRows)
private def box30343_14_gram32_run0 : Option (Grid 12) := box30343_14_gram32_run0Rows.map Grid.ofRows
private theorem box30343_14_gram32_run0_eq : (box30343_14_gram31_left.bind (run row30343Orientation.signs 29 0xa09690526052a0b160b1b09150419031403161a993b843b8b6a865a831979587b38792a6a9b4a8b497b487b4a5b495b491a4ba74b174a174b074)) = box30343_14_gram32_run0 := by decide +kernel

private theorem box30343_14_gram32_run : box30343_14_gram31_left.bind (run row30343Orientation.signs 29 0xa09690526052a0b160b1b09150419031403161a993b843b8b6a865a831979587b38792a6a9b4a8b497b487b4a5b495b491a4ba74b174a174b074) = box30343_14_gram32_run0 :=
  box30343_14_gram32_run0_eq

def box30343_14_gram32 : Tree 12 := .close 29 0xa09690526052a0b160b1b09150419031403161a993b843b8b6a865a831979587b38792a6a9b4a8b497b487b4a5b495b491a4ba74b174a174b074
private theorem box30343_14_gram32_checked : box30343_14_gram32.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box30343_14_gram32_run (by decide +kernel)

private def box30343_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram31_right.bind (run row30343Orientation.signs 31 0xa09690626052a0b160b1b0915041923190314031321061a993b843b8b6a865a831b731972197b387938792a6a9b4a8b497b487b4a5b4ba74b174a174b074))).map Grid.toRows)
private def box30343_14_gram33_run0 : Option (Grid 12) := box30343_14_gram33_run0Rows.map Grid.ofRows
private theorem box30343_14_gram33_run0_eq : (box30343_14_gram31_right.bind (run row30343Orientation.signs 31 0xa09690626052a0b160b1b0915041923190314031321061a993b843b8b6a865a831b731972197b387938792a6a9b4a8b497b487b4a5b4ba74b174a174b074)) = box30343_14_gram33_run0 := by decide +kernel

private theorem box30343_14_gram33_run : box30343_14_gram31_right.bind (run row30343Orientation.signs 31 0xa09690626052a0b160b1b0915041923190314031321061a993b843b8b6a865a831b731972197b387938792a6a9b4a8b497b487b4a5b4ba74b174a174b074) = box30343_14_gram33_run0 :=
  box30343_14_gram33_run0_eq

def box30343_14_gram33 : Tree 12 := .close 31 0xa09690626052a0b160b1b0915041923190314031321061a993b843b8b6a865a831b731972197b387938792a6a9b4a8b497b487b4a5b4ba74b174a174b074
private theorem box30343_14_gram33_checked : box30343_14_gram33.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box30343_14_gram33_run (by decide +kernel)

def box30343_14_gram31 : Tree 12 := .split 15 0x74baa8949184ba7454b174baa9b481b4ba74b17474baba74725190414031 4 7 (-86311399983385) box30343_14_gram32 box30343_14_gram33
private theorem box30343_14_gram31_checked : box30343_14_gram31.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box30343_14_gram31_run box30343_14_gram31_left_eq box30343_14_gram31_right_eq box30343_14_gram32_checked box30343_14_gram33_checked

private def box30343_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram30_right.bind (run row30343Orientation.signs 32 0x953292312130321021a993b853b731b7b38792a6a296a9b487b495b475b495a49184ba74a574a17475b174b154b1547192312130321031b73197219792a6a9b497b4a5b475b481b4ba74b17474b154b154717251))).map Grid.toRows)
private def box30343_14_gram34_run0 : Option (Grid 12) := box30343_14_gram34_run0Rows.map Grid.ofRows
private theorem box30343_14_gram34_run0_eq : (box30343_14_gram30_right.bind (run row30343Orientation.signs 32 0x953292312130321021a993b853b731b7b38792a6a296a9b487b495b475b495a49184ba74a574a17475b174b154b1547192312130321031b73197219792a6a9b497b4a5b475b481b4ba74b17474b154b154717251)) = box30343_14_gram34_run0 := by decide +kernel

private def box30343_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram34_run0.bind (run row30343Orientation.signs 10 0x953292312130321021a993b853b731b7b38792a6))).map Grid.toRows)
private def box30343_14_gram34_run32 : Option (Grid 12) := box30343_14_gram34_run32Rows.map Grid.ofRows
private theorem box30343_14_gram34_run32_eq : (box30343_14_gram34_run0.bind (run row30343Orientation.signs 10 0x953292312130321021a993b853b731b7b38792a6)) = box30343_14_gram34_run32 := by decide +kernel

private theorem box30343_14_gram34_run : box30343_14_gram30_right.bind (run row30343Orientation.signs 42 0x953292312130321021a993b853b731b7b38792a6a296a9b487b495b475b495a49184ba74a574a17475b174b154b1547192312130321031b73197219792a6a9b497b4a5b475b481b4ba74b17474b154b154717251) = box30343_14_gram34_run32 :=
  run_from_eq row30343Orientation.signs 32 10 0x953292312130321021a993b853b731b7b38792a6a296a9b487b495b475b495a49184ba74a574a17475b174b154b1547192312130321031b73197219792a6a9b497b4a5b475b481b4ba74b17474b154b154717251 box30343_14_gram34_run0_eq (box30343_14_gram34_run32_eq)

def box30343_14_gram34 : Tree 12 := .close 42 0x953292312130321021a993b853b731b7b38792a6a296a9b487b495b475b495a49184ba74a574a17475b174b154b1547192312130321031b73197219792a6a9b497b4a5b475b481b4ba74b17474b154b154717251
private theorem box30343_14_gram34_checked : box30343_14_gram34.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box30343_14_gram34_run (by decide +kernel)

def box30343_14_gram30 : Tree 12 := .split 19 0x319797b49184b174a04174baa9b843b84397a8b475b481b471b481a461a4ba74b374b174a174 1 7 (-68795301580784) box30343_14_gram31 box30343_14_gram34
private theorem box30343_14_gram30_checked : box30343_14_gram30.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box30343_14_gram30_run box30343_14_gram30_left_eq box30343_14_gram30_right_eq box30343_14_gram31_checked box30343_14_gram34_checked

private theorem box30343_14_gram35_run : box30343_14_gram29_right.bind (run row30343Orientation.signs 0 0x0) = box30343_14_gram29_right :=
  run_from_zero row30343Orientation.signs 0 box30343_14_gram29_right

private def box30343_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram29_right 0 0 1 7 (-64691604477046) false).map Grid.toRows)
private def box30343_14_gram35_left : Option (Grid 12) := box30343_14_gram35_leftRows.map Grid.ofRows
private theorem box30343_14_gram35_left_eq : splitChild? row30343Orientation.signs box30343_14_gram29_right 0 0 1 7 (-64691604477046) false = box30343_14_gram35_left := by decide +kernel

private def box30343_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram29_right 0 0 1 7 (-64691604477046) true).map Grid.toRows)
private def box30343_14_gram35_right : Option (Grid 12) := box30343_14_gram35_rightRows.map Grid.ofRows
private theorem box30343_14_gram35_right_eq : splitChild? row30343Orientation.signs box30343_14_gram29_right 0 0 1 7 (-64691604477046) true = box30343_14_gram35_right := by decide +kernel

private theorem box30343_14_gram36_run : box30343_14_gram35_left.bind (run row30343Orientation.signs 0 0x0) = box30343_14_gram35_left :=
  run_from_zero row30343Orientation.signs 0 box30343_14_gram35_left

private def box30343_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram35_left 0 0 4 7 (-50963708755114) false).map Grid.toRows)
private def box30343_14_gram36_left : Option (Grid 12) := box30343_14_gram36_leftRows.map Grid.ofRows
private theorem box30343_14_gram36_left_eq : splitChild? row30343Orientation.signs box30343_14_gram35_left 0 0 4 7 (-50963708755114) false = box30343_14_gram36_left := by decide +kernel

private def box30343_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram35_left 0 0 4 7 (-50963708755114) true).map Grid.toRows)
private def box30343_14_gram36_right : Option (Grid 12) := box30343_14_gram36_rightRows.map Grid.ofRows
private theorem box30343_14_gram36_right_eq : splitChild? row30343Orientation.signs box30343_14_gram35_left 0 0 4 7 (-50963708755114) true = box30343_14_gram36_right := by decide +kernel

private def box30343_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram36_left.bind (run row30343Orientation.signs 32 0x931090a660b46052a0b1b05165a8a5b485b450435471531053b775b45043547175b4547153b775b4547175b4b04354714031319775b4a89491845471904164a9a9b475b481b4917454b1b041a0414031a9b893b843b8b6a881973197b38797b487b4ba74b174a174))).map Grid.toRows)
private def box30343_14_gram37_run0 : Option (Grid 12) := box30343_14_gram37_run0Rows.map Grid.ofRows
private theorem box30343_14_gram37_run0_eq : (box30343_14_gram36_left.bind (run row30343Orientation.signs 32 0x931090a660b46052a0b1b05165a8a5b485b450435471531053b775b45043547175b4547153b775b4547175b4b04354714031319775b4a89491845471904164a9a9b475b481b4917454b1b041a0414031a9b893b843b8b6a881973197b38797b487b4ba74b174a174)) = box30343_14_gram37_run0 := by decide +kernel

private def box30343_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram37_run0.bind (run row30343Orientation.signs 20 0x931090a660b46052a0b1b05165a8a5b485b450435471531053b775b45043547175b4547153b775b4))).map Grid.toRows)
private def box30343_14_gram37_run32 : Option (Grid 12) := box30343_14_gram37_run32Rows.map Grid.ofRows
private theorem box30343_14_gram37_run32_eq : (box30343_14_gram37_run0.bind (run row30343Orientation.signs 20 0x931090a660b46052a0b1b05165a8a5b485b450435471531053b775b45043547175b4547153b775b4)) = box30343_14_gram37_run32 := by decide +kernel

private theorem box30343_14_gram37_run : box30343_14_gram36_left.bind (run row30343Orientation.signs 52 0x931090a660b46052a0b1b05165a8a5b485b450435471531053b775b45043547175b4547153b775b4547175b4b04354714031319775b4a89491845471904164a9a9b475b481b4917454b1b041a0414031a9b893b843b8b6a881973197b38797b487b4ba74b174a174) = box30343_14_gram37_run32 :=
  run_from_eq row30343Orientation.signs 32 20 0x931090a660b46052a0b1b05165a8a5b485b450435471531053b775b45043547175b4547153b775b4547175b4b04354714031319775b4a89491845471904164a9a9b475b481b4917454b1b041a0414031a9b893b843b8b6a881973197b38797b487b4ba74b174a174 box30343_14_gram37_run0_eq (box30343_14_gram37_run32_eq)

def box30343_14_gram37 : Tree 12 := .close 52 0x931090a660b46052a0b1b05165a8a5b485b450435471531053b775b45043547175b4547153b775b4547175b4b04354714031319775b4a89491845471904164a9a9b475b481b4917454b1b041a0414031a9b893b843b8b6a881973197b38797b487b4ba74b174a174
private theorem box30343_14_gram37_checked : box30343_14_gram37.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box30343_14_gram37_run (by decide +kernel)

private def box30343_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram36_right.bind (run row30343Orientation.signs 32 0x4073405370435062547140717051531065a860a853974385a085a5b495b485b475b480735043a0b15471b0517051531075b4b154b04350435471a041403153105397319795b475b491745043957154715041403193b843b853b7b39753973197b387a8b497b487b495b475b4ba74b174a1749174b073547140717041))).map Grid.toRows)
private def box30343_14_gram38_run0 : Option (Grid 12) := box30343_14_gram38_run0Rows.map Grid.ofRows
private theorem box30343_14_gram38_run0_eq : (box30343_14_gram36_right.bind (run row30343Orientation.signs 32 0x4073405370435062547140717051531065a860a853974385a085a5b495b485b475b480735043a0b15471b0517051531075b4b154b04350435471a041403153105397319795b475b491745043957154715041403193b843b853b7b39753973197b387a8b497b487b495b475b4ba74b174a1749174b073547140717041)) = box30343_14_gram38_run0 := by decide +kernel

private def box30343_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram38_run0.bind (run row30343Orientation.signs 30 0x4073405370435062547140717051531065a860a853974385a085a5b495b485b475b480735043a0b15471b0517051531075b4b154b04350435471a041))).map Grid.toRows)
private def box30343_14_gram38_run32 : Option (Grid 12) := box30343_14_gram38_run32Rows.map Grid.ofRows
private theorem box30343_14_gram38_run32_eq : (box30343_14_gram38_run0.bind (run row30343Orientation.signs 30 0x4073405370435062547140717051531065a860a853974385a085a5b495b485b475b480735043a0b15471b0517051531075b4b154b04350435471a041)) = box30343_14_gram38_run32 := by decide +kernel

private theorem box30343_14_gram38_run : box30343_14_gram36_right.bind (run row30343Orientation.signs 62 0x4073405370435062547140717051531065a860a853974385a085a5b495b485b475b480735043a0b15471b0517051531075b4b154b04350435471a041403153105397319795b475b491745043957154715041403193b843b853b7b39753973197b387a8b497b487b495b475b4ba74b174a1749174b073547140717041) = box30343_14_gram38_run32 :=
  run_from_eq row30343Orientation.signs 32 30 0x4073405370435062547140717051531065a860a853974385a085a5b495b485b475b480735043a0b15471b0517051531075b4b154b04350435471a041403153105397319795b475b491745043957154715041403193b843b853b7b39753973197b387a8b497b487b495b475b4ba74b174a1749174b073547140717041 box30343_14_gram38_run0_eq (box30343_14_gram38_run32_eq)

def box30343_14_gram38 : Tree 12 := .close 62 0x4073405370435062547140717051531065a860a853974385a085a5b495b485b475b480735043a0b15471b0517051531075b4b154b04350435471a041403153105397319795b475b491745043957154715041403193b843b853b7b39753973197b387a8b497b487b495b475b4ba74b174a1749174b073547140717041
private theorem box30343_14_gram38_checked : box30343_14_gram38.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box30343_14_gram38_run (by decide +kernel)

def box30343_14_gram36 : Tree 12 := .split 0 0x0 4 7 (-50963708755114) box30343_14_gram37 box30343_14_gram38
private theorem box30343_14_gram36_checked : box30343_14_gram36.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box30343_14_gram36_run box30343_14_gram36_left_eq box30343_14_gram36_right_eq box30343_14_gram37_checked box30343_14_gram38_checked

private def box30343_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram35_right.bind (run row30343Orientation.signs 2 0x54b1b174))).map Grid.toRows)
private def box30343_14_gram39_run0 : Option (Grid 12) := box30343_14_gram39_run0Rows.map Grid.ofRows
private theorem box30343_14_gram39_run0_eq : (box30343_14_gram35_right.bind (run row30343Orientation.signs 2 0x54b1b174)) = box30343_14_gram39_run0 := by decide +kernel

private theorem box30343_14_gram39_run : box30343_14_gram35_right.bind (run row30343Orientation.signs 2 0x54b1b174) = box30343_14_gram39_run0 :=
  box30343_14_gram39_run0_eq

private def box30343_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram39_run0 0 0 4 7 (-50963708755114) false).map Grid.toRows)
private def box30343_14_gram39_left : Option (Grid 12) := box30343_14_gram39_leftRows.map Grid.ofRows
private theorem box30343_14_gram39_left_eq : splitChild? row30343Orientation.signs box30343_14_gram39_run0 0 0 4 7 (-50963708755114) false = box30343_14_gram39_left := by decide +kernel

private def box30343_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram39_run0 0 0 4 7 (-50963708755114) true).map Grid.toRows)
private def box30343_14_gram39_right : Option (Grid 12) := box30343_14_gram39_rightRows.map Grid.ofRows
private theorem box30343_14_gram39_right_eq : splitChild? row30343Orientation.signs box30343_14_gram39_run0 0 0 4 7 (-50963708755114) true = box30343_14_gram39_right := by decide +kernel

private def box30343_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram39_left.bind (run row30343Orientation.signs 32 0x2197725121977251219775b454717251219775b4547172512130319792a6a9b475b4918454b15471a9b893b843b8b38797b487b475b481b481a4ba74b174a174))).map Grid.toRows)
private def box30343_14_gram40_run0 : Option (Grid 12) := box30343_14_gram40_run0Rows.map Grid.ofRows
private theorem box30343_14_gram40_run0_eq : (box30343_14_gram39_left.bind (run row30343Orientation.signs 32 0x2197725121977251219775b454717251219775b4547172512130319792a6a9b475b4918454b15471a9b893b843b8b38797b487b475b481b481a4ba74b174a174)) = box30343_14_gram40_run0 := by decide +kernel

private theorem box30343_14_gram40_run : box30343_14_gram39_left.bind (run row30343Orientation.signs 32 0x2197725121977251219775b454717251219775b4547172512130319792a6a9b475b4918454b15471a9b893b843b8b38797b487b475b481b481a4ba74b174a174) = box30343_14_gram40_run0 :=
  box30343_14_gram40_run0_eq

private def box30343_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram40_run0 0 0 1 7 (-52532990305699) false).map Grid.toRows)
private def box30343_14_gram40_left : Option (Grid 12) := box30343_14_gram40_leftRows.map Grid.ofRows
private theorem box30343_14_gram40_left_eq : splitChild? row30343Orientation.signs box30343_14_gram40_run0 0 0 1 7 (-52532990305699) false = box30343_14_gram40_left := by decide +kernel

private def box30343_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram40_run0 0 0 1 7 (-52532990305699) true).map Grid.toRows)
private def box30343_14_gram40_right : Option (Grid 12) := box30343_14_gram40_rightRows.map Grid.ofRows
private theorem box30343_14_gram40_right_eq : splitChild? row30343Orientation.signs box30343_14_gram40_run0 0 0 1 7 (-52532990305699) true = box30343_14_gram40_right := by decide +kernel

private def box30343_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram40_left.bind (run row30343Orientation.signs 20 0x9352953295719231321053b775b4219354715310321075b421935471504140313210319721977251))).map Grid.toRows)
private def box30343_14_gram41_run0 : Option (Grid 12) := box30343_14_gram41_run0Rows.map Grid.ofRows
private theorem box30343_14_gram41_run0_eq : (box30343_14_gram40_left.bind (run row30343Orientation.signs 20 0x9352953295719231321053b775b4219354715310321075b421935471504140313210319721977251)) = box30343_14_gram41_run0 := by decide +kernel

private theorem box30343_14_gram41_run : box30343_14_gram40_left.bind (run row30343Orientation.signs 20 0x9352953295719231321053b775b4219354715310321075b421935471504140313210319721977251) = box30343_14_gram41_run0 :=
  box30343_14_gram41_run0_eq

def box30343_14_gram41 : Tree 12 := .close 20 0x9352953295719231321053b775b4219354715310321075b421935471504140313210319721977251
private theorem box30343_14_gram41_checked : box30343_14_gram41.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box30343_14_gram41_run (by decide +kernel)

private def box30343_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram40_right.bind (run row30343Orientation.signs 21 0x95329571923121305310321053b7319795b475b49184219375b154715041403132103197219781b4b174))).map Grid.toRows)
private def box30343_14_gram42_run0 : Option (Grid 12) := box30343_14_gram42_run0Rows.map Grid.ofRows
private theorem box30343_14_gram42_run0_eq : (box30343_14_gram40_right.bind (run row30343Orientation.signs 21 0x95329571923121305310321053b7319795b475b49184219375b154715041403132103197219781b4b174)) = box30343_14_gram42_run0 := by decide +kernel

private theorem box30343_14_gram42_run : box30343_14_gram40_right.bind (run row30343Orientation.signs 21 0x95329571923121305310321053b7319795b475b49184219375b154715041403132103197219781b4b174) = box30343_14_gram42_run0 :=
  box30343_14_gram42_run0_eq

def box30343_14_gram42 : Tree 12 := .close 21 0x95329571923121305310321053b7319795b475b49184219375b154715041403132103197219781b4b174
private theorem box30343_14_gram42_checked : box30343_14_gram42.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box30343_14_gram42_run (by decide +kernel)

def box30343_14_gram40 : Tree 12 := .split 32 0x2197725121977251219775b454717251219775b4547172512130319792a6a9b475b4918454b15471a9b893b843b8b38797b487b475b481b481a4ba74b174a174 1 7 (-52532990305699) box30343_14_gram41 box30343_14_gram42
private theorem box30343_14_gram40_checked : box30343_14_gram40.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box30343_14_gram40_run box30343_14_gram40_left_eq box30343_14_gram40_right_eq box30343_14_gram41_checked box30343_14_gram42_checked

private def box30343_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram39_right.bind (run row30343Orientation.signs 32 0x90848054409380739062605254715071407170519270652093b865a860a87295a085a5b485b475b4a0745074b35470939073807390626052547192717251705140312130531093b865a860a832954385a085a5b495b485b475b4b354758380735043547170515310539772b5b29595b485b475b45043547175b453b4a0b15471b051531075b450435471531053b775b4b04395715471a04150414031319775b49084917480735471b041403193b843b8b3973197b387a8b497b487b475b4ba74b174a174))).map Grid.toRows)
private def box30343_14_gram43_run0 : Option (Grid 12) := box30343_14_gram43_run0Rows.map Grid.ofRows
private theorem box30343_14_gram43_run0_eq : (box30343_14_gram39_right.bind (run row30343Orientation.signs 32 0x90848054409380739062605254715071407170519270652093b865a860a87295a085a5b485b475b4a0745074b35470939073807390626052547192717251705140312130531093b865a860a832954385a085a5b495b485b475b4b354758380735043547170515310539772b5b29595b485b475b45043547175b453b4a0b15471b051531075b450435471531053b775b4b04395715471a04150414031319775b49084917480735471b041403193b843b8b3973197b387a8b497b487b475b4ba74b174a174)) = box30343_14_gram43_run0 := by decide +kernel

private def box30343_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram43_run0.bind (run row30343Orientation.signs 32 0x90848054409380739062605254715071407170519270652093b865a860a87295a085a5b485b475b4a0745074b35470939073807390626052547192717251705140312130531093b865a860a832954385a085a5b495b485b475b4b354758380735043547170515310539772b5b29595b485b475b45043547175b453b4a0b15471b0515310))).map Grid.toRows)
private def box30343_14_gram43_run32 : Option (Grid 12) := box30343_14_gram43_run32Rows.map Grid.ofRows
private theorem box30343_14_gram43_run32_eq : (box30343_14_gram43_run0.bind (run row30343Orientation.signs 32 0x90848054409380739062605254715071407170519270652093b865a860a87295a085a5b485b475b4a0745074b35470939073807390626052547192717251705140312130531093b865a860a832954385a085a5b495b485b475b4b354758380735043547170515310539772b5b29595b485b475b45043547175b453b4a0b15471b0515310)) = box30343_14_gram43_run32 := by decide +kernel

private def box30343_14_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram43_run32.bind (run row30343Orientation.signs 32 0x90848054409380739062605254715071407170519270652093b865a860a87295a085a5b485b475b4a0745074b35470939073807390626052547192717251705140312130))).map Grid.toRows)
private def box30343_14_gram43_run64 : Option (Grid 12) := box30343_14_gram43_run64Rows.map Grid.ofRows
private theorem box30343_14_gram43_run64_eq : (box30343_14_gram43_run32.bind (run row30343Orientation.signs 32 0x90848054409380739062605254715071407170519270652093b865a860a87295a085a5b485b475b4a0745074b35470939073807390626052547192717251705140312130)) = box30343_14_gram43_run64 := by decide +kernel

private def box30343_14_gram43_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram43_run64.bind (run row30343Orientation.signs 2 0x90848054))).map Grid.toRows)
private def box30343_14_gram43_run96 : Option (Grid 12) := box30343_14_gram43_run96Rows.map Grid.ofRows
private theorem box30343_14_gram43_run96_eq : (box30343_14_gram43_run64.bind (run row30343Orientation.signs 2 0x90848054)) = box30343_14_gram43_run96 := by decide +kernel

private theorem box30343_14_gram43_run : box30343_14_gram39_right.bind (run row30343Orientation.signs 98 0x90848054409380739062605254715071407170519270652093b865a860a87295a085a5b485b475b4a0745074b35470939073807390626052547192717251705140312130531093b865a860a832954385a085a5b495b485b475b4b354758380735043547170515310539772b5b29595b485b475b45043547175b453b4a0b15471b051531075b450435471531053b775b4b04395715471a04150414031319775b49084917480735471b041403193b843b8b3973197b387a8b497b487b475b4ba74b174a174) = box30343_14_gram43_run96 :=
  run_from_eq row30343Orientation.signs 32 66 0x90848054409380739062605254715071407170519270652093b865a860a87295a085a5b485b475b4a0745074b35470939073807390626052547192717251705140312130531093b865a860a832954385a085a5b495b485b475b4b354758380735043547170515310539772b5b29595b485b475b45043547175b453b4a0b15471b051531075b450435471531053b775b4b04395715471a04150414031319775b49084917480735471b041403193b843b8b3973197b387a8b497b487b475b4ba74b174a174 box30343_14_gram43_run0_eq (run_from_eq row30343Orientation.signs 32 34 0x90848054409380739062605254715071407170519270652093b865a860a87295a085a5b485b475b4a0745074b35470939073807390626052547192717251705140312130531093b865a860a832954385a085a5b495b485b475b4b354758380735043547170515310539772b5b29595b485b475b45043547175b453b4a0b15471b0515310 box30343_14_gram43_run32_eq (run_from_eq row30343Orientation.signs 32 2 0x90848054409380739062605254715071407170519270652093b865a860a87295a085a5b485b475b4a0745074b35470939073807390626052547192717251705140312130 box30343_14_gram43_run64_eq (box30343_14_gram43_run96_eq)))

def box30343_14_gram43 : Tree 12 := .close 98 0x90848054409380739062605254715071407170519270652093b865a860a87295a085a5b485b475b4a0745074b35470939073807390626052547192717251705140312130531093b865a860a832954385a085a5b495b485b475b4b354758380735043547170515310539772b5b29595b485b475b45043547175b453b4a0b15471b051531075b450435471531053b775b4b04395715471a04150414031319775b49084917480735471b041403193b843b8b3973197b387a8b497b487b475b4ba74b174a174
private theorem box30343_14_gram43_checked : box30343_14_gram43.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box30343_14_gram43_run (by decide +kernel)

def box30343_14_gram39 : Tree 12 := .split 2 0x54b1b174 4 7 (-50963708755114) box30343_14_gram40 box30343_14_gram43
private theorem box30343_14_gram39_checked : box30343_14_gram39.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box30343_14_gram39_run box30343_14_gram39_left_eq box30343_14_gram39_right_eq box30343_14_gram40_checked box30343_14_gram43_checked

def box30343_14_gram35 : Tree 12 := .split 0 0x0 1 7 (-64691604477046) box30343_14_gram36 box30343_14_gram39
private theorem box30343_14_gram35_checked : box30343_14_gram35.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box30343_14_gram35_run box30343_14_gram35_left_eq box30343_14_gram35_right_eq box30343_14_gram36_checked box30343_14_gram39_checked

def box30343_14_gram29 : Tree 12 := .split 0 0x0 4 7 (-73149055251517) box30343_14_gram30 box30343_14_gram35
private theorem box30343_14_gram29_checked : box30343_14_gram29.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box30343_14_gram29_run box30343_14_gram29_left_eq box30343_14_gram29_right_eq box30343_14_gram30_checked box30343_14_gram35_checked

private def box30343_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram28_right.bind (run row30343Orientation.signs 11 0x2130319797b491b4b17474b1819787b461a4b174a174))).map Grid.toRows)
private def box30343_14_gram44_run0 : Option (Grid 12) := box30343_14_gram44_run0Rows.map Grid.ofRows
private theorem box30343_14_gram44_run0_eq : (box30343_14_gram28_right.bind (run row30343Orientation.signs 11 0x2130319797b491b4b17474b1819787b461a4b174a174)) = box30343_14_gram44_run0 := by decide +kernel

private theorem box30343_14_gram44_run : box30343_14_gram28_right.bind (run row30343Orientation.signs 11 0x2130319797b491b4b17474b1819787b461a4b174a174) = box30343_14_gram44_run0 :=
  box30343_14_gram44_run0_eq

private def box30343_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram44_run0 0 0 1 7 (-16057147791657) false).map Grid.toRows)
private def box30343_14_gram44_left : Option (Grid 12) := box30343_14_gram44_leftRows.map Grid.ofRows
private theorem box30343_14_gram44_left_eq : splitChild? row30343Orientation.signs box30343_14_gram44_run0 0 0 1 7 (-16057147791657) false = box30343_14_gram44_left := by decide +kernel

private def box30343_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram44_run0 0 0 1 7 (-16057147791657) true).map Grid.toRows)
private def box30343_14_gram44_right : Option (Grid 12) := box30343_14_gram44_rightRows.map Grid.ofRows
private theorem box30343_14_gram44_right_eq : splitChild? row30343Orientation.signs box30343_14_gram44_run0 0 0 1 7 (-16057147791657) true = box30343_14_gram44_right := by decide +kernel

private theorem box30343_14_gram45_run : box30343_14_gram44_left.bind (run row30343Orientation.signs 0 0x0) = box30343_14_gram44_left :=
  run_from_zero row30343Orientation.signs 0 box30343_14_gram44_left

private def box30343_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram44_left 0 0 4 7 (-50916400997242) false).map Grid.toRows)
private def box30343_14_gram45_left : Option (Grid 12) := box30343_14_gram45_leftRows.map Grid.ofRows
private theorem box30343_14_gram45_left_eq : splitChild? row30343Orientation.signs box30343_14_gram44_left 0 0 4 7 (-50916400997242) false = box30343_14_gram45_left := by decide +kernel

private def box30343_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram44_left 0 0 4 7 (-50916400997242) true).map Grid.toRows)
private def box30343_14_gram45_right : Option (Grid 12) := box30343_14_gram45_rightRows.map Grid.ofRows
private theorem box30343_14_gram45_right_eq : splitChild? row30343Orientation.signs box30343_14_gram44_left 0 0 4 7 (-50916400997242) true = box30343_14_gram45_right := by decide +kernel

private def box30343_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram45_left.bind (run row30343Orientation.signs 32 0x95323291957192312130321093b853b731972197b38792a6a9b497b487b495b475b49184ba7474b154b1547192717251a9b893b8b38787b475b481b471b4ba74b174))).map Grid.toRows)
private def box30343_14_gram46_run0 : Option (Grid 12) := box30343_14_gram46_run0Rows.map Grid.ofRows
private theorem box30343_14_gram46_run0_eq : (box30343_14_gram45_left.bind (run row30343Orientation.signs 32 0x95323291957192312130321093b853b731972197b38792a6a9b497b487b495b475b49184ba7474b154b1547192717251a9b893b8b38787b475b481b471b4ba74b174)) = box30343_14_gram46_run0 := by decide +kernel

private def box30343_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram46_run0.bind (run row30343Orientation.signs 1 0x9532))).map Grid.toRows)
private def box30343_14_gram46_run32 : Option (Grid 12) := box30343_14_gram46_run32Rows.map Grid.ofRows
private theorem box30343_14_gram46_run32_eq : (box30343_14_gram46_run0.bind (run row30343Orientation.signs 1 0x9532)) = box30343_14_gram46_run32 := by decide +kernel

private theorem box30343_14_gram46_run : box30343_14_gram45_left.bind (run row30343Orientation.signs 33 0x95323291957192312130321093b853b731972197b38792a6a9b497b487b495b475b49184ba7474b154b1547192717251a9b893b8b38787b475b481b471b4ba74b174) = box30343_14_gram46_run32 :=
  run_from_eq row30343Orientation.signs 32 1 0x95323291957192312130321093b853b731972197b38792a6a9b497b487b495b475b49184ba7474b154b1547192717251a9b893b8b38787b475b481b471b4ba74b174 box30343_14_gram46_run0_eq (box30343_14_gram46_run32_eq)

def box30343_14_gram46 : Tree 12 := .close 33 0x95323291957192312130321093b853b731972197b38792a6a9b497b487b495b475b49184ba7474b154b1547192717251a9b893b8b38787b475b481b471b4ba74b174
private theorem box30343_14_gram46_checked : box30343_14_gram46.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box30343_14_gram46_run (by decide +kernel)

private def box30343_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram45_right.bind (run row30343Orientation.signs 28 0x7043407170437091425190314031319772a675b4918454b1b041a0419041403193b843b876a8b3973197b38797b487b481b4ba74b174a174))).map Grid.toRows)
private def box30343_14_gram47_run0 : Option (Grid 12) := box30343_14_gram47_run0Rows.map Grid.ofRows
private theorem box30343_14_gram47_run0_eq : (box30343_14_gram45_right.bind (run row30343Orientation.signs 28 0x7043407170437091425190314031319772a675b4918454b1b041a0419041403193b843b876a8b3973197b38797b487b481b4ba74b174a174)) = box30343_14_gram47_run0 := by decide +kernel

private theorem box30343_14_gram47_run : box30343_14_gram45_right.bind (run row30343Orientation.signs 28 0x7043407170437091425190314031319772a675b4918454b1b041a0419041403193b843b876a8b3973197b38797b487b481b4ba74b174a174) = box30343_14_gram47_run0 :=
  box30343_14_gram47_run0_eq

private def box30343_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram47_run0 0 0 1 7 (-28215761963004) false).map Grid.toRows)
private def box30343_14_gram47_left : Option (Grid 12) := box30343_14_gram47_leftRows.map Grid.ofRows
private theorem box30343_14_gram47_left_eq : splitChild? row30343Orientation.signs box30343_14_gram47_run0 0 0 1 7 (-28215761963004) false = box30343_14_gram47_left := by decide +kernel

private def box30343_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_14_gram47_run0 0 0 1 7 (-28215761963004) true).map Grid.toRows)
private def box30343_14_gram47_right : Option (Grid 12) := box30343_14_gram47_rightRows.map Grid.ofRows
private theorem box30343_14_gram47_right_eq : splitChild? row30343Orientation.signs box30343_14_gram47_run0 0 0 1 7 (-28215761963004) true = box30343_14_gram47_right := by decide +kernel

private def box30343_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram47_left.bind (run row30343Orientation.signs 32 0x90626052903192a03190652060a8a296a0969062605290715071652060a87093807390626052a0b1927150717251705160a875b4b0548073a0b154715071705175b4547175b450b4547175b45471b0512130319775b450b4a89491845471b0515041a9b475b481b4b174a174b043a9715471))).map Grid.toRows)
private def box30343_14_gram48_run0 : Option (Grid 12) := box30343_14_gram48_run0Rows.map Grid.ofRows
private theorem box30343_14_gram48_run0_eq : (box30343_14_gram47_left.bind (run row30343Orientation.signs 32 0x90626052903192a03190652060a8a296a0969062605290715071652060a87093807390626052a0b1927150717251705160a875b4b0548073a0b154715071705175b4547175b450b4547175b45471b0512130319775b450b4a89491845471b0515041a9b475b481b4b174a174b043a9715471)) = box30343_14_gram48_run0 := by decide +kernel

private def box30343_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram48_run0.bind (run row30343Orientation.signs 25 0x90626052903192a03190652060a8a296a0969062605290715071652060a87093807390626052a0b1927150717251705160a8))).map Grid.toRows)
private def box30343_14_gram48_run32 : Option (Grid 12) := box30343_14_gram48_run32Rows.map Grid.ofRows
private theorem box30343_14_gram48_run32_eq : (box30343_14_gram48_run0.bind (run row30343Orientation.signs 25 0x90626052903192a03190652060a8a296a0969062605290715071652060a87093807390626052a0b1927150717251705160a8)) = box30343_14_gram48_run32 := by decide +kernel

private theorem box30343_14_gram48_run : box30343_14_gram47_left.bind (run row30343Orientation.signs 57 0x90626052903192a03190652060a8a296a0969062605290715071652060a87093807390626052a0b1927150717251705160a875b4b0548073a0b154715071705175b4547175b450b4547175b45471b0512130319775b450b4a89491845471b0515041a9b475b481b4b174a174b043a9715471) = box30343_14_gram48_run32 :=
  run_from_eq row30343Orientation.signs 32 25 0x90626052903192a03190652060a8a296a0969062605290715071652060a87093807390626052a0b1927150717251705160a875b4b0548073a0b154715071705175b4547175b450b4547175b45471b0512130319775b450b4a89491845471b0515041a9b475b481b4b174a174b043a9715471 box30343_14_gram48_run0_eq (box30343_14_gram48_run32_eq)

def box30343_14_gram48 : Tree 12 := .close 57 0x90626052903192a03190652060a8a296a0969062605290715071652060a87093807390626052a0b1927150717251705160a875b4b0548073a0b154715071705175b4547175b450b4547175b45471b0512130319775b450b4a89491845471b0515041a9b475b481b4b174a174b043a9715471
private theorem box30343_14_gram48_checked : box30343_14_gram48.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box30343_14_gram48_run (by decide +kernel)

private def box30343_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram47_right.bind (run row30343Orientation.signs 32 0x9731319093109062605260b1b091b07190715071b6a865a861a8a894b07470939052957192717251504172b5a9b4a5b495b475b49184b25475b154b1a9715471427121303210319775b481b4b174a174547140717251))).map Grid.toRows)
private def box30343_14_gram49_run0 : Option (Grid 12) := box30343_14_gram49_run0Rows.map Grid.ofRows
private theorem box30343_14_gram49_run0_eq : (box30343_14_gram47_right.bind (run row30343Orientation.signs 32 0x9731319093109062605260b1b091b07190715071b6a865a861a8a894b07470939052957192717251504172b5a9b4a5b495b475b49184b25475b154b1a9715471427121303210319775b481b4b174a174547140717251)) = box30343_14_gram49_run0 := by decide +kernel

private def box30343_14_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram49_run0.bind (run row30343Orientation.signs 11 0x9731319093109062605260b1b091b07190715071b6a8))).map Grid.toRows)
private def box30343_14_gram49_run32 : Option (Grid 12) := box30343_14_gram49_run32Rows.map Grid.ofRows
private theorem box30343_14_gram49_run32_eq : (box30343_14_gram49_run0.bind (run row30343Orientation.signs 11 0x9731319093109062605260b1b091b07190715071b6a8)) = box30343_14_gram49_run32 := by decide +kernel

private theorem box30343_14_gram49_run : box30343_14_gram47_right.bind (run row30343Orientation.signs 43 0x9731319093109062605260b1b091b07190715071b6a865a861a8a894b07470939052957192717251504172b5a9b4a5b495b475b49184b25475b154b1a9715471427121303210319775b481b4b174a174547140717251) = box30343_14_gram49_run32 :=
  run_from_eq row30343Orientation.signs 32 11 0x9731319093109062605260b1b091b07190715071b6a865a861a8a894b07470939052957192717251504172b5a9b4a5b495b475b49184b25475b154b1a9715471427121303210319775b481b4b174a174547140717251 box30343_14_gram49_run0_eq (box30343_14_gram49_run32_eq)

def box30343_14_gram49 : Tree 12 := .close 43 0x9731319093109062605260b1b091b07190715071b6a865a861a8a894b07470939052957192717251504172b5a9b4a5b495b475b49184b25475b154b1a9715471427121303210319775b481b4b174a174547140717251
private theorem box30343_14_gram49_checked : box30343_14_gram49.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box30343_14_gram49_run (by decide +kernel)

def box30343_14_gram47 : Tree 12 := .split 28 0x7043407170437091425190314031319772a675b4918454b1b041a0419041403193b843b876a8b3973197b38797b487b481b4ba74b174a174 1 7 (-28215761963004) box30343_14_gram48 box30343_14_gram49
private theorem box30343_14_gram47_checked : box30343_14_gram47.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram45_right = true :=
  Tree.checkToFrom_split_eq box30343_14_gram47_run box30343_14_gram47_left_eq box30343_14_gram47_right_eq box30343_14_gram48_checked box30343_14_gram49_checked

def box30343_14_gram45 : Tree 12 := .split 0 0x0 4 7 (-50916400997242) box30343_14_gram46 box30343_14_gram47
private theorem box30343_14_gram45_checked : box30343_14_gram45.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box30343_14_gram45_run box30343_14_gram45_left_eq box30343_14_gram45_right_eq box30343_14_gram46_checked box30343_14_gram47_checked

private def box30343_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram44_right.bind (run row30343Orientation.signs 32 0x9062605260b1b691b091b071907150716120507421937093906297b160b140b1927172512130321093b8b6a861a8b39731972197b38772b5a8b497b487b475b4a1b481b470b491849084ba74b174b04397b175b174b154b1b0814081ba715471b2517251b05180312130321093b843b8b3973197b38797b487b475b4a1b481b48794b174a174917497b174b1ba715471))).map Grid.toRows)
private def box30343_14_gram50_run0 : Option (Grid 12) := box30343_14_gram50_run0Rows.map Grid.ofRows
private theorem box30343_14_gram50_run0_eq : (box30343_14_gram44_right.bind (run row30343Orientation.signs 32 0x9062605260b1b691b091b071907150716120507421937093906297b160b140b1927172512130321093b8b6a861a8b39731972197b38772b5a8b497b487b475b4a1b481b470b491849084ba74b174b04397b175b174b154b1b0814081ba715471b2517251b05180312130321093b843b8b3973197b38797b487b475b4a1b481b48794b174a174917497b174b1ba715471)) = box30343_14_gram50_run0 := by decide +kernel

private def box30343_14_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram50_run0.bind (run row30343Orientation.signs 32 0x9062605260b1b691b091b071907150716120507421937093906297b160b140b1927172512130321093b8b6a861a8b39731972197b38772b5a8b497b487b475b4a1b481b470b491849084ba74b174b043))).map Grid.toRows)
private def box30343_14_gram50_run32 : Option (Grid 12) := box30343_14_gram50_run32Rows.map Grid.ofRows
private theorem box30343_14_gram50_run32_eq : (box30343_14_gram50_run0.bind (run row30343Orientation.signs 32 0x9062605260b1b691b091b071907150716120507421937093906297b160b140b1927172512130321093b8b6a861a8b39731972197b38772b5a8b497b487b475b4a1b481b470b491849084ba74b174b043)) = box30343_14_gram50_run32 := by decide +kernel

private def box30343_14_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_14_gram50_run32.bind (run row30343Orientation.signs 8 0x9062605260b1b691b091b07190715071))).map Grid.toRows)
private def box30343_14_gram50_run64 : Option (Grid 12) := box30343_14_gram50_run64Rows.map Grid.ofRows
private theorem box30343_14_gram50_run64_eq : (box30343_14_gram50_run32.bind (run row30343Orientation.signs 8 0x9062605260b1b691b091b07190715071)) = box30343_14_gram50_run64 := by decide +kernel

private theorem box30343_14_gram50_run : box30343_14_gram44_right.bind (run row30343Orientation.signs 72 0x9062605260b1b691b091b071907150716120507421937093906297b160b140b1927172512130321093b8b6a861a8b39731972197b38772b5a8b497b487b475b4a1b481b470b491849084ba74b174b04397b175b174b154b1b0814081ba715471b2517251b05180312130321093b843b8b3973197b38797b487b475b4a1b481b48794b174a174917497b174b1ba715471) = box30343_14_gram50_run64 :=
  run_from_eq row30343Orientation.signs 32 40 0x9062605260b1b691b091b071907150716120507421937093906297b160b140b1927172512130321093b8b6a861a8b39731972197b38772b5a8b497b487b475b4a1b481b470b491849084ba74b174b04397b175b174b154b1b0814081ba715471b2517251b05180312130321093b843b8b3973197b38797b487b475b4a1b481b48794b174a174917497b174b1ba715471 box30343_14_gram50_run0_eq (run_from_eq row30343Orientation.signs 32 8 0x9062605260b1b691b091b071907150716120507421937093906297b160b140b1927172512130321093b8b6a861a8b39731972197b38772b5a8b497b487b475b4a1b481b470b491849084ba74b174b043 box30343_14_gram50_run32_eq (box30343_14_gram50_run64_eq))

def box30343_14_gram50 : Tree 12 := .close 72 0x9062605260b1b691b091b071907150716120507421937093906297b160b140b1927172512130321093b8b6a861a8b39731972197b38772b5a8b497b487b475b4a1b481b470b491849084ba74b174b04397b175b174b154b1b0814081ba715471b2517251b05180312130321093b843b8b3973197b38797b487b475b4a1b481b48794b174a174917497b174b1ba715471
private theorem box30343_14_gram50_checked : box30343_14_gram50.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box30343_14_gram50_run (by decide +kernel)

def box30343_14_gram44 : Tree 12 := .split 11 0x2130319797b491b4b17474b1819787b461a4b174a174 1 7 (-16057147791657) box30343_14_gram45 box30343_14_gram50
private theorem box30343_14_gram44_checked : box30343_14_gram44.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box30343_14_gram44_run box30343_14_gram44_left_eq box30343_14_gram44_right_eq box30343_14_gram45_checked box30343_14_gram50_checked

def box30343_14_gram28 : Tree 12 := .split 0 0x0 1 7 (-40374376134351) box30343_14_gram29 box30343_14_gram44
theorem box30343_14_gram28_checked : box30343_14_gram28.checkToFrom row30343Orientation.signs (fun _ => false) box30343_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box30343_14_gram28_run box30343_14_gram28_left_eq box30343_14_gram28_right_eq box30343_14_gram29_checked box30343_14_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_25_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram908_left.bind (run row12112Orientation.signs 3 0x506365326032))).map Grid.toRows)
private def box12112_25_gram909_run0 : Option (Grid 12) := box12112_25_gram909_run0Rows.map Grid.ofRows
private theorem box12112_25_gram909_run0_eq : (box12112_25_gram908_left.bind (run row12112Orientation.signs 3 0x506365326032)) = box12112_25_gram909_run0 := by decide +kernel

private theorem box12112_25_gram909_run : box12112_25_gram908_left.bind (run row12112Orientation.signs 3 0x506365326032) = box12112_25_gram909_run0 :=
  box12112_25_gram909_run0_eq

private def box12112_25_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram909_run0 0 0 2 8 (-95180821442664) false).map Grid.toRows)
private def box12112_25_gram909_left : Option (Grid 12) := box12112_25_gram909_leftRows.map Grid.ofRows
private theorem box12112_25_gram909_left_eq : splitChild? row12112Orientation.signs box12112_25_gram909_run0 0 0 2 8 (-95180821442664) false = box12112_25_gram909_left := by decide +kernel

private def box12112_25_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram909_run0 0 0 2 8 (-95180821442664) true).map Grid.toRows)
private def box12112_25_gram909_right : Option (Grid 12) := box12112_25_gram909_rightRows.map Grid.ofRows
private theorem box12112_25_gram909_right_eq : splitChild? row12112Orientation.signs box12112_25_gram909_run0 0 0 2 8 (-95180821442664) true = box12112_25_gram909_right := by decide +kernel

private def box12112_25_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram909_left.bind (run row12112Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12112_25_gram910_run0 : Option (Grid 12) := box12112_25_gram910_run0Rows.map Grid.ofRows
private theorem box12112_25_gram910_run0_eq : (box12112_25_gram909_left.bind (run row12112Orientation.signs 1 0x5120)) = box12112_25_gram910_run0 := by decide +kernel

private theorem box12112_25_gram910_run : box12112_25_gram909_left.bind (run row12112Orientation.signs 1 0x5120) = box12112_25_gram910_run0 :=
  box12112_25_gram910_run0_eq

private def box12112_25_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram910_run0 0 0 2 3 (75003074830787) false).map Grid.toRows)
private def box12112_25_gram910_left : Option (Grid 12) := box12112_25_gram910_leftRows.map Grid.ofRows
private theorem box12112_25_gram910_left_eq : splitChild? row12112Orientation.signs box12112_25_gram910_run0 0 0 2 3 (75003074830787) false = box12112_25_gram910_left := by decide +kernel

private def box12112_25_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram910_run0 0 0 2 3 (75003074830787) true).map Grid.toRows)
private def box12112_25_gram910_right : Option (Grid 12) := box12112_25_gram910_rightRows.map Grid.ofRows
private theorem box12112_25_gram910_right_eq : splitChild? row12112Orientation.signs box12112_25_gram910_run0 0 0 2 3 (75003074830787) true = box12112_25_gram910_right := by decide +kernel

private def box12112_25_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram910_left.bind (run row12112Orientation.signs 5 0xb1628652653261322130))).map Grid.toRows)
private def box12112_25_gram911_run0 : Option (Grid 12) := box12112_25_gram911_run0Rows.map Grid.ofRows
private theorem box12112_25_gram911_run0_eq : (box12112_25_gram910_left.bind (run row12112Orientation.signs 5 0xb1628652653261322130)) = box12112_25_gram911_run0 := by decide +kernel

private theorem box12112_25_gram911_run : box12112_25_gram910_left.bind (run row12112Orientation.signs 5 0xb1628652653261322130) = box12112_25_gram911_run0 :=
  box12112_25_gram911_run0_eq

private def box12112_25_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram911_run0 0 0 3 6 (31491043460220) false).map Grid.toRows)
private def box12112_25_gram911_left : Option (Grid 12) := box12112_25_gram911_leftRows.map Grid.ofRows
private theorem box12112_25_gram911_left_eq : splitChild? row12112Orientation.signs box12112_25_gram911_run0 0 0 3 6 (31491043460220) false = box12112_25_gram911_left := by decide +kernel

private def box12112_25_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram911_run0 0 0 3 6 (31491043460220) true).map Grid.toRows)
private def box12112_25_gram911_right : Option (Grid 12) := box12112_25_gram911_rightRows.map Grid.ofRows
private theorem box12112_25_gram911_right_eq : splitChild? row12112Orientation.signs box12112_25_gram911_run0 0 0 3 6 (31491043460220) true = box12112_25_gram911_right := by decide +kernel

private def box12112_25_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram911_left.bind (run row12112Orientation.signs 2 0x81636132))).map Grid.toRows)
private def box12112_25_gram912_run0 : Option (Grid 12) := box12112_25_gram912_run0Rows.map Grid.ofRows
private theorem box12112_25_gram912_run0_eq : (box12112_25_gram911_left.bind (run row12112Orientation.signs 2 0x81636132)) = box12112_25_gram912_run0 := by decide +kernel

private theorem box12112_25_gram912_run : box12112_25_gram911_left.bind (run row12112Orientation.signs 2 0x81636132) = box12112_25_gram912_run0 :=
  box12112_25_gram912_run0_eq

private def box12112_25_gram912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram912_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram912_left : Option (Grid 12) := box12112_25_gram912_leftRows.map Grid.ofRows
private theorem box12112_25_gram912_left_eq : splitChild? row12112Orientation.signs box12112_25_gram912_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram912_left := by decide +kernel

private def box12112_25_gram912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram912_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram912_right : Option (Grid 12) := box12112_25_gram912_rightRows.map Grid.ofRows
private theorem box12112_25_gram912_right_eq : splitChild? row12112Orientation.signs box12112_25_gram912_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram912_right := by decide +kernel

private def box12112_25_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram912_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b3727283b26372637683816353828632))).map Grid.toRows)
private def box12112_25_gram913_run0 : Option (Grid 12) := box12112_25_gram913_run0Rows.map Grid.ofRows
private theorem box12112_25_gram913_run0_eq : (box12112_25_gram912_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b3727283b26372637683816353828632)) = box12112_25_gram913_run0 := by decide +kernel

private theorem box12112_25_gram913_run : box12112_25_gram912_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b3727283b26372637683816353828632) = box12112_25_gram913_run0 :=
  box12112_25_gram913_run0_eq

private def box12112_25_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram913_run0 0 0 2 3 (67025059750835) false).map Grid.toRows)
private def box12112_25_gram913_left : Option (Grid 12) := box12112_25_gram913_leftRows.map Grid.ofRows
private theorem box12112_25_gram913_left_eq : splitChild? row12112Orientation.signs box12112_25_gram913_run0 0 0 2 3 (67025059750835) false = box12112_25_gram913_left := by decide +kernel

private def box12112_25_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram913_run0 0 0 2 3 (67025059750835) true).map Grid.toRows)
private def box12112_25_gram913_right : Option (Grid 12) := box12112_25_gram913_rightRows.map Grid.ofRows
private theorem box12112_25_gram913_right_eq : splitChild? row12112Orientation.signs box12112_25_gram913_run0 0 0 2 3 (67025059750835) true = box12112_25_gram913_right := by decide +kernel

private def box12112_25_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram913_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130))).map Grid.toRows)
private def box12112_25_gram914_run0 : Option (Grid 12) := box12112_25_gram914_run0Rows.map Grid.ofRows
private theorem box12112_25_gram914_run0_eq : (box12112_25_gram913_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130)) = box12112_25_gram914_run0 := by decide +kernel

private theorem box12112_25_gram914_run : box12112_25_gram913_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130) = box12112_25_gram914_run0 :=
  box12112_25_gram914_run0_eq

def box12112_25_gram914 : Tree 12 := .close 12 0xb1a5a194b563538291825182b3726532b132813251322130
private theorem box12112_25_gram914_checked : box12112_25_gram914.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram913_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram914_run (by decide +kernel)

private def box12112_25_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram913_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram915_run0 : Option (Grid 12) := box12112_25_gram915_run0Rows.map Grid.ofRows
private theorem box12112_25_gram915_run0_eq : (box12112_25_gram913_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130)) = box12112_25_gram915_run0 := by decide +kernel

private theorem box12112_25_gram915_run : box12112_25_gram913_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130) = box12112_25_gram915_run0 :=
  box12112_25_gram915_run0_eq

def box12112_25_gram915 : Tree 12 := .close 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130
private theorem box12112_25_gram915_checked : box12112_25_gram915.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram913_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram915_run (by decide +kernel)

def box12112_25_gram913 : Tree 12 := .split 13 0xb263b372b263b372b263b3727283b26372637683816353828632 2 3 (67025059750835) box12112_25_gram914 box12112_25_gram915
private theorem box12112_25_gram913_checked : box12112_25_gram913.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram912_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram913_run box12112_25_gram913_left_eq box12112_25_gram913_right_eq box12112_25_gram914_checked box12112_25_gram915_checked

private def box12112_25_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram912_right.bind (run row12112Orientation.signs 5 0x81948461918286328132))).map Grid.toRows)
private def box12112_25_gram916_run0 : Option (Grid 12) := box12112_25_gram916_run0Rows.map Grid.ofRows
private theorem box12112_25_gram916_run0_eq : (box12112_25_gram912_right.bind (run row12112Orientation.signs 5 0x81948461918286328132)) = box12112_25_gram916_run0 := by decide +kernel

private theorem box12112_25_gram916_run : box12112_25_gram912_right.bind (run row12112Orientation.signs 5 0x81948461918286328132) = box12112_25_gram916_run0 :=
  box12112_25_gram916_run0_eq

def box12112_25_gram916 : Tree 12 := .close 5 0x81948461918286328132
private theorem box12112_25_gram916_checked : box12112_25_gram916.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram912_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram916_run (by decide +kernel)

def box12112_25_gram912 : Tree 12 := .split 2 0x81636132 2 8 (-106521794291262) box12112_25_gram913 box12112_25_gram916
private theorem box12112_25_gram912_checked : box12112_25_gram912.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram911_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram912_run box12112_25_gram912_left_eq box12112_25_gram912_right_eq box12112_25_gram913_checked box12112_25_gram916_checked

private def box12112_25_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram911_right.bind (run row12112Orientation.signs 7 0x7285756376838163865265326132))).map Grid.toRows)
private def box12112_25_gram917_run0 : Option (Grid 12) := box12112_25_gram917_run0Rows.map Grid.ofRows
private theorem box12112_25_gram917_run0_eq : (box12112_25_gram911_right.bind (run row12112Orientation.signs 7 0x7285756376838163865265326132)) = box12112_25_gram917_run0 := by decide +kernel

private theorem box12112_25_gram917_run : box12112_25_gram911_right.bind (run row12112Orientation.signs 7 0x7285756376838163865265326132) = box12112_25_gram917_run0 :=
  box12112_25_gram917_run0_eq

private def box12112_25_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram917_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram917_left : Option (Grid 12) := box12112_25_gram917_leftRows.map Grid.ofRows
private theorem box12112_25_gram917_left_eq : splitChild? row12112Orientation.signs box12112_25_gram917_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram917_left := by decide +kernel

private def box12112_25_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram917_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram917_right : Option (Grid 12) := box12112_25_gram917_rightRows.map Grid.ofRows
private theorem box12112_25_gram917_right_eq : splitChild? row12112Orientation.signs box12112_25_gram917_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram917_right := by decide +kernel

private def box12112_25_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram917_left.bind (run row12112Orientation.signs 12 0xb263b372b2639182b37281329286b2767683728381638632))).map Grid.toRows)
private def box12112_25_gram918_run0 : Option (Grid 12) := box12112_25_gram918_run0Rows.map Grid.ofRows
private theorem box12112_25_gram918_run0_eq : (box12112_25_gram917_left.bind (run row12112Orientation.signs 12 0xb263b372b2639182b37281329286b2767683728381638632)) = box12112_25_gram918_run0 := by decide +kernel

private theorem box12112_25_gram918_run : box12112_25_gram917_left.bind (run row12112Orientation.signs 12 0xb263b372b2639182b37281329286b2767683728381638632) = box12112_25_gram918_run0 :=
  box12112_25_gram918_run0_eq

private def box12112_25_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram918_run0 0 0 2 3 (67025059750835) false).map Grid.toRows)
private def box12112_25_gram918_left : Option (Grid 12) := box12112_25_gram918_leftRows.map Grid.ofRows
private theorem box12112_25_gram918_left_eq : splitChild? row12112Orientation.signs box12112_25_gram918_run0 0 0 2 3 (67025059750835) false = box12112_25_gram918_left := by decide +kernel

private def box12112_25_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram918_run0 0 0 2 3 (67025059750835) true).map Grid.toRows)
private def box12112_25_gram918_right : Option (Grid 12) := box12112_25_gram918_rightRows.map Grid.ofRows
private theorem box12112_25_gram918_right_eq : splitChild? row12112Orientation.signs box12112_25_gram918_run0 0 0 2 3 (67025059750835) true = box12112_25_gram918_right := by decide +kernel

private def box12112_25_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram918_left.bind (run row12112Orientation.signs 13 0xb1a5a194b56353825182b37291626532b1328132613251322130))).map Grid.toRows)
private def box12112_25_gram919_run0 : Option (Grid 12) := box12112_25_gram919_run0Rows.map Grid.ofRows
private theorem box12112_25_gram919_run0_eq : (box12112_25_gram918_left.bind (run row12112Orientation.signs 13 0xb1a5a194b56353825182b37291626532b1328132613251322130)) = box12112_25_gram919_run0 := by decide +kernel

private theorem box12112_25_gram919_run : box12112_25_gram918_left.bind (run row12112Orientation.signs 13 0xb1a5a194b56353825182b37291626532b1328132613251322130) = box12112_25_gram919_run0 :=
  box12112_25_gram919_run0_eq

def box12112_25_gram919 : Tree 12 := .close 13 0xb1a5a194b56353825182b37291626532b1328132613251322130
private theorem box12112_25_gram919_checked : box12112_25_gram919.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram918_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram919_run (by decide +kernel)

private def box12112_25_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram918_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472839183b5635382518293628132713251322130))).map Grid.toRows)
private def box12112_25_gram920_run0 : Option (Grid 12) := box12112_25_gram920_run0Rows.map Grid.ofRows
private theorem box12112_25_gram920_run0_eq : (box12112_25_gram918_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472839183b5635382518293628132713251322130)) = box12112_25_gram920_run0 := by decide +kernel

private theorem box12112_25_gram920_run : box12112_25_gram918_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472839183b5635382518293628132713251322130) = box12112_25_gram920_run0 :=
  box12112_25_gram920_run0_eq

def box12112_25_gram920 : Tree 12 := .close 13 0x21b7b1a5a19472839183b5635382518293628132713251322130
private theorem box12112_25_gram920_checked : box12112_25_gram920.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram918_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram920_run (by decide +kernel)

def box12112_25_gram918 : Tree 12 := .split 12 0xb263b372b2639182b37281329286b2767683728381638632 2 3 (67025059750835) box12112_25_gram919 box12112_25_gram920
private theorem box12112_25_gram918_checked : box12112_25_gram918.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram917_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram918_run box12112_25_gram918_left_eq box12112_25_gram918_right_eq box12112_25_gram919_checked box12112_25_gram920_checked

private def box12112_25_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram917_right.bind (run row12112Orientation.signs 9 0x619491846481846184656582918286328132))).map Grid.toRows)
private def box12112_25_gram921_run0 : Option (Grid 12) := box12112_25_gram921_run0Rows.map Grid.ofRows
private theorem box12112_25_gram921_run0_eq : (box12112_25_gram917_right.bind (run row12112Orientation.signs 9 0x619491846481846184656582918286328132)) = box12112_25_gram921_run0 := by decide +kernel

private theorem box12112_25_gram921_run : box12112_25_gram917_right.bind (run row12112Orientation.signs 9 0x619491846481846184656582918286328132) = box12112_25_gram921_run0 :=
  box12112_25_gram921_run0_eq

def box12112_25_gram921 : Tree 12 := .close 9 0x619491846481846184656582918286328132
private theorem box12112_25_gram921_checked : box12112_25_gram921.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram917_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram921_run (by decide +kernel)

def box12112_25_gram917 : Tree 12 := .split 7 0x7285756376838163865265326132 2 8 (-106521794291262) box12112_25_gram918 box12112_25_gram921
private theorem box12112_25_gram917_checked : box12112_25_gram917.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram911_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram917_run box12112_25_gram917_left_eq box12112_25_gram917_right_eq box12112_25_gram918_checked box12112_25_gram921_checked

def box12112_25_gram911 : Tree 12 := .split 5 0xb1628652653261322130 3 6 (31491043460220) box12112_25_gram912 box12112_25_gram917
private theorem box12112_25_gram911_checked : box12112_25_gram911.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram910_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram911_run box12112_25_gram911_left_eq box12112_25_gram911_right_eq box12112_25_gram912_checked box12112_25_gram917_checked

private def box12112_25_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram910_right.bind (run row12112Orientation.signs 6 0x927175217283425351322130))).map Grid.toRows)
private def box12112_25_gram922_run0 : Option (Grid 12) := box12112_25_gram922_run0Rows.map Grid.ofRows
private theorem box12112_25_gram922_run0_eq : (box12112_25_gram910_right.bind (run row12112Orientation.signs 6 0x927175217283425351322130)) = box12112_25_gram922_run0 := by decide +kernel

private theorem box12112_25_gram922_run : box12112_25_gram910_right.bind (run row12112Orientation.signs 6 0x927175217283425351322130) = box12112_25_gram922_run0 :=
  box12112_25_gram922_run0_eq

private def box12112_25_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram922_run0 0 0 3 6 (31491043460220) false).map Grid.toRows)
private def box12112_25_gram922_left : Option (Grid 12) := box12112_25_gram922_leftRows.map Grid.ofRows
private theorem box12112_25_gram922_left_eq : splitChild? row12112Orientation.signs box12112_25_gram922_run0 0 0 3 6 (31491043460220) false = box12112_25_gram922_left := by decide +kernel

private def box12112_25_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram922_run0 0 0 3 6 (31491043460220) true).map Grid.toRows)
private def box12112_25_gram922_right : Option (Grid 12) := box12112_25_gram922_rightRows.map Grid.ofRows
private theorem box12112_25_gram922_right_eq : splitChild? row12112Orientation.signs box12112_25_gram922_run0 0 0 3 6 (31491043460220) true = box12112_25_gram922_right := by decide +kernel

private def box12112_25_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram922_left.bind (run row12112Orientation.signs 4 0x8673936290626032))).map Grid.toRows)
private def box12112_25_gram923_run0 : Option (Grid 12) := box12112_25_gram923_run0Rows.map Grid.ofRows
private theorem box12112_25_gram923_run0_eq : (box12112_25_gram922_left.bind (run row12112Orientation.signs 4 0x8673936290626032)) = box12112_25_gram923_run0 := by decide +kernel

private theorem box12112_25_gram923_run : box12112_25_gram922_left.bind (run row12112Orientation.signs 4 0x8673936290626032) = box12112_25_gram923_run0 :=
  box12112_25_gram923_run0_eq

private def box12112_25_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram923_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram923_left : Option (Grid 12) := box12112_25_gram923_leftRows.map Grid.ofRows
private theorem box12112_25_gram923_left_eq : splitChild? row12112Orientation.signs box12112_25_gram923_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram923_left := by decide +kernel

private def box12112_25_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram923_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram923_right : Option (Grid 12) := box12112_25_gram923_rightRows.map Grid.ofRows
private theorem box12112_25_gram923_right_eq : splitChild? row12112Orientation.signs box12112_25_gram923_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram923_right := by decide +kernel

private def box12112_25_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram923_left.bind (run row12112Orientation.signs 7 0x9071728570637683918386328132))).map Grid.toRows)
private def box12112_25_gram924_run0 : Option (Grid 12) := box12112_25_gram924_run0Rows.map Grid.ofRows
private theorem box12112_25_gram924_run0_eq : (box12112_25_gram923_left.bind (run row12112Orientation.signs 7 0x9071728570637683918386328132)) = box12112_25_gram924_run0 := by decide +kernel

private theorem box12112_25_gram924_run : box12112_25_gram923_left.bind (run row12112Orientation.signs 7 0x9071728570637683918386328132) = box12112_25_gram924_run0 :=
  box12112_25_gram924_run0_eq

private def box12112_25_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram924_run0 0 0 2 3 (82981089910739) false).map Grid.toRows)
private def box12112_25_gram924_left : Option (Grid 12) := box12112_25_gram924_leftRows.map Grid.ofRows
private theorem box12112_25_gram924_left_eq : splitChild? row12112Orientation.signs box12112_25_gram924_run0 0 0 2 3 (82981089910739) false = box12112_25_gram924_left := by decide +kernel

private def box12112_25_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram924_run0 0 0 2 3 (82981089910739) true).map Grid.toRows)
private def box12112_25_gram924_right : Option (Grid 12) := box12112_25_gram924_rightRows.map Grid.ofRows
private theorem box12112_25_gram924_right_eq : splitChild? row12112Orientation.signs box12112_25_gram924_run0 0 0 2 3 (82981089910739) true = box12112_25_gram924_right := by decide +kernel

private def box12112_25_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram924_left.bind (run row12112Orientation.signs 20 0x61946430403143214210439193629271728572839183718393628152813261325132927175212130))).map Grid.toRows)
private def box12112_25_gram925_run0 : Option (Grid 12) := box12112_25_gram925_run0Rows.map Grid.ofRows
private theorem box12112_25_gram925_run0_eq : (box12112_25_gram924_left.bind (run row12112Orientation.signs 20 0x61946430403143214210439193629271728572839183718393628152813261325132927175212130)) = box12112_25_gram925_run0 := by decide +kernel

private theorem box12112_25_gram925_run : box12112_25_gram924_left.bind (run row12112Orientation.signs 20 0x61946430403143214210439193629271728572839183718393628152813261325132927175212130) = box12112_25_gram925_run0 :=
  box12112_25_gram925_run0_eq

def box12112_25_gram925 : Tree 12 := .close 20 0x61946430403143214210439193629271728572839183718393628152813261325132927175212130
private theorem box12112_25_gram925_checked : box12112_25_gram925.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram924_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram925_run (by decide +kernel)

private def box12112_25_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram924_right.bind (run row12112Orientation.signs 21 0x916464916430918393624031432192864391927186904210918393629062863281326132603292712130))).map Grid.toRows)
private def box12112_25_gram926_run0 : Option (Grid 12) := box12112_25_gram926_run0Rows.map Grid.ofRows
private theorem box12112_25_gram926_run0_eq : (box12112_25_gram924_right.bind (run row12112Orientation.signs 21 0x916464916430918393624031432192864391927186904210918393629062863281326132603292712130)) = box12112_25_gram926_run0 := by decide +kernel

private theorem box12112_25_gram926_run : box12112_25_gram924_right.bind (run row12112Orientation.signs 21 0x916464916430918393624031432192864391927186904210918393629062863281326132603292712130) = box12112_25_gram926_run0 :=
  box12112_25_gram926_run0_eq

def box12112_25_gram926 : Tree 12 := .close 21 0x916464916430918393624031432192864391927186904210918393629062863281326132603292712130
private theorem box12112_25_gram926_checked : box12112_25_gram926.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram924_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram926_run (by decide +kernel)

def box12112_25_gram924 : Tree 12 := .split 7 0x9071728570637683918386328132 2 3 (82981089910739) box12112_25_gram925 box12112_25_gram926
private theorem box12112_25_gram924_checked : box12112_25_gram924.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram923_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram924_run box12112_25_gram924_left_eq box12112_25_gram924_right_eq box12112_25_gram925_checked box12112_25_gram926_checked

private def box12112_25_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram923_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_25_gram927_run0 : Option (Grid 12) := box12112_25_gram927_run0Rows.map Grid.ofRows
private theorem box12112_25_gram927_run0_eq : (box12112_25_gram923_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_25_gram927_run0 := by decide +kernel

private theorem box12112_25_gram927_run : box12112_25_gram923_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_25_gram927_run0 :=
  box12112_25_gram927_run0_eq

private def box12112_25_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram927_run0 0 0 2 3 (82981089910739) false).map Grid.toRows)
private def box12112_25_gram927_left : Option (Grid 12) := box12112_25_gram927_leftRows.map Grid.ofRows
private theorem box12112_25_gram927_left_eq : splitChild? row12112Orientation.signs box12112_25_gram927_run0 0 0 2 3 (82981089910739) false = box12112_25_gram927_left := by decide +kernel

private def box12112_25_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram927_run0 0 0 2 3 (82981089910739) true).map Grid.toRows)
private def box12112_25_gram927_right : Option (Grid 12) := box12112_25_gram927_rightRows.map Grid.ofRows
private theorem box12112_25_gram927_right_eq : splitChild? row12112Orientation.signs box12112_25_gram927_run0 0 0 2 3 (82981089910739) true = box12112_25_gram927_right := by decide +kernel

private def box12112_25_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram927_left.bind (run row12112Orientation.signs 14 0x61949184648343818461863281329183865281526532613251322130))).map Grid.toRows)
private def box12112_25_gram928_run0 : Option (Grid 12) := box12112_25_gram928_run0Rows.map Grid.ofRows
private theorem box12112_25_gram928_run0_eq : (box12112_25_gram927_left.bind (run row12112Orientation.signs 14 0x61949184648343818461863281329183865281526532613251322130)) = box12112_25_gram928_run0 := by decide +kernel

private theorem box12112_25_gram928_run : box12112_25_gram927_left.bind (run row12112Orientation.signs 14 0x61949184648343818461863281329183865281526532613251322130) = box12112_25_gram928_run0 :=
  box12112_25_gram928_run0_eq

def box12112_25_gram928 : Tree 12 := .close 14 0x61949184648343818461863281329183865281526532613251322130
private theorem box12112_25_gram928_checked : box12112_25_gram928.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram927_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram928_run (by decide +kernel)

private def box12112_25_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram927_right.bind (run row12112Orientation.signs 32 0x61a4a132a3b6a6b3a653b3726532a321a3b7b2635382b372a352a25153217283b263726351828132b376a194768391838163863286909071706376839183936290628632813261325132603292712130))).map Grid.toRows)
private def box12112_25_gram929_run0 : Option (Grid 12) := box12112_25_gram929_run0Rows.map Grid.ofRows
private theorem box12112_25_gram929_run0_eq : (box12112_25_gram927_right.bind (run row12112Orientation.signs 32 0x61a4a132a3b6a6b3a653b3726532a321a3b7b2635382b372a352a25153217283b263726351828132b376a194768391838163863286909071706376839183936290628632813261325132603292712130)) = box12112_25_gram929_run0 := by decide +kernel

private def box12112_25_gram929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram929_run0.bind (run row12112Orientation.signs 8 0x61a4a132a3b6a6b3a653b3726532a321))).map Grid.toRows)
private def box12112_25_gram929_run32 : Option (Grid 12) := box12112_25_gram929_run32Rows.map Grid.ofRows
private theorem box12112_25_gram929_run32_eq : (box12112_25_gram929_run0.bind (run row12112Orientation.signs 8 0x61a4a132a3b6a6b3a653b3726532a321)) = box12112_25_gram929_run32 := by decide +kernel

private theorem box12112_25_gram929_run : box12112_25_gram927_right.bind (run row12112Orientation.signs 40 0x61a4a132a3b6a6b3a653b3726532a321a3b7b2635382b372a352a25153217283b263726351828132b376a194768391838163863286909071706376839183936290628632813261325132603292712130) = box12112_25_gram929_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x61a4a132a3b6a6b3a653b3726532a321a3b7b2635382b372a352a25153217283b263726351828132b376a194768391838163863286909071706376839183936290628632813261325132603292712130 box12112_25_gram929_run0_eq (box12112_25_gram929_run32_eq)

def box12112_25_gram929 : Tree 12 := .close 40 0x61a4a132a3b6a6b3a653b3726532a321a3b7b2635382b372a352a25153217283b263726351828132b376a194768391838163863286909071706376839183936290628632813261325132603292712130
private theorem box12112_25_gram929_checked : box12112_25_gram929.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram927_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram929_run (by decide +kernel)

def box12112_25_gram927 : Tree 12 := .split 1 0x7285 2 3 (82981089910739) box12112_25_gram928 box12112_25_gram929
private theorem box12112_25_gram927_checked : box12112_25_gram927.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram923_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram927_run box12112_25_gram927_left_eq box12112_25_gram927_right_eq box12112_25_gram928_checked box12112_25_gram929_checked

def box12112_25_gram923 : Tree 12 := .split 4 0x8673936290626032 2 8 (-106521794291262) box12112_25_gram924 box12112_25_gram927
private theorem box12112_25_gram923_checked : box12112_25_gram923.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram922_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram923_run box12112_25_gram923_left_eq box12112_25_gram923_right_eq box12112_25_gram924_checked box12112_25_gram927_checked

private def box12112_25_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram922_right.bind (run row12112Orientation.signs 1 0x9362))).map Grid.toRows)
private def box12112_25_gram930_run0 : Option (Grid 12) := box12112_25_gram930_run0Rows.map Grid.ofRows
private theorem box12112_25_gram930_run0_eq : (box12112_25_gram922_right.bind (run row12112Orientation.signs 1 0x9362)) = box12112_25_gram930_run0 := by decide +kernel

private theorem box12112_25_gram930_run : box12112_25_gram922_right.bind (run row12112Orientation.signs 1 0x9362) = box12112_25_gram930_run0 :=
  box12112_25_gram930_run0_eq

private def box12112_25_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram930_run0 0 0 2 8 (-106521794291262) false).map Grid.toRows)
private def box12112_25_gram930_left : Option (Grid 12) := box12112_25_gram930_leftRows.map Grid.ofRows
private theorem box12112_25_gram930_left_eq : splitChild? row12112Orientation.signs box12112_25_gram930_run0 0 0 2 8 (-106521794291262) false = box12112_25_gram930_left := by decide +kernel

private def box12112_25_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram930_run0 0 0 2 8 (-106521794291262) true).map Grid.toRows)
private def box12112_25_gram930_right : Option (Grid 12) := box12112_25_gram930_rightRows.map Grid.ofRows
private theorem box12112_25_gram930_right_eq : splitChild? row12112Orientation.signs box12112_25_gram930_run0 0 0 2 8 (-106521794291262) true = box12112_25_gram930_right := by decide +kernel

private def box12112_25_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram930_left.bind (run row12112Orientation.signs 4 0x7285728391838132))).map Grid.toRows)
private def box12112_25_gram931_run0 : Option (Grid 12) := box12112_25_gram931_run0Rows.map Grid.ofRows
private theorem box12112_25_gram931_run0_eq : (box12112_25_gram930_left.bind (run row12112Orientation.signs 4 0x7285728391838132)) = box12112_25_gram931_run0 := by decide +kernel

private theorem box12112_25_gram931_run : box12112_25_gram930_left.bind (run row12112Orientation.signs 4 0x7285728391838132) = box12112_25_gram931_run0 :=
  box12112_25_gram931_run0_eq

private def box12112_25_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram931_run0 0 0 2 3 (82981089910739) false).map Grid.toRows)
private def box12112_25_gram931_left : Option (Grid 12) := box12112_25_gram931_leftRows.map Grid.ofRows
private theorem box12112_25_gram931_left_eq : splitChild? row12112Orientation.signs box12112_25_gram931_run0 0 0 2 3 (82981089910739) false = box12112_25_gram931_left := by decide +kernel

private def box12112_25_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram931_run0 0 0 2 3 (82981089910739) true).map Grid.toRows)
private def box12112_25_gram931_right : Option (Grid 12) := box12112_25_gram931_rightRows.map Grid.ofRows
private theorem box12112_25_gram931_right_eq : splitChild? row12112Orientation.signs box12112_25_gram931_run0 0 0 2 3 (82981089910739) true = box12112_25_gram931_right := by decide +kernel

private def box12112_25_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram931_left.bind (run row12112Orientation.signs 15 0x619464304031432143914210918393628152813261325132603292712130))).map Grid.toRows)
private def box12112_25_gram932_run0 : Option (Grid 12) := box12112_25_gram932_run0Rows.map Grid.ofRows
private theorem box12112_25_gram932_run0_eq : (box12112_25_gram931_left.bind (run row12112Orientation.signs 15 0x619464304031432143914210918393628152813261325132603292712130)) = box12112_25_gram932_run0 := by decide +kernel

private theorem box12112_25_gram932_run : box12112_25_gram931_left.bind (run row12112Orientation.signs 15 0x619464304031432143914210918393628152813261325132603292712130) = box12112_25_gram932_run0 :=
  box12112_25_gram932_run0_eq

def box12112_25_gram932 : Tree 12 := .close 15 0x619464304031432143914210918393628152813261325132603292712130
private theorem box12112_25_gram932_checked : box12112_25_gram932.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram931_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram932_run (by decide +kernel)

private def box12112_25_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram931_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183425393628132613260329271))).map Grid.toRows)
private def box12112_25_gram933_run0 : Option (Grid 12) := box12112_25_gram933_run0Rows.map Grid.ofRows
private theorem box12112_25_gram933_run0_eq : (box12112_25_gram931_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183425393628132613260329271)) = box12112_25_gram933_run0 := by decide +kernel

private theorem box12112_25_gram933_run : box12112_25_gram931_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183425393628132613260329271) = box12112_25_gram933_run0 :=
  box12112_25_gram933_run0_eq

def box12112_25_gram933 : Tree 12 := .close 13 0x6194643040314321439142109183425393628132613260329271
private theorem box12112_25_gram933_checked : box12112_25_gram933.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram931_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram933_run (by decide +kernel)

def box12112_25_gram931 : Tree 12 := .split 4 0x7285728391838132 2 3 (82981089910739) box12112_25_gram932 box12112_25_gram933
private theorem box12112_25_gram931_checked : box12112_25_gram931.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram930_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram931_run box12112_25_gram931_left_eq box12112_25_gram931_right_eq box12112_25_gram932_checked box12112_25_gram933_checked

private def box12112_25_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram930_right.bind (run row12112Orientation.signs 2 0x72857683))).map Grid.toRows)
private def box12112_25_gram934_run0 : Option (Grid 12) := box12112_25_gram934_run0Rows.map Grid.ofRows
private theorem box12112_25_gram934_run0_eq : (box12112_25_gram930_right.bind (run row12112Orientation.signs 2 0x72857683)) = box12112_25_gram934_run0 := by decide +kernel

private theorem box12112_25_gram934_run : box12112_25_gram930_right.bind (run row12112Orientation.signs 2 0x72857683) = box12112_25_gram934_run0 :=
  box12112_25_gram934_run0_eq

private def box12112_25_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram934_run0 0 0 2 3 (82981089910739) false).map Grid.toRows)
private def box12112_25_gram934_left : Option (Grid 12) := box12112_25_gram934_leftRows.map Grid.ofRows
private theorem box12112_25_gram934_left_eq : splitChild? row12112Orientation.signs box12112_25_gram934_run0 0 0 2 3 (82981089910739) false = box12112_25_gram934_left := by decide +kernel

private def box12112_25_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram934_run0 0 0 2 3 (82981089910739) true).map Grid.toRows)
private def box12112_25_gram934_right : Option (Grid 12) := box12112_25_gram934_rightRows.map Grid.ofRows
private theorem box12112_25_gram934_right_eq : splitChild? row12112Orientation.signs box12112_25_gram934_run0 0 0 2 3 (82981089910739) true = box12112_25_gram934_right := by decide +kernel

private def box12112_25_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram934_left.bind (run row12112Orientation.signs 19 0x21b7b1a5a194b563b26391825182b3726532813271327283b263b16353828152613251322130))).map Grid.toRows)
private def box12112_25_gram935_run0 : Option (Grid 12) := box12112_25_gram935_run0Rows.map Grid.ofRows
private theorem box12112_25_gram935_run0_eq : (box12112_25_gram934_left.bind (run row12112Orientation.signs 19 0x21b7b1a5a194b563b26391825182b3726532813271327283b263b16353828152613251322130)) = box12112_25_gram935_run0 := by decide +kernel

private theorem box12112_25_gram935_run : box12112_25_gram934_left.bind (run row12112Orientation.signs 19 0x21b7b1a5a194b563b26391825182b3726532813271327283b263b16353828152613251322130) = box12112_25_gram935_run0 :=
  box12112_25_gram935_run0_eq

def box12112_25_gram935 : Tree 12 := .close 19 0x21b7b1a5a194b563b26391825182b3726532813271327283b263b16353828152613251322130
private theorem box12112_25_gram935_checked : box12112_25_gram935.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram934_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram935_run (by decide +kernel)

private def box12112_25_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram934_right.bind (run row12112Orientation.signs 10 0x9071918370639362906286528132603292712130))).map Grid.toRows)
private def box12112_25_gram936_run0 : Option (Grid 12) := box12112_25_gram936_run0Rows.map Grid.ofRows
private theorem box12112_25_gram936_run0_eq : (box12112_25_gram934_right.bind (run row12112Orientation.signs 10 0x9071918370639362906286528132603292712130)) = box12112_25_gram936_run0 := by decide +kernel

private theorem box12112_25_gram936_run : box12112_25_gram934_right.bind (run row12112Orientation.signs 10 0x9071918370639362906286528132603292712130) = box12112_25_gram936_run0 :=
  box12112_25_gram936_run0_eq

private def box12112_25_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram936_run0 0 0 3 6 (37394360342500) false).map Grid.toRows)
private def box12112_25_gram936_left : Option (Grid 12) := box12112_25_gram936_leftRows.map Grid.ofRows
private theorem box12112_25_gram936_left_eq : splitChild? row12112Orientation.signs box12112_25_gram936_run0 0 0 3 6 (37394360342500) false = box12112_25_gram936_left := by decide +kernel

private def box12112_25_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram936_run0 0 0 3 6 (37394360342500) true).map Grid.toRows)
private def box12112_25_gram936_right : Option (Grid 12) := box12112_25_gram936_rightRows.map Grid.ofRows
private theorem box12112_25_gram936_right_eq : splitChild? row12112Orientation.signs box12112_25_gram936_run0 0 0 3 6 (37394360342500) true = box12112_25_gram936_right := by decide +kernel

private def box12112_25_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram936_left.bind (run row12112Orientation.signs 32 0xb172b142b43242514321421051ba5496b1a54285b563b2639582b372b17265329271546172837183b263538251828132513243917260b1605386b376a19476839183658293628162863286909062653261326032))).map Grid.toRows)
private def box12112_25_gram937_run0 : Option (Grid 12) := box12112_25_gram937_run0Rows.map Grid.ofRows
private theorem box12112_25_gram937_run0_eq : (box12112_25_gram936_left.bind (run row12112Orientation.signs 32 0xb172b142b43242514321421051ba5496b1a54285b563b2639582b372b17265329271546172837183b263538251828132513243917260b1605386b376a19476839183658293628162863286909062653261326032)) = box12112_25_gram937_run0 := by decide +kernel

private def box12112_25_gram937_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram937_run0.bind (run row12112Orientation.signs 10 0xb172b142b43242514321421051ba5496b1a54285))).map Grid.toRows)
private def box12112_25_gram937_run32 : Option (Grid 12) := box12112_25_gram937_run32Rows.map Grid.ofRows
private theorem box12112_25_gram937_run32_eq : (box12112_25_gram937_run0.bind (run row12112Orientation.signs 10 0xb172b142b43242514321421051ba5496b1a54285)) = box12112_25_gram937_run32 := by decide +kernel

private theorem box12112_25_gram937_run : box12112_25_gram936_left.bind (run row12112Orientation.signs 42 0xb172b142b43242514321421051ba5496b1a54285b563b2639582b372b17265329271546172837183b263538251828132513243917260b1605386b376a19476839183658293628162863286909062653261326032) = box12112_25_gram937_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb172b142b43242514321421051ba5496b1a54285b563b2639582b372b17265329271546172837183b263538251828132513243917260b1605386b376a19476839183658293628162863286909062653261326032 box12112_25_gram937_run0_eq (box12112_25_gram937_run32_eq)

def box12112_25_gram937 : Tree 12 := .close 42 0xb172b142b43242514321421051ba5496b1a54285b563b2639582b372b17265329271546172837183b263538251828132513243917260b1605386b376a19476839183658293628162863286909062653261326032
private theorem box12112_25_gram937_checked : box12112_25_gram937.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram936_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram937_run (by decide +kernel)

private def box12112_25_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram936_right.bind (run row12112Orientation.signs 28 0x6194648184314321648042104253538281324391403153869183806365828162863243918690918390717063936292617683906261326032))).map Grid.toRows)
private def box12112_25_gram938_run0 : Option (Grid 12) := box12112_25_gram938_run0Rows.map Grid.ofRows
private theorem box12112_25_gram938_run0_eq : (box12112_25_gram936_right.bind (run row12112Orientation.signs 28 0x6194648184314321648042104253538281324391403153869183806365828162863243918690918390717063936292617683906261326032)) = box12112_25_gram938_run0 := by decide +kernel

private theorem box12112_25_gram938_run : box12112_25_gram936_right.bind (run row12112Orientation.signs 28 0x6194648184314321648042104253538281324391403153869183806365828162863243918690918390717063936292617683906261326032) = box12112_25_gram938_run0 :=
  box12112_25_gram938_run0_eq

def box12112_25_gram938 : Tree 12 := .close 28 0x6194648184314321648042104253538281324391403153869183806365828162863243918690918390717063936292617683906261326032
private theorem box12112_25_gram938_checked : box12112_25_gram938.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram936_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram938_run (by decide +kernel)

def box12112_25_gram936 : Tree 12 := .split 10 0x9071918370639362906286528132603292712130 3 6 (37394360342500) box12112_25_gram937 box12112_25_gram938
private theorem box12112_25_gram936_checked : box12112_25_gram936.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram934_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram936_run box12112_25_gram936_left_eq box12112_25_gram936_right_eq box12112_25_gram937_checked box12112_25_gram938_checked

def box12112_25_gram934 : Tree 12 := .split 2 0x72857683 2 3 (82981089910739) box12112_25_gram935 box12112_25_gram936
private theorem box12112_25_gram934_checked : box12112_25_gram934.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram930_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram934_run box12112_25_gram934_left_eq box12112_25_gram934_right_eq box12112_25_gram935_checked box12112_25_gram936_checked

def box12112_25_gram930 : Tree 12 := .split 1 0x9362 2 8 (-106521794291262) box12112_25_gram931 box12112_25_gram934
private theorem box12112_25_gram930_checked : box12112_25_gram930.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram922_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram930_run box12112_25_gram930_left_eq box12112_25_gram930_right_eq box12112_25_gram931_checked box12112_25_gram934_checked

def box12112_25_gram922 : Tree 12 := .split 6 0x927175217283425351322130 3 6 (31491043460220) box12112_25_gram923 box12112_25_gram930
private theorem box12112_25_gram922_checked : box12112_25_gram922.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram910_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram922_run box12112_25_gram922_left_eq box12112_25_gram922_right_eq box12112_25_gram923_checked box12112_25_gram930_checked

def box12112_25_gram910 : Tree 12 := .split 1 0x5120 2 3 (75003074830787) box12112_25_gram911 box12112_25_gram922
private theorem box12112_25_gram910_checked : box12112_25_gram910.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram909_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram910_run box12112_25_gram910_left_eq box12112_25_gram910_right_eq box12112_25_gram911_checked box12112_25_gram922_checked

private def box12112_25_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram909_right.bind (run row12112Orientation.signs 2 0x51204285))).map Grid.toRows)
private def box12112_25_gram939_run0 : Option (Grid 12) := box12112_25_gram939_run0Rows.map Grid.ofRows
private theorem box12112_25_gram939_run0_eq : (box12112_25_gram909_right.bind (run row12112Orientation.signs 2 0x51204285)) = box12112_25_gram939_run0 := by decide +kernel

private theorem box12112_25_gram939_run : box12112_25_gram909_right.bind (run row12112Orientation.signs 2 0x51204285) = box12112_25_gram939_run0 :=
  box12112_25_gram939_run0_eq

private def box12112_25_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram939_run0 0 0 2 3 (75003074830787) false).map Grid.toRows)
private def box12112_25_gram939_left : Option (Grid 12) := box12112_25_gram939_leftRows.map Grid.ofRows
private theorem box12112_25_gram939_left_eq : splitChild? row12112Orientation.signs box12112_25_gram939_run0 0 0 2 3 (75003074830787) false = box12112_25_gram939_left := by decide +kernel

private def box12112_25_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram939_run0 0 0 2 3 (75003074830787) true).map Grid.toRows)
private def box12112_25_gram939_right : Option (Grid 12) := box12112_25_gram939_rightRows.map Grid.ofRows
private theorem box12112_25_gram939_right_eq : splitChild? row12112Orientation.signs box12112_25_gram939_run0 0 0 2 3 (75003074830787) true = box12112_25_gram939_right := by decide +kernel

private def box12112_25_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram939_left.bind (run row12112Orientation.signs 12 0x819491828461862161838163638261828652653281322130))).map Grid.toRows)
private def box12112_25_gram940_run0 : Option (Grid 12) := box12112_25_gram940_run0Rows.map Grid.ofRows
private theorem box12112_25_gram940_run0_eq : (box12112_25_gram939_left.bind (run row12112Orientation.signs 12 0x819491828461862161838163638261828652653281322130)) = box12112_25_gram940_run0 := by decide +kernel

private theorem box12112_25_gram940_run : box12112_25_gram939_left.bind (run row12112Orientation.signs 12 0x819491828461862161838163638261828652653281322130) = box12112_25_gram940_run0 :=
  box12112_25_gram940_run0_eq

def box12112_25_gram940 : Tree 12 := .close 12 0x819491828461862161838163638261828652653281322130
private theorem box12112_25_gram940_checked : box12112_25_gram940.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram939_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram940_run (by decide +kernel)

private def box12112_25_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram939_right.bind (run row12112Orientation.signs 20 0xb263b37286328673b263b372763272837263813276838652815265325132b2635382b16261322130))).map Grid.toRows)
private def box12112_25_gram941_run0 : Option (Grid 12) := box12112_25_gram941_run0Rows.map Grid.ofRows
private theorem box12112_25_gram941_run0_eq : (box12112_25_gram939_right.bind (run row12112Orientation.signs 20 0xb263b37286328673b263b372763272837263813276838652815265325132b2635382b16261322130)) = box12112_25_gram941_run0 := by decide +kernel

private theorem box12112_25_gram941_run : box12112_25_gram939_right.bind (run row12112Orientation.signs 20 0xb263b37286328673b263b372763272837263813276838652815265325132b2635382b16261322130) = box12112_25_gram941_run0 :=
  box12112_25_gram941_run0_eq

private def box12112_25_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram941_run0 0 0 3 6 (31491043460220) false).map Grid.toRows)
private def box12112_25_gram941_left : Option (Grid 12) := box12112_25_gram941_leftRows.map Grid.ofRows
private theorem box12112_25_gram941_left_eq : splitChild? row12112Orientation.signs box12112_25_gram941_run0 0 0 3 6 (31491043460220) false = box12112_25_gram941_left := by decide +kernel

private def box12112_25_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram941_run0 0 0 3 6 (31491043460220) true).map Grid.toRows)
private def box12112_25_gram941_right : Option (Grid 12) := box12112_25_gram941_rightRows.map Grid.ofRows
private theorem box12112_25_gram941_right_eq : splitChild? row12112Orientation.signs box12112_25_gram941_run0 0 0 3 6 (31491043460220) true = box12112_25_gram941_right := by decide +kernel

private theorem box12112_25_gram942_run : box12112_25_gram941_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram941_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram941_left

private def box12112_25_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram941_left 0 0 2 8 (-83839848594067) false).map Grid.toRows)
private def box12112_25_gram942_left : Option (Grid 12) := box12112_25_gram942_leftRows.map Grid.ofRows
private theorem box12112_25_gram942_left_eq : splitChild? row12112Orientation.signs box12112_25_gram941_left 0 0 2 8 (-83839848594067) false = box12112_25_gram942_left := by decide +kernel

private def box12112_25_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram941_left 0 0 2 8 (-83839848594067) true).map Grid.toRows)
private def box12112_25_gram942_right : Option (Grid 12) := box12112_25_gram942_rightRows.map Grid.ofRows
private theorem box12112_25_gram942_right_eq : splitChild? row12112Orientation.signs box12112_25_gram941_left 0 0 2 8 (-83839848594067) true = box12112_25_gram942_right := by decide +kernel

private def box12112_25_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram942_left.bind (run row12112Orientation.signs 14 0xb263b387b873b863b387b873b863b387b873b863b3879286b873b863))).map Grid.toRows)
private def box12112_25_gram943_run0 : Option (Grid 12) := box12112_25_gram943_run0Rows.map Grid.ofRows
private theorem box12112_25_gram943_run0_eq : (box12112_25_gram942_left.bind (run row12112Orientation.signs 14 0xb263b387b873b863b387b873b863b387b873b863b3879286b873b863)) = box12112_25_gram943_run0 := by decide +kernel

private theorem box12112_25_gram943_run : box12112_25_gram942_left.bind (run row12112Orientation.signs 14 0xb263b387b873b863b387b873b863b387b873b863b3879286b873b863) = box12112_25_gram943_run0 :=
  box12112_25_gram943_run0_eq

private def box12112_25_gram943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram943_run0 0 0 2 3 (82981089910739) false).map Grid.toRows)
private def box12112_25_gram943_left : Option (Grid 12) := box12112_25_gram943_leftRows.map Grid.ofRows
private theorem box12112_25_gram943_left_eq : splitChild? row12112Orientation.signs box12112_25_gram943_run0 0 0 2 3 (82981089910739) false = box12112_25_gram943_left := by decide +kernel

private def box12112_25_gram943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram943_run0 0 0 2 3 (82981089910739) true).map Grid.toRows)
private def box12112_25_gram943_right : Option (Grid 12) := box12112_25_gram943_rightRows.map Grid.ofRows
private theorem box12112_25_gram943_right_eq : splitChild? row12112Orientation.signs box12112_25_gram943_run0 0 0 2 3 (82981089910739) true = box12112_25_gram943_right := by decide +kernel

private def box12112_25_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram943_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b5636582538291825182863281322130))).map Grid.toRows)
private def box12112_25_gram944_run0 : Option (Grid 12) := box12112_25_gram944_run0Rows.map Grid.ofRows
private theorem box12112_25_gram944_run0_eq : (box12112_25_gram943_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b5636582538291825182863281322130)) = box12112_25_gram944_run0 := by decide +kernel

private theorem box12112_25_gram944_run : box12112_25_gram943_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b5636582538291825182863281322130) = box12112_25_gram944_run0 :=
  box12112_25_gram944_run0_eq

def box12112_25_gram944 : Tree 12 := .close 13 0x21b7b1a5a19472837183b5636582538291825182863281322130
private theorem box12112_25_gram944_checked : box12112_25_gram944.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram943_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram944_run (by decide +kernel)

private def box12112_25_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram943_right.bind (run row12112Orientation.signs 21 0x814242b184618451425151ba54969586b1a5a194b56365825382918251826532b1328132613251322130))).map Grid.toRows)
private def box12112_25_gram945_run0 : Option (Grid 12) := box12112_25_gram945_run0Rows.map Grid.ofRows
private theorem box12112_25_gram945_run0_eq : (box12112_25_gram943_right.bind (run row12112Orientation.signs 21 0x814242b184618451425151ba54969586b1a5a194b56365825382918251826532b1328132613251322130)) = box12112_25_gram945_run0 := by decide +kernel

private theorem box12112_25_gram945_run : box12112_25_gram943_right.bind (run row12112Orientation.signs 21 0x814242b184618451425151ba54969586b1a5a194b56365825382918251826532b1328132613251322130) = box12112_25_gram945_run0 :=
  box12112_25_gram945_run0_eq

def box12112_25_gram945 : Tree 12 := .close 21 0x814242b184618451425151ba54969586b1a5a194b56365825382918251826532b1328132613251322130
private theorem box12112_25_gram945_checked : box12112_25_gram945.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram943_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram945_run (by decide +kernel)

def box12112_25_gram943 : Tree 12 := .split 14 0xb263b387b873b863b387b873b863b387b873b863b3879286b873b863 2 3 (82981089910739) box12112_25_gram944 box12112_25_gram945
private theorem box12112_25_gram943_checked : box12112_25_gram943.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram942_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram943_run box12112_25_gram943_left_eq box12112_25_gram943_right_eq box12112_25_gram944_checked box12112_25_gram945_checked

private def box12112_25_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram942_right.bind (run row12112Orientation.signs 18 0x804242814081425184214298549695869286428584658163806365826182608286328132))).map Grid.toRows)
private def box12112_25_gram946_run0 : Option (Grid 12) := box12112_25_gram946_run0Rows.map Grid.ofRows
private theorem box12112_25_gram946_run0_eq : (box12112_25_gram942_right.bind (run row12112Orientation.signs 18 0x804242814081425184214298549695869286428584658163806365826182608286328132)) = box12112_25_gram946_run0 := by decide +kernel

private theorem box12112_25_gram946_run : box12112_25_gram942_right.bind (run row12112Orientation.signs 18 0x804242814081425184214298549695869286428584658163806365826182608286328132) = box12112_25_gram946_run0 :=
  box12112_25_gram946_run0_eq

def box12112_25_gram946 : Tree 12 := .close 18 0x804242814081425184214298549695869286428584658163806365826182608286328132
private theorem box12112_25_gram946_checked : box12112_25_gram946.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram942_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram946_run (by decide +kernel)

def box12112_25_gram942 : Tree 12 := .split 0 0x0 2 8 (-83839848594067) box12112_25_gram943 box12112_25_gram946
private theorem box12112_25_gram942_checked : box12112_25_gram942.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram941_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram942_run box12112_25_gram942_left_eq box12112_25_gram942_right_eq box12112_25_gram943_checked box12112_25_gram946_checked

private def box12112_25_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram941_right.bind (run row12112Orientation.signs 32 0x643242818461864184314321643043104210403143b24251b3875496b873b863b26365325132b38795865386b873b8636532b3875386b873b8638163b3728632653261326032))).map Grid.toRows)
private def box12112_25_gram947_run0 : Option (Grid 12) := box12112_25_gram947_run0Rows.map Grid.ofRows
private theorem box12112_25_gram947_run0_eq : (box12112_25_gram941_right.bind (run row12112Orientation.signs 32 0x643242818461864184314321643043104210403143b24251b3875496b873b863b26365325132b38795865386b873b8636532b3875386b873b8638163b3728632653261326032)) = box12112_25_gram947_run0 := by decide +kernel

private def box12112_25_gram947_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram947_run0.bind (run row12112Orientation.signs 3 0x643242818461))).map Grid.toRows)
private def box12112_25_gram947_run32 : Option (Grid 12) := box12112_25_gram947_run32Rows.map Grid.ofRows
private theorem box12112_25_gram947_run32_eq : (box12112_25_gram947_run0.bind (run row12112Orientation.signs 3 0x643242818461)) = box12112_25_gram947_run32 := by decide +kernel

private theorem box12112_25_gram947_run : box12112_25_gram941_right.bind (run row12112Orientation.signs 35 0x643242818461864184314321643043104210403143b24251b3875496b873b863b26365325132b38795865386b873b8636532b3875386b873b8638163b3728632653261326032) = box12112_25_gram947_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x643242818461864184314321643043104210403143b24251b3875496b873b863b26365325132b38795865386b873b8636532b3875386b873b8638163b3728632653261326032 box12112_25_gram947_run0_eq (box12112_25_gram947_run32_eq)

def box12112_25_gram947 : Tree 12 := .close 35 0x643242818461864184314321643043104210403143b24251b3875496b873b863b26365325132b38795865386b873b8636532b3875386b873b8638163b3728632653261326032
private theorem box12112_25_gram947_checked : box12112_25_gram947.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram941_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram947_run (by decide +kernel)

def box12112_25_gram941 : Tree 12 := .split 20 0xb263b37286328673b263b372763272837263813276838652815265325132b2635382b16261322130 3 6 (31491043460220) box12112_25_gram942 box12112_25_gram947
private theorem box12112_25_gram941_checked : box12112_25_gram941.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram939_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram941_run box12112_25_gram941_left_eq box12112_25_gram941_right_eq box12112_25_gram942_checked box12112_25_gram947_checked

def box12112_25_gram939 : Tree 12 := .split 2 0x51204285 2 3 (75003074830787) box12112_25_gram940 box12112_25_gram941
private theorem box12112_25_gram939_checked : box12112_25_gram939.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram909_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram939_run box12112_25_gram939_left_eq box12112_25_gram939_right_eq box12112_25_gram940_checked box12112_25_gram941_checked

def box12112_25_gram909 : Tree 12 := .split 3 0x506365326032 2 8 (-95180821442664) box12112_25_gram910 box12112_25_gram939
theorem box12112_25_gram909_checked : box12112_25_gram909.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram908_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram909_run box12112_25_gram909_left_eq box12112_25_gram909_right_eq box12112_25_gram910_checked box12112_25_gram939_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

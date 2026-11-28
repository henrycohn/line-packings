module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box08.Bounds

/-! # Gram checks for row 27654 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_8_gram23_run : box27654_8_gram1_right.bind (run row27654Orientation.signs 0 0x0) = box27654_8_gram1_right :=
  run_from_zero row27654Orientation.signs 0 box27654_8_gram1_right

private def box27654_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram1_right 0 0 0 7 (71478005935787) false).map Grid.toRows)
private def box27654_8_gram23_left : Option (Grid 12) := box27654_8_gram23_leftRows.map Grid.ofRows
private theorem box27654_8_gram23_left_eq : splitChild? row27654Orientation.signs box27654_8_gram1_right 0 0 0 7 (71478005935787) false = box27654_8_gram23_left := by decide +kernel

private def box27654_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram1_right 0 0 0 7 (71478005935787) true).map Grid.toRows)
private def box27654_8_gram23_right : Option (Grid 12) := box27654_8_gram23_rightRows.map Grid.ofRows
private theorem box27654_8_gram23_right_eq : splitChild? row27654Orientation.signs box27654_8_gram1_right 0 0 0 7 (71478005935787) true = box27654_8_gram23_right := by decide +kernel

private def box27654_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram23_left.bind (run row27654Orientation.signs 17 0x80b4b084b082b072408180718490987084708710b287807287908490987097408720))).map Grid.toRows)
private def box27654_8_gram24_run0 : Option (Grid 12) := box27654_8_gram24_run0Rows.map Grid.ofRows
private theorem box27654_8_gram24_run0_eq : (box27654_8_gram23_left.bind (run row27654Orientation.signs 17 0x80b4b084b082b072408180718490987084708710b287807287908490987097408720)) = box27654_8_gram24_run0 := by decide +kernel

private theorem box27654_8_gram24_run : box27654_8_gram23_left.bind (run row27654Orientation.signs 17 0x80b4b084b082b072408180718490987084708710b287807287908490987097408720) = box27654_8_gram24_run0 :=
  box27654_8_gram24_run0_eq

def box27654_8_gram24 : Tree 12 := .close 17 0x80b4b084b082b072408180718490987084708710b287807287908490987097408720
private theorem box27654_8_gram24_checked : box27654_8_gram24.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram24_run (by decide +kernel)

private theorem box27654_8_gram25_run : box27654_8_gram23_right.bind (run row27654Orientation.signs 0 0x0) = box27654_8_gram23_right :=
  run_from_zero row27654Orientation.signs 0 box27654_8_gram23_right

private def box27654_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram23_right 0 0 1 7 (-60887503889422) false).map Grid.toRows)
private def box27654_8_gram25_left : Option (Grid 12) := box27654_8_gram25_leftRows.map Grid.ofRows
private theorem box27654_8_gram25_left_eq : splitChild? row27654Orientation.signs box27654_8_gram23_right 0 0 1 7 (-60887503889422) false = box27654_8_gram25_left := by decide +kernel

private def box27654_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram23_right 0 0 1 7 (-60887503889422) true).map Grid.toRows)
private def box27654_8_gram25_right : Option (Grid 12) := box27654_8_gram25_rightRows.map Grid.ofRows
private theorem box27654_8_gram25_right_eq : splitChild? row27654Orientation.signs box27654_8_gram23_right 0 0 1 7 (-60887503889422) true = box27654_8_gram25_right := by decide +kernel

private theorem box27654_8_gram26_run : box27654_8_gram25_left.bind (run row27654Orientation.signs 0 0x0) = box27654_8_gram25_left :=
  run_from_zero row27654Orientation.signs 0 box27654_8_gram25_left

private def box27654_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram25_left 0 0 0 7 (93628302151457) false).map Grid.toRows)
private def box27654_8_gram26_left : Option (Grid 12) := box27654_8_gram26_leftRows.map Grid.ofRows
private theorem box27654_8_gram26_left_eq : splitChild? row27654Orientation.signs box27654_8_gram25_left 0 0 0 7 (93628302151457) false = box27654_8_gram26_left := by decide +kernel

private def box27654_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram25_left 0 0 0 7 (93628302151457) true).map Grid.toRows)
private def box27654_8_gram26_right : Option (Grid 12) := box27654_8_gram26_rightRows.map Grid.ofRows
private theorem box27654_8_gram26_right_eq : splitChild? row27654Orientation.signs box27654_8_gram25_left 0 0 0 7 (93628302151457) true = box27654_8_gram26_right := by decide +kernel

private def box27654_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram26_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27654_8_gram27_run0 : Option (Grid 12) := box27654_8_gram27_run0Rows.map Grid.ofRows
private theorem box27654_8_gram27_run0_eq : (box27654_8_gram26_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_8_gram27_run0 := by decide +kernel

private theorem box27654_8_gram27_run : box27654_8_gram26_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_8_gram27_run0 :=
  box27654_8_gram27_run0_eq

private def box27654_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram27_run0 0 0 1 7 (-80215738635087) false).map Grid.toRows)
private def box27654_8_gram27_left : Option (Grid 12) := box27654_8_gram27_leftRows.map Grid.ofRows
private theorem box27654_8_gram27_left_eq : splitChild? row27654Orientation.signs box27654_8_gram27_run0 0 0 1 7 (-80215738635087) false = box27654_8_gram27_left := by decide +kernel

private def box27654_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram27_run0 0 0 1 7 (-80215738635087) true).map Grid.toRows)
private def box27654_8_gram27_right : Option (Grid 12) := box27654_8_gram27_rightRows.map Grid.ofRows
private theorem box27654_8_gram27_right_eq : splitChild? row27654Orientation.signs box27654_8_gram27_run0 0 0 1 7 (-80215738635087) true = box27654_8_gram27_right := by decide +kernel

private def box27654_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram27_left.bind (run row27654Orientation.signs 15 0x807287909870738280728790807284718790987087209740974191404071))).map Grid.toRows)
private def box27654_8_gram28_run0 : Option (Grid 12) := box27654_8_gram28_run0Rows.map Grid.ofRows
private theorem box27654_8_gram28_run0_eq : (box27654_8_gram27_left.bind (run row27654Orientation.signs 15 0x807287909870738280728790807284718790987087209740974191404071)) = box27654_8_gram28_run0 := by decide +kernel

private theorem box27654_8_gram28_run : box27654_8_gram27_left.bind (run row27654Orientation.signs 15 0x807287909870738280728790807284718790987087209740974191404071) = box27654_8_gram28_run0 :=
  box27654_8_gram28_run0_eq

private def box27654_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram28_run0 0 0 0 7 (82553154043622) false).map Grid.toRows)
private def box27654_8_gram28_left : Option (Grid 12) := box27654_8_gram28_leftRows.map Grid.ofRows
private theorem box27654_8_gram28_left_eq : splitChild? row27654Orientation.signs box27654_8_gram28_run0 0 0 0 7 (82553154043622) false = box27654_8_gram28_left := by decide +kernel

private def box27654_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram28_run0 0 0 0 7 (82553154043622) true).map Grid.toRows)
private def box27654_8_gram28_right : Option (Grid 12) := box27654_8_gram28_rightRows.map Grid.ofRows
private theorem box27654_8_gram28_right_eq : splitChild? row27654Orientation.signs box27654_8_gram28_run0 0 0 0 7 (82553154043622) true = box27654_8_gram28_right := by decide +kernel

private def box27654_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram28_left.bind (run row27654Orientation.signs 10 0x80b7b084b0748073407184909870974087207310))).map Grid.toRows)
private def box27654_8_gram29_run0 : Option (Grid 12) := box27654_8_gram29_run0Rows.map Grid.ofRows
private theorem box27654_8_gram29_run0_eq : (box27654_8_gram28_left.bind (run row27654Orientation.signs 10 0x80b7b084b0748073407184909870974087207310)) = box27654_8_gram29_run0 := by decide +kernel

private theorem box27654_8_gram29_run : box27654_8_gram28_left.bind (run row27654Orientation.signs 10 0x80b7b084b0748073407184909870974087207310) = box27654_8_gram29_run0 :=
  box27654_8_gram29_run0_eq

def box27654_8_gram29 : Tree 12 := .close 10 0x80b7b084b0748073407184909870974087207310
private theorem box27654_8_gram29_checked : box27654_8_gram29.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram29_run (by decide +kernel)

private def box27654_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram28_right.bind (run row27654Orientation.signs 15 0x80b7b08484708720807287908490987097408720b0748072407187909740))).map Grid.toRows)
private def box27654_8_gram30_run0 : Option (Grid 12) := box27654_8_gram30_run0Rows.map Grid.ofRows
private theorem box27654_8_gram30_run0_eq : (box27654_8_gram28_right.bind (run row27654Orientation.signs 15 0x80b7b08484708720807287908490987097408720b0748072407187909740)) = box27654_8_gram30_run0 := by decide +kernel

private theorem box27654_8_gram30_run : box27654_8_gram28_right.bind (run row27654Orientation.signs 15 0x80b7b08484708720807287908490987097408720b0748072407187909740) = box27654_8_gram30_run0 :=
  box27654_8_gram30_run0_eq

def box27654_8_gram30 : Tree 12 := .close 15 0x80b7b08484708720807287908490987097408720b0748072407187909740
private theorem box27654_8_gram30_checked : box27654_8_gram30.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram30_run (by decide +kernel)

def box27654_8_gram28 : Tree 12 := .split 15 0x807287909870738280728790807284718790987087209740974191404071 0 7 (82553154043622) box27654_8_gram29 box27654_8_gram30
private theorem box27654_8_gram28_checked : box27654_8_gram28.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram28_run box27654_8_gram28_left_eq box27654_8_gram28_right_eq box27654_8_gram29_checked box27654_8_gram30_checked

private def box27654_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram27_right.bind (run row27654Orientation.signs 19 0xb084b0748490b4808470b0738071849098709740973087207310b07473828072847140718710))).map Grid.toRows)
private def box27654_8_gram31_run0 : Option (Grid 12) := box27654_8_gram31_run0Rows.map Grid.ofRows
private theorem box27654_8_gram31_run0_eq : (box27654_8_gram27_right.bind (run row27654Orientation.signs 19 0xb084b0748490b4808470b0738071849098709740973087207310b07473828072847140718710)) = box27654_8_gram31_run0 := by decide +kernel

private theorem box27654_8_gram31_run : box27654_8_gram27_right.bind (run row27654Orientation.signs 19 0xb084b0748490b4808470b0738071849098709740973087207310b07473828072847140718710) = box27654_8_gram31_run0 :=
  box27654_8_gram31_run0_eq

def box27654_8_gram31 : Tree 12 := .close 19 0xb084b0748490b4808470b0738071849098709740973087207310b07473828072847140718710
private theorem box27654_8_gram31_checked : box27654_8_gram31.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram31_run (by decide +kernel)

def box27654_8_gram27 : Tree 12 := .split 1 0x8072 1 7 (-80215738635087) box27654_8_gram28 box27654_8_gram31
private theorem box27654_8_gram27_checked : box27654_8_gram27.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram26_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram27_run box27654_8_gram27_left_eq box27654_8_gram27_right_eq box27654_8_gram28_checked box27654_8_gram31_checked

private theorem box27654_8_gram32_run : box27654_8_gram26_right.bind (run row27654Orientation.signs 0 0x0) = box27654_8_gram26_right :=
  run_from_zero row27654Orientation.signs 0 box27654_8_gram26_right

private def box27654_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram26_right 0 0 1 7 (-80215738635087) false).map Grid.toRows)
private def box27654_8_gram32_left : Option (Grid 12) := box27654_8_gram32_leftRows.map Grid.ofRows
private theorem box27654_8_gram32_left_eq : splitChild? row27654Orientation.signs box27654_8_gram26_right 0 0 1 7 (-80215738635087) false = box27654_8_gram32_left := by decide +kernel

private def box27654_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram26_right 0 0 1 7 (-80215738635087) true).map Grid.toRows)
private def box27654_8_gram32_right : Option (Grid 12) := box27654_8_gram32_rightRows.map Grid.ofRows
private theorem box27654_8_gram32_right_eq : splitChild? row27654Orientation.signs box27654_8_gram26_right 0 0 1 7 (-80215738635087) true = box27654_8_gram32_right := by decide +kernel

private theorem box27654_8_gram33_run : box27654_8_gram32_left.bind (run row27654Orientation.signs 0 0x0) = box27654_8_gram32_left :=
  run_from_zero row27654Orientation.signs 0 box27654_8_gram32_left

private def box27654_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram32_left 0 0 0 7 (104703450259292) false).map Grid.toRows)
private def box27654_8_gram33_left : Option (Grid 12) := box27654_8_gram33_leftRows.map Grid.ofRows
private theorem box27654_8_gram33_left_eq : splitChild? row27654Orientation.signs box27654_8_gram32_left 0 0 0 7 (104703450259292) false = box27654_8_gram33_left := by decide +kernel

private def box27654_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram32_left 0 0 0 7 (104703450259292) true).map Grid.toRows)
private def box27654_8_gram33_right : Option (Grid 12) := box27654_8_gram33_rightRows.map Grid.ofRows
private theorem box27654_8_gram33_right_eq : splitChild? row27654Orientation.signs box27654_8_gram32_left 0 0 0 7 (104703450259292) true = box27654_8_gram33_right := by decide +kernel

private def box27654_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram33_left.bind (run row27654Orientation.signs 2 0x42b7b287))).map Grid.toRows)
private def box27654_8_gram34_run0 : Option (Grid 12) := box27654_8_gram34_run0Rows.map Grid.ofRows
private theorem box27654_8_gram34_run0_eq : (box27654_8_gram33_left.bind (run row27654Orientation.signs 2 0x42b7b287)) = box27654_8_gram34_run0 := by decide +kernel

private theorem box27654_8_gram34_run : box27654_8_gram33_left.bind (run row27654Orientation.signs 2 0x42b7b287) = box27654_8_gram34_run0 :=
  box27654_8_gram34_run0_eq

private def box27654_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram34_run0 0 0 1 7 (-89879856007920) false).map Grid.toRows)
private def box27654_8_gram34_left : Option (Grid 12) := box27654_8_gram34_leftRows.map Grid.ofRows
private theorem box27654_8_gram34_left_eq : splitChild? row27654Orientation.signs box27654_8_gram34_run0 0 0 1 7 (-89879856007920) false = box27654_8_gram34_left := by decide +kernel

private def box27654_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram34_run0 0 0 1 7 (-89879856007920) true).map Grid.toRows)
private def box27654_8_gram34_right : Option (Grid 12) := box27654_8_gram34_rightRows.map Grid.ofRows
private theorem box27654_8_gram34_right_eq : splitChild? row27654Orientation.signs box27654_8_gram34_run0 0 0 1 7 (-89879856007920) true = box27654_8_gram34_right := by decide +kernel

private def box27654_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram34_left.bind (run row27654Orientation.signs 10 0x97537341534143509540b2875471507187212170))).map Grid.toRows)
private def box27654_8_gram35_run0 : Option (Grid 12) := box27654_8_gram35_run0Rows.map Grid.ofRows
private theorem box27654_8_gram35_run0_eq : (box27654_8_gram34_left.bind (run row27654Orientation.signs 10 0x97537341534143509540b2875471507187212170)) = box27654_8_gram35_run0 := by decide +kernel

private theorem box27654_8_gram35_run : box27654_8_gram34_left.bind (run row27654Orientation.signs 10 0x97537341534143509540b2875471507187212170) = box27654_8_gram35_run0 :=
  box27654_8_gram35_run0_eq

private def box27654_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram35_run0 0 0 0 7 (99165876205374) false).map Grid.toRows)
private def box27654_8_gram35_left : Option (Grid 12) := box27654_8_gram35_leftRows.map Grid.ofRows
private theorem box27654_8_gram35_left_eq : splitChild? row27654Orientation.signs box27654_8_gram35_run0 0 0 0 7 (99165876205374) false = box27654_8_gram35_left := by decide +kernel

private def box27654_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram35_run0 0 0 0 7 (99165876205374) true).map Grid.toRows)
private def box27654_8_gram35_right : Option (Grid 12) := box27654_8_gram35_rightRows.map Grid.ofRows
private theorem box27654_8_gram35_right_eq : splitChild? row27654Orientation.signs box27654_8_gram35_run0 0 0 0 7 (99165876205374) true = box27654_8_gram35_right := by decide +kernel

private def box27654_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram35_left.bind (run row27654Orientation.signs 32 0x9074905497839583987387b1854153418790849098704370b170974095407310b0a950a985b7a095b175b98390538072b3528432437173415341879098709740b5409540431042b7a09750748493b07280724071872198703270217097407310))).map Grid.toRows)
private def box27654_8_gram36_run0 : Option (Grid 12) := box27654_8_gram36_run0Rows.map Grid.ofRows
private theorem box27654_8_gram36_run0_eq : (box27654_8_gram35_left.bind (run row27654Orientation.signs 32 0x9074905497839583987387b1854153418790849098704370b170974095407310b0a950a985b7a095b175b98390538072b3528432437173415341879098709740b5409540431042b7a09750748493b07280724071872198703270217097407310)) = box27654_8_gram36_run0 := by decide +kernel

private def box27654_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram36_run0.bind (run row27654Orientation.signs 16 0x9074905497839583987387b1854153418790849098704370b170974095407310))).map Grid.toRows)
private def box27654_8_gram36_run32 : Option (Grid 12) := box27654_8_gram36_run32Rows.map Grid.ofRows
private theorem box27654_8_gram36_run32_eq : (box27654_8_gram36_run0.bind (run row27654Orientation.signs 16 0x9074905497839583987387b1854153418790849098704370b170974095407310)) = box27654_8_gram36_run32 := by decide +kernel

private theorem box27654_8_gram36_run : box27654_8_gram35_left.bind (run row27654Orientation.signs 48 0x9074905497839583987387b1854153418790849098704370b170974095407310b0a950a985b7a095b175b98390538072b3528432437173415341879098709740b5409540431042b7a09750748493b07280724071872198703270217097407310) = box27654_8_gram36_run32 :=
  run_from_eq row27654Orientation.signs 32 16 0x9074905497839583987387b1854153418790849098704370b170974095407310b0a950a985b7a095b175b98390538072b3528432437173415341879098709740b5409540431042b7a09750748493b07280724071872198703270217097407310 box27654_8_gram36_run0_eq (box27654_8_gram36_run32_eq)

def box27654_8_gram36 : Tree 12 := .close 48 0x9074905497839583987387b1854153418790849098704370b170974095407310b0a950a985b7a095b175b98390538072b3528432437173415341879098709740b5409540431042b7a09750748493b07280724071872198703270217097407310
private theorem box27654_8_gram36_checked : box27654_8_gram36.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram36_run (by decide +kernel)

private def box27654_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram35_right.bind (run row27654Orientation.signs 14 0xa097b175b9749740b5409540975392539053b0725341435095405071))).map Grid.toRows)
private def box27654_8_gram37_run0 : Option (Grid 12) := box27654_8_gram37_run0Rows.map Grid.ofRows
private theorem box27654_8_gram37_run0_eq : (box27654_8_gram35_right.bind (run row27654Orientation.signs 14 0xa097b175b9749740b5409540975392539053b0725341435095405071)) = box27654_8_gram37_run0 := by decide +kernel

private theorem box27654_8_gram37_run : box27654_8_gram35_right.bind (run row27654Orientation.signs 14 0xa097b175b9749740b5409540975392539053b0725341435095405071) = box27654_8_gram37_run0 :=
  box27654_8_gram37_run0_eq

private def box27654_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram37_run0 0 0 1 7 (-94711914694336) false).map Grid.toRows)
private def box27654_8_gram37_left : Option (Grid 12) := box27654_8_gram37_leftRows.map Grid.ofRows
private theorem box27654_8_gram37_left_eq : splitChild? row27654Orientation.signs box27654_8_gram37_run0 0 0 1 7 (-94711914694336) false = box27654_8_gram37_left := by decide +kernel

private def box27654_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram37_run0 0 0 1 7 (-94711914694336) true).map Grid.toRows)
private def box27654_8_gram37_right : Option (Grid 12) := box27654_8_gram37_rightRows.map Grid.ofRows
private theorem box27654_8_gram37_right_eq : splitChild? row27654Orientation.signs box27654_8_gram37_run0 0 0 1 7 (-94711914694336) true = box27654_8_gram37_right := by decide +kernel

private def box27654_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram37_left.bind (run row27654Orientation.signs 29 0x80b4b0a4a094b084849390538072a4515341403198b084b0a170b9409540b0a9a095b98390539852b3528532843254714371b071507132707310))).map Grid.toRows)
private def box27654_8_gram38_run0 : Option (Grid 12) := box27654_8_gram38_run0Rows.map Grid.ofRows
private theorem box27654_8_gram38_run0_eq : (box27654_8_gram37_left.bind (run row27654Orientation.signs 29 0x80b4b0a4a094b084849390538072a4515341403198b084b0a170b9409540b0a9a095b98390539852b3528532843254714371b071507132707310)) = box27654_8_gram38_run0 := by decide +kernel

private theorem box27654_8_gram38_run : box27654_8_gram37_left.bind (run row27654Orientation.signs 29 0x80b4b0a4a094b084849390538072a4515341403198b084b0a170b9409540b0a9a095b98390539852b3528532843254714371b071507132707310) = box27654_8_gram38_run0 :=
  box27654_8_gram38_run0_eq

def box27654_8_gram38 : Tree 12 := .close 29 0x80b4b0a4a094b084849390538072a4515341403198b084b0a170b9409540b0a9a095b98390539852b3528532843254714371b071507132707310
private theorem box27654_8_gram38_checked : box27654_8_gram38.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram38_run (by decide +kernel)

private def box27654_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram37_right.bind (run row27654Orientation.signs 21 0xa095a0b4b08484938432803298713270425097409540914073104310507490535471b071507140717341))).map Grid.toRows)
private def box27654_8_gram39_run0 : Option (Grid 12) := box27654_8_gram39_run0Rows.map Grid.ofRows
private theorem box27654_8_gram39_run0_eq : (box27654_8_gram37_right.bind (run row27654Orientation.signs 21 0xa095a0b4b08484938432803298713270425097409540914073104310507490535471b071507140717341)) = box27654_8_gram39_run0 := by decide +kernel

private theorem box27654_8_gram39_run : box27654_8_gram37_right.bind (run row27654Orientation.signs 21 0xa095a0b4b08484938432803298713270425097409540914073104310507490535471b071507140717341) = box27654_8_gram39_run0 :=
  box27654_8_gram39_run0_eq

def box27654_8_gram39 : Tree 12 := .close 21 0xa095a0b4b08484938432803298713270425097409540914073104310507490535471b071507140717341
private theorem box27654_8_gram39_checked : box27654_8_gram39.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram39_run (by decide +kernel)

def box27654_8_gram37 : Tree 12 := .split 14 0xa097b175b9749740b5409540975392539053b0725341435095405071 1 7 (-94711914694336) box27654_8_gram38 box27654_8_gram39
private theorem box27654_8_gram37_checked : box27654_8_gram37.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram37_run box27654_8_gram37_left_eq box27654_8_gram37_right_eq box27654_8_gram38_checked box27654_8_gram39_checked

def box27654_8_gram35 : Tree 12 := .split 10 0x97537341534143509540b2875471507187212170 0 7 (99165876205374) box27654_8_gram36 box27654_8_gram37
private theorem box27654_8_gram35_checked : box27654_8_gram35.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram35_run box27654_8_gram35_left_eq box27654_8_gram35_right_eq box27654_8_gram36_checked box27654_8_gram37_checked

private def box27654_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram34_right.bind (run row27654Orientation.signs 31 0xb0a4b08484938073843298714371a4518721327021704350a1507310a09591742174a0525071734142704350974095404310b07450745471507140719741))).map Grid.toRows)
private def box27654_8_gram40_run0 : Option (Grid 12) := box27654_8_gram40_run0Rows.map Grid.ofRows
private theorem box27654_8_gram40_run0_eq : (box27654_8_gram34_right.bind (run row27654Orientation.signs 31 0xb0a4b08484938073843298714371a4518721327021704350a1507310a09591742174a0525071734142704350974095404310b07450745471507140719741)) = box27654_8_gram40_run0 := by decide +kernel

private theorem box27654_8_gram40_run : box27654_8_gram34_right.bind (run row27654Orientation.signs 31 0xb0a4b08484938073843298714371a4518721327021704350a1507310a09591742174a0525071734142704350974095404310b07450745471507140719741) = box27654_8_gram40_run0 :=
  box27654_8_gram40_run0_eq

def box27654_8_gram40 : Tree 12 := .close 31 0xb0a4b08484938073843298714371a4518721327021704350a1507310a09591742174a0525071734142704350974095404310b07450745471507140719741
private theorem box27654_8_gram40_checked : box27654_8_gram40.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram40_run (by decide +kernel)

def box27654_8_gram34 : Tree 12 := .split 2 0x42b7b287 1 7 (-89879856007920) box27654_8_gram35 box27654_8_gram40
private theorem box27654_8_gram34_checked : box27654_8_gram34.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram34_run box27654_8_gram34_left_eq box27654_8_gram34_right_eq box27654_8_gram35_checked box27654_8_gram40_checked

private theorem box27654_8_gram41_run : box27654_8_gram33_right.bind (run row27654Orientation.signs 0 0x0) = box27654_8_gram33_right :=
  run_from_zero row27654Orientation.signs 0 box27654_8_gram33_right

private def box27654_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram33_right 0 0 1 7 (-89879856007920) false).map Grid.toRows)
private def box27654_8_gram41_left : Option (Grid 12) := box27654_8_gram41_leftRows.map Grid.ofRows
private theorem box27654_8_gram41_left_eq : splitChild? row27654Orientation.signs box27654_8_gram33_right 0 0 1 7 (-89879856007920) false = box27654_8_gram41_left := by decide +kernel

private def box27654_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram33_right 0 0 1 7 (-89879856007920) true).map Grid.toRows)
private def box27654_8_gram41_right : Option (Grid 12) := box27654_8_gram41_rightRows.map Grid.ofRows
private theorem box27654_8_gram41_right_eq : splitChild? row27654Orientation.signs box27654_8_gram33_right 0 0 1 7 (-89879856007920) true = box27654_8_gram41_right := by decide +kernel

private def box27654_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram41_left.bind (run row27654Orientation.signs 17 0x9540b17592539053b54095409053b0727341534143509540b2875471507187212170))).map Grid.toRows)
private def box27654_8_gram42_run0 : Option (Grid 12) := box27654_8_gram42_run0Rows.map Grid.ofRows
private theorem box27654_8_gram42_run0_eq : (box27654_8_gram41_left.bind (run row27654Orientation.signs 17 0x9540b17592539053b54095409053b0727341534143509540b2875471507187212170)) = box27654_8_gram42_run0 := by decide +kernel

private theorem box27654_8_gram42_run : box27654_8_gram41_left.bind (run row27654Orientation.signs 17 0x9540b17592539053b54095409053b0727341534143509540b2875471507187212170) = box27654_8_gram42_run0 :=
  box27654_8_gram42_run0_eq

private def box27654_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram42_run0 0 0 0 7 (110241024313210) false).map Grid.toRows)
private def box27654_8_gram42_left : Option (Grid 12) := box27654_8_gram42_leftRows.map Grid.ofRows
private theorem box27654_8_gram42_left_eq : splitChild? row27654Orientation.signs box27654_8_gram42_run0 0 0 0 7 (110241024313210) false = box27654_8_gram42_left := by decide +kernel

private def box27654_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram42_run0 0 0 0 7 (110241024313210) true).map Grid.toRows)
private def box27654_8_gram42_right : Option (Grid 12) := box27654_8_gram42_rightRows.map Grid.ofRows
private theorem box27654_8_gram42_right_eq : splitChild? row27654Orientation.signs box27654_8_gram42_run0 0 0 0 7 (110241024313210) true = box27654_8_gram42_right := by decide +kernel

private def box27654_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram42_left.bind (run row27654Orientation.signs 19 0xb9839852b35285bab175a8b2b281b170b540b175a052b071b540a2959253b072327021707310))).map Grid.toRows)
private def box27654_8_gram43_run0 : Option (Grid 12) := box27654_8_gram43_run0Rows.map Grid.ofRows
private theorem box27654_8_gram43_run0_eq : (box27654_8_gram42_left.bind (run row27654Orientation.signs 19 0xb9839852b35285bab175a8b2b281b170b540b175a052b071b540a2959253b072327021707310)) = box27654_8_gram43_run0 := by decide +kernel

private theorem box27654_8_gram43_run : box27654_8_gram42_left.bind (run row27654Orientation.signs 19 0xb9839852b35285bab175a8b2b281b170b540b175a052b071b540a2959253b072327021707310) = box27654_8_gram43_run0 :=
  box27654_8_gram43_run0_eq

private def box27654_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram43_run0 0 0 1 7 (-94711914694336) false).map Grid.toRows)
private def box27654_8_gram43_left : Option (Grid 12) := box27654_8_gram43_leftRows.map Grid.ofRows
private theorem box27654_8_gram43_left_eq : splitChild? row27654Orientation.signs box27654_8_gram43_run0 0 0 1 7 (-94711914694336) false = box27654_8_gram43_left := by decide +kernel

private def box27654_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram43_run0 0 0 1 7 (-94711914694336) true).map Grid.toRows)
private def box27654_8_gram43_right : Option (Grid 12) := box27654_8_gram43_rightRows.map Grid.ofRows
private theorem box27654_8_gram43_right_eq : splitChild? row27654Orientation.signs box27654_8_gram43_run0 0 0 1 7 (-94711914694336) true = box27654_8_gram43_right := by decide +kernel

private def box27654_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram43_left.bind (run row27654Orientation.signs 9 0x10baa095b084849384324371b07150717310))).map Grid.toRows)
private def box27654_8_gram44_run0 : Option (Grid 12) := box27654_8_gram44_run0Rows.map Grid.ofRows
private theorem box27654_8_gram44_run0_eq : (box27654_8_gram43_left.bind (run row27654Orientation.signs 9 0x10baa095b084849384324371b07150717310)) = box27654_8_gram44_run0 := by decide +kernel

private theorem box27654_8_gram44_run : box27654_8_gram43_left.bind (run row27654Orientation.signs 9 0x10baa095b084849384324371b07150717310) = box27654_8_gram44_run0 :=
  box27654_8_gram44_run0_eq

def box27654_8_gram44 : Tree 12 := .close 9 0x10baa095b084849384324371b07150717310
private theorem box27654_8_gram44_checked : box27654_8_gram44.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram43_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram44_run (by decide +kernel)

private def box27654_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram43_right.bind (run row27654Orientation.signs 20 0xb094b9839053b382b352b281b5715341b2703270b170b5409540b0a9a09590535471b07150717341))).map Grid.toRows)
private def box27654_8_gram45_run0 : Option (Grid 12) := box27654_8_gram45_run0Rows.map Grid.ofRows
private theorem box27654_8_gram45_run0_eq : (box27654_8_gram43_right.bind (run row27654Orientation.signs 20 0xb094b9839053b382b352b281b5715341b2703270b170b5409540b0a9a09590535471b07150717341)) = box27654_8_gram45_run0 := by decide +kernel

private theorem box27654_8_gram45_run : box27654_8_gram43_right.bind (run row27654Orientation.signs 20 0xb094b9839053b382b352b281b5715341b2703270b170b5409540b0a9a09590535471b07150717341) = box27654_8_gram45_run0 :=
  box27654_8_gram45_run0_eq

def box27654_8_gram45 : Tree 12 := .close 20 0xb094b9839053b382b352b281b5715341b2703270b170b5409540b0a9a09590535471b07150717341
private theorem box27654_8_gram45_checked : box27654_8_gram45.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram45_run (by decide +kernel)

def box27654_8_gram43 : Tree 12 := .split 19 0xb9839852b35285bab175a8b2b281b170b540b175a052b071b540a2959253b072327021707310 1 7 (-94711914694336) box27654_8_gram44 box27654_8_gram45
private theorem box27654_8_gram43_checked : box27654_8_gram43.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram43_run box27654_8_gram43_left_eq box27654_8_gram43_right_eq box27654_8_gram44_checked box27654_8_gram45_checked

private def box27654_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram42_right.bind (run row27654Orientation.signs 15 0x10baa095b084849398528532843280324371b07150714231327021707310))).map Grid.toRows)
private def box27654_8_gram46_run0 : Option (Grid 12) := box27654_8_gram46_run0Rows.map Grid.ofRows
private theorem box27654_8_gram46_run0_eq : (box27654_8_gram42_right.bind (run row27654Orientation.signs 15 0x10baa095b084849398528532843280324371b07150714231327021707310)) = box27654_8_gram46_run0 := by decide +kernel

private theorem box27654_8_gram46_run : box27654_8_gram42_right.bind (run row27654Orientation.signs 15 0x10baa095b084849398528532843280324371b07150714231327021707310) = box27654_8_gram46_run0 :=
  box27654_8_gram46_run0_eq

def box27654_8_gram46 : Tree 12 := .close 15 0x10baa095b084849398528532843280324371b07150714231327021707310
private theorem box27654_8_gram46_checked : box27654_8_gram46.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram46_run (by decide +kernel)

def box27654_8_gram42 : Tree 12 := .split 17 0x9540b17592539053b54095409053b0727341534143509540b2875471507187212170 0 7 (110241024313210) box27654_8_gram43 box27654_8_gram46
private theorem box27654_8_gram42_checked : box27654_8_gram42.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram41_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram42_run box27654_8_gram42_left_eq box27654_8_gram42_right_eq box27654_8_gram43_checked box27654_8_gram46_checked

private def box27654_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram41_right.bind (run row27654Orientation.signs 4 0x4350b17454715071))).map Grid.toRows)
private def box27654_8_gram47_run0 : Option (Grid 12) := box27654_8_gram47_run0Rows.map Grid.ofRows
private theorem box27654_8_gram47_run0_eq : (box27654_8_gram41_right.bind (run row27654Orientation.signs 4 0x4350b17454715071)) = box27654_8_gram47_run0 := by decide +kernel

private theorem box27654_8_gram47_run : box27654_8_gram41_right.bind (run row27654Orientation.signs 4 0x4350b17454715071) = box27654_8_gram47_run0 :=
  box27654_8_gram47_run0_eq

private def box27654_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram47_run0 0 0 0 7 (110241024313210) false).map Grid.toRows)
private def box27654_8_gram47_left : Option (Grid 12) := box27654_8_gram47_leftRows.map Grid.ofRows
private theorem box27654_8_gram47_left_eq : splitChild? row27654Orientation.signs box27654_8_gram47_run0 0 0 0 7 (110241024313210) false = box27654_8_gram47_left := by decide +kernel

private def box27654_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram47_run0 0 0 0 7 (110241024313210) true).map Grid.toRows)
private def box27654_8_gram47_right : Option (Grid 12) := box27654_8_gram47_rightRows.map Grid.ofRows
private theorem box27654_8_gram47_right_eq : splitChild? row27654Orientation.signs box27654_8_gram47_run0 0 0 0 7 (110241024313210) true = box27654_8_gram47_right := by decide +kernel

private def box27654_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram47_left.bind (run row27654Orientation.signs 4 0xb072b28787212170))).map Grid.toRows)
private def box27654_8_gram48_run0 : Option (Grid 12) := box27654_8_gram48_run0Rows.map Grid.ofRows
private theorem box27654_8_gram48_run0_eq : (box27654_8_gram47_left.bind (run row27654Orientation.signs 4 0xb072b28787212170)) = box27654_8_gram48_run0 := by decide +kernel

private theorem box27654_8_gram48_run : box27654_8_gram47_left.bind (run row27654Orientation.signs 4 0xb072b28787212170) = box27654_8_gram48_run0 :=
  box27654_8_gram48_run0_eq

private def box27654_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram48_run0 0 0 1 7 (-85047797321504) false).map Grid.toRows)
private def box27654_8_gram48_left : Option (Grid 12) := box27654_8_gram48_leftRows.map Grid.ofRows
private theorem box27654_8_gram48_left_eq : splitChild? row27654Orientation.signs box27654_8_gram48_run0 0 0 1 7 (-85047797321504) false = box27654_8_gram48_left := by decide +kernel

private def box27654_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram48_run0 0 0 1 7 (-85047797321504) true).map Grid.toRows)
private def box27654_8_gram48_right : Option (Grid 12) := box27654_8_gram48_rightRows.map Grid.ofRows
private theorem box27654_8_gram48_right_eq : splitChild? row27654Orientation.signs box27654_8_gram48_run0 0 0 1 7 (-85047797321504) true = box27654_8_gram48_right := by decide +kernel

private def box27654_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram48_left.bind (run row27654Orientation.signs 32 0xa095a0b490b4b0a4b094b983b382b352b571a451b270b170a170b5409540b0a9a095b974b98390539852b352a0528532b281b07192703270b17097409540a295b175975392539053734153413270b5409540b28754714371b07150717341872121707310))).map Grid.toRows)
private def box27654_8_gram49_run0 : Option (Grid 12) := box27654_8_gram49_run0Rows.map Grid.ofRows
private theorem box27654_8_gram49_run0_eq : (box27654_8_gram48_left.bind (run row27654Orientation.signs 32 0xa095a0b490b4b0a4b094b983b382b352b571a451b270b170a170b5409540b0a9a095b974b98390539852b352a0528532b281b07192703270b17097409540a295b175975392539053734153413270b5409540b28754714371b07150717341872121707310)) = box27654_8_gram49_run0 := by decide +kernel

private def box27654_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram49_run0.bind (run row27654Orientation.signs 18 0xa095a0b490b4b0a4b094b983b382b352b571a451b270b170a170b5409540b0a9a095b974))).map Grid.toRows)
private def box27654_8_gram49_run32 : Option (Grid 12) := box27654_8_gram49_run32Rows.map Grid.ofRows
private theorem box27654_8_gram49_run32_eq : (box27654_8_gram49_run0.bind (run row27654Orientation.signs 18 0xa095a0b490b4b0a4b094b983b382b352b571a451b270b170a170b5409540b0a9a095b974)) = box27654_8_gram49_run32 := by decide +kernel

private theorem box27654_8_gram49_run : box27654_8_gram48_left.bind (run row27654Orientation.signs 50 0xa095a0b490b4b0a4b094b983b382b352b571a451b270b170a170b5409540b0a9a095b974b98390539852b352a0528532b281b07192703270b17097409540a295b175975392539053734153413270b5409540b28754714371b07150717341872121707310) = box27654_8_gram49_run32 :=
  run_from_eq row27654Orientation.signs 32 18 0xa095a0b490b4b0a4b094b983b382b352b571a451b270b170a170b5409540b0a9a095b974b98390539852b352a0528532b281b07192703270b17097409540a295b175975392539053734153413270b5409540b28754714371b07150717341872121707310 box27654_8_gram49_run0_eq (box27654_8_gram49_run32_eq)

def box27654_8_gram49 : Tree 12 := .close 50 0xa095a0b490b4b0a4b094b983b382b352b571a451b270b170a170b5409540b0a9a095b974b98390539852b352a0528532b281b07192703270b17097409540a295b175975392539053734153413270b5409540b28754714371b07150717341872121707310
private theorem box27654_8_gram49_checked : box27654_8_gram49.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram48_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram49_run (by decide +kernel)

private def box27654_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram48_right.bind (run row27654Orientation.signs 21 0xa095a0b4b084849380739053a0529871974095409140731053104310a475b07450745471507140717341))).map Grid.toRows)
private def box27654_8_gram50_run0 : Option (Grid 12) := box27654_8_gram50_run0Rows.map Grid.ofRows
private theorem box27654_8_gram50_run0_eq : (box27654_8_gram48_right.bind (run row27654Orientation.signs 21 0xa095a0b4b084849380739053a0529871974095409140731053104310a475b07450745471507140717341)) = box27654_8_gram50_run0 := by decide +kernel

private theorem box27654_8_gram50_run : box27654_8_gram48_right.bind (run row27654Orientation.signs 21 0xa095a0b4b084849380739053a0529871974095409140731053104310a475b07450745471507140717341) = box27654_8_gram50_run0 :=
  box27654_8_gram50_run0_eq

def box27654_8_gram50 : Tree 12 := .close 21 0xa095a0b4b084849380739053a0529871974095409140731053104310a475b07450745471507140717341
private theorem box27654_8_gram50_checked : box27654_8_gram50.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram50_run (by decide +kernel)

def box27654_8_gram48 : Tree 12 := .split 4 0xb072b28787212170 1 7 (-85047797321504) box27654_8_gram49 box27654_8_gram50
private theorem box27654_8_gram48_checked : box27654_8_gram48.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram47_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram48_run box27654_8_gram48_left_eq box27654_8_gram48_right_eq box27654_8_gram49_checked box27654_8_gram50_checked

private def box27654_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram47_right.bind (run row27654Orientation.signs 18 0xa0529540a2959253905395409053734153414350954042b7b28750718721327021707310))).map Grid.toRows)
private def box27654_8_gram51_run0 : Option (Grid 12) := box27654_8_gram51_run0Rows.map Grid.ofRows
private theorem box27654_8_gram51_run0_eq : (box27654_8_gram47_right.bind (run row27654Orientation.signs 18 0xa0529540a2959253905395409053734153414350954042b7b28750718721327021707310)) = box27654_8_gram51_run0 := by decide +kernel

private theorem box27654_8_gram51_run : box27654_8_gram47_right.bind (run row27654Orientation.signs 18 0xa0529540a2959253905395409053734153414350954042b7b28750718721327021707310) = box27654_8_gram51_run0 :=
  box27654_8_gram51_run0_eq

private def box27654_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram51_run0 0 0 1 7 (-85047797321504) false).map Grid.toRows)
private def box27654_8_gram51_left : Option (Grid 12) := box27654_8_gram51_leftRows.map Grid.ofRows
private theorem box27654_8_gram51_left_eq : splitChild? row27654Orientation.signs box27654_8_gram51_run0 0 0 1 7 (-85047797321504) false = box27654_8_gram51_left := by decide +kernel

private def box27654_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram51_run0 0 0 1 7 (-85047797321504) true).map Grid.toRows)
private def box27654_8_gram51_right : Option (Grid 12) := box27654_8_gram51_rightRows.map Grid.ofRows
private theorem box27654_8_gram51_right_eq : splitChild? row27654Orientation.signs box27654_8_gram51_run0 0 0 1 7 (-85047797321504) true = box27654_8_gram51_right := by decide +kernel

private def box27654_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram51_left.bind (run row27654Orientation.signs 32 0x80b4b0a4b094a0948493b98380739053b3829852b352853287b184b1b571a451b5415341403184b0a490b2703270b170a1709540b0a9a495a095b175b983925390539852b352b53285328432803254714371b0715071734132707310))).map Grid.toRows)
private def box27654_8_gram52_run0 : Option (Grid 12) := box27654_8_gram52_run0Rows.map Grid.ofRows
private theorem box27654_8_gram52_run0_eq : (box27654_8_gram51_left.bind (run row27654Orientation.signs 32 0x80b4b0a4b094a0948493b98380739053b3829852b352853287b184b1b571a451b5415341403184b0a490b2703270b170a1709540b0a9a495a095b175b983925390539852b352b53285328432803254714371b0715071734132707310)) = box27654_8_gram52_run0 := by decide +kernel

private def box27654_8_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram52_run0.bind (run row27654Orientation.signs 14 0x80b4b0a4b094a0948493b98380739053b3829852b352853287b184b1))).map Grid.toRows)
private def box27654_8_gram52_run32 : Option (Grid 12) := box27654_8_gram52_run32Rows.map Grid.ofRows
private theorem box27654_8_gram52_run32_eq : (box27654_8_gram52_run0.bind (run row27654Orientation.signs 14 0x80b4b0a4b094a0948493b98380739053b3829852b352853287b184b1)) = box27654_8_gram52_run32 := by decide +kernel

private theorem box27654_8_gram52_run : box27654_8_gram51_left.bind (run row27654Orientation.signs 46 0x80b4b0a4b094a0948493b98380739053b3829852b352853287b184b1b571a451b5415341403184b0a490b2703270b170a1709540b0a9a495a095b175b983925390539852b352b53285328432803254714371b0715071734132707310) = box27654_8_gram52_run32 :=
  run_from_eq row27654Orientation.signs 32 14 0x80b4b0a4b094a0948493b98380739053b3829852b352853287b184b1b571a451b5415341403184b0a490b2703270b170a1709540b0a9a495a095b175b983925390539852b352b53285328432803254714371b0715071734132707310 box27654_8_gram52_run0_eq (box27654_8_gram52_run32_eq)

def box27654_8_gram52 : Tree 12 := .close 46 0x80b4b0a4b094a0948493b98380739053b3829852b352853287b184b1b571a451b5415341403184b0a490b2703270b170a1709540b0a9a495a095b175b983925390539852b352b53285328432803254714371b0715071734132707310
private theorem box27654_8_gram52_checked : box27654_8_gram52.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram51_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram52_run (by decide +kernel)

private def box27654_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram51_right.bind (run row27654Orientation.signs 32 0x50a950b7a0b4b0a4b094b983b9539053b3829852b352b571a451b270b170a150b5409540b0a9a095b983925390539852b3528532b07153413270b5409540b17490535471b07150717341))).map Grid.toRows)
private def box27654_8_gram53_run0 : Option (Grid 12) := box27654_8_gram53_run0Rows.map Grid.ofRows
private theorem box27654_8_gram53_run0_eq : (box27654_8_gram51_right.bind (run row27654Orientation.signs 32 0x50a950b7a0b4b0a4b094b983b9539053b3829852b352b571a451b270b170a150b5409540b0a9a095b983925390539852b3528532b07153413270b5409540b17490535471b07150717341)) = box27654_8_gram53_run0 := by decide +kernel

private def box27654_8_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram53_run0.bind (run row27654Orientation.signs 5 0x50a950b7a0b4b0a4b094))).map Grid.toRows)
private def box27654_8_gram53_run32 : Option (Grid 12) := box27654_8_gram53_run32Rows.map Grid.ofRows
private theorem box27654_8_gram53_run32_eq : (box27654_8_gram53_run0.bind (run row27654Orientation.signs 5 0x50a950b7a0b4b0a4b094)) = box27654_8_gram53_run32 := by decide +kernel

private theorem box27654_8_gram53_run : box27654_8_gram51_right.bind (run row27654Orientation.signs 37 0x50a950b7a0b4b0a4b094b983b9539053b3829852b352b571a451b270b170a150b5409540b0a9a095b983925390539852b3528532b07153413270b5409540b17490535471b07150717341) = box27654_8_gram53_run32 :=
  run_from_eq row27654Orientation.signs 32 5 0x50a950b7a0b4b0a4b094b983b9539053b3829852b352b571a451b270b170a150b5409540b0a9a095b983925390539852b3528532b07153413270b5409540b17490535471b07150717341 box27654_8_gram53_run0_eq (box27654_8_gram53_run32_eq)

def box27654_8_gram53 : Tree 12 := .close 37 0x50a950b7a0b4b0a4b094b983b9539053b3829852b352b571a451b270b170a150b5409540b0a9a095b983925390539852b3528532b07153413270b5409540b17490535471b07150717341
private theorem box27654_8_gram53_checked : box27654_8_gram53.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram51_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram53_run (by decide +kernel)

def box27654_8_gram51 : Tree 12 := .split 18 0xa0529540a2959253905395409053734153414350954042b7b28750718721327021707310 1 7 (-85047797321504) box27654_8_gram52 box27654_8_gram53
private theorem box27654_8_gram51_checked : box27654_8_gram51.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram47_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram51_run box27654_8_gram51_left_eq box27654_8_gram51_right_eq box27654_8_gram52_checked box27654_8_gram53_checked

def box27654_8_gram47 : Tree 12 := .split 4 0x4350b17454715071 0 7 (110241024313210) box27654_8_gram48 box27654_8_gram51
private theorem box27654_8_gram47_checked : box27654_8_gram47.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram41_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram47_run box27654_8_gram47_left_eq box27654_8_gram47_right_eq box27654_8_gram48_checked box27654_8_gram51_checked

def box27654_8_gram41 : Tree 12 := .split 0 0x0 1 7 (-89879856007920) box27654_8_gram42 box27654_8_gram47
private theorem box27654_8_gram41_checked : box27654_8_gram41.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram41_run box27654_8_gram41_left_eq box27654_8_gram41_right_eq box27654_8_gram42_checked box27654_8_gram47_checked

def box27654_8_gram33 : Tree 12 := .split 0 0x0 0 7 (104703450259292) box27654_8_gram34 box27654_8_gram41
private theorem box27654_8_gram33_checked : box27654_8_gram33.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram33_run box27654_8_gram33_left_eq box27654_8_gram33_right_eq box27654_8_gram34_checked box27654_8_gram41_checked

private def box27654_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram32_right.bind (run row27654Orientation.signs 2 0xb1747351))).map Grid.toRows)
private def box27654_8_gram54_run0 : Option (Grid 12) := box27654_8_gram54_run0Rows.map Grid.ofRows
private theorem box27654_8_gram54_run0_eq : (box27654_8_gram32_right.bind (run row27654Orientation.signs 2 0xb1747351)) = box27654_8_gram54_run0 := by decide +kernel

private theorem box27654_8_gram54_run : box27654_8_gram32_right.bind (run row27654Orientation.signs 2 0xb1747351) = box27654_8_gram54_run0 :=
  box27654_8_gram54_run0_eq

private def box27654_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram54_run0 0 0 0 7 (104703450259292) false).map Grid.toRows)
private def box27654_8_gram54_left : Option (Grid 12) := box27654_8_gram54_leftRows.map Grid.ofRows
private theorem box27654_8_gram54_left_eq : splitChild? row27654Orientation.signs box27654_8_gram54_run0 0 0 0 7 (104703450259292) false = box27654_8_gram54_left := by decide +kernel

private def box27654_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram54_run0 0 0 0 7 (104703450259292) true).map Grid.toRows)
private def box27654_8_gram54_right : Option (Grid 12) := box27654_8_gram54_rightRows.map Grid.ofRows
private theorem box27654_8_gram54_right_eq : splitChild? row27654Orientation.signs box27654_8_gram54_run0 0 0 0 7 (104703450259292) true = box27654_8_gram54_right := by decide +kernel

private def box27654_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram54_left.bind (run row27654Orientation.signs 25 0xb09790b4b094b983b073b372b2819870b1702170b9409740213087208710b974b074b0738073407132709740973087207310))).map Grid.toRows)
private def box27654_8_gram55_run0 : Option (Grid 12) := box27654_8_gram55_run0Rows.map Grid.ofRows
private theorem box27654_8_gram55_run0_eq : (box27654_8_gram54_left.bind (run row27654Orientation.signs 25 0xb09790b4b094b983b073b372b2819870b1702170b9409740213087208710b974b074b0738073407132709740973087207310)) = box27654_8_gram55_run0 := by decide +kernel

private theorem box27654_8_gram55_run : box27654_8_gram54_left.bind (run row27654Orientation.signs 25 0xb09790b4b094b983b073b372b2819870b1702170b9409740213087208710b974b074b0738073407132709740973087207310) = box27654_8_gram55_run0 :=
  box27654_8_gram55_run0_eq

def box27654_8_gram55 : Tree 12 := .close 25 0xb09790b4b094b983b073b372b2819870b1702170b9409740213087208710b974b074b0738073407132709740973087207310
private theorem box27654_8_gram55_checked : box27654_8_gram55.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram54_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram55_run (by decide +kernel)

private def box27654_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram54_right.bind (run row27654Orientation.signs 2 0x42b7b287))).map Grid.toRows)
private def box27654_8_gram56_run0 : Option (Grid 12) := box27654_8_gram56_run0Rows.map Grid.ofRows
private theorem box27654_8_gram56_run0_eq : (box27654_8_gram54_right.bind (run row27654Orientation.signs 2 0x42b7b287)) = box27654_8_gram56_run0 := by decide +kernel

private theorem box27654_8_gram56_run : box27654_8_gram54_right.bind (run row27654Orientation.signs 2 0x42b7b287) = box27654_8_gram56_run0 :=
  box27654_8_gram56_run0_eq

private def box27654_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram56_run0 0 0 1 7 (-70551621262255) false).map Grid.toRows)
private def box27654_8_gram56_left : Option (Grid 12) := box27654_8_gram56_leftRows.map Grid.ofRows
private theorem box27654_8_gram56_left_eq : splitChild? row27654Orientation.signs box27654_8_gram56_run0 0 0 1 7 (-70551621262255) false = box27654_8_gram56_left := by decide +kernel

private def box27654_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram56_run0 0 0 1 7 (-70551621262255) true).map Grid.toRows)
private def box27654_8_gram56_right : Option (Grid 12) := box27654_8_gram56_rightRows.map Grid.ofRows
private theorem box27654_8_gram56_right_eq : splitChild? row27654Orientation.signs box27654_8_gram56_run0 0 0 1 7 (-70551621262255) true = box27654_8_gram56_right := by decide +kernel

private def box27654_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram56_left.bind (run row27654Orientation.signs 2 0x54715071))).map Grid.toRows)
private def box27654_8_gram57_run0 : Option (Grid 12) := box27654_8_gram57_run0Rows.map Grid.ofRows
private theorem box27654_8_gram57_run0_eq : (box27654_8_gram56_left.bind (run row27654Orientation.signs 2 0x54715071)) = box27654_8_gram57_run0 := by decide +kernel

private theorem box27654_8_gram57_run : box27654_8_gram56_left.bind (run row27654Orientation.signs 2 0x54715071) = box27654_8_gram57_run0 :=
  box27654_8_gram57_run0_eq

private def box27654_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram57_run0 0 0 0 7 (110241024313210) false).map Grid.toRows)
private def box27654_8_gram57_left : Option (Grid 12) := box27654_8_gram57_leftRows.map Grid.ofRows
private theorem box27654_8_gram57_left_eq : splitChild? row27654Orientation.signs box27654_8_gram57_run0 0 0 0 7 (110241024313210) false = box27654_8_gram57_left := by decide +kernel

private def box27654_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram57_run0 0 0 0 7 (110241024313210) true).map Grid.toRows)
private def box27654_8_gram57_right : Option (Grid 12) := box27654_8_gram57_rightRows.map Grid.ofRows
private theorem box27654_8_gram57_right_eq : splitChild? row27654Orientation.signs box27654_8_gram57_run0 0 0 0 7 (110241024313210) true = box27654_8_gram57_right := by decide +kernel

private def box27654_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram57_left.bind (run row27654Orientation.signs 31 0xb983b37298528532b281b27192313270b1702170b9407310b0a5a095b97421749053a052507197417341534142704350b540954091404310b07450744071))).map Grid.toRows)
private def box27654_8_gram58_run0 : Option (Grid 12) := box27654_8_gram58_run0Rows.map Grid.ofRows
private theorem box27654_8_gram58_run0_eq : (box27654_8_gram57_left.bind (run row27654Orientation.signs 31 0xb983b37298528532b281b27192313270b1702170b9407310b0a5a095b97421749053a052507197417341534142704350b540954091404310b07450744071)) = box27654_8_gram58_run0 := by decide +kernel

private theorem box27654_8_gram58_run : box27654_8_gram57_left.bind (run row27654Orientation.signs 31 0xb983b37298528532b281b27192313270b1702170b9407310b0a5a095b97421749053a052507197417341534142704350b540954091404310b07450744071) = box27654_8_gram58_run0 :=
  box27654_8_gram58_run0_eq

def box27654_8_gram58 : Tree 12 := .close 31 0xb983b37298528532b281b27192313270b1702170b9407310b0a5a095b97421749053a052507197417341534142704350b540954091404310b07450744071
private theorem box27654_8_gram58_checked : box27654_8_gram58.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram58_run (by decide +kernel)

private def box27654_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram57_right.bind (run row27654Orientation.signs 2 0x43505071))).map Grid.toRows)
private def box27654_8_gram59_run0 : Option (Grid 12) := box27654_8_gram59_run0Rows.map Grid.ofRows
private theorem box27654_8_gram59_run0_eq : (box27654_8_gram57_right.bind (run row27654Orientation.signs 2 0x43505071)) = box27654_8_gram59_run0 := by decide +kernel

private theorem box27654_8_gram59_run : box27654_8_gram57_right.bind (run row27654Orientation.signs 2 0x43505071) = box27654_8_gram59_run0 :=
  box27654_8_gram59_run0_eq

private def box27654_8_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram59_run0 0 0 1 7 (-75383679948671) false).map Grid.toRows)
private def box27654_8_gram59_left : Option (Grid 12) := box27654_8_gram59_leftRows.map Grid.ofRows
private theorem box27654_8_gram59_left_eq : splitChild? row27654Orientation.signs box27654_8_gram59_run0 0 0 1 7 (-75383679948671) false = box27654_8_gram59_left := by decide +kernel

private def box27654_8_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_8_gram59_run0 0 0 1 7 (-75383679948671) true).map Grid.toRows)
private def box27654_8_gram59_right : Option (Grid 12) := box27654_8_gram59_rightRows.map Grid.ofRows
private theorem box27654_8_gram59_right_eq : splitChild? row27654Orientation.signs box27654_8_gram59_run0 0 0 1 7 (-75383679948671) true = box27654_8_gram59_right := by decide +kernel

private def box27654_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram59_left.bind (run row27654Orientation.signs 24 0xa095a0b4b08484939053a0528432987143715071734142709740954091404310b0745074407197418721327021707310))).map Grid.toRows)
private def box27654_8_gram60_run0 : Option (Grid 12) := box27654_8_gram60_run0Rows.map Grid.ofRows
private theorem box27654_8_gram60_run0_eq : (box27654_8_gram59_left.bind (run row27654Orientation.signs 24 0xa095a0b4b08484939053a0528432987143715071734142709740954091404310b0745074407197418721327021707310)) = box27654_8_gram60_run0 := by decide +kernel

private theorem box27654_8_gram60_run : box27654_8_gram59_left.bind (run row27654Orientation.signs 24 0xa095a0b4b08484939053a0528432987143715071734142709740954091404310b0745074407197418721327021707310) = box27654_8_gram60_run0 :=
  box27654_8_gram60_run0_eq

def box27654_8_gram60 : Tree 12 := .close 24 0xa095a0b4b08484939053a0528432987143715071734142709740954091404310b0745074407197418721327021707310
private theorem box27654_8_gram60_checked : box27654_8_gram60.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram59_left = true :=
  Tree.checkToFrom_close_eq box27654_8_gram60_run (by decide +kernel)

private def box27654_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram59_right.bind (run row27654Orientation.signs 19 0xb0848493b07398528532843280324371b3709270427032709740954097307310b07440717341))).map Grid.toRows)
private def box27654_8_gram61_run0 : Option (Grid 12) := box27654_8_gram61_run0Rows.map Grid.ofRows
private theorem box27654_8_gram61_run0_eq : (box27654_8_gram59_right.bind (run row27654Orientation.signs 19 0xb0848493b07398528532843280324371b3709270427032709740954097307310b07440717341)) = box27654_8_gram61_run0 := by decide +kernel

private theorem box27654_8_gram61_run : box27654_8_gram59_right.bind (run row27654Orientation.signs 19 0xb0848493b07398528532843280324371b3709270427032709740954097307310b07440717341) = box27654_8_gram61_run0 :=
  box27654_8_gram61_run0_eq

def box27654_8_gram61 : Tree 12 := .close 19 0xb0848493b07398528532843280324371b3709270427032709740954097307310b07440717341
private theorem box27654_8_gram61_checked : box27654_8_gram61.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram59_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram61_run (by decide +kernel)

def box27654_8_gram59 : Tree 12 := .split 2 0x43505071 1 7 (-75383679948671) box27654_8_gram60 box27654_8_gram61
private theorem box27654_8_gram59_checked : box27654_8_gram59.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram57_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram59_run box27654_8_gram59_left_eq box27654_8_gram59_right_eq box27654_8_gram60_checked box27654_8_gram61_checked

def box27654_8_gram57 : Tree 12 := .split 2 0x54715071 0 7 (110241024313210) box27654_8_gram58 box27654_8_gram59
private theorem box27654_8_gram57_checked : box27654_8_gram57.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram56_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram57_run box27654_8_gram57_left_eq box27654_8_gram57_right_eq box27654_8_gram58_checked box27654_8_gram59_checked

private def box27654_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram56_right.bind (run row27654Orientation.signs 27 0xa095a0b4b08484938073a052843298714371507187214270327091704350215097409540914097307310b07450745471507140717351))).map Grid.toRows)
private def box27654_8_gram62_run0 : Option (Grid 12) := box27654_8_gram62_run0Rows.map Grid.ofRows
private theorem box27654_8_gram62_run0_eq : (box27654_8_gram56_right.bind (run row27654Orientation.signs 27 0xa095a0b4b08484938073a052843298714371507187214270327091704350215097409540914097307310b07450745471507140717351)) = box27654_8_gram62_run0 := by decide +kernel

private theorem box27654_8_gram62_run : box27654_8_gram56_right.bind (run row27654Orientation.signs 27 0xa095a0b4b08484938073a052843298714371507187214270327091704350215097409540914097307310b07450745471507140717351) = box27654_8_gram62_run0 :=
  box27654_8_gram62_run0_eq

def box27654_8_gram62 : Tree 12 := .close 27 0xa095a0b4b08484938073a052843298714371507187214270327091704350215097409540914097307310b07450745471507140717351
private theorem box27654_8_gram62_checked : box27654_8_gram62.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram56_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram62_run (by decide +kernel)

def box27654_8_gram56 : Tree 12 := .split 2 0x42b7b287 1 7 (-70551621262255) box27654_8_gram57 box27654_8_gram62
private theorem box27654_8_gram56_checked : box27654_8_gram56.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram54_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram56_run box27654_8_gram56_left_eq box27654_8_gram56_right_eq box27654_8_gram57_checked box27654_8_gram62_checked

def box27654_8_gram54 : Tree 12 := .split 2 0xb1747351 0 7 (104703450259292) box27654_8_gram55 box27654_8_gram56
private theorem box27654_8_gram54_checked : box27654_8_gram54.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram32_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram54_run box27654_8_gram54_left_eq box27654_8_gram54_right_eq box27654_8_gram55_checked box27654_8_gram56_checked

def box27654_8_gram32 : Tree 12 := .split 0 0x0 1 7 (-80215738635087) box27654_8_gram33 box27654_8_gram54
private theorem box27654_8_gram32_checked : box27654_8_gram32.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram32_run box27654_8_gram32_left_eq box27654_8_gram32_right_eq box27654_8_gram33_checked box27654_8_gram54_checked

def box27654_8_gram26 : Tree 12 := .split 0 0x0 0 7 (93628302151457) box27654_8_gram27 box27654_8_gram32
private theorem box27654_8_gram26_checked : box27654_8_gram26.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box27654_8_gram26_run box27654_8_gram26_left_eq box27654_8_gram26_right_eq box27654_8_gram27_checked box27654_8_gram32_checked

private def box27654_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_8_gram25_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_8_gram63_run0 : Option (Grid 12) := box27654_8_gram63_run0Rows.map Grid.ofRows
private theorem box27654_8_gram63_run0_eq : (box27654_8_gram25_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_8_gram63_run0 := by decide +kernel

private theorem box27654_8_gram63_run : box27654_8_gram25_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_8_gram63_run0 :=
  box27654_8_gram63_run0_eq

def box27654_8_gram63 : Tree 12 := .close 1 0x5471
private theorem box27654_8_gram63_checked : box27654_8_gram63.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box27654_8_gram63_run (by decide +kernel)

def box27654_8_gram25 : Tree 12 := .split 0 0x0 1 7 (-60887503889422) box27654_8_gram26 box27654_8_gram63
private theorem box27654_8_gram25_checked : box27654_8_gram25.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram25_run box27654_8_gram25_left_eq box27654_8_gram25_right_eq box27654_8_gram26_checked box27654_8_gram63_checked

def box27654_8_gram23 : Tree 12 := .split 0 0x0 0 7 (71478005935787) box27654_8_gram24 box27654_8_gram25
theorem box27654_8_gram23_checked : box27654_8_gram23.checkToFrom row27654Orientation.signs (fun _ => false) box27654_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27654_8_gram23_run box27654_8_gram23_left_eq box27654_8_gram23_right_eq box27654_8_gram24_checked box27654_8_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

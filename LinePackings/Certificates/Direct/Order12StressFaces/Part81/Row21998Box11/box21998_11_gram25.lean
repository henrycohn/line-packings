module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box11.Bounds

/-! # Gram checks for row 21998 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21998_11_gram25_run : box21998_11_gram17_right.bind (run row21998Orientation.signs 0 0x0) = box21998_11_gram17_right :=
  run_from_zero row21998Orientation.signs 0 box21998_11_gram17_right

private def box21998_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram17_right 0 0 0 8 (185896485884338) false).map Grid.toRows)
private def box21998_11_gram25_left : Option (Grid 12) := box21998_11_gram25_leftRows.map Grid.ofRows
private theorem box21998_11_gram25_left_eq : splitChild? row21998Orientation.signs box21998_11_gram17_right 0 0 0 8 (185896485884338) false = box21998_11_gram25_left := by decide +kernel

private def box21998_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram17_right 0 0 0 8 (185896485884338) true).map Grid.toRows)
private def box21998_11_gram25_right : Option (Grid 12) := box21998_11_gram25_rightRows.map Grid.ofRows
private theorem box21998_11_gram25_right_eq : splitChild? row21998Orientation.signs box21998_11_gram17_right 0 0 0 8 (185896485884338) true = box21998_11_gram25_right := by decide +kernel

private def box21998_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram25_left.bind (run row21998Orientation.signs 6 0x91309720b093928390839180))).map Grid.toRows)
private def box21998_11_gram26_run0 : Option (Grid 12) := box21998_11_gram26_run0Rows.map Grid.ofRows
private theorem box21998_11_gram26_run0_eq : (box21998_11_gram25_left.bind (run row21998Orientation.signs 6 0x91309720b093928390839180)) = box21998_11_gram26_run0 := by decide +kernel

private theorem box21998_11_gram26_run : box21998_11_gram25_left.bind (run row21998Orientation.signs 6 0x91309720b093928390839180) = box21998_11_gram26_run0 :=
  box21998_11_gram26_run0_eq

private def box21998_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram26_run0 0 0 2 8 (94167843041086) false).map Grid.toRows)
private def box21998_11_gram26_left : Option (Grid 12) := box21998_11_gram26_leftRows.map Grid.ofRows
private theorem box21998_11_gram26_left_eq : splitChild? row21998Orientation.signs box21998_11_gram26_run0 0 0 2 8 (94167843041086) false = box21998_11_gram26_left := by decide +kernel

private def box21998_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram26_run0 0 0 2 8 (94167843041086) true).map Grid.toRows)
private def box21998_11_gram26_right : Option (Grid 12) := box21998_11_gram26_rightRows.map Grid.ofRows
private theorem box21998_11_gram26_right_eq : splitChild? row21998Orientation.signs box21998_11_gram26_run0 0 0 2 8 (94167843041086) true = box21998_11_gram26_right := by decide +kernel

private def box21998_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram26_left.bind (run row21998Orientation.signs 5 0x71909781719076827082))).map Grid.toRows)
private def box21998_11_gram27_run0 : Option (Grid 12) := box21998_11_gram27_run0Rows.map Grid.ofRows
private theorem box21998_11_gram27_run0_eq : (box21998_11_gram26_left.bind (run row21998Orientation.signs 5 0x71909781719076827082)) = box21998_11_gram27_run0 := by decide +kernel

private theorem box21998_11_gram27_run : box21998_11_gram26_left.bind (run row21998Orientation.signs 5 0x71909781719076827082) = box21998_11_gram27_run0 :=
  box21998_11_gram27_run0_eq

private def box21998_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram27_run0 0 0 0 8 (174734171815654) false).map Grid.toRows)
private def box21998_11_gram27_left : Option (Grid 12) := box21998_11_gram27_leftRows.map Grid.ofRows
private theorem box21998_11_gram27_left_eq : splitChild? row21998Orientation.signs box21998_11_gram27_run0 0 0 0 8 (174734171815654) false = box21998_11_gram27_left := by decide +kernel

private def box21998_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram27_run0 0 0 0 8 (174734171815654) true).map Grid.toRows)
private def box21998_11_gram27_right : Option (Grid 12) := box21998_11_gram27_rightRows.map Grid.ofRows
private theorem box21998_11_gram27_right_eq : splitChild? row21998Orientation.signs box21998_11_gram27_run0 0 0 0 8 (174734171815654) true = box21998_11_gram27_right := by decide +kernel

private def box21998_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram27_left.bind (run row21998Orientation.signs 26 0x74bab490749094606072b73240919781b05171909460b19876826082b8328690769091839083b253738270826082978132808130))).map Grid.toRows)
private def box21998_11_gram28_run0 : Option (Grid 12) := box21998_11_gram28_run0Rows.map Grid.ofRows
private theorem box21998_11_gram28_run0_eq : (box21998_11_gram27_left.bind (run row21998Orientation.signs 26 0x74bab490749094606072b73240919781b05171909460b19876826082b8328690769091839083b253738270826082978132808130)) = box21998_11_gram28_run0 := by decide +kernel

private theorem box21998_11_gram28_run : box21998_11_gram27_left.bind (run row21998Orientation.signs 26 0x74bab490749094606072b73240919781b05171909460b19876826082b8328690769091839083b253738270826082978132808130) = box21998_11_gram28_run0 :=
  box21998_11_gram28_run0_eq

def box21998_11_gram28 : Tree 12 := .close 26 0x74bab490749094606072b73240919781b05171909460b19876826082b8328690769091839083b253738270826082978132808130
private theorem box21998_11_gram28_checked : box21998_11_gram28.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box21998_11_gram28_run (by decide +kernel)

private def box21998_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram27_right.bind (run row21998Orientation.signs 32 0x97417190946074ba719440919781b4907190946074ba4091b490946060724091b0519460b19876826072b832b73276914091978171906190946091309083b25373827082978132808130))).map Grid.toRows)
private def box21998_11_gram29_run0 : Option (Grid 12) := box21998_11_gram29_run0Rows.map Grid.ofRows
private theorem box21998_11_gram29_run0_eq : (box21998_11_gram27_right.bind (run row21998Orientation.signs 32 0x97417190946074ba719440919781b4907190946074ba4091b490946060724091b0519460b19876826072b832b73276914091978171906190946091309083b25373827082978132808130)) = box21998_11_gram29_run0 := by decide +kernel

private def box21998_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram29_run0.bind (run row21998Orientation.signs 5 0x97417190946074ba7194))).map Grid.toRows)
private def box21998_11_gram29_run32 : Option (Grid 12) := box21998_11_gram29_run32Rows.map Grid.ofRows
private theorem box21998_11_gram29_run32_eq : (box21998_11_gram29_run0.bind (run row21998Orientation.signs 5 0x97417190946074ba7194)) = box21998_11_gram29_run32 := by decide +kernel

private theorem box21998_11_gram29_run : box21998_11_gram27_right.bind (run row21998Orientation.signs 37 0x97417190946074ba719440919781b4907190946074ba4091b490946060724091b0519460b19876826072b832b73276914091978171906190946091309083b25373827082978132808130) = box21998_11_gram29_run32 :=
  run_from_eq row21998Orientation.signs 32 5 0x97417190946074ba719440919781b4907190946074ba4091b490946060724091b0519460b19876826072b832b73276914091978171906190946091309083b25373827082978132808130 box21998_11_gram29_run0_eq (box21998_11_gram29_run32_eq)

def box21998_11_gram29 : Tree 12 := .close 37 0x97417190946074ba719440919781b4907190946074ba4091b490946060724091b0519460b19876826072b832b73276914091978171906190946091309083b25373827082978132808130
private theorem box21998_11_gram29_checked : box21998_11_gram29.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box21998_11_gram29_run (by decide +kernel)

def box21998_11_gram27 : Tree 12 := .split 5 0x71909781719076827082 0 8 (174734171815654) box21998_11_gram28 box21998_11_gram29
private theorem box21998_11_gram27_checked : box21998_11_gram27.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box21998_11_gram27_run box21998_11_gram27_left_eq box21998_11_gram27_right_eq box21998_11_gram28_checked box21998_11_gram29_checked

private theorem box21998_11_gram30_run : box21998_11_gram26_right.bind (run row21998Orientation.signs 0 0x0) = box21998_11_gram26_right :=
  run_from_zero row21998Orientation.signs 0 box21998_11_gram26_right

private def box21998_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram26_right 0 0 0 8 (174734171815654) false).map Grid.toRows)
private def box21998_11_gram30_left : Option (Grid 12) := box21998_11_gram30_leftRows.map Grid.ofRows
private theorem box21998_11_gram30_left_eq : splitChild? row21998Orientation.signs box21998_11_gram26_right 0 0 0 8 (174734171815654) false = box21998_11_gram30_left := by decide +kernel

private def box21998_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram26_right 0 0 0 8 (174734171815654) true).map Grid.toRows)
private def box21998_11_gram30_right : Option (Grid 12) := box21998_11_gram30_rightRows.map Grid.ofRows
private theorem box21998_11_gram30_right_eq : splitChild? row21998Orientation.signs box21998_11_gram26_right 0 0 0 8 (174734171815654) true = box21998_11_gram30_right := by decide +kernel

private def box21998_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram30_left.bind (run row21998Orientation.signs 32 0x74bab732b49074909460321073852185b253709140919781b0518521532171909460b198718521856052b132409197816581b851852150218690619094609130b19891839083b253715321536582738271827082b832b1323251853121808130))).map Grid.toRows)
private def box21998_11_gram31_run0 : Option (Grid 12) := box21998_11_gram31_run0Rows.map Grid.ofRows
private theorem box21998_11_gram31_run0_eq : (box21998_11_gram30_left.bind (run row21998Orientation.signs 32 0x74bab732b49074909460321073852185b253709140919781b0518521532171909460b198718521856052b132409197816581b851852150218690619094609130b19891839083b253715321536582738271827082b832b1323251853121808130)) = box21998_11_gram31_run0 := by decide +kernel

private def box21998_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram31_run0.bind (run row21998Orientation.signs 16 0x74bab732b49074909460321073852185b253709140919781b051852153217190))).map Grid.toRows)
private def box21998_11_gram31_run32 : Option (Grid 12) := box21998_11_gram31_run32Rows.map Grid.ofRows
private theorem box21998_11_gram31_run32_eq : (box21998_11_gram31_run0.bind (run row21998Orientation.signs 16 0x74bab732b49074909460321073852185b253709140919781b051852153217190)) = box21998_11_gram31_run32 := by decide +kernel

private theorem box21998_11_gram31_run : box21998_11_gram30_left.bind (run row21998Orientation.signs 48 0x74bab732b49074909460321073852185b253709140919781b0518521532171909460b198718521856052b132409197816581b851852150218690619094609130b19891839083b253715321536582738271827082b832b1323251853121808130) = box21998_11_gram31_run32 :=
  run_from_eq row21998Orientation.signs 32 16 0x74bab732b49074909460321073852185b253709140919781b0518521532171909460b198718521856052b132409197816581b851852150218690619094609130b19891839083b253715321536582738271827082b832b1323251853121808130 box21998_11_gram31_run0_eq (box21998_11_gram31_run32_eq)

def box21998_11_gram31 : Tree 12 := .close 48 0x74bab732b49074909460321073852185b253709140919781b0518521532171909460b198718521856052b132409197816581b851852150218690619094609130b19891839083b253715321536582738271827082b832b1323251853121808130
private theorem box21998_11_gram31_checked : box21998_11_gram31.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box21998_11_gram31_run (by decide +kernel)

private def box21998_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram30_right.bind (run row21998Orientation.signs 11 0x76919781619091307185908371828521218081308520))).map Grid.toRows)
private def box21998_11_gram32_run0 : Option (Grid 12) := box21998_11_gram32_run0Rows.map Grid.ofRows
private theorem box21998_11_gram32_run0_eq : (box21998_11_gram30_right.bind (run row21998Orientation.signs 11 0x76919781619091307185908371828521218081308520)) = box21998_11_gram32_run0 := by decide +kernel

private theorem box21998_11_gram32_run : box21998_11_gram30_right.bind (run row21998Orientation.signs 11 0x76919781619091307185908371828521218081308520) = box21998_11_gram32_run0 :=
  box21998_11_gram32_run0_eq

private def box21998_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram32_run0 0 0 2 8 (104428355651108) false).map Grid.toRows)
private def box21998_11_gram32_left : Option (Grid 12) := box21998_11_gram32_leftRows.map Grid.ofRows
private theorem box21998_11_gram32_left_eq : splitChild? row21998Orientation.signs box21998_11_gram32_run0 0 0 2 8 (104428355651108) false = box21998_11_gram32_left := by decide +kernel

private def box21998_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram32_run0 0 0 2 8 (104428355651108) true).map Grid.toRows)
private def box21998_11_gram32_right : Option (Grid 12) := box21998_11_gram32_rightRows.map Grid.ofRows
private theorem box21998_11_gram32_right_eq : splitChild? row21998Orientation.signs box21998_11_gram32_run0 0 0 2 8 (104428355651108) true = box21998_11_gram32_right := by decide +kernel

private def box21998_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram32_left.bind (run row21998Orientation.signs 18 0x74bab490749094606072b73240919781b05171909460b1987682738270826082b8323280))).map Grid.toRows)
private def box21998_11_gram33_run0 : Option (Grid 12) := box21998_11_gram33_run0Rows.map Grid.ofRows
private theorem box21998_11_gram33_run0_eq : (box21998_11_gram32_left.bind (run row21998Orientation.signs 18 0x74bab490749094606072b73240919781b05171909460b1987682738270826082b8323280)) = box21998_11_gram33_run0 := by decide +kernel

private theorem box21998_11_gram33_run : box21998_11_gram32_left.bind (run row21998Orientation.signs 18 0x74bab490749094606072b73240919781b05171909460b1987682738270826082b8323280) = box21998_11_gram33_run0 :=
  box21998_11_gram33_run0_eq

def box21998_11_gram33 : Tree 12 := .close 18 0x74bab490749094606072b73240919781b05171909460b1987682738270826082b8323280
private theorem box21998_11_gram33_checked : box21998_11_gram33.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box21998_11_gram33_run (by decide +kernel)

private def box21998_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram32_right.bind (run row21998Orientation.signs 31 0x74bab732b49074909460321073852185b253738240919781b05185215321719094603210b198718521856072b83276827082409185213280218094608520))).map Grid.toRows)
private def box21998_11_gram34_run0 : Option (Grid 12) := box21998_11_gram34_run0Rows.map Grid.ofRows
private theorem box21998_11_gram34_run0_eq : (box21998_11_gram32_right.bind (run row21998Orientation.signs 31 0x74bab732b49074909460321073852185b253738240919781b05185215321719094603210b198718521856072b83276827082409185213280218094608520)) = box21998_11_gram34_run0 := by decide +kernel

private theorem box21998_11_gram34_run : box21998_11_gram32_right.bind (run row21998Orientation.signs 31 0x74bab732b49074909460321073852185b253738240919781b05185215321719094603210b198718521856072b83276827082409185213280218094608520) = box21998_11_gram34_run0 :=
  box21998_11_gram34_run0_eq

def box21998_11_gram34 : Tree 12 := .close 31 0x74bab732b49074909460321073852185b253738240919781b05185215321719094603210b198718521856072b83276827082409185213280218094608520
private theorem box21998_11_gram34_checked : box21998_11_gram34.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box21998_11_gram34_run (by decide +kernel)

def box21998_11_gram32 : Tree 12 := .split 11 0x76919781619091307185908371828521218081308520 2 8 (104428355651108) box21998_11_gram33 box21998_11_gram34
private theorem box21998_11_gram32_checked : box21998_11_gram32.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box21998_11_gram32_run box21998_11_gram32_left_eq box21998_11_gram32_right_eq box21998_11_gram33_checked box21998_11_gram34_checked

def box21998_11_gram30 : Tree 12 := .split 0 0x0 0 8 (174734171815654) box21998_11_gram31 box21998_11_gram32
private theorem box21998_11_gram30_checked : box21998_11_gram30.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box21998_11_gram30_run box21998_11_gram30_left_eq box21998_11_gram30_right_eq box21998_11_gram31_checked box21998_11_gram32_checked

def box21998_11_gram26 : Tree 12 := .split 6 0x91309720b093928390839180 2 8 (94167843041086) box21998_11_gram27 box21998_11_gram30
private theorem box21998_11_gram26_checked : box21998_11_gram26.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box21998_11_gram26_run box21998_11_gram26_left_eq box21998_11_gram26_right_eq box21998_11_gram27_checked box21998_11_gram30_checked

private def box21998_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram25_right.bind (run row21998Orientation.signs 4 0x9130908391808410))).map Grid.toRows)
private def box21998_11_gram35_run0 : Option (Grid 12) := box21998_11_gram35_run0Rows.map Grid.ofRows
private theorem box21998_11_gram35_run0_eq : (box21998_11_gram25_right.bind (run row21998Orientation.signs 4 0x9130908391808410)) = box21998_11_gram35_run0 := by decide +kernel

private theorem box21998_11_gram35_run : box21998_11_gram25_right.bind (run row21998Orientation.signs 4 0x9130908391808410) = box21998_11_gram35_run0 :=
  box21998_11_gram35_run0_eq

private def box21998_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram35_run0 0 0 2 8 (94167843041086) false).map Grid.toRows)
private def box21998_11_gram35_left : Option (Grid 12) := box21998_11_gram35_leftRows.map Grid.ofRows
private theorem box21998_11_gram35_left_eq : splitChild? row21998Orientation.signs box21998_11_gram35_run0 0 0 2 8 (94167843041086) false = box21998_11_gram35_left := by decide +kernel

private def box21998_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram35_run0 0 0 2 8 (94167843041086) true).map Grid.toRows)
private def box21998_11_gram35_right : Option (Grid 12) := box21998_11_gram35_rightRows.map Grid.ofRows
private theorem box21998_11_gram35_right_eq : splitChild? row21998Orientation.signs box21998_11_gram35_run0 0 0 2 8 (94167843041086) true = box21998_11_gram35_right := by decide +kernel

private def box21998_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram35_left.bind (run row21998Orientation.signs 8 0x71909781719021309782708292813280))).map Grid.toRows)
private def box21998_11_gram36_run0 : Option (Grid 12) := box21998_11_gram36_run0Rows.map Grid.ofRows
private theorem box21998_11_gram36_run0_eq : (box21998_11_gram35_left.bind (run row21998Orientation.signs 8 0x71909781719021309782708292813280)) = box21998_11_gram36_run0 := by decide +kernel

private theorem box21998_11_gram36_run : box21998_11_gram35_left.bind (run row21998Orientation.signs 8 0x71909781719021309782708292813280) = box21998_11_gram36_run0 :=
  box21998_11_gram36_run0_eq

private def box21998_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram36_run0 0 0 0 8 (197058799953022) false).map Grid.toRows)
private def box21998_11_gram36_left : Option (Grid 12) := box21998_11_gram36_leftRows.map Grid.ofRows
private theorem box21998_11_gram36_left_eq : splitChild? row21998Orientation.signs box21998_11_gram36_run0 0 0 0 8 (197058799953022) false = box21998_11_gram36_left := by decide +kernel

private def box21998_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram36_run0 0 0 0 8 (197058799953022) true).map Grid.toRows)
private def box21998_11_gram36_right : Option (Grid 12) := box21998_11_gram36_rightRows.map Grid.ofRows
private theorem box21998_11_gram36_right_eq : splitChild? row21998Orientation.signs box21998_11_gram36_run0 0 0 0 8 (197058799953022) true = box21998_11_gram36_right := by decide +kernel

private def box21998_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram36_left.bind (run row21998Orientation.signs 24 0x60728691409161909460768260728691409161909460768260728691768276919781719061909130b093908370828130))).map Grid.toRows)
private def box21998_11_gram37_run0 : Option (Grid 12) := box21998_11_gram37_run0Rows.map Grid.ofRows
private theorem box21998_11_gram37_run0_eq : (box21998_11_gram36_left.bind (run row21998Orientation.signs 24 0x60728691409161909460768260728691409161909460768260728691768276919781719061909130b093908370828130)) = box21998_11_gram37_run0 := by decide +kernel

private theorem box21998_11_gram37_run : box21998_11_gram36_left.bind (run row21998Orientation.signs 24 0x60728691409161909460768260728691409161909460768260728691768276919781719061909130b093908370828130) = box21998_11_gram37_run0 :=
  box21998_11_gram37_run0_eq

private def box21998_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram37_run0 0 0 2 8 (83907330431064) false).map Grid.toRows)
private def box21998_11_gram37_left : Option (Grid 12) := box21998_11_gram37_leftRows.map Grid.ofRows
private theorem box21998_11_gram37_left_eq : splitChild? row21998Orientation.signs box21998_11_gram37_run0 0 0 2 8 (83907330431064) false = box21998_11_gram37_left := by decide +kernel

private def box21998_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram37_run0 0 0 2 8 (83907330431064) true).map Grid.toRows)
private def box21998_11_gram37_right : Option (Grid 12) := box21998_11_gram37_rightRows.map Grid.ofRows
private theorem box21998_11_gram37_right_eq : splitChild? row21998Orientation.signs box21998_11_gram37_run0 0 0 2 8 (83907330431064) true = box21998_11_gram37_right := by decide +kernel

private def box21998_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram37_left.bind (run row21998Orientation.signs 32 0x9187719481748472849174914291947197417190946074bab73240919781b49071909460b253b092607240919781537171909460213042969283b253768273827082409132809460))).map Grid.toRows)
private def box21998_11_gram38_run0 : Option (Grid 12) := box21998_11_gram38_run0Rows.map Grid.ofRows
private theorem box21998_11_gram38_run0_eq : (box21998_11_gram37_left.bind (run row21998Orientation.signs 32 0x9187719481748472849174914291947197417190946074bab73240919781b49071909460b253b092607240919781537171909460213042969283b253768273827082409132809460)) = box21998_11_gram38_run0 := by decide +kernel

private def box21998_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram38_run0.bind (run row21998Orientation.signs 4 0x9187719481748472))).map Grid.toRows)
private def box21998_11_gram38_run32 : Option (Grid 12) := box21998_11_gram38_run32Rows.map Grid.ofRows
private theorem box21998_11_gram38_run32_eq : (box21998_11_gram38_run0.bind (run row21998Orientation.signs 4 0x9187719481748472)) = box21998_11_gram38_run32 := by decide +kernel

private theorem box21998_11_gram38_run : box21998_11_gram37_left.bind (run row21998Orientation.signs 36 0x9187719481748472849174914291947197417190946074bab73240919781b49071909460b253b092607240919781537171909460213042969283b253768273827082409132809460) = box21998_11_gram38_run32 :=
  run_from_eq row21998Orientation.signs 32 4 0x9187719481748472849174914291947197417190946074bab73240919781b49071909460b253b092607240919781537171909460213042969283b253768273827082409132809460 box21998_11_gram38_run0_eq (box21998_11_gram38_run32_eq)

def box21998_11_gram38 : Tree 12 := .close 36 0x9187719481748472849174914291947197417190946074bab73240919781b49071909460b253b092607240919781537171909460213042969283b253768273827082409132809460
private theorem box21998_11_gram38_checked : box21998_11_gram38.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box21998_11_gram38_run (by decide +kernel)

private def box21998_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram37_right.bind (run row21998Orientation.signs 22 0x764074ba7682b73240918690b49074909460b25360724091b0519460b198768273827082b832409132809460))).map Grid.toRows)
private def box21998_11_gram39_run0 : Option (Grid 12) := box21998_11_gram39_run0Rows.map Grid.ofRows
private theorem box21998_11_gram39_run0_eq : (box21998_11_gram37_right.bind (run row21998Orientation.signs 22 0x764074ba7682b73240918690b49074909460b25360724091b0519460b198768273827082b832409132809460)) = box21998_11_gram39_run0 := by decide +kernel

private theorem box21998_11_gram39_run : box21998_11_gram37_right.bind (run row21998Orientation.signs 22 0x764074ba7682b73240918690b49074909460b25360724091b0519460b198768273827082b832409132809460) = box21998_11_gram39_run0 :=
  box21998_11_gram39_run0_eq

def box21998_11_gram39 : Tree 12 := .close 22 0x764074ba7682b73240918690b49074909460b25360724091b0519460b198768273827082b832409132809460
private theorem box21998_11_gram39_checked : box21998_11_gram39.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box21998_11_gram39_run (by decide +kernel)

def box21998_11_gram37 : Tree 12 := .split 24 0x60728691409161909460768260728691409161909460768260728691768276919781719061909130b093908370828130 2 8 (83907330431064) box21998_11_gram38 box21998_11_gram39
private theorem box21998_11_gram37_checked : box21998_11_gram37.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box21998_11_gram37_run box21998_11_gram37_left_eq box21998_11_gram37_right_eq box21998_11_gram38_checked box21998_11_gram39_checked

private def box21998_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram36_right.bind (run row21998Orientation.signs 32 0x8742824184212130321074ba42b9b4a742872187b7a471949283b253b49284728491749197814281947184715371946081302130321074bab4a74287b7a4719492832183b2536072b73280327032849174914091978194715371b4907190946081302130321074bab4a7b0927682738271826072b732803270328691749140919781b4907190619094602130321074ba429692832183b253b0927682738271826072b73270328691409197815371b4907190619094608130213032109283b253b0927682738271826072803270328691409197815371719061909460213032109283b25376827382718260727032869140919781719061909460213032107682738271826072869176919781719061909130213032102183908376827082978182308130))).map Grid.toRows)
private def box21998_11_gram40_run0 : Option (Grid 12) := box21998_11_gram40_run0Rows.map Grid.ofRows
private theorem box21998_11_gram40_run0_eq : (box21998_11_gram36_right.bind (run row21998Orientation.signs 32 0x8742824184212130321074ba42b9b4a742872187b7a471949283b253b49284728491749197814281947184715371946081302130321074bab4a74287b7a4719492832183b2536072b73280327032849174914091978194715371b4907190946081302130321074bab4a7b0927682738271826072b732803270328691749140919781b4907190619094602130321074ba429692832183b253b0927682738271826072b73270328691409197815371b4907190619094608130213032109283b253b0927682738271826072803270328691409197815371719061909460213032109283b25376827382718260727032869140919781719061909460213032107682738271826072869176919781719061909130213032102183908376827082978182308130)) = box21998_11_gram40_run0 := by decide +kernel

private def box21998_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram40_run0.bind (run row21998Orientation.signs 32 0x8742824184212130321074ba42b9b4a742872187b7a471949283b253b49284728491749197814281947184715371946081302130321074bab4a74287b7a4719492832183b2536072b73280327032849174914091978194715371b4907190946081302130321074bab4a7b0927682738271826072b732803270328691749140919781b4907190619094602130321074ba429692832183b253b0927682738271826072b73270328691409197815371b4907190619094608130213032109283b253b0927682738271826072803270328691409197815371719061909460213032109283b253))).map Grid.toRows)
private def box21998_11_gram40_run32 : Option (Grid 12) := box21998_11_gram40_run32Rows.map Grid.ofRows
private theorem box21998_11_gram40_run32_eq : (box21998_11_gram40_run0.bind (run row21998Orientation.signs 32 0x8742824184212130321074ba42b9b4a742872187b7a471949283b253b49284728491749197814281947184715371946081302130321074bab4a74287b7a4719492832183b2536072b73280327032849174914091978194715371b4907190946081302130321074bab4a7b0927682738271826072b732803270328691749140919781b4907190619094602130321074ba429692832183b253b0927682738271826072b73270328691409197815371b4907190619094608130213032109283b253b0927682738271826072803270328691409197815371719061909460213032109283b253)) = box21998_11_gram40_run32 := by decide +kernel

private def box21998_11_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram40_run32.bind (run row21998Orientation.signs 32 0x8742824184212130321074ba42b9b4a742872187b7a471949283b253b49284728491749197814281947184715371946081302130321074bab4a74287b7a4719492832183b2536072b73280327032849174914091978194715371b4907190946081302130321074bab4a7b0927682738271826072b732803270328691749140919781b4907190619094602130321074ba429692832183b253b0927682738271826072b732))).map Grid.toRows)
private def box21998_11_gram40_run64 : Option (Grid 12) := box21998_11_gram40_run64Rows.map Grid.ofRows
private theorem box21998_11_gram40_run64_eq : (box21998_11_gram40_run32.bind (run row21998Orientation.signs 32 0x8742824184212130321074ba42b9b4a742872187b7a471949283b253b49284728491749197814281947184715371946081302130321074bab4a74287b7a4719492832183b2536072b73280327032849174914091978194715371b4907190946081302130321074bab4a7b0927682738271826072b732803270328691749140919781b4907190619094602130321074ba429692832183b253b0927682738271826072b732)) = box21998_11_gram40_run64 := by decide +kernel

private def box21998_11_gram40_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram40_run64.bind (run row21998Orientation.signs 32 0x8742824184212130321074ba42b9b4a742872187b7a471949283b253b49284728491749197814281947184715371946081302130321074bab4a74287b7a4719492832183b2536072b73280327032849174914091978194715371b4907190946081302130))).map Grid.toRows)
private def box21998_11_gram40_run96 : Option (Grid 12) := box21998_11_gram40_run96Rows.map Grid.ofRows
private theorem box21998_11_gram40_run96_eq : (box21998_11_gram40_run64.bind (run row21998Orientation.signs 32 0x8742824184212130321074ba42b9b4a742872187b7a471949283b253b49284728491749197814281947184715371946081302130321074bab4a74287b7a4719492832183b2536072b73280327032849174914091978194715371b4907190946081302130)) = box21998_11_gram40_run96 := by decide +kernel

private def box21998_11_gram40_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram40_run96.bind (run row21998Orientation.signs 18 0x8742824184212130321074ba42b9b4a742872187b7a471949283b253b492847284917491))).map Grid.toRows)
private def box21998_11_gram40_run128 : Option (Grid 12) := box21998_11_gram40_run128Rows.map Grid.ofRows
private theorem box21998_11_gram40_run128_eq : (box21998_11_gram40_run96.bind (run row21998Orientation.signs 18 0x8742824184212130321074ba42b9b4a742872187b7a471949283b253b492847284917491)) = box21998_11_gram40_run128 := by decide +kernel

private theorem box21998_11_gram40_run : box21998_11_gram36_right.bind (run row21998Orientation.signs 146 0x8742824184212130321074ba42b9b4a742872187b7a471949283b253b49284728491749197814281947184715371946081302130321074bab4a74287b7a4719492832183b2536072b73280327032849174914091978194715371b4907190946081302130321074bab4a7b0927682738271826072b732803270328691749140919781b4907190619094602130321074ba429692832183b253b0927682738271826072b73270328691409197815371b4907190619094608130213032109283b253b0927682738271826072803270328691409197815371719061909460213032109283b25376827382718260727032869140919781719061909460213032107682738271826072869176919781719061909130213032102183908376827082978182308130) = box21998_11_gram40_run128 :=
  run_from_eq row21998Orientation.signs 32 114 0x8742824184212130321074ba42b9b4a742872187b7a471949283b253b49284728491749197814281947184715371946081302130321074bab4a74287b7a4719492832183b2536072b73280327032849174914091978194715371b4907190946081302130321074bab4a7b0927682738271826072b732803270328691749140919781b4907190619094602130321074ba429692832183b253b0927682738271826072b73270328691409197815371b4907190619094608130213032109283b253b0927682738271826072803270328691409197815371719061909460213032109283b25376827382718260727032869140919781719061909460213032107682738271826072869176919781719061909130213032102183908376827082978182308130 box21998_11_gram40_run0_eq (run_from_eq row21998Orientation.signs 32 82 0x8742824184212130321074ba42b9b4a742872187b7a471949283b253b49284728491749197814281947184715371946081302130321074bab4a74287b7a4719492832183b2536072b73280327032849174914091978194715371b4907190946081302130321074bab4a7b0927682738271826072b732803270328691749140919781b4907190619094602130321074ba429692832183b253b0927682738271826072b73270328691409197815371b4907190619094608130213032109283b253b0927682738271826072803270328691409197815371719061909460213032109283b253 box21998_11_gram40_run32_eq (run_from_eq row21998Orientation.signs 32 50 0x8742824184212130321074ba42b9b4a742872187b7a471949283b253b49284728491749197814281947184715371946081302130321074bab4a74287b7a4719492832183b2536072b73280327032849174914091978194715371b4907190946081302130321074bab4a7b0927682738271826072b732803270328691749140919781b4907190619094602130321074ba429692832183b253b0927682738271826072b732 box21998_11_gram40_run64_eq (run_from_eq row21998Orientation.signs 32 18 0x8742824184212130321074ba42b9b4a742872187b7a471949283b253b49284728491749197814281947184715371946081302130321074bab4a74287b7a4719492832183b2536072b73280327032849174914091978194715371b4907190946081302130 box21998_11_gram40_run96_eq (box21998_11_gram40_run128_eq))))

def box21998_11_gram40 : Tree 12 := .close 146 0x8742824184212130321074ba42b9b4a742872187b7a471949283b253b49284728491749197814281947184715371946081302130321074bab4a74287b7a4719492832183b2536072b73280327032849174914091978194715371b4907190946081302130321074bab4a7b0927682738271826072b732803270328691749140919781b4907190619094602130321074ba429692832183b253b0927682738271826072b73270328691409197815371b4907190619094608130213032109283b253b0927682738271826072803270328691409197815371719061909460213032109283b25376827382718260727032869140919781719061909460213032107682738271826072869176919781719061909130213032102183908376827082978182308130
private theorem box21998_11_gram40_checked : box21998_11_gram40.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box21998_11_gram40_run (by decide +kernel)

def box21998_11_gram36 : Tree 12 := .split 8 0x71909781719021309782708292813280 0 8 (197058799953022) box21998_11_gram37 box21998_11_gram40
private theorem box21998_11_gram36_checked : box21998_11_gram36.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box21998_11_gram36_run box21998_11_gram36_left_eq box21998_11_gram36_right_eq box21998_11_gram37_checked box21998_11_gram40_checked

private def box21998_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram35_right.bind (run row21998Orientation.signs 3 0x978371537382))).map Grid.toRows)
private def box21998_11_gram41_run0 : Option (Grid 12) := box21998_11_gram41_run0Rows.map Grid.ofRows
private theorem box21998_11_gram41_run0_eq : (box21998_11_gram35_right.bind (run row21998Orientation.signs 3 0x978371537382)) = box21998_11_gram41_run0 := by decide +kernel

private theorem box21998_11_gram41_run : box21998_11_gram35_right.bind (run row21998Orientation.signs 3 0x978371537382) = box21998_11_gram41_run0 :=
  box21998_11_gram41_run0_eq

private def box21998_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram41_run0 0 0 0 8 (197058799953022) false).map Grid.toRows)
private def box21998_11_gram41_left : Option (Grid 12) := box21998_11_gram41_leftRows.map Grid.ofRows
private theorem box21998_11_gram41_left_eq : splitChild? row21998Orientation.signs box21998_11_gram41_run0 0 0 0 8 (197058799953022) false = box21998_11_gram41_left := by decide +kernel

private def box21998_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram41_run0 0 0 0 8 (197058799953022) true).map Grid.toRows)
private def box21998_11_gram41_right : Option (Grid 12) := box21998_11_gram41_rightRows.map Grid.ofRows
private theorem box21998_11_gram41_right_eq : splitChild? row21998Orientation.signs box21998_11_gram41_run0 0 0 0 8 (197058799953022) true = box21998_11_gram41_right := by decide +kernel

private def box21998_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram41_left.bind (run row21998Orientation.signs 12 0x76919781719086919781719061909130b093908370828130))).map Grid.toRows)
private def box21998_11_gram42_run0 : Option (Grid 12) := box21998_11_gram42_run0Rows.map Grid.ofRows
private theorem box21998_11_gram42_run0_eq : (box21998_11_gram41_left.bind (run row21998Orientation.signs 12 0x76919781719086919781719061909130b093908370828130)) = box21998_11_gram42_run0 := by decide +kernel

private theorem box21998_11_gram42_run : box21998_11_gram41_left.bind (run row21998Orientation.signs 12 0x76919781719086919781719061909130b093908370828130) = box21998_11_gram42_run0 :=
  box21998_11_gram42_run0_eq

private def box21998_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram42_run0 0 0 2 8 (104428355651108) false).map Grid.toRows)
private def box21998_11_gram42_left : Option (Grid 12) := box21998_11_gram42_leftRows.map Grid.ofRows
private theorem box21998_11_gram42_left_eq : splitChild? row21998Orientation.signs box21998_11_gram42_run0 0 0 2 8 (104428355651108) false = box21998_11_gram42_left := by decide +kernel

private def box21998_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram42_run0 0 0 2 8 (104428355651108) true).map Grid.toRows)
private def box21998_11_gram42_right : Option (Grid 12) := box21998_11_gram42_rightRows.map Grid.ofRows
private theorem box21998_11_gram42_right_eq : splitChild? row21998Orientation.signs box21998_11_gram42_run0 0 0 2 8 (104428355651108) true = box21998_11_gram42_right := by decide +kernel

private def box21998_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram42_left.bind (run row21998Orientation.signs 32 0x42b9b4a742874296b7a4b253b73284915371b4907490946074bab4a7b253b732749140919781b49071909460607297815371b0517190b1989283b253768273827082b8323280))).map Grid.toRows)
private def box21998_11_gram43_run0 : Option (Grid 12) := box21998_11_gram43_run0Rows.map Grid.ofRows
private theorem box21998_11_gram43_run0_eq : (box21998_11_gram42_left.bind (run row21998Orientation.signs 32 0x42b9b4a742874296b7a4b253b73284915371b4907490946074bab4a7b253b732749140919781b49071909460607297815371b0517190b1989283b253768273827082b8323280)) = box21998_11_gram43_run0 := by decide +kernel

private def box21998_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram43_run0.bind (run row21998Orientation.signs 3 0x42b9b4a74287))).map Grid.toRows)
private def box21998_11_gram43_run32 : Option (Grid 12) := box21998_11_gram43_run32Rows.map Grid.ofRows
private theorem box21998_11_gram43_run32_eq : (box21998_11_gram43_run0.bind (run row21998Orientation.signs 3 0x42b9b4a74287)) = box21998_11_gram43_run32 := by decide +kernel

private theorem box21998_11_gram43_run : box21998_11_gram42_left.bind (run row21998Orientation.signs 35 0x42b9b4a742874296b7a4b253b73284915371b4907490946074bab4a7b253b732749140919781b49071909460607297815371b0517190b1989283b253768273827082b8323280) = box21998_11_gram43_run32 :=
  run_from_eq row21998Orientation.signs 32 3 0x42b9b4a742874296b7a4b253b73284915371b4907490946074bab4a7b253b732749140919781b49071909460607297815371b0517190b1989283b253768273827082b8323280 box21998_11_gram43_run0_eq (box21998_11_gram43_run32_eq)

def box21998_11_gram43 : Tree 12 := .close 35 0x42b9b4a742874296b7a4b253b73284915371b4907490946074bab4a7b253b732749140919781b49071909460607297815371b0517190b1989283b253768273827082b8323280
private theorem box21998_11_gram43_checked : box21998_11_gram43.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box21998_11_gram43_run (by decide +kernel)

private def box21998_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram42_right.bind (run row21998Orientation.signs 32 0x876476828472849174919781428084709460764074ba4287719484914091978142318690b4909460431074ba6072b7324091b49074909460b25321537682869140915371b051719061909460b1986072b83297817190b25376827691978153717190738270823280))).map Grid.toRows)
private def box21998_11_gram44_run0 : Option (Grid 12) := box21998_11_gram44_run0Rows.map Grid.ofRows
private theorem box21998_11_gram44_run0_eq : (box21998_11_gram42_right.bind (run row21998Orientation.signs 32 0x876476828472849174919781428084709460764074ba4287719484914091978142318690b4909460431074ba6072b7324091b49074909460b25321537682869140915371b051719061909460b1986072b83297817190b25376827691978153717190738270823280)) = box21998_11_gram44_run0 := by decide +kernel

private def box21998_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram44_run0.bind (run row21998Orientation.signs 20 0x876476828472849174919781428084709460764074ba4287719484914091978142318690b4909460))).map Grid.toRows)
private def box21998_11_gram44_run32 : Option (Grid 12) := box21998_11_gram44_run32Rows.map Grid.ofRows
private theorem box21998_11_gram44_run32_eq : (box21998_11_gram44_run0.bind (run row21998Orientation.signs 20 0x876476828472849174919781428084709460764074ba4287719484914091978142318690b4909460)) = box21998_11_gram44_run32 := by decide +kernel

private theorem box21998_11_gram44_run : box21998_11_gram42_right.bind (run row21998Orientation.signs 52 0x876476828472849174919781428084709460764074ba4287719484914091978142318690b4909460431074ba6072b7324091b49074909460b25321537682869140915371b051719061909460b1986072b83297817190b25376827691978153717190738270823280) = box21998_11_gram44_run32 :=
  run_from_eq row21998Orientation.signs 32 20 0x876476828472849174919781428084709460764074ba4287719484914091978142318690b4909460431074ba6072b7324091b49074909460b25321537682869140915371b051719061909460b1986072b83297817190b25376827691978153717190738270823280 box21998_11_gram44_run0_eq (box21998_11_gram44_run32_eq)

def box21998_11_gram44 : Tree 12 := .close 52 0x876476828472849174919781428084709460764074ba4287719484914091978142318690b4909460431074ba6072b7324091b49074909460b25321537682869140915371b051719061909460b1986072b83297817190b25376827691978153717190738270823280
private theorem box21998_11_gram44_checked : box21998_11_gram44.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box21998_11_gram44_run (by decide +kernel)

def box21998_11_gram42 : Tree 12 := .split 12 0x76919781719086919781719061909130b093908370828130 2 8 (104428355651108) box21998_11_gram43 box21998_11_gram44
private theorem box21998_11_gram42_checked : box21998_11_gram42.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram41_left = true :=
  Tree.checkToFrom_split_eq box21998_11_gram42_run box21998_11_gram42_left_eq box21998_11_gram42_right_eq box21998_11_gram43_checked box21998_11_gram44_checked

private def box21998_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram41_right.bind (run row21998Orientation.signs 24 0x409194604091946060724091768286916190946060727682769197817190869197817190619091309083708297818130))).map Grid.toRows)
private def box21998_11_gram45_run0 : Option (Grid 12) := box21998_11_gram45_run0Rows.map Grid.ofRows
private theorem box21998_11_gram45_run0_eq : (box21998_11_gram41_right.bind (run row21998Orientation.signs 24 0x409194604091946060724091768286916190946060727682769197817190869197817190619091309083708297818130)) = box21998_11_gram45_run0 := by decide +kernel

private theorem box21998_11_gram45_run : box21998_11_gram41_right.bind (run row21998Orientation.signs 24 0x409194604091946060724091768286916190946060727682769197817190869197817190619091309083708297818130) = box21998_11_gram45_run0 :=
  box21998_11_gram45_run0_eq

private def box21998_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram45_run0 0 0 2 8 (104428355651108) false).map Grid.toRows)
private def box21998_11_gram45_left : Option (Grid 12) := box21998_11_gram45_leftRows.map Grid.ofRows
private theorem box21998_11_gram45_left_eq : splitChild? row21998Orientation.signs box21998_11_gram45_run0 0 0 2 8 (104428355651108) false = box21998_11_gram45_left := by decide +kernel

private def box21998_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram45_run0 0 0 2 8 (104428355651108) true).map Grid.toRows)
private def box21998_11_gram45_right : Option (Grid 12) := box21998_11_gram45_rightRows.map Grid.ofRows
private theorem box21998_11_gram45_right_eq : splitChild? row21998Orientation.signs box21998_11_gram45_run0 0 0 2 8 (104428355651108) true = box21998_11_gram45_right := by decide +kernel

private def box21998_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram45_left.bind (run row21998Orientation.signs 32 0x40b9b4a7b7a4b492b042749140919781428184717190946074bab4a742874296b7a4719484914091b4907490946074bab4a7607240919781b49074907190946074ba7682869140919781b051b49061909460b1986072b832b7324091b051719094602130b1989283b253768273827082b832869161903280))).map Grid.toRows)
private def box21998_11_gram46_run0 : Option (Grid 12) := box21998_11_gram46_run0Rows.map Grid.ofRows
private theorem box21998_11_gram46_run0_eq : (box21998_11_gram45_left.bind (run row21998Orientation.signs 32 0x40b9b4a7b7a4b492b042749140919781428184717190946074bab4a742874296b7a4719484914091b4907490946074bab4a7607240919781b49074907190946074ba7682869140919781b051b49061909460b1986072b832b7324091b051719094602130b1989283b253768273827082b832869161903280)) = box21998_11_gram46_run0 := by decide +kernel

private def box21998_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram46_run0.bind (run row21998Orientation.signs 28 0x40b9b4a7b7a4b492b042749140919781428184717190946074bab4a742874296b7a4719484914091b4907490946074bab4a7607240919781))).map Grid.toRows)
private def box21998_11_gram46_run32 : Option (Grid 12) := box21998_11_gram46_run32Rows.map Grid.ofRows
private theorem box21998_11_gram46_run32_eq : (box21998_11_gram46_run0.bind (run row21998Orientation.signs 28 0x40b9b4a7b7a4b492b042749140919781428184717190946074bab4a742874296b7a4719484914091b4907490946074bab4a7607240919781)) = box21998_11_gram46_run32 := by decide +kernel

private theorem box21998_11_gram46_run : box21998_11_gram45_left.bind (run row21998Orientation.signs 60 0x40b9b4a7b7a4b492b042749140919781428184717190946074bab4a742874296b7a4719484914091b4907490946074bab4a7607240919781b49074907190946074ba7682869140919781b051b49061909460b1986072b832b7324091b051719094602130b1989283b253768273827082b832869161903280) = box21998_11_gram46_run32 :=
  run_from_eq row21998Orientation.signs 32 28 0x40b9b4a7b7a4b492b042749140919781428184717190946074bab4a742874296b7a4719484914091b4907490946074bab4a7607240919781b49074907190946074ba7682869140919781b051b49061909460b1986072b832b7324091b051719094602130b1989283b253768273827082b832869161903280 box21998_11_gram46_run0_eq (box21998_11_gram46_run32_eq)

def box21998_11_gram46 : Tree 12 := .close 60 0x40b9b4a7b7a4b492b042749140919781428184717190946074bab4a742874296b7a4719484914091b4907490946074bab4a7607240919781b49074907190946074ba7682869140919781b051b49061909460b1986072b832b7324091b051719094602130b1989283b253768273827082b832869161903280
private theorem box21998_11_gram46_checked : box21998_11_gram46.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box21998_11_gram46_run (by decide +kernel)

private def box21998_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram45_right.bind (run row21998Orientation.signs 32 0x7240742074ba42874286706486728691b4909460764074bab73284914091b49074909460b253409197815371b051719061909460b1986072b8324091978171909460b25376827382708286914091619032809460))).map Grid.toRows)
private def box21998_11_gram47_run0 : Option (Grid 12) := box21998_11_gram47_run0Rows.map Grid.ofRows
private theorem box21998_11_gram47_run0_eq : (box21998_11_gram45_right.bind (run row21998Orientation.signs 32 0x7240742074ba42874286706486728691b4909460764074bab73284914091b49074909460b253409197815371b051719061909460b1986072b8324091978171909460b25376827382708286914091619032809460)) = box21998_11_gram47_run0 := by decide +kernel

private def box21998_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram47_run0.bind (run row21998Orientation.signs 10 0x7240742074ba42874286706486728691b4909460))).map Grid.toRows)
private def box21998_11_gram47_run32 : Option (Grid 12) := box21998_11_gram47_run32Rows.map Grid.ofRows
private theorem box21998_11_gram47_run32_eq : (box21998_11_gram47_run0.bind (run row21998Orientation.signs 10 0x7240742074ba42874286706486728691b4909460)) = box21998_11_gram47_run32 := by decide +kernel

private theorem box21998_11_gram47_run : box21998_11_gram45_right.bind (run row21998Orientation.signs 42 0x7240742074ba42874286706486728691b4909460764074bab73284914091b49074909460b253409197815371b051719061909460b1986072b8324091978171909460b25376827382708286914091619032809460) = box21998_11_gram47_run32 :=
  run_from_eq row21998Orientation.signs 32 10 0x7240742074ba42874286706486728691b4909460764074bab73284914091b49074909460b253409197815371b051719061909460b1986072b8324091978171909460b25376827382708286914091619032809460 box21998_11_gram47_run0_eq (box21998_11_gram47_run32_eq)

def box21998_11_gram47 : Tree 12 := .close 42 0x7240742074ba42874286706486728691b4909460764074bab73284914091b49074909460b253409197815371b051719061909460b1986072b8324091978171909460b25376827382708286914091619032809460
private theorem box21998_11_gram47_checked : box21998_11_gram47.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box21998_11_gram47_run (by decide +kernel)

def box21998_11_gram45 : Tree 12 := .split 24 0x409194604091946060724091768286916190946060727682769197817190869197817190619091309083708297818130 2 8 (104428355651108) box21998_11_gram46 box21998_11_gram47
private theorem box21998_11_gram45_checked : box21998_11_gram45.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram41_right = true :=
  Tree.checkToFrom_split_eq box21998_11_gram45_run box21998_11_gram45_left_eq box21998_11_gram45_right_eq box21998_11_gram46_checked box21998_11_gram47_checked

def box21998_11_gram41 : Tree 12 := .split 3 0x978371537382 0 8 (197058799953022) box21998_11_gram42 box21998_11_gram45
private theorem box21998_11_gram41_checked : box21998_11_gram41.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box21998_11_gram41_run box21998_11_gram41_left_eq box21998_11_gram41_right_eq box21998_11_gram42_checked box21998_11_gram45_checked

def box21998_11_gram35 : Tree 12 := .split 4 0x9130908391808410 2 8 (94167843041086) box21998_11_gram36 box21998_11_gram41
private theorem box21998_11_gram35_checked : box21998_11_gram35.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box21998_11_gram35_run box21998_11_gram35_left_eq box21998_11_gram35_right_eq box21998_11_gram36_checked box21998_11_gram41_checked

def box21998_11_gram25 : Tree 12 := .split 0 0x0 0 8 (185896485884338) box21998_11_gram26 box21998_11_gram35
theorem box21998_11_gram25_checked : box21998_11_gram25.checkToFrom row21998Orientation.signs (fun _ => false) box21998_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box21998_11_gram25_run box21998_11_gram25_left_eq box21998_11_gram25_right_eq box21998_11_gram26_checked box21998_11_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

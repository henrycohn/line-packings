module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box13.Bounds

/-! # Gram checks for row 27768 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram64_right.bind (run row27768Orientation.signs 8 0x73a1a321764252a1a271a25152103210))).map Grid.toRows)
private def box27768_13_gram84_run0 : Option (Grid 12) := box27768_13_gram84_run0Rows.map Grid.ofRows
private theorem box27768_13_gram84_run0_eq : (box27768_13_gram64_right.bind (run row27768Orientation.signs 8 0x73a1a321764252a1a271a25152103210)) = box27768_13_gram84_run0 := by decide +kernel

private theorem box27768_13_gram84_run : box27768_13_gram64_right.bind (run row27768Orientation.signs 8 0x73a1a321764252a1a271a25152103210) = box27768_13_gram84_run0 :=
  box27768_13_gram84_run0_eq

private def box27768_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram84_run0 0 0 0 5 (142481401950508) false).map Grid.toRows)
private def box27768_13_gram84_left : Option (Grid 12) := box27768_13_gram84_leftRows.map Grid.ofRows
private theorem box27768_13_gram84_left_eq : splitChild? row27768Orientation.signs box27768_13_gram84_run0 0 0 0 5 (142481401950508) false = box27768_13_gram84_left := by decide +kernel

private def box27768_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram84_run0 0 0 0 5 (142481401950508) true).map Grid.toRows)
private def box27768_13_gram84_right : Option (Grid 12) := box27768_13_gram84_rightRows.map Grid.ofRows
private theorem box27768_13_gram84_right_eq : splitChild? row27768Orientation.signs box27768_13_gram84_run0 0 0 0 5 (142481401950508) true = box27768_13_gram84_right := by decide +kernel

private def box27768_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram84_left.bind (run row27768Orientation.signs 10 0x9053954063207354a05490537532405143505310))).map Grid.toRows)
private def box27768_13_gram85_run0 : Option (Grid 12) := box27768_13_gram85_run0Rows.map Grid.ofRows
private theorem box27768_13_gram85_run0_eq : (box27768_13_gram84_left.bind (run row27768Orientation.signs 10 0x9053954063207354a05490537532405143505310)) = box27768_13_gram85_run0 := by decide +kernel

private theorem box27768_13_gram85_run : box27768_13_gram84_left.bind (run row27768Orientation.signs 10 0x9053954063207354a05490537532405143505310) = box27768_13_gram85_run0 :=
  box27768_13_gram85_run0_eq

private def box27768_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram85_run0 0 0 1 2 (75629228445363) false).map Grid.toRows)
private def box27768_13_gram85_left : Option (Grid 12) := box27768_13_gram85_leftRows.map Grid.ofRows
private theorem box27768_13_gram85_left_eq : splitChild? row27768Orientation.signs box27768_13_gram85_run0 0 0 1 2 (75629228445363) false = box27768_13_gram85_left := by decide +kernel

private def box27768_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram85_run0 0 0 1 2 (75629228445363) true).map Grid.toRows)
private def box27768_13_gram85_right : Option (Grid 12) := box27768_13_gram85_rightRows.map Grid.ofRows
private theorem box27768_13_gram85_right_eq : splitChild? row27768Orientation.signs box27768_13_gram85_run0 0 0 1 2 (75629228445363) true = box27768_13_gram85_right := by decide +kernel

private def box27768_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram85_left.bind (run row27768Orientation.signs 11 0x87a1873282a1823080a3a321a021a032a27173213210))).map Grid.toRows)
private def box27768_13_gram86_run0 : Option (Grid 12) := box27768_13_gram86_run0Rows.map Grid.ofRows
private theorem box27768_13_gram86_run0_eq : (box27768_13_gram85_left.bind (run row27768Orientation.signs 11 0x87a1873282a1823080a3a321a021a032a27173213210)) = box27768_13_gram86_run0 := by decide +kernel

private theorem box27768_13_gram86_run : box27768_13_gram85_left.bind (run row27768Orientation.signs 11 0x87a1873282a1823080a3a321a021a032a27173213210) = box27768_13_gram86_run0 :=
  box27768_13_gram86_run0_eq

private def box27768_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram86_run0 0 0 0 5 (131401637969664) false).map Grid.toRows)
private def box27768_13_gram86_left : Option (Grid 12) := box27768_13_gram86_leftRows.map Grid.ofRows
private theorem box27768_13_gram86_left_eq : splitChild? row27768Orientation.signs box27768_13_gram86_run0 0 0 0 5 (131401637969664) false = box27768_13_gram86_left := by decide +kernel

private def box27768_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram86_run0 0 0 0 5 (131401637969664) true).map Grid.toRows)
private def box27768_13_gram86_right : Option (Grid 12) := box27768_13_gram86_rightRows.map Grid.ofRows
private theorem box27768_13_gram86_right_eq : splitChild? row27768Orientation.signs box27768_13_gram86_run0 0 0 0 5 (131401637969664) true = box27768_13_gram86_right := by decide +kernel

private def box27768_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram86_left.bind (run row27768Orientation.signs 14 0x9053954090539540a0549053435091509540a4759053405195405310))).map Grid.toRows)
private def box27768_13_gram87_run0 : Option (Grid 12) := box27768_13_gram87_run0Rows.map Grid.ofRows
private theorem box27768_13_gram87_run0_eq : (box27768_13_gram86_left.bind (run row27768Orientation.signs 14 0x9053954090539540a0549053435091509540a4759053405195405310)) = box27768_13_gram87_run0 := by decide +kernel

private theorem box27768_13_gram87_run : box27768_13_gram86_left.bind (run row27768Orientation.signs 14 0x9053954090539540a0549053435091509540a4759053405195405310) = box27768_13_gram87_run0 :=
  box27768_13_gram87_run0_eq

private def box27768_13_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram87_run0 0 0 1 2 (67638072388190) false).map Grid.toRows)
private def box27768_13_gram87_left : Option (Grid 12) := box27768_13_gram87_leftRows.map Grid.ofRows
private theorem box27768_13_gram87_left_eq : splitChild? row27768Orientation.signs box27768_13_gram87_run0 0 0 1 2 (67638072388190) false = box27768_13_gram87_left := by decide +kernel

private def box27768_13_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram87_run0 0 0 1 2 (67638072388190) true).map Grid.toRows)
private def box27768_13_gram87_right : Option (Grid 12) := box27768_13_gram87_rightRows.map Grid.ofRows
private theorem box27768_13_gram87_right_eq : splitChild? row27768Orientation.signs box27768_13_gram87_run0 0 0 1 2 (67638072388190) true = box27768_13_gram87_right := by decide +kernel

private def box27768_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram87_left.bind (run row27768Orientation.signs 28 0x826186b996b8618798b68132826186b996b898b682b6983282a18671a271762196509640b264715461526052753242519231732152103210))).map Grid.toRows)
private def box27768_13_gram88_run0 : Option (Grid 12) := box27768_13_gram88_run0Rows.map Grid.ofRows
private theorem box27768_13_gram88_run0_eq : (box27768_13_gram87_left.bind (run row27768Orientation.signs 28 0x826186b996b8618798b68132826186b996b898b682b6983282a18671a271762196509640b264715461526052753242519231732152103210)) = box27768_13_gram88_run0 := by decide +kernel

private theorem box27768_13_gram88_run : box27768_13_gram87_left.bind (run row27768Orientation.signs 28 0x826186b996b8618798b68132826186b996b898b682b6983282a18671a271762196509640b264715461526052753242519231732152103210) = box27768_13_gram88_run0 :=
  box27768_13_gram88_run0_eq

def box27768_13_gram88 : Tree 12 := .close 28 0x826186b996b8618798b68132826186b996b898b682b6983282a18671a271762196509640b264715461526052753242519231732152103210
private theorem box27768_13_gram88_checked : box27768_13_gram88.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram87_left = true :=
  Tree.checkToFrom_close_eq box27768_13_gram88_run (by decide +kernel)

private def box27768_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram87_right.bind (run row27768Orientation.signs 32 0x32a882b6b265b593b2838273b342a27182618621a3217321b49086b998b682b6b2967154b0838273b492b0629832753287a182a18671a2717621732196509640b264715480a3925361526052753242519231a3217321a02152103210))).map Grid.toRows)
private def box27768_13_gram89_run0 : Option (Grid 12) := box27768_13_gram89_run0Rows.map Grid.ofRows
private theorem box27768_13_gram89_run0_eq : (box27768_13_gram87_right.bind (run row27768Orientation.signs 32 0x32a882b6b265b593b2838273b342a27182618621a3217321b49086b998b682b6b2967154b0838273b492b0629832753287a182a18671a2717621732196509640b264715480a3925361526052753242519231a3217321a02152103210)) = box27768_13_gram89_run0 := by decide +kernel

private def box27768_13_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram89_run0.bind (run row27768Orientation.signs 14 0x32a882b6b265b593b2838273b342a27182618621a3217321b49086b9))).map Grid.toRows)
private def box27768_13_gram89_run32 : Option (Grid 12) := box27768_13_gram89_run32Rows.map Grid.ofRows
private theorem box27768_13_gram89_run32_eq : (box27768_13_gram89_run0.bind (run row27768Orientation.signs 14 0x32a882b6b265b593b2838273b342a27182618621a3217321b49086b9)) = box27768_13_gram89_run32 := by decide +kernel

private theorem box27768_13_gram89_run : box27768_13_gram87_right.bind (run row27768Orientation.signs 46 0x32a882b6b265b593b2838273b342a27182618621a3217321b49086b998b682b6b2967154b0838273b492b0629832753287a182a18671a2717621732196509640b264715480a3925361526052753242519231a3217321a02152103210) = box27768_13_gram89_run32 :=
  run_from_eq row27768Orientation.signs 32 14 0x32a882b6b265b593b2838273b342a27182618621a3217321b49086b998b682b6b2967154b0838273b492b0629832753287a182a18671a2717621732196509640b264715480a3925361526052753242519231a3217321a02152103210 box27768_13_gram89_run0_eq (box27768_13_gram89_run32_eq)

def box27768_13_gram89 : Tree 12 := .close 46 0x32a882b6b265b593b2838273b342a27182618621a3217321b49086b998b682b6b2967154b0838273b492b0629832753287a182a18671a2717621732196509640b264715480a3925361526052753242519231a3217321a02152103210
private theorem box27768_13_gram89_checked : box27768_13_gram89.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram87_right = true :=
  Tree.checkToFrom_close_eq box27768_13_gram89_run (by decide +kernel)

def box27768_13_gram87 : Tree 12 := .split 14 0x9053954090539540a0549053435091509540a4759053405195405310 1 2 (67638072388190) box27768_13_gram88 box27768_13_gram89
private theorem box27768_13_gram87_checked : box27768_13_gram87.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram86_left = true :=
  Tree.checkToFrom_split_eq box27768_13_gram87_run box27768_13_gram87_left_eq box27768_13_gram87_right_eq box27768_13_gram88_checked box27768_13_gram89_checked

private def box27768_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram86_right.bind (run row27768Orientation.signs 15 0x965096409053954090536021954090536152605240519150954053105210))).map Grid.toRows)
private def box27768_13_gram90_run0 : Option (Grid 12) := box27768_13_gram90_run0Rows.map Grid.ofRows
private theorem box27768_13_gram90_run0_eq : (box27768_13_gram86_right.bind (run row27768Orientation.signs 15 0x965096409053954090536021954090536152605240519150954053105210)) = box27768_13_gram90_run0 := by decide +kernel

private theorem box27768_13_gram90_run : box27768_13_gram86_right.bind (run row27768Orientation.signs 15 0x965096409053954090536021954090536152605240519150954053105210) = box27768_13_gram90_run0 :=
  box27768_13_gram90_run0_eq

private def box27768_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram90_run0 0 0 1 2 (67638072388190) false).map Grid.toRows)
private def box27768_13_gram90_left : Option (Grid 12) := box27768_13_gram90_leftRows.map Grid.ofRows
private theorem box27768_13_gram90_left_eq : splitChild? row27768Orientation.signs box27768_13_gram90_run0 0 0 1 2 (67638072388190) false = box27768_13_gram90_left := by decide +kernel

private def box27768_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram90_run0 0 0 1 2 (67638072388190) true).map Grid.toRows)
private def box27768_13_gram90_right : Option (Grid 12) := box27768_13_gram90_rightRows.map Grid.ofRows
private theorem box27768_13_gram90_right_eq : splitChild? row27768Orientation.signs box27768_13_gram90_run0 0 0 1 2 (67638072388190) true = box27768_13_gram90_right := by decide +kernel

private def box27768_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram90_left.bind (run row27768Orientation.signs 25 0x826186b996b898b6867176219650964086b998b6715486736352615260529832753282a1a251923176217321632152103210))).map Grid.toRows)
private def box27768_13_gram91_run0 : Option (Grid 12) := box27768_13_gram91_run0Rows.map Grid.ofRows
private theorem box27768_13_gram91_run0_eq : (box27768_13_gram90_left.bind (run row27768Orientation.signs 25 0x826186b996b898b6867176219650964086b998b6715486736352615260529832753282a1a251923176217321632152103210)) = box27768_13_gram91_run0 := by decide +kernel

private theorem box27768_13_gram91_run : box27768_13_gram90_left.bind (run row27768Orientation.signs 25 0x826186b996b898b6867176219650964086b998b6715486736352615260529832753282a1a251923176217321632152103210) = box27768_13_gram91_run0 :=
  box27768_13_gram91_run0_eq

def box27768_13_gram91 : Tree 12 := .close 25 0x826186b996b898b6867176219650964086b998b6715486736352615260529832753282a1a251923176217321632152103210
private theorem box27768_13_gram91_checked : box27768_13_gram91.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram90_left = true :=
  Tree.checkToFrom_close_eq box27768_13_gram91_run (by decide +kernel)

private def box27768_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram90_right.bind (run row27768Orientation.signs 24 0x218682a3a38281328261a2518621a32186b998b686736352a1526152983282a18271a251923176217321632152103210))).map Grid.toRows)
private def box27768_13_gram92_run0 : Option (Grid 12) := box27768_13_gram92_run0Rows.map Grid.ofRows
private theorem box27768_13_gram92_run0_eq : (box27768_13_gram90_right.bind (run row27768Orientation.signs 24 0x218682a3a38281328261a2518621a32186b998b686736352a1526152983282a18271a251923176217321632152103210)) = box27768_13_gram92_run0 := by decide +kernel

private theorem box27768_13_gram92_run : box27768_13_gram90_right.bind (run row27768Orientation.signs 24 0x218682a3a38281328261a2518621a32186b998b686736352a1526152983282a18271a251923176217321632152103210) = box27768_13_gram92_run0 :=
  box27768_13_gram92_run0_eq

def box27768_13_gram92 : Tree 12 := .close 24 0x218682a3a38281328261a2518621a32186b998b686736352a1526152983282a18271a251923176217321632152103210
private theorem box27768_13_gram92_checked : box27768_13_gram92.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram90_right = true :=
  Tree.checkToFrom_close_eq box27768_13_gram92_run (by decide +kernel)

def box27768_13_gram90 : Tree 12 := .split 15 0x965096409053954090536021954090536152605240519150954053105210 1 2 (67638072388190) box27768_13_gram91 box27768_13_gram92
private theorem box27768_13_gram90_checked : box27768_13_gram90.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram86_right = true :=
  Tree.checkToFrom_split_eq box27768_13_gram90_run box27768_13_gram90_left_eq box27768_13_gram90_right_eq box27768_13_gram91_checked box27768_13_gram92_checked

def box27768_13_gram86 : Tree 12 := .split 11 0x87a1873282a1823080a3a321a021a032a27173213210 0 5 (131401637969664) box27768_13_gram87 box27768_13_gram90
private theorem box27768_13_gram86_checked : box27768_13_gram86.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram85_left = true :=
  Tree.checkToFrom_split_eq box27768_13_gram86_run box27768_13_gram86_left_eq box27768_13_gram86_right_eq box27768_13_gram87_checked box27768_13_gram90_checked

private def box27768_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram85_right.bind (run row27768Orientation.signs 29 0x87a17321a9747154753275a1872173217154753275a182a173218230a475715480a3753275a1a321732171547532a03252a1a251732152103210))).map Grid.toRows)
private def box27768_13_gram93_run0 : Option (Grid 12) := box27768_13_gram93_run0Rows.map Grid.ofRows
private theorem box27768_13_gram93_run0_eq : (box27768_13_gram85_right.bind (run row27768Orientation.signs 29 0x87a17321a9747154753275a1872173217154753275a182a173218230a475715480a3753275a1a321732171547532a03252a1a251732152103210)) = box27768_13_gram93_run0 := by decide +kernel

private theorem box27768_13_gram93_run : box27768_13_gram85_right.bind (run row27768Orientation.signs 29 0x87a17321a9747154753275a1872173217154753275a182a173218230a475715480a3753275a1a321732171547532a03252a1a251732152103210) = box27768_13_gram93_run0 :=
  box27768_13_gram93_run0_eq

private def box27768_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram93_run0 0 0 0 5 (131401637969664) false).map Grid.toRows)
private def box27768_13_gram93_left : Option (Grid 12) := box27768_13_gram93_leftRows.map Grid.ofRows
private theorem box27768_13_gram93_left_eq : splitChild? row27768Orientation.signs box27768_13_gram93_run0 0 0 0 5 (131401637969664) false = box27768_13_gram93_left := by decide +kernel

private def box27768_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram93_run0 0 0 0 5 (131401637969664) true).map Grid.toRows)
private def box27768_13_gram93_right : Option (Grid 12) := box27768_13_gram93_rightRows.map Grid.ofRows
private theorem box27768_13_gram93_right_eq : splitChild? row27768Orientation.signs box27768_13_gram93_run0 0 0 0 5 (131401637969664) true = box27768_13_gram93_right := by decide +kernel

private def box27768_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram93_left.bind (run row27768Orientation.signs 13 0x905387a175a19150954071549053615275324051954053105210))).map Grid.toRows)
private def box27768_13_gram94_run0 : Option (Grid 12) := box27768_13_gram94_run0Rows.map Grid.ofRows
private theorem box27768_13_gram94_run0_eq : (box27768_13_gram93_left.bind (run row27768Orientation.signs 13 0x905387a175a19150954071549053615275324051954053105210)) = box27768_13_gram94_run0 := by decide +kernel

private theorem box27768_13_gram94_run : box27768_13_gram93_left.bind (run row27768Orientation.signs 13 0x905387a175a19150954071549053615275324051954053105210) = box27768_13_gram94_run0 :=
  box27768_13_gram94_run0_eq

private def box27768_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram94_run0 0 0 1 2 (83620384502535) false).map Grid.toRows)
private def box27768_13_gram94_left : Option (Grid 12) := box27768_13_gram94_leftRows.map Grid.ofRows
private theorem box27768_13_gram94_left_eq : splitChild? row27768Orientation.signs box27768_13_gram94_run0 0 0 1 2 (83620384502535) false = box27768_13_gram94_left := by decide +kernel

private def box27768_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_13_gram94_run0 0 0 1 2 (83620384502535) true).map Grid.toRows)
private def box27768_13_gram94_right : Option (Grid 12) := box27768_13_gram94_rightRows.map Grid.ofRows
private theorem box27768_13_gram94_right_eq : splitChild? row27768Orientation.signs box27768_13_gram94_run0 0 0 1 2 (83620384502535) true = box27768_13_gram94_right := by decide +kernel

private def box27768_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram94_left.bind (run row27768Orientation.signs 32 0xa3828261a251a321a12086b996b898b6a065a653983282a18671a251a6217621a321632196509640a120a0657154a6536352615260526042753242519231a6217321a02152103210))).map Grid.toRows)
private def box27768_13_gram95_run0 : Option (Grid 12) := box27768_13_gram95_run0Rows.map Grid.ofRows
private theorem box27768_13_gram95_run0_eq : (box27768_13_gram94_left.bind (run row27768Orientation.signs 32 0xa3828261a251a321a12086b996b898b6a065a653983282a18671a251a6217621a321632196509640a120a0657154a6536352615260526042753242519231a6217321a02152103210)) = box27768_13_gram95_run0 := by decide +kernel

private def box27768_13_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram95_run0.bind (run row27768Orientation.signs 4 0xa3828261a251a321))).map Grid.toRows)
private def box27768_13_gram95_run32 : Option (Grid 12) := box27768_13_gram95_run32Rows.map Grid.ofRows
private theorem box27768_13_gram95_run32_eq : (box27768_13_gram95_run0.bind (run row27768Orientation.signs 4 0xa3828261a251a321)) = box27768_13_gram95_run32 := by decide +kernel

private theorem box27768_13_gram95_run : box27768_13_gram94_left.bind (run row27768Orientation.signs 36 0xa3828261a251a321a12086b996b898b6a065a653983282a18671a251a6217621a321632196509640a120a0657154a6536352615260526042753242519231a6217321a02152103210) = box27768_13_gram95_run32 :=
  run_from_eq row27768Orientation.signs 32 4 0xa3828261a251a321a12086b996b898b6a065a653983282a18671a251a6217621a321632196509640a120a0657154a6536352615260526042753242519231a6217321a02152103210 box27768_13_gram95_run0_eq (box27768_13_gram95_run32_eq)

def box27768_13_gram95 : Tree 12 := .close 36 0xa3828261a251a321a12086b996b898b6a065a653983282a18671a251a6217621a321632196509640a120a0657154a6536352615260526042753242519231a6217321a02152103210
private theorem box27768_13_gram95_checked : box27768_13_gram95.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram94_left = true :=
  Tree.checkToFrom_close_eq box27768_13_gram95_run (by decide +kernel)

private def box27768_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram94_right.bind (run row27768Orientation.signs 22 0x63b996b8b39898b68671762163219650964071a563526152605260429832753282a1a2514251923152103210))).map Grid.toRows)
private def box27768_13_gram96_run0 : Option (Grid 12) := box27768_13_gram96_run0Rows.map Grid.ofRows
private theorem box27768_13_gram96_run0_eq : (box27768_13_gram94_right.bind (run row27768Orientation.signs 22 0x63b996b8b39898b68671762163219650964071a563526152605260429832753282a1a2514251923152103210)) = box27768_13_gram96_run0 := by decide +kernel

private theorem box27768_13_gram96_run : box27768_13_gram94_right.bind (run row27768Orientation.signs 22 0x63b996b8b39898b68671762163219650964071a563526152605260429832753282a1a2514251923152103210) = box27768_13_gram96_run0 :=
  box27768_13_gram96_run0_eq

def box27768_13_gram96 : Tree 12 := .close 22 0x63b996b8b39898b68671762163219650964071a563526152605260429832753282a1a2514251923152103210
private theorem box27768_13_gram96_checked : box27768_13_gram96.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram94_right = true :=
  Tree.checkToFrom_close_eq box27768_13_gram96_run (by decide +kernel)

def box27768_13_gram94 : Tree 12 := .split 13 0x905387a175a19150954071549053615275324051954053105210 1 2 (83620384502535) box27768_13_gram95 box27768_13_gram96
private theorem box27768_13_gram94_checked : box27768_13_gram94.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram93_left = true :=
  Tree.checkToFrom_split_eq box27768_13_gram94_run box27768_13_gram94_left_eq box27768_13_gram94_right_eq box27768_13_gram95_checked box27768_13_gram96_checked

private def box27768_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram93_right.bind (run row27768Orientation.signs 32 0x826186b996b898b698a596a5a974a954975485736152753287a182a152a186718571a251a621762173219650a940954071a5a475a175a0659053615260526042753242514051954053105210))).map Grid.toRows)
private def box27768_13_gram97_run0 : Option (Grid 12) := box27768_13_gram97_run0Rows.map Grid.ofRows
private theorem box27768_13_gram97_run0_eq : (box27768_13_gram93_right.bind (run row27768Orientation.signs 32 0x826186b996b898b698a596a5a974a954975485736152753287a182a152a186718571a251a621762173219650a940954071a5a475a175a0659053615260526042753242514051954053105210)) = box27768_13_gram97_run0 := by decide +kernel

private def box27768_13_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram97_run0.bind (run row27768Orientation.signs 6 0x826186b996b898b698a596a5))).map Grid.toRows)
private def box27768_13_gram97_run32 : Option (Grid 12) := box27768_13_gram97_run32Rows.map Grid.ofRows
private theorem box27768_13_gram97_run32_eq : (box27768_13_gram97_run0.bind (run row27768Orientation.signs 6 0x826186b996b898b698a596a5)) = box27768_13_gram97_run32 := by decide +kernel

private theorem box27768_13_gram97_run : box27768_13_gram93_right.bind (run row27768Orientation.signs 38 0x826186b996b898b698a596a5a974a954975485736152753287a182a152a186718571a251a621762173219650a940954071a5a475a175a0659053615260526042753242514051954053105210) = box27768_13_gram97_run32 :=
  run_from_eq row27768Orientation.signs 32 6 0x826186b996b898b698a596a5a974a954975485736152753287a182a152a186718571a251a621762173219650a940954071a5a475a175a0659053615260526042753242514051954053105210 box27768_13_gram97_run0_eq (box27768_13_gram97_run32_eq)

def box27768_13_gram97 : Tree 12 := .close 38 0x826186b996b898b698a596a5a974a954975485736152753287a182a152a186718571a251a621762173219650a940954071a5a475a175a0659053615260526042753242514051954053105210
private theorem box27768_13_gram97_checked : box27768_13_gram97.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram93_right = true :=
  Tree.checkToFrom_close_eq box27768_13_gram97_run (by decide +kernel)

def box27768_13_gram93 : Tree 12 := .split 29 0x87a17321a9747154753275a1872173217154753275a182a173218230a475715480a3753275a1a321732171547532a03252a1a251732152103210 0 5 (131401637969664) box27768_13_gram94 box27768_13_gram97
private theorem box27768_13_gram93_checked : box27768_13_gram93.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram85_right = true :=
  Tree.checkToFrom_split_eq box27768_13_gram93_run box27768_13_gram93_left_eq box27768_13_gram93_right_eq box27768_13_gram94_checked box27768_13_gram97_checked

def box27768_13_gram85 : Tree 12 := .split 10 0x9053954063207354a05490537532405143505310 1 2 (75629228445363) box27768_13_gram86 box27768_13_gram93
private theorem box27768_13_gram85_checked : box27768_13_gram85.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram84_left = true :=
  Tree.checkToFrom_split_eq box27768_13_gram85_run box27768_13_gram85_left_eq box27768_13_gram85_right_eq box27768_13_gram86_checked box27768_13_gram93_checked

private def box27768_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram84_right.bind (run row27768Orientation.signs 32 0x846086b996b898b684a5a4756084859380436052753275a152a153418431403198a084a04390965086409540a12053104310a210a095719450946084a95497547354905391438043a952605252a1534184314031a02184a0439092509540a12053104310a095509490538043a95275a15341403184a043909250954053104310a0955094a9749754715480a390537532843282a15341403182a0439095404310a095a975a47550949754a35480a39043753275a153414031a02143909540a095a975a475509497547354715495439043a0427532a032a321732143904310a475905373a2a2514251405175214350954053105210))).map Grid.toRows)
private def box27768_13_gram98_run0 : Option (Grid 12) := box27768_13_gram98_run0Rows.map Grid.ofRows
private theorem box27768_13_gram98_run0_eq : (box27768_13_gram84_right.bind (run row27768Orientation.signs 32 0x846086b996b898b684a5a4756084859380436052753275a152a153418431403198a084a04390965086409540a12053104310a210a095719450946084a95497547354905391438043a952605252a1534184314031a02184a0439092509540a12053104310a095509490538043a95275a15341403184a043909250954053104310a0955094a9749754715480a390537532843282a15341403182a0439095404310a095a975a47550949754a35480a39043753275a153414031a02143909540a095a975a475509497547354715495439043a0427532a032a321732143904310a475905373a2a2514251405175214350954053105210)) = box27768_13_gram98_run0 := by decide +kernel

private def box27768_13_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram98_run0.bind (run row27768Orientation.signs 32 0x846086b996b898b684a5a4756084859380436052753275a152a153418431403198a084a04390965086409540a12053104310a210a095719450946084a95497547354905391438043a952605252a1534184314031a02184a0439092509540a12053104310a095509490538043a95275a15341403184a043909250954053104310a0955094a9749754715480a390537532843282a15341403182a0439095404310a095a975a47550949754a35480a39043753275a1))).map Grid.toRows)
private def box27768_13_gram98_run32 : Option (Grid 12) := box27768_13_gram98_run32Rows.map Grid.ofRows
private theorem box27768_13_gram98_run32_eq : (box27768_13_gram98_run0.bind (run row27768Orientation.signs 32 0x846086b996b898b684a5a4756084859380436052753275a152a153418431403198a084a04390965086409540a12053104310a210a095719450946084a95497547354905391438043a952605252a1534184314031a02184a0439092509540a12053104310a095509490538043a95275a15341403184a043909250954053104310a0955094a9749754715480a390537532843282a15341403182a0439095404310a095a975a47550949754a35480a39043753275a1)) = box27768_13_gram98_run32 := by decide +kernel

private def box27768_13_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram98_run32.bind (run row27768Orientation.signs 32 0x846086b996b898b684a5a4756084859380436052753275a152a153418431403198a084a04390965086409540a12053104310a210a095719450946084a95497547354905391438043a952605252a1534184314031a02184a0439092509540a12053104310a095509490538043a95275a153414031))).map Grid.toRows)
private def box27768_13_gram98_run64 : Option (Grid 12) := box27768_13_gram98_run64Rows.map Grid.ofRows
private theorem box27768_13_gram98_run64_eq : (box27768_13_gram98_run32.bind (run row27768Orientation.signs 32 0x846086b996b898b684a5a4756084859380436052753275a152a153418431403198a084a04390965086409540a12053104310a210a095719450946084a95497547354905391438043a952605252a1534184314031a02184a0439092509540a12053104310a095509490538043a95275a153414031)) = box27768_13_gram98_run64 := by decide +kernel

private def box27768_13_gram98_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_13_gram98_run64.bind (run row27768Orientation.signs 26 0x846086b996b898b684a5a4756084859380436052753275a152a153418431403198a084a04390965086409540a12053104310a210))).map Grid.toRows)
private def box27768_13_gram98_run96 : Option (Grid 12) := box27768_13_gram98_run96Rows.map Grid.ofRows
private theorem box27768_13_gram98_run96_eq : (box27768_13_gram98_run64.bind (run row27768Orientation.signs 26 0x846086b996b898b684a5a4756084859380436052753275a152a153418431403198a084a04390965086409540a12053104310a210)) = box27768_13_gram98_run96 := by decide +kernel

private theorem box27768_13_gram98_run : box27768_13_gram84_right.bind (run row27768Orientation.signs 122 0x846086b996b898b684a5a4756084859380436052753275a152a153418431403198a084a04390965086409540a12053104310a210a095719450946084a95497547354905391438043a952605252a1534184314031a02184a0439092509540a12053104310a095509490538043a95275a15341403184a043909250954053104310a0955094a9749754715480a390537532843282a15341403182a0439095404310a095a975a47550949754a35480a39043753275a153414031a02143909540a095a975a475509497547354715495439043a0427532a032a321732143904310a475905373a2a2514251405175214350954053105210) = box27768_13_gram98_run96 :=
  run_from_eq row27768Orientation.signs 32 90 0x846086b996b898b684a5a4756084859380436052753275a152a153418431403198a084a04390965086409540a12053104310a210a095719450946084a95497547354905391438043a952605252a1534184314031a02184a0439092509540a12053104310a095509490538043a95275a15341403184a043909250954053104310a0955094a9749754715480a390537532843282a15341403182a0439095404310a095a975a47550949754a35480a39043753275a153414031a02143909540a095a975a475509497547354715495439043a0427532a032a321732143904310a475905373a2a2514251405175214350954053105210 box27768_13_gram98_run0_eq (run_from_eq row27768Orientation.signs 32 58 0x846086b996b898b684a5a4756084859380436052753275a152a153418431403198a084a04390965086409540a12053104310a210a095719450946084a95497547354905391438043a952605252a1534184314031a02184a0439092509540a12053104310a095509490538043a95275a15341403184a043909250954053104310a0955094a9749754715480a390537532843282a15341403182a0439095404310a095a975a47550949754a35480a39043753275a1 box27768_13_gram98_run32_eq (run_from_eq row27768Orientation.signs 32 26 0x846086b996b898b684a5a4756084859380436052753275a152a153418431403198a084a04390965086409540a12053104310a210a095719450946084a95497547354905391438043a952605252a1534184314031a02184a0439092509540a12053104310a095509490538043a95275a153414031 box27768_13_gram98_run64_eq (box27768_13_gram98_run96_eq)))

def box27768_13_gram98 : Tree 12 := .close 122 0x846086b996b898b684a5a4756084859380436052753275a152a153418431403198a084a04390965086409540a12053104310a210a095719450946084a95497547354905391438043a952605252a1534184314031a02184a0439092509540a12053104310a095509490538043a95275a15341403184a043909250954053104310a0955094a9749754715480a390537532843282a15341403182a0439095404310a095a975a47550949754a35480a39043753275a153414031a02143909540a095a975a475509497547354715495439043a0427532a032a321732143904310a475905373a2a2514251405175214350954053105210
private theorem box27768_13_gram98_checked : box27768_13_gram98.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram84_right = true :=
  Tree.checkToFrom_close_eq box27768_13_gram98_run (by decide +kernel)

def box27768_13_gram84 : Tree 12 := .split 8 0x73a1a321764252a1a271a25152103210 0 5 (142481401950508) box27768_13_gram85 box27768_13_gram98
theorem box27768_13_gram84_checked : box27768_13_gram84.checkToFrom row27768Orientation.signs (fun _ => false) box27768_13_gram64_right = true :=
  Tree.checkToFrom_split_eq box27768_13_gram84_run box27768_13_gram84_left_eq box27768_13_gram84_right_eq box27768_13_gram85_checked box27768_13_gram98_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

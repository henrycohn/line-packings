module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box13.Bounds

/-! # Gram checks for row 27758 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_13_gram65_run : box27758_13_gram41_right.bind (run row27758Orientation.signs 0 0x0) = box27758_13_gram41_right :=
  run_from_zero row27758Orientation.signs 0 box27758_13_gram41_right

private def box27758_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram41_right 0 0 1 9 (94360821425833) false).map Grid.toRows)
private def box27758_13_gram65_left : Option (Grid 12) := box27758_13_gram65_leftRows.map Grid.ofRows
private theorem box27758_13_gram65_left_eq : splitChild? row27758Orientation.signs box27758_13_gram41_right 0 0 1 9 (94360821425833) false = box27758_13_gram65_left := by decide +kernel

private def box27758_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram41_right 0 0 1 9 (94360821425833) true).map Grid.toRows)
private def box27758_13_gram65_right : Option (Grid 12) := box27758_13_gram65_rightRows.map Grid.ofRows
private theorem box27758_13_gram65_right_eq : splitChild? row27758Orientation.signs box27758_13_gram41_right 0 0 1 9 (94360821425833) true = box27758_13_gram65_right := by decide +kernel

private def box27758_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram65_left.bind (run row27758Orientation.signs 12 0xa154a4959540905353414031327073947054759143915091))).map Grid.toRows)
private def box27758_13_gram66_run0 : Option (Grid 12) := box27758_13_gram66_run0Rows.map Grid.ofRows
private theorem box27758_13_gram66_run0_eq : (box27758_13_gram65_left.bind (run row27758Orientation.signs 12 0xa154a4959540905353414031327073947054759143915091)) = box27758_13_gram66_run0 := by decide +kernel

private theorem box27758_13_gram66_run : box27758_13_gram65_left.bind (run row27758Orientation.signs 12 0xa154a4959540905353414031327073947054759143915091) = box27758_13_gram66_run0 :=
  box27758_13_gram66_run0_eq

private def box27758_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram66_run0 0 0 4 6 (-53843290103757) false).map Grid.toRows)
private def box27758_13_gram66_left : Option (Grid 12) := box27758_13_gram66_leftRows.map Grid.ofRows
private theorem box27758_13_gram66_left_eq : splitChild? row27758Orientation.signs box27758_13_gram66_run0 0 0 4 6 (-53843290103757) false = box27758_13_gram66_left := by decide +kernel

private def box27758_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram66_run0 0 0 4 6 (-53843290103757) true).map Grid.toRows)
private def box27758_13_gram66_right : Option (Grid 12) := box27758_13_gram66_rightRows.map Grid.ofRows
private theorem box27758_13_gram66_right_eq : splitChild? row27758Orientation.signs box27758_13_gram66_run0 0 0 4 6 (-53843290103757) true = box27758_13_gram66_right := by decide +kernel

private def box27758_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram66_left.bind (run row27758Orientation.signs 13 0xa154a950a450a051a154a450a051a154a495a950a0626094a051))).map Grid.toRows)
private def box27758_13_gram67_run0 : Option (Grid 12) := box27758_13_gram67_run0Rows.map Grid.ofRows
private theorem box27758_13_gram67_run0_eq : (box27758_13_gram66_left.bind (run row27758Orientation.signs 13 0xa154a950a450a051a154a450a051a154a495a950a0626094a051)) = box27758_13_gram67_run0 := by decide +kernel

private theorem box27758_13_gram67_run : box27758_13_gram66_left.bind (run row27758Orientation.signs 13 0xa154a950a450a051a154a450a051a154a495a950a0626094a051) = box27758_13_gram67_run0 :=
  box27758_13_gram67_run0_eq

private def box27758_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram67_run0 0 0 1 9 (77381726131666) false).map Grid.toRows)
private def box27758_13_gram67_left : Option (Grid 12) := box27758_13_gram67_leftRows.map Grid.ofRows
private theorem box27758_13_gram67_left_eq : splitChild? row27758Orientation.signs box27758_13_gram67_run0 0 0 1 9 (77381726131666) false = box27758_13_gram67_left := by decide +kernel

private def box27758_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram67_run0 0 0 1 9 (77381726131666) true).map Grid.toRows)
private def box27758_13_gram67_right : Option (Grid 12) := box27758_13_gram67_rightRows.map Grid.ofRows
private theorem box27758_13_gram67_right_eq : splitChild? row27758Orientation.signs box27758_13_gram67_run0 0 0 1 9 (77381726131666) true = box27758_13_gram67_right := by decide +kernel

private def box27758_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram67_left.bind (run row27758Orientation.signs 21 0x40a5a085a084a064a45085baa89686946094b584a064859384938093905353914391809150914091a051))).map Grid.toRows)
private def box27758_13_gram68_run0 : Option (Grid 12) := box27758_13_gram68_run0Rows.map Grid.ofRows
private theorem box27758_13_gram68_run0_eq : (box27758_13_gram67_left.bind (run row27758Orientation.signs 21 0x40a5a085a084a064a45085baa89686946094b584a064859384938093905353914391809150914091a051)) = box27758_13_gram68_run0 := by decide +kernel

private theorem box27758_13_gram68_run : box27758_13_gram67_left.bind (run row27758Orientation.signs 21 0x40a5a085a084a064a45085baa89686946094b584a064859384938093905353914391809150914091a051) = box27758_13_gram68_run0 :=
  box27758_13_gram68_run0_eq

def box27758_13_gram68 : Tree 12 := .close 21 0x40a5a085a084a064a45085baa89686946094b584a064859384938093905353914391809150914091a051
private theorem box27758_13_gram68_checked : box27758_13_gram68.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram67_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram68_run (by decide +kernel)

private def box27758_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram67_right.bind (run row27758Orientation.signs 28 0xa154a450a051a154a450a051a154a450a0628091a0516094b584a15470549053759184919781854153414031a450819343915091a0519741))).map Grid.toRows)
private def box27758_13_gram69_run0 : Option (Grid 12) := box27758_13_gram69_run0Rows.map Grid.ofRows
private theorem box27758_13_gram69_run0_eq : (box27758_13_gram67_right.bind (run row27758Orientation.signs 28 0xa154a450a051a154a450a051a154a450a0628091a0516094b584a15470549053759184919781854153414031a450819343915091a0519741)) = box27758_13_gram69_run0 := by decide +kernel

private theorem box27758_13_gram69_run : box27758_13_gram67_right.bind (run row27758Orientation.signs 28 0xa154a450a051a154a450a051a154a450a0628091a0516094b584a15470549053759184919781854153414031a450819343915091a0519741) = box27758_13_gram69_run0 :=
  box27758_13_gram69_run0_eq

private def box27758_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram69_run0 0 0 4 6 (-64923054084601) false).map Grid.toRows)
private def box27758_13_gram69_left : Option (Grid 12) := box27758_13_gram69_leftRows.map Grid.ofRows
private theorem box27758_13_gram69_left_eq : splitChild? row27758Orientation.signs box27758_13_gram69_run0 0 0 4 6 (-64923054084601) false = box27758_13_gram69_left := by decide +kernel

private def box27758_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram69_run0 0 0 4 6 (-64923054084601) true).map Grid.toRows)
private def box27758_13_gram69_right : Option (Grid 12) := box27758_13_gram69_rightRows.map Grid.ofRows
private theorem box27758_13_gram69_right_eq : splitChild? row27758Orientation.signs box27758_13_gram69_run0 0 0 4 6 (-64923054084601) true = box27758_13_gram69_right := by decide +kernel

private def box27758_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram69_left.bind (run row27758Orientation.signs 20 0x81a4a15484a1a481a451a841a450a085a184a084a064a1546072a45085ba7694a084a064a051a841))).map Grid.toRows)
private def box27758_13_gram70_run0 : Option (Grid 12) := box27758_13_gram70_run0Rows.map Grid.ofRows
private theorem box27758_13_gram70_run0_eq : (box27758_13_gram69_left.bind (run row27758Orientation.signs 20 0x81a4a15484a1a481a451a841a450a085a184a084a064a1546072a45085ba7694a084a064a051a841)) = box27758_13_gram70_run0 := by decide +kernel

private theorem box27758_13_gram70_run : box27758_13_gram69_left.bind (run row27758Orientation.signs 20 0x81a4a15484a1a481a451a841a450a085a184a084a064a1546072a45085ba7694a084a064a051a841) = box27758_13_gram70_run0 :=
  box27758_13_gram70_run0_eq

def box27758_13_gram70 : Tree 12 := .close 20 0x81a4a15484a1a481a451a841a450a085a184a084a064a1546072a45085ba7694a084a064a051a841
private theorem box27758_13_gram70_checked : box27758_13_gram70.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram69_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram70_run (by decide +kernel)

private def box27758_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram69_right.bind (run row27758Orientation.signs 20 0x81a4a15484a1a481a841a450a198a89640a5a085a064a154a950a45085baa098a8968694a051a950))).map Grid.toRows)
private def box27758_13_gram71_run0 : Option (Grid 12) := box27758_13_gram71_run0Rows.map Grid.ofRows
private theorem box27758_13_gram71_run0_eq : (box27758_13_gram69_right.bind (run row27758Orientation.signs 20 0x81a4a15484a1a481a841a450a198a89640a5a085a064a154a950a45085baa098a8968694a051a950)) = box27758_13_gram71_run0 := by decide +kernel

private theorem box27758_13_gram71_run : box27758_13_gram69_right.bind (run row27758Orientation.signs 20 0x81a4a15484a1a481a841a450a198a89640a5a085a064a154a950a45085baa098a8968694a051a950) = box27758_13_gram71_run0 :=
  box27758_13_gram71_run0_eq

def box27758_13_gram71 : Tree 12 := .close 20 0x81a4a15484a1a481a841a450a198a89640a5a085a064a154a950a45085baa098a8968694a051a950
private theorem box27758_13_gram71_checked : box27758_13_gram71.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram69_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram71_run (by decide +kernel)

def box27758_13_gram69 : Tree 12 := .split 28 0xa154a450a051a154a450a051a154a450a0628091a0516094b584a15470549053759184919781854153414031a450819343915091a0519741 4 6 (-64923054084601) box27758_13_gram70 box27758_13_gram71
private theorem box27758_13_gram69_checked : box27758_13_gram69.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram67_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram69_run box27758_13_gram69_left_eq box27758_13_gram69_right_eq box27758_13_gram70_checked box27758_13_gram71_checked

def box27758_13_gram67 : Tree 12 := .split 13 0xa154a950a450a051a154a450a051a154a495a950a0626094a051 1 9 (77381726131666) box27758_13_gram68 box27758_13_gram69
private theorem box27758_13_gram67_checked : box27758_13_gram67.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram66_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram67_run box27758_13_gram67_left_eq box27758_13_gram67_right_eq box27758_13_gram68_checked box27758_13_gram69_checked

private def box27758_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram66_right.bind (run row27758Orientation.signs 6 0x213032505210213052a66594))).map Grid.toRows)
private def box27758_13_gram72_run0 : Option (Grid 12) := box27758_13_gram72_run0Rows.map Grid.ofRows
private theorem box27758_13_gram72_run0_eq : (box27758_13_gram66_right.bind (run row27758Orientation.signs 6 0x213032505210213052a66594)) = box27758_13_gram72_run0 := by decide +kernel

private theorem box27758_13_gram72_run : box27758_13_gram66_right.bind (run row27758Orientation.signs 6 0x213032505210213052a66594) = box27758_13_gram72_run0 :=
  box27758_13_gram72_run0_eq

private def box27758_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram72_run0 0 0 1 9 (77381726131666) false).map Grid.toRows)
private def box27758_13_gram72_left : Option (Grid 12) := box27758_13_gram72_leftRows.map Grid.ofRows
private theorem box27758_13_gram72_left_eq : splitChild? row27758Orientation.signs box27758_13_gram72_run0 0 0 1 9 (77381726131666) false = box27758_13_gram72_left := by decide +kernel

private def box27758_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram72_run0 0 0 1 9 (77381726131666) true).map Grid.toRows)
private def box27758_13_gram72_right : Option (Grid 12) := box27758_13_gram72_rightRows.map Grid.ofRows
private theorem box27758_13_gram72_right_eq : splitChild? row27758Orientation.signs box27758_13_gram72_run0 0 0 1 9 (77381726131666) true = box27758_13_gram72_right := by decide +kernel

private def box27758_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram72_left.bind (run row27758Orientation.signs 32 0x85baa89686948593b580a9509540b584859384938093b0739053a052a05153415231403132502150213052a665947394709453914391809150919741953132505210))).map Grid.toRows)
private def box27758_13_gram73_run0 : Option (Grid 12) := box27758_13_gram73_run0Rows.map Grid.ofRows
private theorem box27758_13_gram73_run0_eq : (box27758_13_gram72_left.bind (run row27758Orientation.signs 32 0x85baa89686948593b580a9509540b584859384938093b0739053a052a05153415231403132502150213052a665947394709453914391809150919741953132505210)) = box27758_13_gram73_run0 := by decide +kernel

private def box27758_13_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram73_run0.bind (run row27758Orientation.signs 1 0x85ba))).map Grid.toRows)
private def box27758_13_gram73_run32 : Option (Grid 12) := box27758_13_gram73_run32Rows.map Grid.ofRows
private theorem box27758_13_gram73_run32_eq : (box27758_13_gram73_run0.bind (run row27758Orientation.signs 1 0x85ba)) = box27758_13_gram73_run32 := by decide +kernel

private theorem box27758_13_gram73_run : box27758_13_gram72_left.bind (run row27758Orientation.signs 33 0x85baa89686948593b580a9509540b584859384938093b0739053a052a05153415231403132502150213052a665947394709453914391809150919741953132505210) = box27758_13_gram73_run32 :=
  run_from_eq row27758Orientation.signs 32 1 0x85baa89686948593b580a9509540b584859384938093b0739053a052a05153415231403132502150213052a665947394709453914391809150919741953132505210 box27758_13_gram73_run0_eq (box27758_13_gram73_run32_eq)

def box27758_13_gram73 : Tree 12 := .close 33 0x85baa89686948593b580a9509540b584859384938093b0739053a052a05153415231403132502150213052a665947394709453914391809150919741953132505210
private theorem box27758_13_gram73_checked : box27758_13_gram73.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram72_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram73_run (by decide +kernel)

private def box27758_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram72_right.bind (run row27758Orientation.signs 18 0x325095405210659360939053849185415341403182302130819343918091509132505210))).map Grid.toRows)
private def box27758_13_gram74_run0 : Option (Grid 12) := box27758_13_gram74_run0Rows.map Grid.ofRows
private theorem box27758_13_gram74_run0_eq : (box27758_13_gram72_right.bind (run row27758Orientation.signs 18 0x325095405210659360939053849185415341403182302130819343918091509132505210)) = box27758_13_gram74_run0 := by decide +kernel

private theorem box27758_13_gram74_run : box27758_13_gram72_right.bind (run row27758Orientation.signs 18 0x325095405210659360939053849185415341403182302130819343918091509132505210) = box27758_13_gram74_run0 :=
  box27758_13_gram74_run0_eq

private def box27758_13_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram74_run0 0 0 4 6 (-42763526122913) false).map Grid.toRows)
private def box27758_13_gram74_left : Option (Grid 12) := box27758_13_gram74_leftRows.map Grid.ofRows
private theorem box27758_13_gram74_left_eq : splitChild? row27758Orientation.signs box27758_13_gram74_run0 0 0 4 6 (-42763526122913) false = box27758_13_gram74_left := by decide +kernel

private def box27758_13_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram74_run0 0 0 4 6 (-42763526122913) true).map Grid.toRows)
private def box27758_13_gram74_right : Option (Grid 12) := box27758_13_gram74_rightRows.map Grid.ofRows
private theorem box27758_13_gram74_right_eq : splitChild? row27758Orientation.signs box27758_13_gram74_run0 0 0 4 6 (-42763526122913) true = box27758_13_gram74_right := by decide +kernel

private def box27758_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram74_left.bind (run row27758Orientation.signs 10 0xa061a154a450a061a154a450a051a06461946094))).map Grid.toRows)
private def box27758_13_gram75_run0 : Option (Grid 12) := box27758_13_gram75_run0Rows.map Grid.ofRows
private theorem box27758_13_gram75_run0_eq : (box27758_13_gram74_left.bind (run row27758Orientation.signs 10 0xa061a154a450a061a154a450a051a06461946094)) = box27758_13_gram75_run0 := by decide +kernel

private theorem box27758_13_gram75_run : box27758_13_gram74_left.bind (run row27758Orientation.signs 10 0xa061a154a450a061a154a450a051a06461946094) = box27758_13_gram75_run0 :=
  box27758_13_gram75_run0_eq

private def box27758_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram75_run0 0 0 1 9 (85871273778749) false).map Grid.toRows)
private def box27758_13_gram75_left : Option (Grid 12) := box27758_13_gram75_leftRows.map Grid.ofRows
private theorem box27758_13_gram75_left_eq : splitChild? row27758Orientation.signs box27758_13_gram75_run0 0 0 1 9 (85871273778749) false = box27758_13_gram75_left := by decide +kernel

private def box27758_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram75_run0 0 0 1 9 (85871273778749) true).map Grid.toRows)
private def box27758_13_gram75_right : Option (Grid 12) := box27758_13_gram75_rightRows.map Grid.ofRows
private theorem box27758_13_gram75_right_eq : splitChild? row27758Orientation.signs box27758_13_gram75_run0 0 0 1 9 (85871273778749) true = box27758_13_gram75_right := by decide +kernel

private def box27758_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram75_left.bind (run row27758Orientation.signs 22 0x86a4a864a450a098a8968694a06484918091a0614031a950a4506094a064a15481934391509140919541a450))).map Grid.toRows)
private def box27758_13_gram76_run0 : Option (Grid 12) := box27758_13_gram76_run0Rows.map Grid.ofRows
private theorem box27758_13_gram76_run0_eq : (box27758_13_gram75_left.bind (run row27758Orientation.signs 22 0x86a4a864a450a098a8968694a06484918091a0614031a950a4506094a064a15481934391509140919541a450)) = box27758_13_gram76_run0 := by decide +kernel

private theorem box27758_13_gram76_run : box27758_13_gram75_left.bind (run row27758Orientation.signs 22 0x86a4a864a450a098a8968694a06484918091a0614031a950a4506094a064a15481934391509140919541a450) = box27758_13_gram76_run0 :=
  box27758_13_gram76_run0_eq

def box27758_13_gram76 : Tree 12 := .close 22 0x86a4a864a450a098a8968694a06484918091a0614031a950a4506094a064a15481934391509140919541a450
private theorem box27758_13_gram76_checked : box27758_13_gram76.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram75_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram76_run (by decide +kernel)

private def box27758_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram75_right.bind (run row27758Orientation.signs 32 0xa084a06480538451a45085baa098a896a98686946094b584a06485938491a06153414031a950a450a896869461946094a1548193439180915091409195419031a950a450))).map Grid.toRows)
private def box27758_13_gram77_run0 : Option (Grid 12) := box27758_13_gram77_run0Rows.map Grid.ofRows
private theorem box27758_13_gram77_run0_eq : (box27758_13_gram75_right.bind (run row27758Orientation.signs 32 0xa084a06480538451a45085baa098a896a98686946094b584a06485938491a06153414031a950a450a896869461946094a1548193439180915091409195419031a950a450)) = box27758_13_gram77_run0 := by decide +kernel

private def box27758_13_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram77_run0.bind (run row27758Orientation.signs 2 0xa084a064))).map Grid.toRows)
private def box27758_13_gram77_run32 : Option (Grid 12) := box27758_13_gram77_run32Rows.map Grid.ofRows
private theorem box27758_13_gram77_run32_eq : (box27758_13_gram77_run0.bind (run row27758Orientation.signs 2 0xa084a064)) = box27758_13_gram77_run32 := by decide +kernel

private theorem box27758_13_gram77_run : box27758_13_gram75_right.bind (run row27758Orientation.signs 34 0xa084a06480538451a45085baa098a896a98686946094b584a06485938491a06153414031a950a450a896869461946094a1548193439180915091409195419031a950a450) = box27758_13_gram77_run32 :=
  run_from_eq row27758Orientation.signs 32 2 0xa084a06480538451a45085baa098a896a98686946094b584a06485938491a06153414031a950a450a896869461946094a1548193439180915091409195419031a950a450 box27758_13_gram77_run0_eq (box27758_13_gram77_run32_eq)

def box27758_13_gram77 : Tree 12 := .close 34 0xa084a06480538451a45085baa098a896a98686946094b584a06485938491a06153414031a950a450a896869461946094a1548193439180915091409195419031a950a450
private theorem box27758_13_gram77_checked : box27758_13_gram77.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram75_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram77_run (by decide +kernel)

def box27758_13_gram75 : Tree 12 := .split 10 0xa061a154a450a061a154a450a051a06461946094 1 9 (85871273778749) box27758_13_gram76 box27758_13_gram77
private theorem box27758_13_gram75_checked : box27758_13_gram75.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram74_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram75_run box27758_13_gram75_left_eq box27758_13_gram75_right_eq box27758_13_gram76_checked box27758_13_gram77_checked

private def box27758_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram74_right.bind (run row27758Orientation.signs 32 0x52a885a652a6a296829686a5a285a864926452814281a950a450213085baa89682969264a052b5324281a0615231a95032502130b398b28752a682964296a16565939253a0528791b971a261a061925032502150654052106398619852a6b1a5a16586946594619460949764b1832130))).map Grid.toRows)
private def box27758_13_gram78_run0 : Option (Grid 12) := box27758_13_gram78_run0Rows.map Grid.ofRows
private theorem box27758_13_gram78_run0_eq : (box27758_13_gram74_right.bind (run row27758Orientation.signs 32 0x52a885a652a6a296829686a5a285a864926452814281a950a450213085baa89682969264a052b5324281a0615231a95032502130b398b28752a682964296a16565939253a0528791b971a261a061925032502150654052106398619852a6b1a5a16586946594619460949764b1832130)) = box27758_13_gram78_run0 := by decide +kernel

private def box27758_13_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram78_run0.bind (run row27758Orientation.signs 24 0x52a885a652a6a296829686a5a285a864926452814281a950a450213085baa89682969264a052b5324281a0615231a950))).map Grid.toRows)
private def box27758_13_gram78_run32 : Option (Grid 12) := box27758_13_gram78_run32Rows.map Grid.ofRows
private theorem box27758_13_gram78_run32_eq : (box27758_13_gram78_run0.bind (run row27758Orientation.signs 24 0x52a885a652a6a296829686a5a285a864926452814281a950a450213085baa89682969264a052b5324281a0615231a950)) = box27758_13_gram78_run32 := by decide +kernel

private theorem box27758_13_gram78_run : box27758_13_gram74_right.bind (run row27758Orientation.signs 56 0x52a885a652a6a296829686a5a285a864926452814281a950a450213085baa89682969264a052b5324281a0615231a95032502130b398b28752a682964296a16565939253a0528791b971a261a061925032502150654052106398619852a6b1a5a16586946594619460949764b1832130) = box27758_13_gram78_run32 :=
  run_from_eq row27758Orientation.signs 32 24 0x52a885a652a6a296829686a5a285a864926452814281a950a450213085baa89682969264a052b5324281a0615231a95032502130b398b28752a682964296a16565939253a0528791b971a261a061925032502150654052106398619852a6b1a5a16586946594619460949764b1832130 box27758_13_gram78_run0_eq (box27758_13_gram78_run32_eq)

def box27758_13_gram78 : Tree 12 := .close 56 0x52a885a652a6a296829686a5a285a864926452814281a950a450213085baa89682969264a052b5324281a0615231a95032502130b398b28752a682964296a16565939253a0528791b971a261a061925032502150654052106398619852a6b1a5a16586946594619460949764b1832130
private theorem box27758_13_gram78_checked : box27758_13_gram78.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram74_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram78_run (by decide +kernel)

def box27758_13_gram74 : Tree 12 := .split 18 0x325095405210659360939053849185415341403182302130819343918091509132505210 4 6 (-42763526122913) box27758_13_gram75 box27758_13_gram78
private theorem box27758_13_gram74_checked : box27758_13_gram74.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram72_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram74_run box27758_13_gram74_left_eq box27758_13_gram74_right_eq box27758_13_gram75_checked box27758_13_gram78_checked

def box27758_13_gram72 : Tree 12 := .split 6 0x213032505210213052a66594 1 9 (77381726131666) box27758_13_gram73 box27758_13_gram74
private theorem box27758_13_gram72_checked : box27758_13_gram72.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram66_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram72_run box27758_13_gram72_left_eq box27758_13_gram72_right_eq box27758_13_gram73_checked box27758_13_gram74_checked

def box27758_13_gram66 : Tree 12 := .split 12 0xa154a4959540905353414031327073947054759143915091 4 6 (-53843290103757) box27758_13_gram67 box27758_13_gram72
private theorem box27758_13_gram66_checked : box27758_13_gram66.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram65_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram66_run box27758_13_gram66_left_eq box27758_13_gram66_right_eq box27758_13_gram67_checked box27758_13_gram72_checked

private def box27758_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram65_right.bind (run row27758Orientation.signs 1 0x6194))).map Grid.toRows)
private def box27758_13_gram79_run0 : Option (Grid 12) := box27758_13_gram79_run0Rows.map Grid.ofRows
private theorem box27758_13_gram79_run0_eq : (box27758_13_gram65_right.bind (run row27758Orientation.signs 1 0x6194)) = box27758_13_gram79_run0 := by decide +kernel

private theorem box27758_13_gram79_run : box27758_13_gram65_right.bind (run row27758Orientation.signs 1 0x6194) = box27758_13_gram79_run0 :=
  box27758_13_gram79_run0_eq

private def box27758_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram79_run0 0 0 4 6 (-53843290103757) false).map Grid.toRows)
private def box27758_13_gram79_left : Option (Grid 12) := box27758_13_gram79_leftRows.map Grid.ofRows
private theorem box27758_13_gram79_left_eq : splitChild? row27758Orientation.signs box27758_13_gram79_run0 0 0 4 6 (-53843290103757) false = box27758_13_gram79_left := by decide +kernel

private def box27758_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram79_run0 0 0 4 6 (-53843290103757) true).map Grid.toRows)
private def box27758_13_gram79_right : Option (Grid 12) := box27758_13_gram79_rightRows.map Grid.ofRows
private theorem box27758_13_gram79_right_eq : splitChild? row27758Orientation.signs box27758_13_gram79_run0 0 0 4 6 (-53843290103757) true = box27758_13_gram79_right := by decide +kernel

private theorem box27758_13_gram80_run : box27758_13_gram79_left.bind (run row27758Orientation.signs 0 0x0) = box27758_13_gram79_left :=
  run_from_zero row27758Orientation.signs 0 box27758_13_gram79_left

private def box27758_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram79_left 0 0 1 9 (113460682160789) false).map Grid.toRows)
private def box27758_13_gram80_left : Option (Grid 12) := box27758_13_gram80_leftRows.map Grid.ofRows
private theorem box27758_13_gram80_left_eq : splitChild? row27758Orientation.signs box27758_13_gram79_left 0 0 1 9 (113460682160789) false = box27758_13_gram80_left := by decide +kernel

private def box27758_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram79_left 0 0 1 9 (113460682160789) true).map Grid.toRows)
private def box27758_13_gram80_right : Option (Grid 12) := box27758_13_gram80_rightRows.map Grid.ofRows
private theorem box27758_13_gram80_right_eq : splitChild? row27758Orientation.signs box27758_13_gram79_left 0 0 1 9 (113460682160789) true = box27758_13_gram80_right := by decide +kernel

private def box27758_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram80_left.bind (run row27758Orientation.signs 11 0xa154a495954090535341403170547591439150919541))).map Grid.toRows)
private def box27758_13_gram81_run0 : Option (Grid 12) := box27758_13_gram81_run0Rows.map Grid.ofRows
private theorem box27758_13_gram81_run0_eq : (box27758_13_gram80_left.bind (run row27758Orientation.signs 11 0xa154a495954090535341403170547591439150919541)) = box27758_13_gram81_run0 := by decide +kernel

private theorem box27758_13_gram81_run : box27758_13_gram80_left.bind (run row27758Orientation.signs 11 0xa154a495954090535341403170547591439150919541) = box27758_13_gram81_run0 :=
  box27758_13_gram81_run0_eq

private def box27758_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram81_run0 0 0 4 6 (-64923054084601) false).map Grid.toRows)
private def box27758_13_gram81_left : Option (Grid 12) := box27758_13_gram81_leftRows.map Grid.ofRows
private theorem box27758_13_gram81_left_eq : splitChild? row27758Orientation.signs box27758_13_gram81_run0 0 0 4 6 (-64923054084601) false = box27758_13_gram81_left := by decide +kernel

private def box27758_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram81_run0 0 0 4 6 (-64923054084601) true).map Grid.toRows)
private def box27758_13_gram81_right : Option (Grid 12) := box27758_13_gram81_rightRows.map Grid.ofRows
private theorem box27758_13_gram81_right_eq : splitChild? row27758Orientation.signs box27758_13_gram81_run0 0 0 4 6 (-64923054084601) true = box27758_13_gram81_right := by decide +kernel

private def box27758_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram81_left.bind (run row27758Orientation.signs 5 0x97647620709432906094))).map Grid.toRows)
private def box27758_13_gram82_run0 : Option (Grid 12) := box27758_13_gram82_run0Rows.map Grid.ofRows
private theorem box27758_13_gram82_run0_eq : (box27758_13_gram81_left.bind (run row27758Orientation.signs 5 0x97647620709432906094)) = box27758_13_gram82_run0 := by decide +kernel

private theorem box27758_13_gram82_run : box27758_13_gram81_left.bind (run row27758Orientation.signs 5 0x97647620709432906094) = box27758_13_gram82_run0 :=
  box27758_13_gram82_run0_eq

private def box27758_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram82_run0 0 0 1 9 (103910751793311) false).map Grid.toRows)
private def box27758_13_gram82_left : Option (Grid 12) := box27758_13_gram82_leftRows.map Grid.ofRows
private theorem box27758_13_gram82_left_eq : splitChild? row27758Orientation.signs box27758_13_gram82_run0 0 0 1 9 (103910751793311) false = box27758_13_gram82_left := by decide +kernel

private def box27758_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram82_run0 0 0 1 9 (103910751793311) true).map Grid.toRows)
private def box27758_13_gram82_right : Option (Grid 12) := box27758_13_gram82_rightRows.map Grid.ofRows
private theorem box27758_13_gram82_right_eq : splitChild? row27758Orientation.signs box27758_13_gram82_run0 0 0 1 9 (103910751793311) true = box27758_13_gram82_right := by decide +kernel

private def box27758_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram82_left.bind (run row27758Orientation.signs 32 0x40a5a085a0628091a841a450a165609465749053a062509195406540762070946094a16470548593a05185415341403161948493819390537591539143915091))).map Grid.toRows)
private def box27758_13_gram83_run0 : Option (Grid 12) := box27758_13_gram83_run0Rows.map Grid.ofRows
private theorem box27758_13_gram83_run0_eq : (box27758_13_gram82_left.bind (run row27758Orientation.signs 32 0x40a5a085a0628091a841a450a165609465749053a062509195406540762070946094a16470548593a05185415341403161948493819390537591539143915091)) = box27758_13_gram83_run0 := by decide +kernel

private theorem box27758_13_gram83_run : box27758_13_gram82_left.bind (run row27758Orientation.signs 32 0x40a5a085a0628091a841a450a165609465749053a062509195406540762070946094a16470548593a05185415341403161948493819390537591539143915091) = box27758_13_gram83_run0 :=
  box27758_13_gram83_run0_eq

def box27758_13_gram83 : Tree 12 := .close 32 0x40a5a085a0628091a841a450a165609465749053a062509195406540762070946094a16470548593a05185415341403161948493819390537591539143915091
private theorem box27758_13_gram83_checked : box27758_13_gram83.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram82_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram83_run (by decide +kernel)

private def box27758_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram82_right.bind (run row27758Orientation.signs 32 0x409660a540a5a085a084657485937632759180915091a061a841a45032509540a165736452739053a0625091a0615260325095406540762052a67094609497647364a164705490535091526153414031216065407620619470946094705484938193905375915391439150914091974195419031))).map Grid.toRows)
private def box27758_13_gram84_run0 : Option (Grid 12) := box27758_13_gram84_run0Rows.map Grid.ofRows
private theorem box27758_13_gram84_run0_eq : (box27758_13_gram82_right.bind (run row27758Orientation.signs 32 0x409660a540a5a085a084657485937632759180915091a061a841a45032509540a165736452739053a0625091a0615260325095406540762052a67094609497647364a164705490535091526153414031216065407620619470946094705484938193905375915391439150914091974195419031)) = box27758_13_gram84_run0 := by decide +kernel

private def box27758_13_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram84_run0.bind (run row27758Orientation.signs 26 0x409660a540a5a085a084657485937632759180915091a061a841a45032509540a165736452739053a0625091a061526032509540))).map Grid.toRows)
private def box27758_13_gram84_run32 : Option (Grid 12) := box27758_13_gram84_run32Rows.map Grid.ofRows
private theorem box27758_13_gram84_run32_eq : (box27758_13_gram84_run0.bind (run row27758Orientation.signs 26 0x409660a540a5a085a084657485937632759180915091a061a841a45032509540a165736452739053a0625091a061526032509540)) = box27758_13_gram84_run32 := by decide +kernel

private theorem box27758_13_gram84_run : box27758_13_gram82_right.bind (run row27758Orientation.signs 58 0x409660a540a5a085a084657485937632759180915091a061a841a45032509540a165736452739053a0625091a0615260325095406540762052a67094609497647364a164705490535091526153414031216065407620619470946094705484938193905375915391439150914091974195419031) = box27758_13_gram84_run32 :=
  run_from_eq row27758Orientation.signs 32 26 0x409660a540a5a085a084657485937632759180915091a061a841a45032509540a165736452739053a0625091a0615260325095406540762052a67094609497647364a164705490535091526153414031216065407620619470946094705484938193905375915391439150914091974195419031 box27758_13_gram84_run0_eq (box27758_13_gram84_run32_eq)

def box27758_13_gram84 : Tree 12 := .close 58 0x409660a540a5a085a084657485937632759180915091a061a841a45032509540a165736452739053a0625091a0615260325095406540762052a67094609497647364a164705490535091526153414031216065407620619470946094705484938193905375915391439150914091974195419031
private theorem box27758_13_gram84_checked : box27758_13_gram84.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram82_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram84_run (by decide +kernel)

def box27758_13_gram82 : Tree 12 := .split 5 0x97647620709432906094 1 9 (103910751793311) box27758_13_gram83 box27758_13_gram84
private theorem box27758_13_gram82_checked : box27758_13_gram82.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram81_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram82_run box27758_13_gram82_left_eq box27758_13_gram82_right_eq box27758_13_gram83_checked box27758_13_gram84_checked

private theorem box27758_13_gram85_run : box27758_13_gram81_right.bind (run row27758Orientation.signs 0 0x0) = box27758_13_gram81_right :=
  run_from_zero row27758Orientation.signs 0 box27758_13_gram81_right

private def box27758_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram81_right 0 0 1 9 (103910751793311) false).map Grid.toRows)
private def box27758_13_gram85_left : Option (Grid 12) := box27758_13_gram85_leftRows.map Grid.ofRows
private theorem box27758_13_gram85_left_eq : splitChild? row27758Orientation.signs box27758_13_gram81_right 0 0 1 9 (103910751793311) false = box27758_13_gram85_left := by decide +kernel

private def box27758_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram81_right 0 0 1 9 (103910751793311) true).map Grid.toRows)
private def box27758_13_gram85_right : Option (Grid 12) := box27758_13_gram85_rightRows.map Grid.ofRows
private theorem box27758_13_gram85_right_eq : splitChild? row27758Orientation.signs box27758_13_gram81_right 0 0 1 9 (103910751793311) true = box27758_13_gram85_right := by decide +kernel

private def box27758_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram85_left.bind (run row27758Orientation.signs 26 0x40a5a085a08480915091a841a45095409053a062a061a16560948541534140316540619460948493819390535391439150914091))).map Grid.toRows)
private def box27758_13_gram86_run0 : Option (Grid 12) := box27758_13_gram86_run0Rows.map Grid.ofRows
private theorem box27758_13_gram86_run0_eq : (box27758_13_gram85_left.bind (run row27758Orientation.signs 26 0x40a5a085a08480915091a841a45095409053a062a061a16560948541534140316540619460948493819390535391439150914091)) = box27758_13_gram86_run0 := by decide +kernel

private theorem box27758_13_gram86_run : box27758_13_gram85_left.bind (run row27758Orientation.signs 26 0x40a5a085a08480915091a841a45095409053a062a061a16560948541534140316540619460948493819390535391439150914091) = box27758_13_gram86_run0 :=
  box27758_13_gram86_run0_eq

def box27758_13_gram86 : Tree 12 := .close 26 0x40a5a085a08480915091a841a45095409053a062a061a16560948541534140316540619460948493819390535391439150914091
private theorem box27758_13_gram86_checked : box27758_13_gram86.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram85_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram86_run (by decide +kernel)

private def box27758_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram85_right.bind (run row27758Orientation.signs 32 0xa084a064a450a098a896a986a0628091a061a950a895a16586946094859365939053a06284915091a061534140316540639461946094819390535391439140919541))).map Grid.toRows)
private def box27758_13_gram87_run0 : Option (Grid 12) := box27758_13_gram87_run0Rows.map Grid.ofRows
private theorem box27758_13_gram87_run0_eq : (box27758_13_gram85_right.bind (run row27758Orientation.signs 32 0xa084a064a450a098a896a986a0628091a061a950a895a16586946094859365939053a06284915091a061534140316540639461946094819390535391439140919541)) = box27758_13_gram87_run0 := by decide +kernel

private def box27758_13_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram87_run0.bind (run row27758Orientation.signs 1 0xa084))).map Grid.toRows)
private def box27758_13_gram87_run32 : Option (Grid 12) := box27758_13_gram87_run32Rows.map Grid.ofRows
private theorem box27758_13_gram87_run32_eq : (box27758_13_gram87_run0.bind (run row27758Orientation.signs 1 0xa084)) = box27758_13_gram87_run32 := by decide +kernel

private theorem box27758_13_gram87_run : box27758_13_gram85_right.bind (run row27758Orientation.signs 33 0xa084a064a450a098a896a986a0628091a061a950a895a16586946094859365939053a06284915091a061534140316540639461946094819390535391439140919541) = box27758_13_gram87_run32 :=
  run_from_eq row27758Orientation.signs 32 1 0xa084a064a450a098a896a986a0628091a061a950a895a16586946094859365939053a06284915091a061534140316540639461946094819390535391439140919541 box27758_13_gram87_run0_eq (box27758_13_gram87_run32_eq)

def box27758_13_gram87 : Tree 12 := .close 33 0xa084a064a450a098a896a986a0628091a061a950a895a16586946094859365939053a06284915091a061534140316540639461946094819390535391439140919541
private theorem box27758_13_gram87_checked : box27758_13_gram87.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram85_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram87_run (by decide +kernel)

def box27758_13_gram85 : Tree 12 := .split 0 0x0 1 9 (103910751793311) box27758_13_gram86 box27758_13_gram87
private theorem box27758_13_gram85_checked : box27758_13_gram85.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram81_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram85_run box27758_13_gram85_left_eq box27758_13_gram85_right_eq box27758_13_gram86_checked box27758_13_gram87_checked

def box27758_13_gram81 : Tree 12 := .split 11 0xa154a495954090535341403170547591439150919541 4 6 (-64923054084601) box27758_13_gram82 box27758_13_gram85
private theorem box27758_13_gram81_checked : box27758_13_gram81.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram80_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram81_run box27758_13_gram81_left_eq box27758_13_gram81_right_eq box27758_13_gram82_checked box27758_13_gram85_checked

private def box27758_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram80_right.bind (run row27758Orientation.signs 6 0x4031a4958193439150919541))).map Grid.toRows)
private def box27758_13_gram88_run0 : Option (Grid 12) := box27758_13_gram88_run0Rows.map Grid.ofRows
private theorem box27758_13_gram88_run0_eq : (box27758_13_gram80_right.bind (run row27758Orientation.signs 6 0x4031a4958193439150919541)) = box27758_13_gram88_run0 := by decide +kernel

private theorem box27758_13_gram88_run : box27758_13_gram80_right.bind (run row27758Orientation.signs 6 0x4031a4958193439150919541) = box27758_13_gram88_run0 :=
  box27758_13_gram88_run0_eq

private def box27758_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram88_run0 0 0 4 6 (-64923054084601) false).map Grid.toRows)
private def box27758_13_gram88_left : Option (Grid 12) := box27758_13_gram88_leftRows.map Grid.ofRows
private theorem box27758_13_gram88_left_eq : splitChild? row27758Orientation.signs box27758_13_gram88_run0 0 0 4 6 (-64923054084601) false = box27758_13_gram88_left := by decide +kernel

private def box27758_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram88_run0 0 0 4 6 (-64923054084601) true).map Grid.toRows)
private def box27758_13_gram88_right : Option (Grid 12) := box27758_13_gram88_rightRows.map Grid.ofRows
private theorem box27758_13_gram88_right_eq : splitChild? row27758Orientation.signs box27758_13_gram88_run0 0 0 4 6 (-64923054084601) true = box27758_13_gram88_right := by decide +kernel

private def box27758_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram88_left.bind (run row27758Orientation.signs 2 0x65406094))).map Grid.toRows)
private def box27758_13_gram89_run0 : Option (Grid 12) := box27758_13_gram89_run0Rows.map Grid.ofRows
private theorem box27758_13_gram89_run0_eq : (box27758_13_gram88_left.bind (run row27758Orientation.signs 2 0x65406094)) = box27758_13_gram89_run0 := by decide +kernel

private theorem box27758_13_gram89_run : box27758_13_gram88_left.bind (run row27758Orientation.signs 2 0x65406094) = box27758_13_gram89_run0 :=
  box27758_13_gram89_run0_eq

private def box27758_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram89_run0 0 0 1 9 (123010612528267) false).map Grid.toRows)
private def box27758_13_gram89_left : Option (Grid 12) := box27758_13_gram89_leftRows.map Grid.ofRows
private theorem box27758_13_gram89_left_eq : splitChild? row27758Orientation.signs box27758_13_gram89_run0 0 0 1 9 (123010612528267) false = box27758_13_gram89_left := by decide +kernel

private def box27758_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram89_run0 0 0 1 9 (123010612528267) true).map Grid.toRows)
private def box27758_13_gram89_right : Option (Grid 12) := box27758_13_gram89_rightRows.map Grid.ofRows
private theorem box27758_13_gram89_right_eq : splitChild? row27758Orientation.signs box27758_13_gram89_run0 0 0 1 9 (123010612528267) true = box27758_13_gram89_right := by decide +kernel

private def box27758_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram89_left.bind (run row27758Orientation.signs 24 0x60a5a085a084a064a4508091a0616540a165609485936593a06253414031654061946094849381934391509195419031))).map Grid.toRows)
private def box27758_13_gram90_run0 : Option (Grid 12) := box27758_13_gram90_run0Rows.map Grid.ofRows
private theorem box27758_13_gram90_run0_eq : (box27758_13_gram89_left.bind (run row27758Orientation.signs 24 0x60a5a085a084a064a4508091a0616540a165609485936593a06253414031654061946094849381934391509195419031)) = box27758_13_gram90_run0 := by decide +kernel

private theorem box27758_13_gram90_run : box27758_13_gram89_left.bind (run row27758Orientation.signs 24 0x60a5a085a084a064a4508091a0616540a165609485936593a06253414031654061946094849381934391509195419031) = box27758_13_gram90_run0 :=
  box27758_13_gram90_run0_eq

def box27758_13_gram90 : Tree 12 := .close 24 0x60a5a085a084a064a4508091a0616540a165609485936593a06253414031654061946094849381934391509195419031
private theorem box27758_13_gram90_checked : box27758_13_gram90.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram89_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram90_run (by decide +kernel)

private def box27758_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram89_right.bind (run row27758Orientation.signs 25 0x85baa861a841a450a165b58485936593a062a061654153414031a495a1658694659461946094849381934391509195419031))).map Grid.toRows)
private def box27758_13_gram91_run0 : Option (Grid 12) := box27758_13_gram91_run0Rows.map Grid.ofRows
private theorem box27758_13_gram91_run0_eq : (box27758_13_gram89_right.bind (run row27758Orientation.signs 25 0x85baa861a841a450a165b58485936593a062a061654153414031a495a1658694659461946094849381934391509195419031)) = box27758_13_gram91_run0 := by decide +kernel

private theorem box27758_13_gram91_run : box27758_13_gram89_right.bind (run row27758Orientation.signs 25 0x85baa861a841a450a165b58485936593a062a061654153414031a495a1658694659461946094849381934391509195419031) = box27758_13_gram91_run0 :=
  box27758_13_gram91_run0_eq

def box27758_13_gram91 : Tree 12 := .close 25 0x85baa861a841a450a165b58485936593a062a061654153414031a495a1658694659461946094849381934391509195419031
private theorem box27758_13_gram91_checked : box27758_13_gram91.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram89_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram91_run (by decide +kernel)

def box27758_13_gram89 : Tree 12 := .split 2 0x65406094 1 9 (123010612528267) box27758_13_gram90 box27758_13_gram91
private theorem box27758_13_gram89_checked : box27758_13_gram89.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram88_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram89_run box27758_13_gram89_left_eq box27758_13_gram89_right_eq box27758_13_gram90_checked box27758_13_gram91_checked

private def box27758_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram88_right.bind (run row27758Orientation.signs 20 0xa840a061a165a0626540605380918694609461846593849390535341504140314396869463946194))).map Grid.toRows)
private def box27758_13_gram92_run0 : Option (Grid 12) := box27758_13_gram92_run0Rows.map Grid.ofRows
private theorem box27758_13_gram92_run0_eq : (box27758_13_gram88_right.bind (run row27758Orientation.signs 20 0xa840a061a165a0626540605380918694609461846593849390535341504140314396869463946194)) = box27758_13_gram92_run0 := by decide +kernel

private theorem box27758_13_gram92_run : box27758_13_gram88_right.bind (run row27758Orientation.signs 20 0xa840a061a165a0626540605380918694609461846593849390535341504140314396869463946194) = box27758_13_gram92_run0 :=
  box27758_13_gram92_run0_eq

private def box27758_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram92_run0 0 0 1 9 (123010612528267) false).map Grid.toRows)
private def box27758_13_gram92_left : Option (Grid 12) := box27758_13_gram92_leftRows.map Grid.ofRows
private theorem box27758_13_gram92_left_eq : splitChild? row27758Orientation.signs box27758_13_gram92_run0 0 0 1 9 (123010612528267) false = box27758_13_gram92_left := by decide +kernel

private def box27758_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram92_run0 0 0 1 9 (123010612528267) true).map Grid.toRows)
private def box27758_13_gram92_right : Option (Grid 12) := box27758_13_gram92_rightRows.map Grid.ofRows
private theorem box27758_13_gram92_right_eq : splitChild? row27758Orientation.signs box27758_13_gram92_run0 0 0 1 9 (123010612528267) true = box27758_13_gram92_right := by decide +kernel

private def box27758_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram92_left.bind (run row27758Orientation.signs 18 0x85a686a585936593a861a8415341a4506540869463946194849381936053439150919541))).map Grid.toRows)
private def box27758_13_gram93_run0 : Option (Grid 12) := box27758_13_gram93_run0Rows.map Grid.ofRows
private theorem box27758_13_gram93_run0_eq : (box27758_13_gram92_left.bind (run row27758Orientation.signs 18 0x85a686a585936593a861a8415341a4506540869463946194849381936053439150919541)) = box27758_13_gram93_run0 := by decide +kernel

private theorem box27758_13_gram93_run : box27758_13_gram92_left.bind (run row27758Orientation.signs 18 0x85a686a585936593a861a8415341a4506540869463946194849381936053439150919541) = box27758_13_gram93_run0 :=
  box27758_13_gram93_run0_eq

def box27758_13_gram93 : Tree 12 := .close 18 0x85a686a585936593a861a8415341a4506540869463946194849381936053439150919541
private theorem box27758_13_gram93_checked : box27758_13_gram93.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram92_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram93_run (by decide +kernel)

private def box27758_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram92_right.bind (run row27758Orientation.signs 26 0x81a6a18686a5a16561846593a861a841854165415341a45085a64396a1658694639461946184a064849381936043439150919541))).map Grid.toRows)
private def box27758_13_gram94_run0 : Option (Grid 12) := box27758_13_gram94_run0Rows.map Grid.ofRows
private theorem box27758_13_gram94_run0_eq : (box27758_13_gram92_right.bind (run row27758Orientation.signs 26 0x81a6a18686a5a16561846593a861a841854165415341a45085a64396a1658694639461946184a064849381936043439150919541)) = box27758_13_gram94_run0 := by decide +kernel

private theorem box27758_13_gram94_run : box27758_13_gram92_right.bind (run row27758Orientation.signs 26 0x81a6a18686a5a16561846593a861a841854165415341a45085a64396a1658694639461946184a064849381936043439150919541) = box27758_13_gram94_run0 :=
  box27758_13_gram94_run0_eq

def box27758_13_gram94 : Tree 12 := .close 26 0x81a6a18686a5a16561846593a861a841854165415341a45085a64396a1658694639461946184a064849381936043439150919541
private theorem box27758_13_gram94_checked : box27758_13_gram94.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram92_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram94_run (by decide +kernel)

def box27758_13_gram92 : Tree 12 := .split 20 0xa840a061a165a0626540605380918694609461846593849390535341504140314396869463946194 1 9 (123010612528267) box27758_13_gram93 box27758_13_gram94
private theorem box27758_13_gram92_checked : box27758_13_gram92.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram88_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram92_run box27758_13_gram92_left_eq box27758_13_gram92_right_eq box27758_13_gram93_checked box27758_13_gram94_checked

def box27758_13_gram88 : Tree 12 := .split 6 0x4031a4958193439150919541 4 6 (-64923054084601) box27758_13_gram89 box27758_13_gram92
private theorem box27758_13_gram88_checked : box27758_13_gram88.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram80_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram88_run box27758_13_gram88_left_eq box27758_13_gram88_right_eq box27758_13_gram89_checked box27758_13_gram92_checked

def box27758_13_gram80 : Tree 12 := .split 0 0x0 1 9 (113460682160789) box27758_13_gram81 box27758_13_gram88
private theorem box27758_13_gram80_checked : box27758_13_gram80.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram79_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram80_run box27758_13_gram80_left_eq box27758_13_gram80_right_eq box27758_13_gram81_checked box27758_13_gram88_checked

private def box27758_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram79_right.bind (run row27758Orientation.signs 1 0x9764))).map Grid.toRows)
private def box27758_13_gram95_run0 : Option (Grid 12) := box27758_13_gram95_run0Rows.map Grid.ofRows
private theorem box27758_13_gram95_run0_eq : (box27758_13_gram79_right.bind (run row27758Orientation.signs 1 0x9764)) = box27758_13_gram95_run0 := by decide +kernel

private theorem box27758_13_gram95_run : box27758_13_gram79_right.bind (run row27758Orientation.signs 1 0x9764) = box27758_13_gram95_run0 :=
  box27758_13_gram95_run0_eq

private def box27758_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram95_run0 0 0 1 9 (113460682160789) false).map Grid.toRows)
private def box27758_13_gram95_left : Option (Grid 12) := box27758_13_gram95_leftRows.map Grid.ofRows
private theorem box27758_13_gram95_left_eq : splitChild? row27758Orientation.signs box27758_13_gram95_run0 0 0 1 9 (113460682160789) false = box27758_13_gram95_left := by decide +kernel

private def box27758_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram95_run0 0 0 1 9 (113460682160789) true).map Grid.toRows)
private def box27758_13_gram95_right : Option (Grid 12) := box27758_13_gram95_rightRows.map Grid.ofRows
private theorem box27758_13_gram95_right_eq : splitChild? row27758Orientation.signs box27758_13_gram95_run0 0 0 1 9 (113460682160789) true = box27758_13_gram95_right := by decide +kernel

private def box27758_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram95_left.bind (run row27758Orientation.signs 10 0x6053609465938791534140318193439150919541))).map Grid.toRows)
private def box27758_13_gram96_run0 : Option (Grid 12) := box27758_13_gram96_run0Rows.map Grid.ofRows
private theorem box27758_13_gram96_run0_eq : (box27758_13_gram95_left.bind (run row27758Orientation.signs 10 0x6053609465938791534140318193439150919541)) = box27758_13_gram96_run0 := by decide +kernel

private theorem box27758_13_gram96_run : box27758_13_gram95_left.bind (run row27758Orientation.signs 10 0x6053609465938791534140318193439150919541) = box27758_13_gram96_run0 :=
  box27758_13_gram96_run0_eq

private def box27758_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram96_run0 0 0 4 6 (-42763526122913) false).map Grid.toRows)
private def box27758_13_gram96_left : Option (Grid 12) := box27758_13_gram96_leftRows.map Grid.ofRows
private theorem box27758_13_gram96_left_eq : splitChild? row27758Orientation.signs box27758_13_gram96_run0 0 0 4 6 (-42763526122913) false = box27758_13_gram96_left := by decide +kernel

private def box27758_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram96_run0 0 0 4 6 (-42763526122913) true).map Grid.toRows)
private def box27758_13_gram96_right : Option (Grid 12) := box27758_13_gram96_rightRows.map Grid.ofRows
private theorem box27758_13_gram96_right_eq : splitChild? row27758Orientation.signs box27758_13_gram96_run0 0 0 4 6 (-42763526122913) true = box27758_13_gram96_right := by decide +kernel

private def box27758_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram96_left.bind (run row27758Orientation.signs 4 0xa061a16565406194))).map Grid.toRows)
private def box27758_13_gram97_run0 : Option (Grid 12) := box27758_13_gram97_run0Rows.map Grid.ofRows
private theorem box27758_13_gram97_run0_eq : (box27758_13_gram96_left.bind (run row27758Orientation.signs 4 0xa061a16565406194)) = box27758_13_gram97_run0 := by decide +kernel

private theorem box27758_13_gram97_run : box27758_13_gram96_left.bind (run row27758Orientation.signs 4 0xa061a16565406194) = box27758_13_gram97_run0 :=
  box27758_13_gram97_run0_eq

private def box27758_13_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram97_run0 0 0 1 9 (103910751793311) false).map Grid.toRows)
private def box27758_13_gram97_left : Option (Grid 12) := box27758_13_gram97_leftRows.map Grid.ofRows
private theorem box27758_13_gram97_left_eq : splitChild? row27758Orientation.signs box27758_13_gram97_run0 0 0 1 9 (103910751793311) false = box27758_13_gram97_left := by decide +kernel

private def box27758_13_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_13_gram97_run0 0 0 1 9 (103910751793311) true).map Grid.toRows)
private def box27758_13_gram97_right : Option (Grid 12) := box27758_13_gram97_rightRows.map Grid.ofRows
private theorem box27758_13_gram97_right_eq : splitChild? row27758Orientation.signs box27758_13_gram97_run0 0 0 1 9 (103910751793311) true = box27758_13_gram97_right := by decide +kernel

private def box27758_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram97_left.bind (run row27758Orientation.signs 32 0x80a5a085a065a864a0648593a0628091a850a4509540654085baa896a096a98686946094b584859365939053849180915091a061a84153414031a950a450a49563946194a0648493819390536053539143915091409195419031))).map Grid.toRows)
private def box27758_13_gram98_run0 : Option (Grid 12) := box27758_13_gram98_run0Rows.map Grid.ofRows
private theorem box27758_13_gram98_run0_eq : (box27758_13_gram97_left.bind (run row27758Orientation.signs 32 0x80a5a085a065a864a0648593a0628091a850a4509540654085baa896a096a98686946094b584859365939053849180915091a061a84153414031a950a450a49563946194a0648493819390536053539143915091409195419031)) = box27758_13_gram98_run0 := by decide +kernel

private def box27758_13_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram98_run0.bind (run row27758Orientation.signs 13 0x80a5a085a065a864a0648593a0628091a850a4509540654085ba))).map Grid.toRows)
private def box27758_13_gram98_run32 : Option (Grid 12) := box27758_13_gram98_run32Rows.map Grid.ofRows
private theorem box27758_13_gram98_run32_eq : (box27758_13_gram98_run0.bind (run row27758Orientation.signs 13 0x80a5a085a065a864a0648593a0628091a850a4509540654085ba)) = box27758_13_gram98_run32 := by decide +kernel

private theorem box27758_13_gram98_run : box27758_13_gram97_left.bind (run row27758Orientation.signs 45 0x80a5a085a065a864a0648593a0628091a850a4509540654085baa896a096a98686946094b584859365939053849180915091a061a84153414031a950a450a49563946194a0648493819390536053539143915091409195419031) = box27758_13_gram98_run32 :=
  run_from_eq row27758Orientation.signs 32 13 0x80a5a085a065a864a0648593a0628091a850a4509540654085baa896a096a98686946094b584859365939053849180915091a061a84153414031a950a450a49563946194a0648493819390536053539143915091409195419031 box27758_13_gram98_run0_eq (box27758_13_gram98_run32_eq)

def box27758_13_gram98 : Tree 12 := .close 45 0x80a5a085a065a864a0648593a0628091a850a4509540654085baa896a096a98686946094b584859365939053849180915091a061a84153414031a950a450a49563946194a0648493819390536053539143915091409195419031
private theorem box27758_13_gram98_checked : box27758_13_gram98.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram97_left = true :=
  Tree.checkToFrom_close_eq box27758_13_gram98_run (by decide +kernel)

private def box27758_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram97_right.bind (run row27758Orientation.signs 17 0x85a6a8968694659385415341a950654063946094a064849381939053604343915091))).map Grid.toRows)
private def box27758_13_gram99_run0 : Option (Grid 12) := box27758_13_gram99_run0Rows.map Grid.ofRows
private theorem box27758_13_gram99_run0_eq : (box27758_13_gram97_right.bind (run row27758Orientation.signs 17 0x85a6a8968694659385415341a950654063946094a064849381939053604343915091)) = box27758_13_gram99_run0 := by decide +kernel

private theorem box27758_13_gram99_run : box27758_13_gram97_right.bind (run row27758Orientation.signs 17 0x85a6a8968694659385415341a950654063946094a064849381939053604343915091) = box27758_13_gram99_run0 :=
  box27758_13_gram99_run0_eq

def box27758_13_gram99 : Tree 12 := .close 17 0x85a6a8968694659385415341a950654063946094a064849381939053604343915091
private theorem box27758_13_gram99_checked : box27758_13_gram99.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram97_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram99_run (by decide +kernel)

def box27758_13_gram97 : Tree 12 := .split 4 0xa061a16565406194 1 9 (103910751793311) box27758_13_gram98 box27758_13_gram99
private theorem box27758_13_gram97_checked : box27758_13_gram97.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram96_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram97_run box27758_13_gram97_left_eq box27758_13_gram97_right_eq box27758_13_gram98_checked box27758_13_gram99_checked

private def box27758_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram96_right.bind (run row27758Orientation.signs 15 0x85a68694859365938493a871534165404396a16563946194609461846540))).map Grid.toRows)
private def box27758_13_gram100_run0 : Option (Grid 12) := box27758_13_gram100_run0Rows.map Grid.ofRows
private theorem box27758_13_gram100_run0_eq : (box27758_13_gram96_right.bind (run row27758Orientation.signs 15 0x85a68694859365938493a871534165404396a16563946194609461846540)) = box27758_13_gram100_run0 := by decide +kernel

private theorem box27758_13_gram100_run : box27758_13_gram96_right.bind (run row27758Orientation.signs 15 0x85a68694859365938493a871534165404396a16563946194609461846540) = box27758_13_gram100_run0 :=
  box27758_13_gram100_run0_eq

def box27758_13_gram100 : Tree 12 := .close 15 0x85a68694859365938493a871534165404396a16563946194609461846540
private theorem box27758_13_gram100_checked : box27758_13_gram100.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram96_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram100_run (by decide +kernel)

def box27758_13_gram96 : Tree 12 := .split 10 0x6053609465938791534140318193439150919541 4 6 (-42763526122913) box27758_13_gram97 box27758_13_gram100
private theorem box27758_13_gram96_checked : box27758_13_gram96.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram95_left = true :=
  Tree.checkToFrom_split_eq box27758_13_gram96_run box27758_13_gram96_left_eq box27758_13_gram96_right_eq box27758_13_gram97_checked box27758_13_gram100_checked

private def box27758_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_13_gram95_right.bind (run row27758Orientation.signs 24 0x85a68694859365938493a87195406540a165639460946184659365436043879153415041403143966394619481934391))).map Grid.toRows)
private def box27758_13_gram101_run0 : Option (Grid 12) := box27758_13_gram101_run0Rows.map Grid.ofRows
private theorem box27758_13_gram101_run0_eq : (box27758_13_gram95_right.bind (run row27758Orientation.signs 24 0x85a68694859365938493a87195406540a165639460946184659365436043879153415041403143966394619481934391)) = box27758_13_gram101_run0 := by decide +kernel

private theorem box27758_13_gram101_run : box27758_13_gram95_right.bind (run row27758Orientation.signs 24 0x85a68694859365938493a87195406540a165639460946184659365436043879153415041403143966394619481934391) = box27758_13_gram101_run0 :=
  box27758_13_gram101_run0_eq

def box27758_13_gram101 : Tree 12 := .close 24 0x85a68694859365938493a87195406540a165639460946184659365436043879153415041403143966394619481934391
private theorem box27758_13_gram101_checked : box27758_13_gram101.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram95_right = true :=
  Tree.checkToFrom_close_eq box27758_13_gram101_run (by decide +kernel)

def box27758_13_gram95 : Tree 12 := .split 1 0x9764 1 9 (113460682160789) box27758_13_gram96 box27758_13_gram101
private theorem box27758_13_gram95_checked : box27758_13_gram95.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram79_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram95_run box27758_13_gram95_left_eq box27758_13_gram95_right_eq box27758_13_gram96_checked box27758_13_gram101_checked

def box27758_13_gram79 : Tree 12 := .split 1 0x6194 4 6 (-53843290103757) box27758_13_gram80 box27758_13_gram95
private theorem box27758_13_gram79_checked : box27758_13_gram79.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram65_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram79_run box27758_13_gram79_left_eq box27758_13_gram79_right_eq box27758_13_gram80_checked box27758_13_gram95_checked

def box27758_13_gram65 : Tree 12 := .split 0 0x0 1 9 (94360821425833) box27758_13_gram66 box27758_13_gram79
theorem box27758_13_gram65_checked : box27758_13_gram65.checkToFrom row27758Orientation.signs (fun _ => false) box27758_13_gram41_right = true :=
  Tree.checkToFrom_split_eq box27758_13_gram65_run box27758_13_gram65_left_eq box27758_13_gram65_right_eq box27758_13_gram66_checked box27758_13_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

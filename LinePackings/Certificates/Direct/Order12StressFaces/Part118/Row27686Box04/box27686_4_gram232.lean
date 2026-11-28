module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram231_left.bind (run row27686Orientation.signs 6 0x9140a94140319143a4714371))).map Grid.toRows)
private def box27686_4_gram232_run0 : Option (Grid 12) := box27686_4_gram232_run0Rows.map Grid.ofRows
private theorem box27686_4_gram232_run0_eq : (box27686_4_gram231_left.bind (run row27686Orientation.signs 6 0x9140a94140319143a4714371)) = box27686_4_gram232_run0 := by decide +kernel

private theorem box27686_4_gram232_run : box27686_4_gram231_left.bind (run row27686Orientation.signs 6 0x9140a94140319143a4714371) = box27686_4_gram232_run0 :=
  box27686_4_gram232_run0_eq

private def box27686_4_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram232_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram232_left : Option (Grid 12) := box27686_4_gram232_leftRows.map Grid.ofRows
private theorem box27686_4_gram232_left_eq : splitChild? row27686Orientation.signs box27686_4_gram232_run0 0 0 1 10 (133852244287610) false = box27686_4_gram232_left := by decide +kernel

private def box27686_4_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram232_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram232_right : Option (Grid 12) := box27686_4_gram232_rightRows.map Grid.ofRows
private theorem box27686_4_gram232_right_eq : splitChild? row27686Orientation.signs box27686_4_gram232_run0 0 0 1 10 (133852244287610) true = box27686_4_gram232_right := by decide +kernel

private def box27686_4_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram232_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_4_gram233_run0 : Option (Grid 12) := box27686_4_gram233_run0Rows.map Grid.ofRows
private theorem box27686_4_gram233_run0_eq : (box27686_4_gram232_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_4_gram233_run0 := by decide +kernel

private theorem box27686_4_gram233_run : box27686_4_gram232_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_4_gram233_run0 :=
  box27686_4_gram233_run0_eq

private def box27686_4_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram233_run0 0 0 3 7 (-1048045653849) false).map Grid.toRows)
private def box27686_4_gram233_left : Option (Grid 12) := box27686_4_gram233_leftRows.map Grid.ofRows
private theorem box27686_4_gram233_left_eq : splitChild? row27686Orientation.signs box27686_4_gram233_run0 0 0 3 7 (-1048045653849) false = box27686_4_gram233_left := by decide +kernel

private def box27686_4_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram233_run0 0 0 3 7 (-1048045653849) true).map Grid.toRows)
private def box27686_4_gram233_right : Option (Grid 12) := box27686_4_gram233_rightRows.map Grid.ofRows
private theorem box27686_4_gram233_right_eq : splitChild? row27686Orientation.signs box27686_4_gram233_run0 0 0 3 7 (-1048045653849) true = box27686_4_gram233_right := by decide +kernel

private def box27686_4_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram233_left.bind (run row27686Orientation.signs 21 0x8493984084939840847184a78793849380919871a940974080739741403187a3a0739143a37143717031))).map Grid.toRows)
private def box27686_4_gram234_run0 : Option (Grid 12) := box27686_4_gram234_run0Rows.map Grid.ofRows
private theorem box27686_4_gram234_run0_eq : (box27686_4_gram233_left.bind (run row27686Orientation.signs 21 0x8493984084939840847184a78793849380919871a940974080739741403187a3a0739143a37143717031)) = box27686_4_gram234_run0 := by decide +kernel

private theorem box27686_4_gram234_run : box27686_4_gram233_left.bind (run row27686Orientation.signs 21 0x8493984084939840847184a78793849380919871a940974080739741403187a3a0739143a37143717031) = box27686_4_gram234_run0 :=
  box27686_4_gram234_run0_eq

private def box27686_4_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram234_run0 0 0 1 7 (-98422629978494) false).map Grid.toRows)
private def box27686_4_gram234_left : Option (Grid 12) := box27686_4_gram234_leftRows.map Grid.ofRows
private theorem box27686_4_gram234_left_eq : splitChild? row27686Orientation.signs box27686_4_gram234_run0 0 0 1 7 (-98422629978494) false = box27686_4_gram234_left := by decide +kernel

private def box27686_4_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram234_run0 0 0 1 7 (-98422629978494) true).map Grid.toRows)
private def box27686_4_gram234_right : Option (Grid 12) := box27686_4_gram234_rightRows.map Grid.ofRows
private theorem box27686_4_gram234_right_eq : splitChild? row27686Orientation.signs box27686_4_gram234_run0 0 0 1 7 (-98422629978494) true = box27686_4_gram234_right := by decide +kernel

private def box27686_4_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram234_left.bind (run row27686Orientation.signs 10 0x30a7a387a09487a3a983a073a471a37187417031))).map Grid.toRows)
private def box27686_4_gram235_run0 : Option (Grid 12) := box27686_4_gram235_run0Rows.map Grid.ofRows
private theorem box27686_4_gram235_run0_eq : (box27686_4_gram234_left.bind (run row27686Orientation.signs 10 0x30a7a387a09487a3a983a073a471a37187417031)) = box27686_4_gram235_run0 := by decide +kernel

private theorem box27686_4_gram235_run : box27686_4_gram234_left.bind (run row27686Orientation.signs 10 0x30a7a387a09487a3a983a073a471a37187417031) = box27686_4_gram235_run0 :=
  box27686_4_gram235_run0_eq

def box27686_4_gram235 : Tree 12 := .close 10 0x30a7a387a09487a3a983a073a471a37187417031
private theorem box27686_4_gram235_checked : box27686_4_gram235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram234_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram235_run (by decide +kernel)

private def box27686_4_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram234_right.bind (run row27686Orientation.signs 24 0xa094a0848493a9839873807380918471a0414031a490a387a0949174817497a387a38493a983a073a471a37143718741))).map Grid.toRows)
private def box27686_4_gram236_run0 : Option (Grid 12) := box27686_4_gram236_run0Rows.map Grid.ofRows
private theorem box27686_4_gram236_run0_eq : (box27686_4_gram234_right.bind (run row27686Orientation.signs 24 0xa094a0848493a9839873807380918471a0414031a490a387a0949174817497a387a38493a983a073a471a37143718741)) = box27686_4_gram236_run0 := by decide +kernel

private theorem box27686_4_gram236_run : box27686_4_gram234_right.bind (run row27686Orientation.signs 24 0xa094a0848493a9839873807380918471a0414031a490a387a0949174817497a387a38493a983a073a471a37143718741) = box27686_4_gram236_run0 :=
  box27686_4_gram236_run0_eq

def box27686_4_gram236 : Tree 12 := .close 24 0xa094a0848493a9839873807380918471a0414031a490a387a0949174817497a387a38493a983a073a471a37143718741
private theorem box27686_4_gram236_checked : box27686_4_gram236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram234_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram236_run (by decide +kernel)

def box27686_4_gram234 : Tree 12 := .split 21 0x8493984084939840847184a78793849380919871a940974080739741403187a3a0739143a37143717031 1 7 (-98422629978494) box27686_4_gram235 box27686_4_gram236
private theorem box27686_4_gram234_checked : box27686_4_gram234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram233_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram234_run box27686_4_gram234_left_eq box27686_4_gram234_right_eq box27686_4_gram235_checked box27686_4_gram236_checked

private theorem box27686_4_gram237_run : box27686_4_gram233_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram233_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram233_right

private def box27686_4_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram233_right 0 0 1 7 (-98422629978494) false).map Grid.toRows)
private def box27686_4_gram237_left : Option (Grid 12) := box27686_4_gram237_leftRows.map Grid.ofRows
private theorem box27686_4_gram237_left_eq : splitChild? row27686Orientation.signs box27686_4_gram233_right 0 0 1 7 (-98422629978494) false = box27686_4_gram237_left := by decide +kernel

private def box27686_4_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram233_right 0 0 1 7 (-98422629978494) true).map Grid.toRows)
private def box27686_4_gram237_right : Option (Grid 12) := box27686_4_gram237_rightRows.map Grid.ofRows
private theorem box27686_4_gram237_right_eq : splitChild? row27686Orientation.signs box27686_4_gram233_right 0 0 1 7 (-98422629978494) true = box27686_4_gram237_right := by decide +kernel

private def box27686_4_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram237_left.bind (run row27686Orientation.signs 19 0xa094a0848493a9839873807380919871a0414031974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_4_gram238_run0 : Option (Grid 12) := box27686_4_gram238_run0Rows.map Grid.ofRows
private theorem box27686_4_gram238_run0_eq : (box27686_4_gram237_left.bind (run row27686Orientation.signs 19 0xa094a0848493a9839873807380919871a0414031974087a3a0739143a471a371437197417031)) = box27686_4_gram238_run0 := by decide +kernel

private theorem box27686_4_gram238_run : box27686_4_gram237_left.bind (run row27686Orientation.signs 19 0xa094a0848493a9839873807380919871a0414031974087a3a0739143a471a371437197417031) = box27686_4_gram238_run0 :=
  box27686_4_gram238_run0_eq

def box27686_4_gram238 : Tree 12 := .close 19 0xa094a0848493a9839873807380919871a0414031974087a3a0739143a471a371437197417031
private theorem box27686_4_gram238_checked : box27686_4_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram237_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram238_run (by decide +kernel)

private def box27686_4_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram237_right.bind (run row27686Orientation.signs 18 0x40a8a09880a7a09487938493a983987380739871a940974087a3a073a471a37197417031))).map Grid.toRows)
private def box27686_4_gram239_run0 : Option (Grid 12) := box27686_4_gram239_run0Rows.map Grid.ofRows
private theorem box27686_4_gram239_run0_eq : (box27686_4_gram237_right.bind (run row27686Orientation.signs 18 0x40a8a09880a7a09487938493a983987380739871a940974087a3a073a471a37197417031)) = box27686_4_gram239_run0 := by decide +kernel

private theorem box27686_4_gram239_run : box27686_4_gram237_right.bind (run row27686Orientation.signs 18 0x40a8a09880a7a09487938493a983987380739871a940974087a3a073a471a37197417031) = box27686_4_gram239_run0 :=
  box27686_4_gram239_run0_eq

def box27686_4_gram239 : Tree 12 := .close 18 0x40a8a09880a7a09487938493a983987380739871a940974087a3a073a471a37197417031
private theorem box27686_4_gram239_checked : box27686_4_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram237_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram239_run (by decide +kernel)

def box27686_4_gram237 : Tree 12 := .split 0 0x0 1 7 (-98422629978494) box27686_4_gram238 box27686_4_gram239
private theorem box27686_4_gram237_checked : box27686_4_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram233_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram237_run box27686_4_gram237_left_eq box27686_4_gram237_right_eq box27686_4_gram238_checked box27686_4_gram239_checked

def box27686_4_gram233 : Tree 12 := .split 1 0xa471 3 7 (-1048045653849) box27686_4_gram234 box27686_4_gram237
private theorem box27686_4_gram233_checked : box27686_4_gram233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram232_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram233_run box27686_4_gram233_left_eq box27686_4_gram233_right_eq box27686_4_gram234_checked box27686_4_gram237_checked

private def box27686_4_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram232_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_4_gram240_run0 : Option (Grid 12) := box27686_4_gram240_run0Rows.map Grid.ofRows
private theorem box27686_4_gram240_run0_eq : (box27686_4_gram232_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_4_gram240_run0 := by decide +kernel

private theorem box27686_4_gram240_run : box27686_4_gram232_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_4_gram240_run0 :=
  box27686_4_gram240_run0_eq

private def box27686_4_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram240_run0 0 0 3 7 (-1048045653849) false).map Grid.toRows)
private def box27686_4_gram240_left : Option (Grid 12) := box27686_4_gram240_leftRows.map Grid.ofRows
private theorem box27686_4_gram240_left_eq : splitChild? row27686Orientation.signs box27686_4_gram240_run0 0 0 3 7 (-1048045653849) false = box27686_4_gram240_left := by decide +kernel

private def box27686_4_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram240_run0 0 0 3 7 (-1048045653849) true).map Grid.toRows)
private def box27686_4_gram240_right : Option (Grid 12) := box27686_4_gram240_rightRows.map Grid.ofRows
private theorem box27686_4_gram240_right_eq : splitChild? row27686Orientation.signs box27686_4_gram240_run0 0 0 3 7 (-1048045653849) true = box27686_4_gram240_right := by decide +kernel

private def box27686_4_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram240_left.bind (run row27686Orientation.signs 11 0x84a7879398719740974187a375a39143a37143717031))).map Grid.toRows)
private def box27686_4_gram241_run0 : Option (Grid 12) := box27686_4_gram241_run0Rows.map Grid.ofRows
private theorem box27686_4_gram241_run0_eq : (box27686_4_gram240_left.bind (run row27686Orientation.signs 11 0x84a7879398719740974187a375a39143a37143717031)) = box27686_4_gram241_run0 := by decide +kernel

private theorem box27686_4_gram241_run : box27686_4_gram240_left.bind (run row27686Orientation.signs 11 0x84a7879398719740974187a375a39143a37143717031) = box27686_4_gram241_run0 :=
  box27686_4_gram241_run0_eq

private def box27686_4_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram241_run0 0 0 1 7 (-98422629978494) false).map Grid.toRows)
private def box27686_4_gram241_left : Option (Grid 12) := box27686_4_gram241_leftRows.map Grid.ofRows
private theorem box27686_4_gram241_left_eq : splitChild? row27686Orientation.signs box27686_4_gram241_run0 0 0 1 7 (-98422629978494) false = box27686_4_gram241_left := by decide +kernel

private def box27686_4_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram241_run0 0 0 1 7 (-98422629978494) true).map Grid.toRows)
private def box27686_4_gram241_right : Option (Grid 12) := box27686_4_gram241_rightRows.map Grid.ofRows
private theorem box27686_4_gram241_right_eq : splitChild? row27686Orientation.signs box27686_4_gram241_run0 0 0 1 7 (-98422629978494) true = box27686_4_gram241_right := by decide +kernel

private def box27686_4_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram241_left.bind (run row27686Orientation.signs 24 0x52b6b265b573b273b781b7a8ba81b1988793b193b39898735273917332709840974087a38493807375a18471a3717031))).map Grid.toRows)
private def box27686_4_gram242_run0 : Option (Grid 12) := box27686_4_gram242_run0Rows.map Grid.ofRows
private theorem box27686_4_gram242_run0_eq : (box27686_4_gram241_left.bind (run row27686Orientation.signs 24 0x52b6b265b573b273b781b7a8ba81b1988793b193b39898735273917332709840974087a38493807375a18471a3717031)) = box27686_4_gram242_run0 := by decide +kernel

private theorem box27686_4_gram242_run : box27686_4_gram241_left.bind (run row27686Orientation.signs 24 0x52b6b265b573b273b781b7a8ba81b1988793b193b39898735273917332709840974087a38493807375a18471a3717031) = box27686_4_gram242_run0 :=
  box27686_4_gram242_run0_eq

def box27686_4_gram242 : Tree 12 := .close 24 0x52b6b265b573b273b781b7a8ba81b1988793b193b39898735273917332709840974087a38493807375a18471a3717031
private theorem box27686_4_gram242_checked : box27686_4_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram241_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram242_run (by decide +kernel)

private def box27686_4_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram241_right.bind (run row27686Orientation.signs 32 0x76a3a69376939683a6736372769196818621321086b996b861a52173a6218621961086b996b861a5a2736052a62186219610321061a5a2738273527321736052a621321061a5a27352732173a65363529731a940914063203210908398735273917321736052a051804150419740321087938493987352732173807354718741a0415031403132709840974087a38493a983807375a1a4718471a37163715371437197317031))).map Grid.toRows)
private def box27686_4_gram243_run0 : Option (Grid 12) := box27686_4_gram243_run0Rows.map Grid.ofRows
private theorem box27686_4_gram243_run0_eq : (box27686_4_gram241_right.bind (run row27686Orientation.signs 32 0x76a3a69376939683a6736372769196818621321086b996b861a52173a6218621961086b996b861a5a2736052a62186219610321061a5a2738273527321736052a621321061a5a27352732173a65363529731a940914063203210908398735273917321736052a051804150419740321087938493987352732173807354718741a0415031403132709840974087a38493a983807375a1a4718471a37163715371437197317031)) = box27686_4_gram243_run0 := by decide +kernel

private def box27686_4_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram243_run0.bind (run row27686Orientation.signs 32 0x76a3a69376939683a6736372769196818621321086b996b861a52173a6218621961086b996b861a5a2736052a62186219610321061a5a2738273527321736052a621321061a5a27352732173a65363529731a940914063203210908398735273917321736052))).map Grid.toRows)
private def box27686_4_gram243_run32 : Option (Grid 12) := box27686_4_gram243_run32Rows.map Grid.ofRows
private theorem box27686_4_gram243_run32_eq : (box27686_4_gram243_run0.bind (run row27686Orientation.signs 32 0x76a3a69376939683a6736372769196818621321086b996b861a52173a6218621961086b996b861a5a2736052a62186219610321061a5a2738273527321736052a621321061a5a27352732173a65363529731a940914063203210908398735273917321736052)) = box27686_4_gram243_run32 := by decide +kernel

private def box27686_4_gram243_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram243_run32.bind (run row27686Orientation.signs 19 0x76a3a69376939683a6736372769196818621321086b996b861a52173a6218621961086b996b8))).map Grid.toRows)
private def box27686_4_gram243_run64 : Option (Grid 12) := box27686_4_gram243_run64Rows.map Grid.ofRows
private theorem box27686_4_gram243_run64_eq : (box27686_4_gram243_run32.bind (run row27686Orientation.signs 19 0x76a3a69376939683a6736372769196818621321086b996b861a52173a6218621961086b996b8)) = box27686_4_gram243_run64 := by decide +kernel

private theorem box27686_4_gram243_run : box27686_4_gram241_right.bind (run row27686Orientation.signs 83 0x76a3a69376939683a6736372769196818621321086b996b861a52173a6218621961086b996b861a5a2736052a62186219610321061a5a2738273527321736052a621321061a5a27352732173a65363529731a940914063203210908398735273917321736052a051804150419740321087938493987352732173807354718741a0415031403132709840974087a38493a983807375a1a4718471a37163715371437197317031) = box27686_4_gram243_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x76a3a69376939683a6736372769196818621321086b996b861a52173a6218621961086b996b861a5a2736052a62186219610321061a5a2738273527321736052a621321061a5a27352732173a65363529731a940914063203210908398735273917321736052a051804150419740321087938493987352732173807354718741a0415031403132709840974087a38493a983807375a1a4718471a37163715371437197317031 box27686_4_gram243_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x76a3a69376939683a6736372769196818621321086b996b861a52173a6218621961086b996b861a5a2736052a62186219610321061a5a2738273527321736052a621321061a5a27352732173a65363529731a940914063203210908398735273917321736052 box27686_4_gram243_run32_eq (box27686_4_gram243_run64_eq))

def box27686_4_gram243 : Tree 12 := .close 83 0x76a3a69376939683a6736372769196818621321086b996b861a52173a6218621961086b996b861a5a2736052a62186219610321061a5a2738273527321736052a621321061a5a27352732173a65363529731a940914063203210908398735273917321736052a051804150419740321087938493987352732173807354718741a0415031403132709840974087a38493a983807375a1a4718471a37163715371437197317031
private theorem box27686_4_gram243_checked : box27686_4_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram241_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram243_run (by decide +kernel)

def box27686_4_gram241 : Tree 12 := .split 11 0x84a7879398719740974187a375a39143a37143717031 1 7 (-98422629978494) box27686_4_gram242 box27686_4_gram243
private theorem box27686_4_gram241_checked : box27686_4_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram240_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram241_run box27686_4_gram241_left_eq box27686_4_gram241_right_eq box27686_4_gram242_checked box27686_4_gram243_checked

private theorem box27686_4_gram244_run : box27686_4_gram240_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram240_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram240_right

private def box27686_4_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram240_right 0 0 1 7 (-98422629978494) false).map Grid.toRows)
private def box27686_4_gram244_left : Option (Grid 12) := box27686_4_gram244_leftRows.map Grid.ofRows
private theorem box27686_4_gram244_left_eq : splitChild? row27686Orientation.signs box27686_4_gram240_right 0 0 1 7 (-98422629978494) false = box27686_4_gram244_left := by decide +kernel

private def box27686_4_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram240_right 0 0 1 7 (-98422629978494) true).map Grid.toRows)
private def box27686_4_gram244_right : Option (Grid 12) := box27686_4_gram244_rightRows.map Grid.ofRows
private theorem box27686_4_gram244_right_eq : splitChild? row27686Orientation.signs box27686_4_gram240_right 0 0 1 7 (-98422629978494) true = box27686_4_gram244_right := by decide +kernel

private def box27686_4_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram244_left.bind (run row27686Orientation.signs 28 0xb783b39884a7879398739740b79497a387938493a983507380919871537140313270a940974087a3a073914375a1a471a371437197417031))).map Grid.toRows)
private def box27686_4_gram245_run0 : Option (Grid 12) := box27686_4_gram245_run0Rows.map Grid.ofRows
private theorem box27686_4_gram245_run0_eq : (box27686_4_gram244_left.bind (run row27686Orientation.signs 28 0xb783b39884a7879398739740b79497a387938493a983507380919871537140313270a940974087a3a073914375a1a471a371437197417031)) = box27686_4_gram245_run0 := by decide +kernel

private theorem box27686_4_gram245_run : box27686_4_gram244_left.bind (run row27686Orientation.signs 28 0xb783b39884a7879398739740b79497a387938493a983507380919871537140313270a940974087a3a073914375a1a471a371437197417031) = box27686_4_gram245_run0 :=
  box27686_4_gram245_run0_eq

private def box27686_4_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram245_run0 0 0 1 10 (145662115723982) false).map Grid.toRows)
private def box27686_4_gram245_left : Option (Grid 12) := box27686_4_gram245_leftRows.map Grid.ofRows
private theorem box27686_4_gram245_left_eq : splitChild? row27686Orientation.signs box27686_4_gram245_run0 0 0 1 10 (145662115723982) false = box27686_4_gram245_left := by decide +kernel

private def box27686_4_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram245_run0 0 0 1 10 (145662115723982) true).map Grid.toRows)
private def box27686_4_gram245_right : Option (Grid 12) := box27686_4_gram245_rightRows.map Grid.ofRows
private theorem box27686_4_gram245_right_eq : splitChild? row27686Orientation.signs box27686_4_gram245_run0 0 0 1 10 (145662115723982) true = box27686_4_gram245_right := by decide +kernel

private def box27686_4_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram245_left.bind (run row27686Orientation.signs 9 0xa094a08490a380a3a983a471a371a051a341))).map Grid.toRows)
private def box27686_4_gram246_run0 : Option (Grid 12) := box27686_4_gram246_run0Rows.map Grid.ofRows
private theorem box27686_4_gram246_run0_eq : (box27686_4_gram245_left.bind (run row27686Orientation.signs 9 0xa094a08490a380a3a983a471a371a051a341)) = box27686_4_gram246_run0 := by decide +kernel

private theorem box27686_4_gram246_run : box27686_4_gram245_left.bind (run row27686Orientation.signs 9 0xa094a08490a380a3a983a471a371a051a341) = box27686_4_gram246_run0 :=
  box27686_4_gram246_run0_eq

def box27686_4_gram246 : Tree 12 := .close 9 0xa094a08490a380a3a983a471a371a051a341
private theorem box27686_4_gram246_checked : box27686_4_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram245_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram246_run (by decide +kernel)

private def box27686_4_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram245_right.bind (run row27686Orientation.signs 26 0xb753b3a2b732b532b3a9b7a8b398b2659873b573ba32a341a940b265b79497a387a3a983b573a273527375a1a471a371a051a041))).map Grid.toRows)
private def box27686_4_gram247_run0 : Option (Grid 12) := box27686_4_gram247_run0Rows.map Grid.ofRows
private theorem box27686_4_gram247_run0_eq : (box27686_4_gram245_right.bind (run row27686Orientation.signs 26 0xb753b3a2b732b532b3a9b7a8b398b2659873b573ba32a341a940b265b79497a387a3a983b573a273527375a1a471a371a051a041)) = box27686_4_gram247_run0 := by decide +kernel

private theorem box27686_4_gram247_run : box27686_4_gram245_right.bind (run row27686Orientation.signs 26 0xb753b3a2b732b532b3a9b7a8b398b2659873b573ba32a341a940b265b79497a387a3a983b573a273527375a1a471a371a051a041) = box27686_4_gram247_run0 :=
  box27686_4_gram247_run0_eq

def box27686_4_gram247 : Tree 12 := .close 26 0xb753b3a2b732b532b3a9b7a8b398b2659873b573ba32a341a940b265b79497a387a3a983b573a273527375a1a471a371a051a041
private theorem box27686_4_gram247_checked : box27686_4_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram245_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram247_run (by decide +kernel)

def box27686_4_gram245 : Tree 12 := .split 28 0xb783b39884a7879398739740b79497a387938493a983507380919871537140313270a940974087a3a073914375a1a471a371437197417031 1 10 (145662115723982) box27686_4_gram246 box27686_4_gram247
private theorem box27686_4_gram245_checked : box27686_4_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram244_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram245_run box27686_4_gram245_left_eq box27686_4_gram245_right_eq box27686_4_gram246_checked box27686_4_gram247_checked

private def box27686_4_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram244_right.bind (run row27686Orientation.signs 22 0x87939873a9409840974084a787938493927321738073987140313270974087a3a073a471a371437197417031))).map Grid.toRows)
private def box27686_4_gram248_run0 : Option (Grid 12) := box27686_4_gram248_run0Rows.map Grid.ofRows
private theorem box27686_4_gram248_run0_eq : (box27686_4_gram244_right.bind (run row27686Orientation.signs 22 0x87939873a9409840974084a787938493927321738073987140313270974087a3a073a471a371437197417031)) = box27686_4_gram248_run0 := by decide +kernel

private theorem box27686_4_gram248_run : box27686_4_gram244_right.bind (run row27686Orientation.signs 22 0x87939873a9409840974084a787938493927321738073987140313270974087a3a073a471a371437197417031) = box27686_4_gram248_run0 :=
  box27686_4_gram248_run0_eq

private def box27686_4_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram248_run0 0 0 1 10 (145662115723982) false).map Grid.toRows)
private def box27686_4_gram248_left : Option (Grid 12) := box27686_4_gram248_leftRows.map Grid.ofRows
private theorem box27686_4_gram248_left_eq : splitChild? row27686Orientation.signs box27686_4_gram248_run0 0 0 1 10 (145662115723982) false = box27686_4_gram248_left := by decide +kernel

private def box27686_4_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram248_run0 0 0 1 10 (145662115723982) true).map Grid.toRows)
private def box27686_4_gram248_right : Option (Grid 12) := box27686_4_gram248_rightRows.map Grid.ofRows
private theorem box27686_4_gram248_right_eq : splitChild? row27686Orientation.signs box27686_4_gram248_run0 0 0 1 10 (145662115723982) true = box27686_4_gram248_right := by decide +kernel

private def box27686_4_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram248_left.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a341a490a940a09487a390a3a983a471a371a341a041))).map Grid.toRows)
private def box27686_4_gram249_run0 : Option (Grid 12) := box27686_4_gram249_run0Rows.map Grid.ofRows
private theorem box27686_4_gram249_run0_eq : (box27686_4_gram248_left.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a341a490a940a09487a390a3a983a471a371a341a041)) = box27686_4_gram249_run0 := by decide +kernel

private theorem box27686_4_gram249_run : box27686_4_gram248_left.bind (run row27686Orientation.signs 15 0x93a898a3a9839873a341a490a940a09487a390a3a983a471a371a341a041) = box27686_4_gram249_run0 :=
  box27686_4_gram249_run0_eq

def box27686_4_gram249 : Tree 12 := .close 15 0x93a898a3a9839873a341a490a940a09487a390a3a983a471a371a341a041
private theorem box27686_4_gram249_checked : box27686_4_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram248_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram249_run (by decide +kernel)

private def box27686_4_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram248_right.bind (run row27686Orientation.signs 32 0x76939673769296726372976276919671632192a0a940914096b861a590a3987376a2a0515031a621862161a597a387a3a27382735371a341a62161a5a67587a392a3a983a273507375a1a471a371))).map Grid.toRows)
private def box27686_4_gram250_run0 : Option (Grid 12) := box27686_4_gram250_run0Rows.map Grid.ofRows
private theorem box27686_4_gram250_run0_eq : (box27686_4_gram248_right.bind (run row27686Orientation.signs 32 0x76939673769296726372976276919671632192a0a940914096b861a590a3987376a2a0515031a621862161a597a387a3a27382735371a341a62161a5a67587a392a3a983a273507375a1a471a371)) = box27686_4_gram250_run0 := by decide +kernel

private def box27686_4_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram250_run0.bind (run row27686Orientation.signs 7 0x7693967376929672637297627691))).map Grid.toRows)
private def box27686_4_gram250_run32 : Option (Grid 12) := box27686_4_gram250_run32Rows.map Grid.ofRows
private theorem box27686_4_gram250_run32_eq : (box27686_4_gram250_run0.bind (run row27686Orientation.signs 7 0x7693967376929672637297627691)) = box27686_4_gram250_run32 := by decide +kernel

private theorem box27686_4_gram250_run : box27686_4_gram248_right.bind (run row27686Orientation.signs 39 0x76939673769296726372976276919671632192a0a940914096b861a590a3987376a2a0515031a621862161a597a387a3a27382735371a341a62161a5a67587a392a3a983a273507375a1a471a371) = box27686_4_gram250_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x76939673769296726372976276919671632192a0a940914096b861a590a3987376a2a0515031a621862161a597a387a3a27382735371a341a62161a5a67587a392a3a983a273507375a1a471a371 box27686_4_gram250_run0_eq (box27686_4_gram250_run32_eq)

def box27686_4_gram250 : Tree 12 := .close 39 0x76939673769296726372976276919671632192a0a940914096b861a590a3987376a2a0515031a621862161a597a387a3a27382735371a341a62161a5a67587a392a3a983a273507375a1a471a371
private theorem box27686_4_gram250_checked : box27686_4_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram248_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram250_run (by decide +kernel)

def box27686_4_gram248 : Tree 12 := .split 22 0x87939873a9409840974084a787938493927321738073987140313270974087a3a073a471a371437197417031 1 10 (145662115723982) box27686_4_gram249 box27686_4_gram250
private theorem box27686_4_gram248_checked : box27686_4_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram244_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram248_run box27686_4_gram248_left_eq box27686_4_gram248_right_eq box27686_4_gram249_checked box27686_4_gram250_checked

def box27686_4_gram244 : Tree 12 := .split 0 0x0 1 7 (-98422629978494) box27686_4_gram245 box27686_4_gram248
private theorem box27686_4_gram244_checked : box27686_4_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram240_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram244_run box27686_4_gram244_left_eq box27686_4_gram244_right_eq box27686_4_gram245_checked box27686_4_gram248_checked

def box27686_4_gram240 : Tree 12 := .split 1 0xa471 3 7 (-1048045653849) box27686_4_gram241 box27686_4_gram244
private theorem box27686_4_gram240_checked : box27686_4_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram232_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram240_run box27686_4_gram240_left_eq box27686_4_gram240_right_eq box27686_4_gram241_checked box27686_4_gram244_checked

def box27686_4_gram232 : Tree 12 := .split 6 0x9140a94140319143a4714371 1 10 (133852244287610) box27686_4_gram233 box27686_4_gram240
theorem box27686_4_gram232_checked : box27686_4_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram231_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram232_run box27686_4_gram232_left_eq box27686_4_gram232_right_eq box27686_4_gram233_checked box27686_4_gram240_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

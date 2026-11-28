module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.Bounds

/-! # Gram checks for row 27768 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram70_right.bind (run row27768Orientation.signs 7 0x73a1a3217642a271a25152103210))).map Grid.toRows)
private def box27768_14_gram92_run0 : Option (Grid 12) := box27768_14_gram92_run0Rows.map Grid.ofRows
private theorem box27768_14_gram92_run0_eq : (box27768_14_gram70_right.bind (run row27768Orientation.signs 7 0x73a1a3217642a271a25152103210)) = box27768_14_gram92_run0 := by decide +kernel

private theorem box27768_14_gram92_run : box27768_14_gram70_right.bind (run row27768Orientation.signs 7 0x73a1a3217642a271a25152103210) = box27768_14_gram92_run0 :=
  box27768_14_gram92_run0_eq

private def box27768_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram92_run0 0 0 0 5 (143099958150569) false).map Grid.toRows)
private def box27768_14_gram92_left : Option (Grid 12) := box27768_14_gram92_leftRows.map Grid.ofRows
private theorem box27768_14_gram92_left_eq : splitChild? row27768Orientation.signs box27768_14_gram92_run0 0 0 0 5 (143099958150569) false = box27768_14_gram92_left := by decide +kernel

private def box27768_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram92_run0 0 0 0 5 (143099958150569) true).map Grid.toRows)
private def box27768_14_gram92_right : Option (Grid 12) := box27768_14_gram92_rightRows.map Grid.ofRows
private theorem box27768_14_gram92_right_eq : splitChild? row27768Orientation.signs box27768_14_gram92_run0 0 0 0 5 (143099958150569) true = box27768_14_gram92_right := by decide +kernel

private def box27768_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram92_left.bind (run row27768Orientation.signs 7 0x63207354a0547532405143505310))).map Grid.toRows)
private def box27768_14_gram93_run0 : Option (Grid 12) := box27768_14_gram93_run0Rows.map Grid.ofRows
private theorem box27768_14_gram93_run0_eq : (box27768_14_gram92_left.bind (run row27768Orientation.signs 7 0x63207354a0547532405143505310)) = box27768_14_gram93_run0 := by decide +kernel

private theorem box27768_14_gram93_run : box27768_14_gram92_left.bind (run row27768Orientation.signs 7 0x63207354a0547532405143505310) = box27768_14_gram93_run0 :=
  box27768_14_gram93_run0_eq

private def box27768_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram93_run0 0 0 1 2 (76520715190640) false).map Grid.toRows)
private def box27768_14_gram93_left : Option (Grid 12) := box27768_14_gram93_leftRows.map Grid.ofRows
private theorem box27768_14_gram93_left_eq : splitChild? row27768Orientation.signs box27768_14_gram93_run0 0 0 1 2 (76520715190640) false = box27768_14_gram93_left := by decide +kernel

private def box27768_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram93_run0 0 0 1 2 (76520715190640) true).map Grid.toRows)
private def box27768_14_gram93_right : Option (Grid 12) := box27768_14_gram93_rightRows.map Grid.ofRows
private theorem box27768_14_gram93_right_eq : splitChild? row27768Orientation.signs box27768_14_gram93_run0 0 0 1 2 (76520715190640) true = box27768_14_gram93_right := by decide +kernel

private def box27768_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram93_left.bind (run row27768Orientation.signs 11 0x87a1872182a1823080a3a321a021a032a271a3213210))).map Grid.toRows)
private def box27768_14_gram94_run0 : Option (Grid 12) := box27768_14_gram94_run0Rows.map Grid.ofRows
private theorem box27768_14_gram94_run0_eq : (box27768_14_gram93_left.bind (run row27768Orientation.signs 11 0x87a1872182a1823080a3a321a021a032a271a3213210)) = box27768_14_gram94_run0 := by decide +kernel

private theorem box27768_14_gram94_run : box27768_14_gram93_left.bind (run row27768Orientation.signs 11 0x87a1872182a1823080a3a321a021a032a271a3213210) = box27768_14_gram94_run0 :=
  box27768_14_gram94_run0_eq

private def box27768_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram94_run0 0 0 0 5 (132061714218579) false).map Grid.toRows)
private def box27768_14_gram94_left : Option (Grid 12) := box27768_14_gram94_leftRows.map Grid.ofRows
private theorem box27768_14_gram94_left_eq : splitChild? row27768Orientation.signs box27768_14_gram94_run0 0 0 0 5 (132061714218579) false = box27768_14_gram94_left := by decide +kernel

private def box27768_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram94_run0 0 0 0 5 (132061714218579) true).map Grid.toRows)
private def box27768_14_gram94_right : Option (Grid 12) := box27768_14_gram94_rightRows.map Grid.ofRows
private theorem box27768_14_gram94_right_eq : splitChild? row27768Orientation.signs box27768_14_gram94_run0 0 0 0 5 (132061714218579) true = box27768_14_gram94_right := by decide +kernel

private def box27768_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram94_left.bind (run row27768Orientation.signs 12 0x905395409154905395409053435091509540905340515310))).map Grid.toRows)
private def box27768_14_gram95_run0 : Option (Grid 12) := box27768_14_gram95_run0Rows.map Grid.ofRows
private theorem box27768_14_gram95_run0_eq : (box27768_14_gram94_left.bind (run row27768Orientation.signs 12 0x905395409154905395409053435091509540905340515310)) = box27768_14_gram95_run0 := by decide +kernel

private theorem box27768_14_gram95_run : box27768_14_gram94_left.bind (run row27768Orientation.signs 12 0x905395409154905395409053435091509540905340515310) = box27768_14_gram95_run0 :=
  box27768_14_gram95_run0_eq

private def box27768_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram95_run0 0 0 1 2 (68563656368651) false).map Grid.toRows)
private def box27768_14_gram95_left : Option (Grid 12) := box27768_14_gram95_leftRows.map Grid.ofRows
private theorem box27768_14_gram95_left_eq : splitChild? row27768Orientation.signs box27768_14_gram95_run0 0 0 1 2 (68563656368651) false = box27768_14_gram95_left := by decide +kernel

private def box27768_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram95_run0 0 0 1 2 (68563656368651) true).map Grid.toRows)
private def box27768_14_gram95_right : Option (Grid 12) := box27768_14_gram95_rightRows.map Grid.ofRows
private theorem box27768_14_gram95_right_eq : splitChild? row27768Orientation.signs box27768_14_gram95_run0 0 0 1 2 (68563656368651) true = box27768_14_gram95_right := by decide +kernel

private def box27768_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram95_left.bind (run row27768Orientation.signs 32 0xa2838263638282a18261862186b996b863a898b682b68193b283b362983282a1b281a2718261a6218621a32186b963a898b682b67154b1938193b3429832753282a18671a271a6217621a3217321b49086b998b67154b492b0629832753287a182a18671a27176217321632196509640b264b0647154615260527532425192317321925052103210))).map Grid.toRows)
private def box27768_14_gram96_run0 : Option (Grid 12) := box27768_14_gram96_run0Rows.map Grid.ofRows
private theorem box27768_14_gram96_run0_eq : (box27768_14_gram95_left.bind (run row27768Orientation.signs 32 0xa2838263638282a18261862186b996b863a898b682b68193b283b362983282a1b281a2718261a6218621a32186b963a898b682b67154b1938193b3429832753282a18671a271a6217621a3217321b49086b998b67154b492b0629832753287a182a18671a27176217321632196509640b264b0647154615260527532425192317321925052103210)) = box27768_14_gram96_run0 := by decide +kernel

private def box27768_14_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram96_run0.bind (run row27768Orientation.signs 32 0xa2838263638282a18261862186b996b863a898b682b68193b283b362983282a1b281a2718261a6218621a32186b963a898b682b67154b1938193b3429832753282a18671a271a621))).map Grid.toRows)
private def box27768_14_gram96_run32 : Option (Grid 12) := box27768_14_gram96_run32Rows.map Grid.ofRows
private theorem box27768_14_gram96_run32_eq : (box27768_14_gram96_run0.bind (run row27768Orientation.signs 32 0xa2838263638282a18261862186b996b863a898b682b68193b283b362983282a1b281a2718261a6218621a32186b963a898b682b67154b1938193b3429832753282a18671a271a621)) = box27768_14_gram96_run32 := by decide +kernel

private def box27768_14_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram96_run32.bind (run row27768Orientation.signs 4 0xa2838263638282a1))).map Grid.toRows)
private def box27768_14_gram96_run64 : Option (Grid 12) := box27768_14_gram96_run64Rows.map Grid.ofRows
private theorem box27768_14_gram96_run64_eq : (box27768_14_gram96_run32.bind (run row27768Orientation.signs 4 0xa2838263638282a1)) = box27768_14_gram96_run64 := by decide +kernel

private theorem box27768_14_gram96_run : box27768_14_gram95_left.bind (run row27768Orientation.signs 68 0xa2838263638282a18261862186b996b863a898b682b68193b283b362983282a1b281a2718261a6218621a32186b963a898b682b67154b1938193b3429832753282a18671a271a6217621a3217321b49086b998b67154b492b0629832753287a182a18671a27176217321632196509640b264b0647154615260527532425192317321925052103210) = box27768_14_gram96_run64 :=
  run_from_eq row27768Orientation.signs 32 36 0xa2838263638282a18261862186b996b863a898b682b68193b283b362983282a1b281a2718261a6218621a32186b963a898b682b67154b1938193b3429832753282a18671a271a6217621a3217321b49086b998b67154b492b0629832753287a182a18671a27176217321632196509640b264b0647154615260527532425192317321925052103210 box27768_14_gram96_run0_eq (run_from_eq row27768Orientation.signs 32 4 0xa2838263638282a18261862186b996b863a898b682b68193b283b362983282a1b281a2718261a6218621a32186b963a898b682b67154b1938193b3429832753282a18671a271a621 box27768_14_gram96_run32_eq (box27768_14_gram96_run64_eq))

def box27768_14_gram96 : Tree 12 := .close 68 0xa2838263638282a18261862186b996b863a898b682b68193b283b362983282a1b281a2718261a6218621a32186b963a898b682b67154b1938193b3429832753282a18671a271a6217621a3217321b49086b998b67154b492b0629832753287a182a18671a27176217321632196509640b264b0647154615260527532425192317321925052103210
private theorem box27768_14_gram96_checked : box27768_14_gram96.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram95_left = true :=
  Tree.checkToFrom_close_eq box27768_14_gram96_run (by decide +kernel)

private def box27768_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram95_right.bind (run row27768Orientation.signs 32 0x32a882b6b265b593b562b362b281826186b963b998b6b193b34298328621b49086b998b682b6b296b0838273b492b162b0628621a3217321632196509640b264715492536152605298327532803282a18271a25142519231732152103210))).map Grid.toRows)
private def box27768_14_gram97_run0 : Option (Grid 12) := box27768_14_gram97_run0Rows.map Grid.ofRows
private theorem box27768_14_gram97_run0_eq : (box27768_14_gram95_right.bind (run row27768Orientation.signs 32 0x32a882b6b265b593b562b362b281826186b963b998b6b193b34298328621b49086b998b682b6b296b0838273b492b162b0628621a3217321632196509640b264715492536152605298327532803282a18271a25142519231732152103210)) = box27768_14_gram97_run0 := by decide +kernel

private def box27768_14_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram97_run0.bind (run row27768Orientation.signs 15 0x32a882b6b265b593b562b362b281826186b963b998b6b193b34298328621))).map Grid.toRows)
private def box27768_14_gram97_run32 : Option (Grid 12) := box27768_14_gram97_run32Rows.map Grid.ofRows
private theorem box27768_14_gram97_run32_eq : (box27768_14_gram97_run0.bind (run row27768Orientation.signs 15 0x32a882b6b265b593b562b362b281826186b963b998b6b193b34298328621)) = box27768_14_gram97_run32 := by decide +kernel

private theorem box27768_14_gram97_run : box27768_14_gram95_right.bind (run row27768Orientation.signs 47 0x32a882b6b265b593b562b362b281826186b963b998b6b193b34298328621b49086b998b682b6b296b0838273b492b162b0628621a3217321632196509640b264715492536152605298327532803282a18271a25142519231732152103210) = box27768_14_gram97_run32 :=
  run_from_eq row27768Orientation.signs 32 15 0x32a882b6b265b593b562b362b281826186b963b998b6b193b34298328621b49086b998b682b6b296b0838273b492b162b0628621a3217321632196509640b264715492536152605298327532803282a18271a25142519231732152103210 box27768_14_gram97_run0_eq (box27768_14_gram97_run32_eq)

def box27768_14_gram97 : Tree 12 := .close 47 0x32a882b6b265b593b562b362b281826186b963b998b6b193b34298328621b49086b998b682b6b296b0838273b492b162b0628621a3217321632196509640b264715492536152605298327532803282a18271a25142519231732152103210
private theorem box27768_14_gram97_checked : box27768_14_gram97.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram95_right = true :=
  Tree.checkToFrom_close_eq box27768_14_gram97_run (by decide +kernel)

def box27768_14_gram95 : Tree 12 := .split 12 0x905395409154905395409053435091509540905340515310 1 2 (68563656368651) box27768_14_gram96 box27768_14_gram97
private theorem box27768_14_gram95_checked : box27768_14_gram95.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram94_left = true :=
  Tree.checkToFrom_split_eq box27768_14_gram95_run box27768_14_gram95_left_eq box27768_14_gram95_right_eq box27768_14_gram96_checked box27768_14_gram97_checked

private def box27768_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram94_right.bind (run row27768Orientation.signs 12 0x954090539540905382719540a95390534051915095405310))).map Grid.toRows)
private def box27768_14_gram98_run0 : Option (Grid 12) := box27768_14_gram98_run0Rows.map Grid.ofRows
private theorem box27768_14_gram98_run0_eq : (box27768_14_gram94_right.bind (run row27768Orientation.signs 12 0x954090539540905382719540a95390534051915095405310)) = box27768_14_gram98_run0 := by decide +kernel

private theorem box27768_14_gram98_run : box27768_14_gram94_right.bind (run row27768Orientation.signs 12 0x954090539540905382719540a95390534051915095405310) = box27768_14_gram98_run0 :=
  box27768_14_gram98_run0_eq

private def box27768_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram98_run0 0 0 1 2 (68563656368651) false).map Grid.toRows)
private def box27768_14_gram98_left : Option (Grid 12) := box27768_14_gram98_leftRows.map Grid.ofRows
private theorem box27768_14_gram98_left_eq : splitChild? row27768Orientation.signs box27768_14_gram98_run0 0 0 1 2 (68563656368651) false = box27768_14_gram98_left := by decide +kernel

private def box27768_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram98_run0 0 0 1 2 (68563656368651) true).map Grid.toRows)
private def box27768_14_gram98_right : Option (Grid 12) := box27768_14_gram98_rightRows.map Grid.ofRows
private theorem box27768_14_gram98_right_eq : splitChild? row27768Orientation.signs box27768_14_gram98_run0 0 0 1 2 (68563656368651) true = box27768_14_gram98_right := by decide +kernel

private def box27768_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram98_left.bind (run row27768Orientation.signs 19 0x218682a3a38281328261a32186b998b686219650964061526052983282a1a251923152103210))).map Grid.toRows)
private def box27768_14_gram99_run0 : Option (Grid 12) := box27768_14_gram99_run0Rows.map Grid.ofRows
private theorem box27768_14_gram99_run0_eq : (box27768_14_gram98_left.bind (run row27768Orientation.signs 19 0x218682a3a38281328261a32186b998b686219650964061526052983282a1a251923152103210)) = box27768_14_gram99_run0 := by decide +kernel

private theorem box27768_14_gram99_run : box27768_14_gram98_left.bind (run row27768Orientation.signs 19 0x218682a3a38281328261a32186b998b686219650964061526052983282a1a251923152103210) = box27768_14_gram99_run0 :=
  box27768_14_gram99_run0_eq

def box27768_14_gram99 : Tree 12 := .close 19 0x218682a3a38281328261a32186b998b686219650964061526052983282a1a251923152103210
private theorem box27768_14_gram99_checked : box27768_14_gram99.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram98_left = true :=
  Tree.checkToFrom_close_eq box27768_14_gram99_run (by decide +kernel)

private def box27768_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram98_right.bind (run row27768Orientation.signs 23 0x826186b996b898b696a5983282a18671a251a621762196507154a952a152615260527532a2519231732152103210))).map Grid.toRows)
private def box27768_14_gram100_run0 : Option (Grid 12) := box27768_14_gram100_run0Rows.map Grid.ofRows
private theorem box27768_14_gram100_run0_eq : (box27768_14_gram98_right.bind (run row27768Orientation.signs 23 0x826186b996b898b696a5983282a18671a251a621762196507154a952a152615260527532a2519231732152103210)) = box27768_14_gram100_run0 := by decide +kernel

private theorem box27768_14_gram100_run : box27768_14_gram98_right.bind (run row27768Orientation.signs 23 0x826186b996b898b696a5983282a18671a251a621762196507154a952a152615260527532a2519231732152103210) = box27768_14_gram100_run0 :=
  box27768_14_gram100_run0_eq

def box27768_14_gram100 : Tree 12 := .close 23 0x826186b996b898b696a5983282a18671a251a621762196507154a952a152615260527532a2519231732152103210
private theorem box27768_14_gram100_checked : box27768_14_gram100.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram98_right = true :=
  Tree.checkToFrom_close_eq box27768_14_gram100_run (by decide +kernel)

def box27768_14_gram98 : Tree 12 := .split 12 0x954090539540905382719540a95390534051915095405310 1 2 (68563656368651) box27768_14_gram99 box27768_14_gram100
private theorem box27768_14_gram98_checked : box27768_14_gram98.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram94_right = true :=
  Tree.checkToFrom_split_eq box27768_14_gram98_run box27768_14_gram98_left_eq box27768_14_gram98_right_eq box27768_14_gram99_checked box27768_14_gram100_checked

def box27768_14_gram94 : Tree 12 := .split 11 0x87a1872182a1823080a3a321a021a032a271a3213210 0 5 (132061714218579) box27768_14_gram95 box27768_14_gram98
private theorem box27768_14_gram94_checked : box27768_14_gram94.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram93_left = true :=
  Tree.checkToFrom_split_eq box27768_14_gram94_run box27768_14_gram94_left_eq box27768_14_gram94_right_eq box27768_14_gram95_checked box27768_14_gram98_checked

private def box27768_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram93_right.bind (run row27768Orientation.signs 17 0xa97497547154753287a18721732182a18230a47580a3a321a03252a1a25152103210))).map Grid.toRows)
private def box27768_14_gram101_run0 : Option (Grid 12) := box27768_14_gram101_run0Rows.map Grid.ofRows
private theorem box27768_14_gram101_run0_eq : (box27768_14_gram93_right.bind (run row27768Orientation.signs 17 0xa97497547154753287a18721732182a18230a47580a3a321a03252a1a25152103210)) = box27768_14_gram101_run0 := by decide +kernel

private theorem box27768_14_gram101_run : box27768_14_gram93_right.bind (run row27768Orientation.signs 17 0xa97497547154753287a18721732182a18230a47580a3a321a03252a1a25152103210) = box27768_14_gram101_run0 :=
  box27768_14_gram101_run0_eq

private def box27768_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram101_run0 0 0 0 5 (132061714218579) false).map Grid.toRows)
private def box27768_14_gram101_left : Option (Grid 12) := box27768_14_gram101_leftRows.map Grid.ofRows
private theorem box27768_14_gram101_left_eq : splitChild? row27768Orientation.signs box27768_14_gram101_run0 0 0 0 5 (132061714218579) false = box27768_14_gram101_left := by decide +kernel

private def box27768_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram101_run0 0 0 0 5 (132061714218579) true).map Grid.toRows)
private def box27768_14_gram101_right : Option (Grid 12) := box27768_14_gram101_rightRows.map Grid.ofRows
private theorem box27768_14_gram101_right_eq : splitChild? row27768Orientation.signs box27768_14_gram101_run0 0 0 0 5 (132061714218579) true = box27768_14_gram101_right := by decide +kernel

private def box27768_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram101_left.bind (run row27768Orientation.signs 13 0x9053954071549053753295409053615240519150954053105210))).map Grid.toRows)
private def box27768_14_gram102_run0 : Option (Grid 12) := box27768_14_gram102_run0Rows.map Grid.ofRows
private theorem box27768_14_gram102_run0_eq : (box27768_14_gram101_left.bind (run row27768Orientation.signs 13 0x9053954071549053753295409053615240519150954053105210)) = box27768_14_gram102_run0 := by decide +kernel

private theorem box27768_14_gram102_run : box27768_14_gram101_left.bind (run row27768Orientation.signs 13 0x9053954071549053753295409053615240519150954053105210) = box27768_14_gram102_run0 :=
  box27768_14_gram102_run0_eq

private def box27768_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram102_run0 0 0 1 2 (84477774012628) false).map Grid.toRows)
private def box27768_14_gram102_left : Option (Grid 12) := box27768_14_gram102_leftRows.map Grid.ofRows
private theorem box27768_14_gram102_left_eq : splitChild? row27768Orientation.signs box27768_14_gram102_run0 0 0 1 2 (84477774012628) false = box27768_14_gram102_left := by decide +kernel

private def box27768_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram102_run0 0 0 1 2 (84477774012628) true).map Grid.toRows)
private def box27768_14_gram102_right : Option (Grid 12) := box27768_14_gram102_rightRows.map Grid.ofRows
private theorem box27768_14_gram102_right_eq : splitChild? row27768Orientation.signs box27768_14_gram102_run0 0 0 1 2 (84477774012628) true = box27768_14_gram102_right := by decide +kernel

private def box27768_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram102_left.bind (run row27768Orientation.signs 32 0x52b6b593b283b3428261b49086b9b0a898b682b6b29680a3b492b062983282a18671a3214321a02196509640a120a065b264a65392536352615260526042a25142519231a6217621a321a02152103210))).map Grid.toRows)
private def box27768_14_gram103_run0 : Option (Grid 12) := box27768_14_gram103_run0Rows.map Grid.ofRows
private theorem box27768_14_gram103_run0_eq : (box27768_14_gram102_left.bind (run row27768Orientation.signs 32 0x52b6b593b283b3428261b49086b9b0a898b682b6b29680a3b492b062983282a18671a3214321a02196509640a120a065b264a65392536352615260526042a25142519231a6217621a321a02152103210)) = box27768_14_gram103_run0 := by decide +kernel

private def box27768_14_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram103_run0.bind (run row27768Orientation.signs 8 0x52b6b593b283b3428261b49086b9b0a8))).map Grid.toRows)
private def box27768_14_gram103_run32 : Option (Grid 12) := box27768_14_gram103_run32Rows.map Grid.ofRows
private theorem box27768_14_gram103_run32_eq : (box27768_14_gram103_run0.bind (run row27768Orientation.signs 8 0x52b6b593b283b3428261b49086b9b0a8)) = box27768_14_gram103_run32 := by decide +kernel

private theorem box27768_14_gram103_run : box27768_14_gram102_left.bind (run row27768Orientation.signs 40 0x52b6b593b283b3428261b49086b9b0a898b682b6b29680a3b492b062983282a18671a3214321a02196509640a120a065b264a65392536352615260526042a25142519231a6217621a321a02152103210) = box27768_14_gram103_run32 :=
  run_from_eq row27768Orientation.signs 32 8 0x52b6b593b283b3428261b49086b9b0a898b682b6b29680a3b492b062983282a18671a3214321a02196509640a120a065b264a65392536352615260526042a25142519231a6217621a321a02152103210 box27768_14_gram103_run0_eq (box27768_14_gram103_run32_eq)

def box27768_14_gram103 : Tree 12 := .close 40 0x52b6b593b283b3428261b49086b9b0a898b682b6b29680a3b492b062983282a18671a3214321a02196509640a120a065b264a65392536352615260526042a25142519231a6217621a321a02152103210
private theorem box27768_14_gram103_checked : box27768_14_gram103.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram102_left = true :=
  Tree.checkToFrom_close_eq box27768_14_gram103_run (by decide +kernel)

private def box27768_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram102_right.bind (run row27768Orientation.signs 32 0x63b996b8b39898b698a596a5a974a95497548573a653753287a186718571a621762173216321965071a5a475a1756352615260526042753287a14251732152103210))).map Grid.toRows)
private def box27768_14_gram104_run0 : Option (Grid 12) := box27768_14_gram104_run0Rows.map Grid.ofRows
private theorem box27768_14_gram104_run0_eq : (box27768_14_gram102_right.bind (run row27768Orientation.signs 32 0x63b996b8b39898b698a596a5a974a95497548573a653753287a186718571a621762173216321965071a5a475a1756352615260526042753287a14251732152103210)) = box27768_14_gram104_run0 := by decide +kernel

private def box27768_14_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram104_run0.bind (run row27768Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27768_14_gram104_run32 : Option (Grid 12) := box27768_14_gram104_run32Rows.map Grid.ofRows
private theorem box27768_14_gram104_run32_eq : (box27768_14_gram104_run0.bind (run row27768Orientation.signs 1 0x63b9)) = box27768_14_gram104_run32 := by decide +kernel

private theorem box27768_14_gram104_run : box27768_14_gram102_right.bind (run row27768Orientation.signs 33 0x63b996b8b39898b698a596a5a974a95497548573a653753287a186718571a621762173216321965071a5a475a1756352615260526042753287a14251732152103210) = box27768_14_gram104_run32 :=
  run_from_eq row27768Orientation.signs 32 1 0x63b996b8b39898b698a596a5a974a95497548573a653753287a186718571a621762173216321965071a5a475a1756352615260526042753287a14251732152103210 box27768_14_gram104_run0_eq (box27768_14_gram104_run32_eq)

def box27768_14_gram104 : Tree 12 := .close 33 0x63b996b8b39898b698a596a5a974a95497548573a653753287a186718571a621762173216321965071a5a475a1756352615260526042753287a14251732152103210
private theorem box27768_14_gram104_checked : box27768_14_gram104.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram102_right = true :=
  Tree.checkToFrom_close_eq box27768_14_gram104_run (by decide +kernel)

def box27768_14_gram102 : Tree 12 := .split 13 0x9053954071549053753295409053615240519150954053105210 1 2 (84477774012628) box27768_14_gram103 box27768_14_gram104
private theorem box27768_14_gram102_checked : box27768_14_gram102.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram101_left = true :=
  Tree.checkToFrom_split_eq box27768_14_gram102_run box27768_14_gram102_left_eq box27768_14_gram102_right_eq box27768_14_gram103_checked box27768_14_gram104_checked

private def box27768_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram101_right.bind (run row27768Orientation.signs 32 0x816261528132613282a152a18261a25186b963b996b8b39898b698a596a5a675a175a974a95497548573753287a175a186718571a621762173219650954071a5a475a175905363526152605260427532425140517321954053105210))).map Grid.toRows)
private def box27768_14_gram105_run0 : Option (Grid 12) := box27768_14_gram105_run0Rows.map Grid.ofRows
private theorem box27768_14_gram105_run0_eq : (box27768_14_gram101_right.bind (run row27768Orientation.signs 32 0x816261528132613282a152a18261a25186b963b996b8b39898b698a596a5a675a175a974a95497548573753287a175a186718571a621762173219650954071a5a475a175905363526152605260427532425140517321954053105210)) = box27768_14_gram105_run0 := by decide +kernel

private def box27768_14_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram105_run0.bind (run row27768Orientation.signs 14 0x816261528132613282a152a18261a25186b963b996b8b39898b698a5))).map Grid.toRows)
private def box27768_14_gram105_run32 : Option (Grid 12) := box27768_14_gram105_run32Rows.map Grid.ofRows
private theorem box27768_14_gram105_run32_eq : (box27768_14_gram105_run0.bind (run row27768Orientation.signs 14 0x816261528132613282a152a18261a25186b963b996b8b39898b698a5)) = box27768_14_gram105_run32 := by decide +kernel

private theorem box27768_14_gram105_run : box27768_14_gram101_right.bind (run row27768Orientation.signs 46 0x816261528132613282a152a18261a25186b963b996b8b39898b698a596a5a675a175a974a95497548573753287a175a186718571a621762173219650954071a5a475a175905363526152605260427532425140517321954053105210) = box27768_14_gram105_run32 :=
  run_from_eq row27768Orientation.signs 32 14 0x816261528132613282a152a18261a25186b963b996b8b39898b698a596a5a675a175a974a95497548573753287a175a186718571a621762173219650954071a5a475a175905363526152605260427532425140517321954053105210 box27768_14_gram105_run0_eq (box27768_14_gram105_run32_eq)

def box27768_14_gram105 : Tree 12 := .close 46 0x816261528132613282a152a18261a25186b963b996b8b39898b698a596a5a675a175a974a95497548573753287a175a186718571a621762173219650954071a5a475a175905363526152605260427532425140517321954053105210
private theorem box27768_14_gram105_checked : box27768_14_gram105.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram101_right = true :=
  Tree.checkToFrom_close_eq box27768_14_gram105_run (by decide +kernel)

def box27768_14_gram101 : Tree 12 := .split 17 0xa97497547154753287a18721732182a18230a47580a3a321a03252a1a25152103210 0 5 (132061714218579) box27768_14_gram102 box27768_14_gram105
private theorem box27768_14_gram101_checked : box27768_14_gram101.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram93_right = true :=
  Tree.checkToFrom_split_eq box27768_14_gram101_run box27768_14_gram101_left_eq box27768_14_gram101_right_eq box27768_14_gram102_checked box27768_14_gram105_checked

def box27768_14_gram93 : Tree 12 := .split 7 0x63207354a0547532405143505310 1 2 (76520715190640) box27768_14_gram94 box27768_14_gram101
private theorem box27768_14_gram93_checked : box27768_14_gram93.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram92_left = true :=
  Tree.checkToFrom_split_eq box27768_14_gram93_run box27768_14_gram93_left_eq box27768_14_gram93_right_eq box27768_14_gram94_checked box27768_14_gram101_checked

private def box27768_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram92_right.bind (run row27768Orientation.signs 32 0x8562826161508640821086b952a996b898b684a550946084a9548593925390538043605298a084a04390965092508640954053104310a095a4755094a95490538043a95260526042753252a1534184314031a02184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a153414031a02184a092a043909540a12053104310a0955094a97480a39053843282a15341403182a0439095404310a095a975a4755094a9549754a35480a39043753253414031a0214390a9409540a095a475a35473549043a0427532a0325341732143904310a9749754905373a2a452a2514251405175214350954053105210))).map Grid.toRows)
private def box27768_14_gram106_run0 : Option (Grid 12) := box27768_14_gram106_run0Rows.map Grid.ofRows
private theorem box27768_14_gram106_run0_eq : (box27768_14_gram92_right.bind (run row27768Orientation.signs 32 0x8562826161508640821086b952a996b898b684a550946084a9548593925390538043605298a084a04390965092508640954053104310a095a4755094a95490538043a95260526042753252a1534184314031a02184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a153414031a02184a092a043909540a12053104310a0955094a97480a39053843282a15341403182a0439095404310a095a975a4755094a9549754a35480a39043753253414031a0214390a9409540a095a475a35473549043a0427532a0325341732143904310a9749754905373a2a452a2514251405175214350954053105210)) = box27768_14_gram106_run0 := by decide +kernel

private def box27768_14_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram106_run0.bind (run row27768Orientation.signs 32 0x8562826161508640821086b952a996b898b684a550946084a9548593925390538043605298a084a04390965092508640954053104310a095a4755094a95490538043a95260526042753252a1534184314031a02184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a153414031a02184a092a043909540a12053104310a0955094a97480a39053843282a15341403182a0439095404310a095a975a4755094a9549754a35480a39043))).map Grid.toRows)
private def box27768_14_gram106_run32 : Option (Grid 12) := box27768_14_gram106_run32Rows.map Grid.ofRows
private theorem box27768_14_gram106_run32_eq : (box27768_14_gram106_run0.bind (run row27768Orientation.signs 32 0x8562826161508640821086b952a996b898b684a550946084a9548593925390538043605298a084a04390965092508640954053104310a095a4755094a95490538043a95260526042753252a1534184314031a02184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a153414031a02184a092a043909540a12053104310a0955094a97480a39053843282a15341403182a0439095404310a095a975a4755094a9549754a35480a39043)) = box27768_14_gram106_run32 := by decide +kernel

private def box27768_14_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram106_run32.bind (run row27768Orientation.signs 32 0x8562826161508640821086b952a996b898b684a550946084a9548593925390538043605298a084a04390965092508640954053104310a095a4755094a95490538043a95260526042753252a1534184314031a02184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a1))).map Grid.toRows)
private def box27768_14_gram106_run64 : Option (Grid 12) := box27768_14_gram106_run64Rows.map Grid.ofRows
private theorem box27768_14_gram106_run64_eq : (box27768_14_gram106_run32.bind (run row27768Orientation.signs 32 0x8562826161508640821086b952a996b898b684a550946084a9548593925390538043605298a084a04390965092508640954053104310a095a4755094a95490538043a95260526042753252a1534184314031a02184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a1)) = box27768_14_gram106_run64 := by decide +kernel

private def box27768_14_gram106_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram106_run64.bind (run row27768Orientation.signs 27 0x8562826161508640821086b952a996b898b684a550946084a9548593925390538043605298a084a04390965092508640954053104310))).map Grid.toRows)
private def box27768_14_gram106_run96 : Option (Grid 12) := box27768_14_gram106_run96Rows.map Grid.ofRows
private theorem box27768_14_gram106_run96_eq : (box27768_14_gram106_run64.bind (run row27768Orientation.signs 27 0x8562826161508640821086b952a996b898b684a550946084a9548593925390538043605298a084a04390965092508640954053104310)) = box27768_14_gram106_run96 := by decide +kernel

private theorem box27768_14_gram106_run : box27768_14_gram92_right.bind (run row27768Orientation.signs 123 0x8562826161508640821086b952a996b898b684a550946084a9548593925390538043605298a084a04390965092508640954053104310a095a4755094a95490538043a95260526042753252a1534184314031a02184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a153414031a02184a092a043909540a12053104310a0955094a97480a39053843282a15341403182a0439095404310a095a975a4755094a9549754a35480a39043753253414031a0214390a9409540a095a475a35473549043a0427532a0325341732143904310a9749754905373a2a452a2514251405175214350954053105210) = box27768_14_gram106_run96 :=
  run_from_eq row27768Orientation.signs 32 91 0x8562826161508640821086b952a996b898b684a550946084a9548593925390538043605298a084a04390965092508640954053104310a095a4755094a95490538043a95260526042753252a1534184314031a02184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a153414031a02184a092a043909540a12053104310a0955094a97480a39053843282a15341403182a0439095404310a095a975a4755094a9549754a35480a39043753253414031a0214390a9409540a095a475a35473549043a0427532a0325341732143904310a9749754905373a2a452a2514251405175214350954053105210 box27768_14_gram106_run0_eq (run_from_eq row27768Orientation.signs 32 59 0x8562826161508640821086b952a996b898b684a550946084a9548593925390538043605298a084a04390965092508640954053104310a095a4755094a95490538043a95260526042753252a1534184314031a02184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a153414031a02184a092a043909540a12053104310a0955094a97480a39053843282a15341403182a0439095404310a095a975a4755094a9549754a35480a39043 box27768_14_gram106_run32_eq (run_from_eq row27768Orientation.signs 32 27 0x8562826161508640821086b952a996b898b684a550946084a9548593925390538043605298a084a04390965092508640954053104310a095a4755094a95490538043a95260526042753252a1534184314031a02184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a1 box27768_14_gram106_run64_eq (box27768_14_gram106_run96_eq)))

def box27768_14_gram106 : Tree 12 := .close 123 0x8562826161508640821086b952a996b898b684a550946084a9548593925390538043605298a084a04390965092508640954053104310a095a4755094a95490538043a95260526042753252a1534184314031a02184a092a042a043909540a12053104310a210a0955094a954425390538043a95252a153414031a02184a092a043909540a12053104310a0955094a97480a39053843282a15341403182a0439095404310a095a975a4755094a9549754a35480a39043753253414031a0214390a9409540a095a475a35473549043a0427532a0325341732143904310a9749754905373a2a452a2514251405175214350954053105210
private theorem box27768_14_gram106_checked : box27768_14_gram106.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram92_right = true :=
  Tree.checkToFrom_close_eq box27768_14_gram106_run (by decide +kernel)

def box27768_14_gram92 : Tree 12 := .split 7 0x73a1a3217642a271a25152103210 0 5 (143099958150569) box27768_14_gram93 box27768_14_gram106
theorem box27768_14_gram92_checked : box27768_14_gram92.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram70_right = true :=
  Tree.checkToFrom_split_eq box27768_14_gram92_run box27768_14_gram92_left_eq box27768_14_gram92_right_eq box27768_14_gram93_checked box27768_14_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

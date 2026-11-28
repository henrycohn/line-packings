module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram237_right.bind (run row27686Orientation.signs 9 0x403143719541327043a7a4715471a3717031))).map Grid.toRows)
private def box27686_6_gram261_run0 : Option (Grid 12) := box27686_6_gram261_run0Rows.map Grid.ofRows
private theorem box27686_6_gram261_run0_eq : (box27686_6_gram237_right.bind (run row27686Orientation.signs 9 0x403143719541327043a7a4715471a3717031)) = box27686_6_gram261_run0 := by decide +kernel

private theorem box27686_6_gram261_run : box27686_6_gram237_right.bind (run row27686Orientation.signs 9 0x403143719541327043a7a4715471a3717031) = box27686_6_gram261_run0 :=
  box27686_6_gram261_run0_eq

private def box27686_6_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram261_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram261_left : Option (Grid 12) := box27686_6_gram261_leftRows.map Grid.ofRows
private theorem box27686_6_gram261_left_eq : splitChild? row27686Orientation.signs box27686_6_gram261_run0 0 0 1 10 (134486167441727) false = box27686_6_gram261_left := by decide +kernel

private def box27686_6_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram261_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram261_right : Option (Grid 12) := box27686_6_gram261_rightRows.map Grid.ofRows
private theorem box27686_6_gram261_right_eq : splitChild? row27686Orientation.signs box27686_6_gram261_run0 0 0 1 10 (134486167441727) true = box27686_6_gram261_right := by decide +kernel

private def box27686_6_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram261_left.bind (run row27686Orientation.signs 4 0x75a1a471a9412130))).map Grid.toRows)
private def box27686_6_gram262_run0 : Option (Grid 12) := box27686_6_gram262_run0Rows.map Grid.ofRows
private theorem box27686_6_gram262_run0_eq : (box27686_6_gram261_left.bind (run row27686Orientation.signs 4 0x75a1a471a9412130)) = box27686_6_gram262_run0 := by decide +kernel

private theorem box27686_6_gram262_run : box27686_6_gram261_left.bind (run row27686Orientation.signs 4 0x75a1a471a9412130) = box27686_6_gram262_run0 :=
  box27686_6_gram262_run0_eq

private def box27686_6_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram262_run0 0 0 3 7 (-219439702473) false).map Grid.toRows)
private def box27686_6_gram262_left : Option (Grid 12) := box27686_6_gram262_leftRows.map Grid.ofRows
private theorem box27686_6_gram262_left_eq : splitChild? row27686Orientation.signs box27686_6_gram262_run0 0 0 3 7 (-219439702473) false = box27686_6_gram262_left := by decide +kernel

private def box27686_6_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram262_run0 0 0 3 7 (-219439702473) true).map Grid.toRows)
private def box27686_6_gram262_right : Option (Grid 12) := box27686_6_gram262_rightRows.map Grid.ofRows
private theorem box27686_6_gram262_right_eq : splitChild? row27686Orientation.signs box27686_6_gram262_run0 0 0 3 7 (-219439702473) true = box27686_6_gram262_right := by decide +kernel

private def box27686_6_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram262_left.bind (run row27686Orientation.signs 32 0x637161a576536371a621213061a5a273a621321061a5a2732173a6212130321061a5a2732173a6212130321021303210a27321736152914021306320321052732173537140312130321087a375a32173a07360727032a37143717031))).map Grid.toRows)
private def box27686_6_gram263_run0 : Option (Grid 12) := box27686_6_gram263_run0Rows.map Grid.ofRows
private theorem box27686_6_gram263_run0_eq : (box27686_6_gram262_left.bind (run row27686Orientation.signs 32 0x637161a576536371a621213061a5a273a621321061a5a2732173a6212130321061a5a2732173a6212130321021303210a27321736152914021306320321052732173537140312130321087a375a32173a07360727032a37143717031)) = box27686_6_gram263_run0 := by decide +kernel

private def box27686_6_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram263_run0.bind (run row27686Orientation.signs 14 0x637161a576536371a621213061a5a273a621321061a5a2732173a621))).map Grid.toRows)
private def box27686_6_gram263_run32 : Option (Grid 12) := box27686_6_gram263_run32Rows.map Grid.ofRows
private theorem box27686_6_gram263_run32_eq : (box27686_6_gram263_run0.bind (run row27686Orientation.signs 14 0x637161a576536371a621213061a5a273a621321061a5a2732173a621)) = box27686_6_gram263_run32 := by decide +kernel

private theorem box27686_6_gram263_run : box27686_6_gram262_left.bind (run row27686Orientation.signs 46 0x637161a576536371a621213061a5a273a621321061a5a2732173a6212130321061a5a2732173a6212130321021303210a27321736152914021306320321052732173537140312130321087a375a32173a07360727032a37143717031) = box27686_6_gram263_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x637161a576536371a621213061a5a273a621321061a5a2732173a6212130321061a5a2732173a6212130321021303210a27321736152914021306320321052732173537140312130321087a375a32173a07360727032a37143717031 box27686_6_gram263_run0_eq (box27686_6_gram263_run32_eq)

private def box27686_6_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram263_run32 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram263_left : Option (Grid 12) := box27686_6_gram263_leftRows.map Grid.ofRows
private theorem box27686_6_gram263_left_eq : splitChild? row27686Orientation.signs box27686_6_gram263_run32 0 0 1 7 (-75657216299185) false = box27686_6_gram263_left := by decide +kernel

private def box27686_6_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram263_run32 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram263_right : Option (Grid 12) := box27686_6_gram263_rightRows.map Grid.ofRows
private theorem box27686_6_gram263_right_eq : splitChild? row27686Orientation.signs box27686_6_gram263_run32 0 0 1 7 (-75657216299185) true = box27686_6_gram263_right := by decide +kernel

private def box27686_6_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram263_left.bind (run row27686Orientation.signs 32 0x21636182637281327691968182619741862186b996b886a561a5917482a3978398738573827381739871857153719741a62121309610321061a597a387a375a3a983a273217398539543914375a185715471a37153714371a6216021a940))).map Grid.toRows)
private def box27686_6_gram264_run0 : Option (Grid 12) := box27686_6_gram264_run0Rows.map Grid.ofRows
private theorem box27686_6_gram264_run0_eq : (box27686_6_gram263_left.bind (run row27686Orientation.signs 32 0x21636182637281327691968182619741862186b996b886a561a5917482a3978398738573827381739871857153719741a62121309610321061a597a387a375a3a983a273217398539543914375a185715471a37153714371a6216021a940)) = box27686_6_gram264_run0 := by decide +kernel

private def box27686_6_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram264_run0.bind (run row27686Orientation.signs 15 0x21636182637281327691968182619741862186b996b886a561a5917482a3))).map Grid.toRows)
private def box27686_6_gram264_run32 : Option (Grid 12) := box27686_6_gram264_run32Rows.map Grid.ofRows
private theorem box27686_6_gram264_run32_eq : (box27686_6_gram264_run0.bind (run row27686Orientation.signs 15 0x21636182637281327691968182619741862186b996b886a561a5917482a3)) = box27686_6_gram264_run32 := by decide +kernel

private theorem box27686_6_gram264_run : box27686_6_gram263_left.bind (run row27686Orientation.signs 47 0x21636182637281327691968182619741862186b996b886a561a5917482a3978398738573827381739871857153719741a62121309610321061a597a387a375a3a983a273217398539543914375a185715471a37153714371a6216021a940) = box27686_6_gram264_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x21636182637281327691968182619741862186b996b886a561a5917482a3978398738573827381739871857153719741a62121309610321061a597a387a375a3a983a273217398539543914375a185715471a37153714371a6216021a940 box27686_6_gram264_run0_eq (box27686_6_gram264_run32_eq)

def box27686_6_gram264 : Tree 12 := .close 47 0x21636182637281327691968182619741862186b996b886a561a5917482a3978398738573827381739871857153719741a62121309610321061a597a387a375a3a983a273217398539543914375a185715471a37153714371a6216021a940
private theorem box27686_6_gram264_checked : box27686_6_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram263_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram264_run (by decide +kernel)

private def box27686_6_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram263_right.bind (run row27686Orientation.signs 32 0x816281328261321086b996b898b686a561a582a38573a2738273987196718571537197419731a62176212130321087a375a3a27321737653914375a1a37143716321))).map Grid.toRows)
private def box27686_6_gram265_run0 : Option (Grid 12) := box27686_6_gram265_run0Rows.map Grid.ofRows
private theorem box27686_6_gram265_run0_eq : (box27686_6_gram263_right.bind (run row27686Orientation.signs 32 0x816281328261321086b996b898b686a561a582a38573a2738273987196718571537197419731a62176212130321087a375a3a27321737653914375a1a37143716321)) = box27686_6_gram265_run0 := by decide +kernel

private def box27686_6_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram265_run0.bind (run row27686Orientation.signs 1 0x8162))).map Grid.toRows)
private def box27686_6_gram265_run32 : Option (Grid 12) := box27686_6_gram265_run32Rows.map Grid.ofRows
private theorem box27686_6_gram265_run32_eq : (box27686_6_gram265_run0.bind (run row27686Orientation.signs 1 0x8162)) = box27686_6_gram265_run32 := by decide +kernel

private theorem box27686_6_gram265_run : box27686_6_gram263_right.bind (run row27686Orientation.signs 33 0x816281328261321086b996b898b686a561a582a38573a2738273987196718571537197419731a62176212130321087a375a3a27321737653914375a1a37143716321) = box27686_6_gram265_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x816281328261321086b996b898b686a561a582a38573a2738273987196718571537197419731a62176212130321087a375a3a27321737653914375a1a37143716321 box27686_6_gram265_run0_eq (box27686_6_gram265_run32_eq)

def box27686_6_gram265 : Tree 12 := .close 33 0x816281328261321086b996b898b686a561a582a38573a2738273987196718571537197419731a62176212130321087a375a3a27321737653914375a1a37143716321
private theorem box27686_6_gram265_checked : box27686_6_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram263_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram265_run (by decide +kernel)

def box27686_6_gram263 : Tree 12 := .split 46 0x637161a576536371a621213061a5a273a621321061a5a2732173a6212130321061a5a2732173a6212130321021303210a27321736152914021306320321052732173537140312130321087a375a32173a07360727032a37143717031 1 7 (-75657216299185) box27686_6_gram264 box27686_6_gram265
private theorem box27686_6_gram263_checked : box27686_6_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram262_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram263_run box27686_6_gram263_left_eq box27686_6_gram263_right_eq box27686_6_gram264_checked box27686_6_gram265_checked

private def box27686_6_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram262_right.bind (run row27686Orientation.signs 11 0x21732130321021732130321021733210213032102173))).map Grid.toRows)
private def box27686_6_gram266_run0 : Option (Grid 12) := box27686_6_gram266_run0Rows.map Grid.ofRows
private theorem box27686_6_gram266_run0_eq : (box27686_6_gram262_right.bind (run row27686Orientation.signs 11 0x21732130321021732130321021733210213032102173)) = box27686_6_gram266_run0 := by decide +kernel

private theorem box27686_6_gram266_run : box27686_6_gram262_right.bind (run row27686Orientation.signs 11 0x21732130321021732130321021733210213032102173) = box27686_6_gram266_run0 :=
  box27686_6_gram266_run0_eq

private def box27686_6_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram266_run0 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram266_left : Option (Grid 12) := box27686_6_gram266_leftRows.map Grid.ofRows
private theorem box27686_6_gram266_left_eq : splitChild? row27686Orientation.signs box27686_6_gram266_run0 0 0 1 7 (-75657216299185) false = box27686_6_gram266_left := by decide +kernel

private def box27686_6_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram266_run0 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram266_right : Option (Grid 12) := box27686_6_gram266_rightRows.map Grid.ofRows
private theorem box27686_6_gram266_right_eq : splitChild? row27686Orientation.signs box27686_6_gram266_run0 0 0 1 7 (-75657216299185) true = box27686_6_gram266_right := by decide +kernel

private def box27686_6_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram266_left.bind (run row27686Orientation.signs 32 0x763276919681967197318621321086b963b996b8b39861a5917498a3a9839783827391738173217396a18741a6218621a9409840321061a5917490a38493a9839783a2738273817321738073a65376536352809198718471537197314031a9408430321087a375a380a352732173a07380739143637275a1a471a3715371437170313210))).map Grid.toRows)
private def box27686_6_gram267_run0 : Option (Grid 12) := box27686_6_gram267_run0Rows.map Grid.ofRows
private theorem box27686_6_gram267_run0_eq : (box27686_6_gram266_left.bind (run row27686Orientation.signs 32 0x763276919681967197318621321086b963b996b8b39861a5917498a3a9839783827391738173217396a18741a6218621a9409840321061a5917490a38493a9839783a2738273817321738073a65376536352809198718471537197314031a9408430321087a375a380a352732173a07380739143637275a1a471a3715371437170313210)) = box27686_6_gram267_run0 := by decide +kernel

private def box27686_6_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram267_run0.bind (run row27686Orientation.signs 32 0x763276919681967197318621321086b963b996b8b39861a5917498a3a9839783827391738173217396a18741a6218621a9409840321061a5917490a38493a9839783a273))).map Grid.toRows)
private def box27686_6_gram267_run32 : Option (Grid 12) := box27686_6_gram267_run32Rows.map Grid.ofRows
private theorem box27686_6_gram267_run32_eq : (box27686_6_gram267_run0.bind (run row27686Orientation.signs 32 0x763276919681967197318621321086b963b996b8b39861a5917498a3a9839783827391738173217396a18741a6218621a9409840321061a5917490a38493a9839783a273)) = box27686_6_gram267_run32 := by decide +kernel

private def box27686_6_gram267_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram267_run32.bind (run row27686Orientation.signs 2 0x76327691))).map Grid.toRows)
private def box27686_6_gram267_run64 : Option (Grid 12) := box27686_6_gram267_run64Rows.map Grid.ofRows
private theorem box27686_6_gram267_run64_eq : (box27686_6_gram267_run32.bind (run row27686Orientation.signs 2 0x76327691)) = box27686_6_gram267_run64 := by decide +kernel

private theorem box27686_6_gram267_run : box27686_6_gram266_left.bind (run row27686Orientation.signs 66 0x763276919681967197318621321086b963b996b8b39861a5917498a3a9839783827391738173217396a18741a6218621a9409840321061a5917490a38493a9839783a2738273817321738073a65376536352809198718471537197314031a9408430321087a375a380a352732173a07380739143637275a1a471a3715371437170313210) = box27686_6_gram267_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x763276919681967197318621321086b963b996b8b39861a5917498a3a9839783827391738173217396a18741a6218621a9409840321061a5917490a38493a9839783a2738273817321738073a65376536352809198718471537197314031a9408430321087a375a380a352732173a07380739143637275a1a471a3715371437170313210 box27686_6_gram267_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x763276919681967197318621321086b963b996b8b39861a5917498a3a9839783827391738173217396a18741a6218621a9409840321061a5917490a38493a9839783a273 box27686_6_gram267_run32_eq (box27686_6_gram267_run64_eq))

def box27686_6_gram267 : Tree 12 := .close 66 0x763276919681967197318621321086b963b996b8b39861a5917498a3a9839783827391738173217396a18741a6218621a9409840321061a5917490a38493a9839783a2738273817321738073a65376536352809198718471537197314031a9408430321087a375a380a352732173a07380739143637275a1a471a3715371437170313210
private theorem box27686_6_gram267_checked : box27686_6_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram266_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram267_run (by decide +kernel)

private def box27686_6_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram266_right.bind (run row27686Orientation.signs 32 0x91749173976176219140961096b861a5a621862198402130321061a582a390a38493a98397838473a2738273817321738073a653765363526052809198715371973150314031a9402130321087a375a352732173a07350739143637287a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_6_gram268_run0 : Option (Grid 12) := box27686_6_gram268_run0Rows.map Grid.ofRows
private theorem box27686_6_gram268_run0_eq : (box27686_6_gram266_right.bind (run row27686Orientation.signs 32 0x91749173976176219140961096b861a5a621862198402130321061a582a390a38493a98397838473a2738273817321738073a653765363526052809198715371973150314031a9402130321087a375a352732173a07350739143637287a175a1a471a371537143717031)) = box27686_6_gram268_run0 := by decide +kernel

private def box27686_6_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram268_run0.bind (run row27686Orientation.signs 21 0x91749173976176219140961096b861a5a621862198402130321061a582a390a38493a98397838473a273))).map Grid.toRows)
private def box27686_6_gram268_run32 : Option (Grid 12) := box27686_6_gram268_run32Rows.map Grid.ofRows
private theorem box27686_6_gram268_run32_eq : (box27686_6_gram268_run0.bind (run row27686Orientation.signs 21 0x91749173976176219140961096b861a5a621862198402130321061a582a390a38493a98397838473a273)) = box27686_6_gram268_run32 := by decide +kernel

private theorem box27686_6_gram268_run : box27686_6_gram266_right.bind (run row27686Orientation.signs 53 0x91749173976176219140961096b861a5a621862198402130321061a582a390a38493a98397838473a2738273817321738073a653765363526052809198715371973150314031a9402130321087a375a352732173a07350739143637287a175a1a471a371537143717031) = box27686_6_gram268_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x91749173976176219140961096b861a5a621862198402130321061a582a390a38493a98397838473a2738273817321738073a653765363526052809198715371973150314031a9402130321087a375a352732173a07350739143637287a175a1a471a371537143717031 box27686_6_gram268_run0_eq (box27686_6_gram268_run32_eq)

def box27686_6_gram268 : Tree 12 := .close 53 0x91749173976176219140961096b861a5a621862198402130321061a582a390a38493a98397838473a2738273817321738073a653765363526052809198715371973150314031a9402130321087a375a352732173a07350739143637287a175a1a471a371537143717031
private theorem box27686_6_gram268_checked : box27686_6_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram266_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram268_run (by decide +kernel)

def box27686_6_gram266 : Tree 12 := .split 11 0x21732130321021732130321021733210213032102173 1 7 (-75657216299185) box27686_6_gram267 box27686_6_gram268
private theorem box27686_6_gram266_checked : box27686_6_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram262_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram266_run box27686_6_gram266_left_eq box27686_6_gram266_right_eq box27686_6_gram267_checked box27686_6_gram268_checked

def box27686_6_gram262 : Tree 12 := .split 4 0x75a1a471a9412130 3 7 (-219439702473) box27686_6_gram263 box27686_6_gram266
private theorem box27686_6_gram262_checked : box27686_6_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram261_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram262_run box27686_6_gram262_left_eq box27686_6_gram262_right_eq box27686_6_gram263_checked box27686_6_gram266_checked

private def box27686_6_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram261_right.bind (run row27686Orientation.signs 15 0x321021732130321021732130321021735371a341213087a175a1a471a941))).map Grid.toRows)
private def box27686_6_gram269_run0 : Option (Grid 12) := box27686_6_gram269_run0Rows.map Grid.ofRows
private theorem box27686_6_gram269_run0_eq : (box27686_6_gram261_right.bind (run row27686Orientation.signs 15 0x321021732130321021732130321021735371a341213087a175a1a471a941)) = box27686_6_gram269_run0 := by decide +kernel

private theorem box27686_6_gram269_run : box27686_6_gram261_right.bind (run row27686Orientation.signs 15 0x321021732130321021732130321021735371a341213087a175a1a471a941) = box27686_6_gram269_run0 :=
  box27686_6_gram269_run0_eq

private def box27686_6_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram269_run0 0 0 3 7 (-219439702473) false).map Grid.toRows)
private def box27686_6_gram269_left : Option (Grid 12) := box27686_6_gram269_leftRows.map Grid.ofRows
private theorem box27686_6_gram269_left_eq : splitChild? row27686Orientation.signs box27686_6_gram269_run0 0 0 3 7 (-219439702473) false = box27686_6_gram269_left := by decide +kernel

private def box27686_6_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram269_run0 0 0 3 7 (-219439702473) true).map Grid.toRows)
private def box27686_6_gram269_right : Option (Grid 12) := box27686_6_gram269_rightRows.map Grid.ofRows
private theorem box27686_6_gram269_right_eq : splitChild? row27686Orientation.signs box27686_6_gram269_run0 0 0 3 7 (-219439702473) true = box27686_6_gram269_right := by decide +kernel

private def box27686_6_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram269_left.bind (run row27686Orientation.signs 32 0x61a582732173763270328261a621862163212130321061a5a2736371a6212130321061a5a2738273217376a2a621321061a5a2732173a621914021303210a27321736152403121306320321087a375a3527321739143a37153714371))).map Grid.toRows)
private def box27686_6_gram270_run0 : Option (Grid 12) := box27686_6_gram270_run0Rows.map Grid.ofRows
private theorem box27686_6_gram270_run0_eq : (box27686_6_gram269_left.bind (run row27686Orientation.signs 32 0x61a582732173763270328261a621862163212130321061a5a2736371a6212130321061a5a2738273217376a2a621321061a5a2732173a621914021303210a27321736152403121306320321087a375a3527321739143a37153714371)) = box27686_6_gram270_run0 := by decide +kernel

private def box27686_6_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram270_run0.bind (run row27686Orientation.signs 14 0x61a582732173763270328261a621862163212130321061a5a2736371))).map Grid.toRows)
private def box27686_6_gram270_run32 : Option (Grid 12) := box27686_6_gram270_run32Rows.map Grid.ofRows
private theorem box27686_6_gram270_run32_eq : (box27686_6_gram270_run0.bind (run row27686Orientation.signs 14 0x61a582732173763270328261a621862163212130321061a5a2736371)) = box27686_6_gram270_run32 := by decide +kernel

private theorem box27686_6_gram270_run : box27686_6_gram269_left.bind (run row27686Orientation.signs 46 0x61a582732173763270328261a621862163212130321061a5a2736371a6212130321061a5a2738273217376a2a621321061a5a2732173a621914021303210a27321736152403121306320321087a375a3527321739143a37153714371) = box27686_6_gram270_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x61a582732173763270328261a621862163212130321061a5a2736371a6212130321061a5a2738273217376a2a621321061a5a2732173a621914021303210a27321736152403121306320321087a375a3527321739143a37153714371 box27686_6_gram270_run0_eq (box27686_6_gram270_run32_eq)

private def box27686_6_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram270_run32 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram270_left : Option (Grid 12) := box27686_6_gram270_leftRows.map Grid.ofRows
private theorem box27686_6_gram270_left_eq : splitChild? row27686Orientation.signs box27686_6_gram270_run32 0 0 1 7 (-75657216299185) false = box27686_6_gram270_left := by decide +kernel

private def box27686_6_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram270_run32 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram270_right : Option (Grid 12) := box27686_6_gram270_rightRows.map Grid.ofRows
private theorem box27686_6_gram270_right_eq : splitChild? row27686Orientation.signs box27686_6_gram270_run32 0 0 1 7 (-75657216299185) true = box27686_6_gram270_right := by decide +kernel

private def box27686_6_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram270_left.bind (run row27686Orientation.signs 32 0x86919681986186b996b898b69671862176219840914061a584938273807376a280918471826197414031a62198402130321087a384938473a273807398539543914385715471a37143717031))).map Grid.toRows)
private def box27686_6_gram271_run0 : Option (Grid 12) := box27686_6_gram271_run0Rows.map Grid.ofRows
private theorem box27686_6_gram271_run0_eq : (box27686_6_gram270_left.bind (run row27686Orientation.signs 32 0x86919681986186b996b898b69671862176219840914061a584938273807376a280918471826197414031a62198402130321087a384938473a273807398539543914385715471a37143717031)) = box27686_6_gram271_run0 := by decide +kernel

private def box27686_6_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram271_run0.bind (run row27686Orientation.signs 6 0x86919681986186b996b898b6))).map Grid.toRows)
private def box27686_6_gram271_run32 : Option (Grid 12) := box27686_6_gram271_run32Rows.map Grid.ofRows
private theorem box27686_6_gram271_run32_eq : (box27686_6_gram271_run0.bind (run row27686Orientation.signs 6 0x86919681986186b996b898b6)) = box27686_6_gram271_run32 := by decide +kernel

private theorem box27686_6_gram271_run : box27686_6_gram270_left.bind (run row27686Orientation.signs 38 0x86919681986186b996b898b69671862176219840914061a584938273807376a280918471826197414031a62198402130321087a384938473a273807398539543914385715471a37143717031) = box27686_6_gram271_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86919681986186b996b898b69671862176219840914061a584938273807376a280918471826197414031a62198402130321087a384938473a273807398539543914385715471a37143717031 box27686_6_gram271_run0_eq (box27686_6_gram271_run32_eq)

def box27686_6_gram271 : Tree 12 := .close 38 0x86919681986186b996b898b69671862176219840914061a584938273807376a280918471826197414031a62198402130321087a384938473a273807398539543914385715471a37143717031
private theorem box27686_6_gram271_checked : box27686_6_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram270_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram271_run (by decide +kernel)

private def box27686_6_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram270_right.bind (run row27686Orientation.signs 32 0x716276919761974176219140961061a5a693a983217363729671403176216021a9402130321098b6637575a32173a07391439671a471a371537143719741973170318621762121303210))).map Grid.toRows)
private def box27686_6_gram272_run0 : Option (Grid 12) := box27686_6_gram272_run0Rows.map Grid.ofRows
private theorem box27686_6_gram272_run0_eq : (box27686_6_gram270_right.bind (run row27686Orientation.signs 32 0x716276919761974176219140961061a5a693a983217363729671403176216021a9402130321098b6637575a32173a07391439671a471a371537143719741973170318621762121303210)) = box27686_6_gram272_run0 := by decide +kernel

private def box27686_6_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram272_run0.bind (run row27686Orientation.signs 5 0x71627691976197417621))).map Grid.toRows)
private def box27686_6_gram272_run32 : Option (Grid 12) := box27686_6_gram272_run32Rows.map Grid.ofRows
private theorem box27686_6_gram272_run32_eq : (box27686_6_gram272_run0.bind (run row27686Orientation.signs 5 0x71627691976197417621)) = box27686_6_gram272_run32 := by decide +kernel

private theorem box27686_6_gram272_run : box27686_6_gram270_right.bind (run row27686Orientation.signs 37 0x716276919761974176219140961061a5a693a983217363729671403176216021a9402130321098b6637575a32173a07391439671a471a371537143719741973170318621762121303210) = box27686_6_gram272_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x716276919761974176219140961061a5a693a983217363729671403176216021a9402130321098b6637575a32173a07391439671a471a371537143719741973170318621762121303210 box27686_6_gram272_run0_eq (box27686_6_gram272_run32_eq)

def box27686_6_gram272 : Tree 12 := .close 37 0x716276919761974176219140961061a5a693a983217363729671403176216021a9402130321098b6637575a32173a07391439671a471a371537143719741973170318621762121303210
private theorem box27686_6_gram272_checked : box27686_6_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram270_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram272_run (by decide +kernel)

def box27686_6_gram270 : Tree 12 := .split 46 0x61a582732173763270328261a621862163212130321061a5a2736371a6212130321061a5a2738273217376a2a621321061a5a2732173a621914021303210a27321736152403121306320321087a375a3527321739143a37153714371 1 7 (-75657216299185) box27686_6_gram271 box27686_6_gram272
private theorem box27686_6_gram270_checked : box27686_6_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram269_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram270_run box27686_6_gram270_left_eq box27686_6_gram270_right_eq box27686_6_gram271_checked box27686_6_gram272_checked

private def box27686_6_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram269_right.bind (run row27686Orientation.signs 30 0x61a5a62161a5a273a6212130321061a52173a62121303210a2732173213032102173213032102173213032102173615221306320321087a352732173))).map Grid.toRows)
private def box27686_6_gram273_run0 : Option (Grid 12) := box27686_6_gram273_run0Rows.map Grid.ofRows
private theorem box27686_6_gram273_run0_eq : (box27686_6_gram269_right.bind (run row27686Orientation.signs 30 0x61a5a62161a5a273a6212130321061a52173a62121303210a2732173213032102173213032102173213032102173615221306320321087a352732173)) = box27686_6_gram273_run0 := by decide +kernel

private theorem box27686_6_gram273_run : box27686_6_gram269_right.bind (run row27686Orientation.signs 30 0x61a5a62161a5a273a6212130321061a52173a62121303210a2732173213032102173213032102173213032102173615221306320321087a352732173) = box27686_6_gram273_run0 :=
  box27686_6_gram273_run0_eq

private def box27686_6_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram273_run0 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram273_left : Option (Grid 12) := box27686_6_gram273_leftRows.map Grid.ofRows
private theorem box27686_6_gram273_left_eq : splitChild? row27686Orientation.signs box27686_6_gram273_run0 0 0 1 7 (-75657216299185) false = box27686_6_gram273_left := by decide +kernel

private def box27686_6_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram273_run0 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram273_right : Option (Grid 12) := box27686_6_gram273_rightRows.map Grid.ofRows
private theorem box27686_6_gram273_right_eq : splitChild? row27686Orientation.signs box27686_6_gram273_run0 0 0 1 7 (-75657216299185) true = box27686_6_gram273_right := by decide +kernel

private def box27686_6_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram273_left.bind (run row27686Orientation.signs 32 0xa965957497a395a3a693a983a653a38282616321a94086b963b996b8b39898b68621984086b984a798b68732809196716371826186217621984086b998b661a52173809196718261a62186217621321086b998b661a58273217396718261a62186217621321061a58493a273827321738261a62186219840321061a58493a2738273217376a28091a0519741a621984097409140321061a584938473a2732173807350314031a621321061a587a32173a07350739853954391438571a4715471a371537143717031a621))).map Grid.toRows)
private def box27686_6_gram274_run0 : Option (Grid 12) := box27686_6_gram274_run0Rows.map Grid.ofRows
private theorem box27686_6_gram274_run0_eq : (box27686_6_gram273_left.bind (run row27686Orientation.signs 32 0xa965957497a395a3a693a983a653a38282616321a94086b963b996b8b39898b68621984086b984a798b68732809196716371826186217621984086b998b661a52173809196718261a62186217621321086b998b661a58273217396718261a62186217621321061a58493a273827321738261a62186219840321061a58493a2738273217376a28091a0519741a621984097409140321061a584938473a2732173807350314031a621321061a587a32173a07350739853954391438571a4715471a371537143717031a621)) = box27686_6_gram274_run0 := by decide +kernel

private def box27686_6_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram274_run0.bind (run row27686Orientation.signs 32 0xa965957497a395a3a693a983a653a38282616321a94086b963b996b8b39898b68621984086b984a798b68732809196716371826186217621984086b998b661a52173809196718261a62186217621321086b998b661a58273217396718261a62186217621321061a58493a273827321738261a62186219840321061a58493a2738273217376a28091a051))).map Grid.toRows)
private def box27686_6_gram274_run32 : Option (Grid 12) := box27686_6_gram274_run32Rows.map Grid.ofRows
private theorem box27686_6_gram274_run32_eq : (box27686_6_gram274_run0.bind (run row27686Orientation.signs 32 0xa965957497a395a3a693a983a653a38282616321a94086b963b996b8b39898b68621984086b984a798b68732809196716371826186217621984086b998b661a52173809196718261a62186217621321086b998b661a58273217396718261a62186217621321061a58493a273827321738261a62186219840321061a58493a2738273217376a28091a051)) = box27686_6_gram274_run32 := by decide +kernel

private def box27686_6_gram274_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram274_run32.bind (run row27686Orientation.signs 32 0xa965957497a395a3a693a983a653a38282616321a94086b963b996b8b39898b68621984086b984a798b68732809196716371826186217621984086b998b661a52173809196718261a621))).map Grid.toRows)
private def box27686_6_gram274_run64 : Option (Grid 12) := box27686_6_gram274_run64Rows.map Grid.ofRows
private theorem box27686_6_gram274_run64_eq : (box27686_6_gram274_run32.bind (run row27686Orientation.signs 32 0xa965957497a395a3a693a983a653a38282616321a94086b963b996b8b39898b68621984086b984a798b68732809196716371826186217621984086b998b661a52173809196718261a621)) = box27686_6_gram274_run64 := by decide +kernel

private def box27686_6_gram274_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram274_run64.bind (run row27686Orientation.signs 5 0xa965957497a395a3a693))).map Grid.toRows)
private def box27686_6_gram274_run96 : Option (Grid 12) := box27686_6_gram274_run96Rows.map Grid.ofRows
private theorem box27686_6_gram274_run96_eq : (box27686_6_gram274_run64.bind (run row27686Orientation.signs 5 0xa965957497a395a3a693)) = box27686_6_gram274_run96 := by decide +kernel

private theorem box27686_6_gram274_run : box27686_6_gram273_left.bind (run row27686Orientation.signs 101 0xa965957497a395a3a693a983a653a38282616321a94086b963b996b8b39898b68621984086b984a798b68732809196716371826186217621984086b998b661a52173809196718261a62186217621321086b998b661a58273217396718261a62186217621321061a58493a273827321738261a62186219840321061a58493a2738273217376a28091a0519741a621984097409140321061a584938473a2732173807350314031a621321061a587a32173a07350739853954391438571a4715471a371537143717031a621) = box27686_6_gram274_run96 :=
  run_from_eq row27686Orientation.signs 32 69 0xa965957497a395a3a693a983a653a38282616321a94086b963b996b8b39898b68621984086b984a798b68732809196716371826186217621984086b998b661a52173809196718261a62186217621321086b998b661a58273217396718261a62186217621321061a58493a273827321738261a62186219840321061a58493a2738273217376a28091a0519741a621984097409140321061a584938473a2732173807350314031a621321061a587a32173a07350739853954391438571a4715471a371537143717031a621 box27686_6_gram274_run0_eq (run_from_eq row27686Orientation.signs 32 37 0xa965957497a395a3a693a983a653a38282616321a94086b963b996b8b39898b68621984086b984a798b68732809196716371826186217621984086b998b661a52173809196718261a62186217621321086b998b661a58273217396718261a62186217621321061a58493a273827321738261a62186219840321061a58493a2738273217376a28091a051 box27686_6_gram274_run32_eq (run_from_eq row27686Orientation.signs 32 5 0xa965957497a395a3a693a983a653a38282616321a94086b963b996b8b39898b68621984086b984a798b68732809196716371826186217621984086b998b661a52173809196718261a621 box27686_6_gram274_run64_eq (box27686_6_gram274_run96_eq)))

def box27686_6_gram274 : Tree 12 := .close 101 0xa965957497a395a3a693a983a653a38282616321a94086b963b996b8b39898b68621984086b984a798b68732809196716371826186217621984086b998b661a52173809196718261a62186217621321086b998b661a58273217396718261a62186217621321061a58493a273827321738261a62186219840321061a58493a2738273217376a28091a0519741a621984097409140321061a584938473a2732173807350314031a621321061a587a32173a07350739853954391438571a4715471a371537143717031a621
private theorem box27686_6_gram274_checked : box27686_6_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram273_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram274_run (by decide +kernel)

private def box27686_6_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram273_right.bind (run row27686Orientation.signs 32 0x63b8b39898b686a563a5a693a9838573a3828732967182616321a9402130321086b998b661a5a27396716371a0519731a62186217621984091402130321061a584938473a27382732173807350739853954350314031a6212130321061a587a38573a2732173914376a287a175a1a4715471a371537143717031a621))).map Grid.toRows)
private def box27686_6_gram275_run0 : Option (Grid 12) := box27686_6_gram275_run0Rows.map Grid.ofRows
private theorem box27686_6_gram275_run0_eq : (box27686_6_gram273_right.bind (run row27686Orientation.signs 32 0x63b8b39898b686a563a5a693a9838573a3828732967182616321a9402130321086b998b661a5a27396716371a0519731a62186217621984091402130321061a584938473a27382732173807350739853954350314031a6212130321061a587a38573a2732173914376a287a175a1a4715471a371537143717031a621)) = box27686_6_gram275_run0 := by decide +kernel

private def box27686_6_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram275_run0.bind (run row27686Orientation.signs 30 0x63b8b39898b686a563a5a693a9838573a3828732967182616321a9402130321086b998b661a5a27396716371a0519731a62186217621984091402130))).map Grid.toRows)
private def box27686_6_gram275_run32 : Option (Grid 12) := box27686_6_gram275_run32Rows.map Grid.ofRows
private theorem box27686_6_gram275_run32_eq : (box27686_6_gram275_run0.bind (run row27686Orientation.signs 30 0x63b8b39898b686a563a5a693a9838573a3828732967182616321a9402130321086b998b661a5a27396716371a0519731a62186217621984091402130)) = box27686_6_gram275_run32 := by decide +kernel

private theorem box27686_6_gram275_run : box27686_6_gram273_right.bind (run row27686Orientation.signs 62 0x63b8b39898b686a563a5a693a9838573a3828732967182616321a9402130321086b998b661a5a27396716371a0519731a62186217621984091402130321061a584938473a27382732173807350739853954350314031a6212130321061a587a38573a2732173914376a287a175a1a4715471a371537143717031a621) = box27686_6_gram275_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x63b8b39898b686a563a5a693a9838573a3828732967182616321a9402130321086b998b661a5a27396716371a0519731a62186217621984091402130321061a584938473a27382732173807350739853954350314031a6212130321061a587a38573a2732173914376a287a175a1a4715471a371537143717031a621 box27686_6_gram275_run0_eq (box27686_6_gram275_run32_eq)

def box27686_6_gram275 : Tree 12 := .close 62 0x63b8b39898b686a563a5a693a9838573a3828732967182616321a9402130321086b998b661a5a27396716371a0519731a62186217621984091402130321061a584938473a27382732173807350739853954350314031a6212130321061a587a38573a2732173914376a287a175a1a4715471a371537143717031a621
private theorem box27686_6_gram275_checked : box27686_6_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram273_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram275_run (by decide +kernel)

def box27686_6_gram273 : Tree 12 := .split 30 0x61a5a62161a5a273a6212130321061a52173a62121303210a2732173213032102173213032102173213032102173615221306320321087a352732173 1 7 (-75657216299185) box27686_6_gram274 box27686_6_gram275
private theorem box27686_6_gram273_checked : box27686_6_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram269_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram273_run box27686_6_gram273_left_eq box27686_6_gram273_right_eq box27686_6_gram274_checked box27686_6_gram275_checked

def box27686_6_gram269 : Tree 12 := .split 15 0x321021732130321021732130321021735371a341213087a175a1a471a941 3 7 (-219439702473) box27686_6_gram270 box27686_6_gram273
private theorem box27686_6_gram269_checked : box27686_6_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram261_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram269_run box27686_6_gram269_left_eq box27686_6_gram269_right_eq box27686_6_gram270_checked box27686_6_gram273_checked

def box27686_6_gram261 : Tree 12 := .split 9 0x403143719541327043a7a4715471a3717031 1 10 (134486167441727) box27686_6_gram262 box27686_6_gram269
theorem box27686_6_gram261_checked : box27686_6_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram237_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram261_run box27686_6_gram261_left_eq box27686_6_gram261_right_eq box27686_6_gram262_checked box27686_6_gram269_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

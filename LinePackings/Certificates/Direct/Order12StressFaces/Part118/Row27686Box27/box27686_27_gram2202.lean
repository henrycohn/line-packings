module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram2202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2201_left.bind (run row27686Orientation.signs 6 0x3210217375a154a121303210))).map Grid.toRows)
private def box27686_27_gram2202_run0 : Option (Grid 12) := box27686_27_gram2202_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2202_run0_eq : (box27686_27_gram2201_left.bind (run row27686Orientation.signs 6 0x3210217375a154a121303210)) = box27686_27_gram2202_run0 := by decide +kernel

private theorem box27686_27_gram2202_run : box27686_27_gram2201_left.bind (run row27686Orientation.signs 6 0x3210217375a154a121303210) = box27686_27_gram2202_run0 :=
  box27686_27_gram2202_run0_eq

private def box27686_27_gram2202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2202_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram2202_left : Option (Grid 12) := box27686_27_gram2202_leftRows.map Grid.ofRows
private theorem box27686_27_gram2202_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2202_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram2202_left := by decide +kernel

private def box27686_27_gram2202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2202_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram2202_right : Option (Grid 12) := box27686_27_gram2202_rightRows.map Grid.ofRows
private theorem box27686_27_gram2202_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2202_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram2202_right := by decide +kernel

private def box27686_27_gram2203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2202_left.bind (run row27686Orientation.signs 26 0x61757621617576212173321021733210217387a1321061a52173a653765363525371321043a787a35273217375a1a471a3715371))).map Grid.toRows)
private def box27686_27_gram2203_run0 : Option (Grid 12) := box27686_27_gram2203_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2203_run0_eq : (box27686_27_gram2202_left.bind (run row27686Orientation.signs 26 0x61757621617576212173321021733210217387a1321061a52173a653765363525371321043a787a35273217375a1a471a3715371)) = box27686_27_gram2203_run0 := by decide +kernel

private theorem box27686_27_gram2203_run : box27686_27_gram2202_left.bind (run row27686Orientation.signs 26 0x61757621617576212173321021733210217387a1321061a52173a653765363525371321043a787a35273217375a1a471a3715371) = box27686_27_gram2203_run0 :=
  box27686_27_gram2203_run0_eq

private def box27686_27_gram2203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2203_run0 0 0 3 7 (49972887551607) false).map Grid.toRows)
private def box27686_27_gram2203_left : Option (Grid 12) := box27686_27_gram2203_leftRows.map Grid.ofRows
private theorem box27686_27_gram2203_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2203_run0 0 0 3 7 (49972887551607) false = box27686_27_gram2203_left := by decide +kernel

private def box27686_27_gram2203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2203_run0 0 0 3 7 (49972887551607) true).map Grid.toRows)
private def box27686_27_gram2203_right : Option (Grid 12) := box27686_27_gram2203_rightRows.map Grid.ofRows
private theorem box27686_27_gram2203_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2203_run0 0 0 3 7 (49972887551607) true = box27686_27_gram2203_right := by decide +kernel

private def box27686_27_gram2204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2203_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996b898b661a58273217382a19671a621862176219840321084a76175a273827381732173807387a1973176219140321081732173914390434031321043a787a32173a37143717031))).map Grid.toRows)
private def box27686_27_gram2204_run0 : Option (Grid 12) := box27686_27_gram2204_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2204_run0_eq : (box27686_27_gram2203_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762186b996b898b661a58273217382a19671a621862176219840321084a76175a273827381732173807387a1973176219140321081732173914390434031321043a787a32173a37143717031)) = box27686_27_gram2204_run0 := by decide +kernel

private def box27686_27_gram2204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2204_run0.bind (run row27686Orientation.signs 11 0x86b996b898b696718621762186b996b898b661a58273))).map Grid.toRows)
private def box27686_27_gram2204_run32 : Option (Grid 12) := box27686_27_gram2204_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2204_run32_eq : (box27686_27_gram2204_run0.bind (run row27686Orientation.signs 11 0x86b996b898b696718621762186b996b898b661a58273)) = box27686_27_gram2204_run32 := by decide +kernel

private theorem box27686_27_gram2204_run : box27686_27_gram2203_left.bind (run row27686Orientation.signs 43 0x86b996b898b696718621762186b996b898b661a58273217382a19671a621862176219840321084a76175a273827381732173807387a1973176219140321081732173914390434031321043a787a32173a37143717031) = box27686_27_gram2204_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x86b996b898b696718621762186b996b898b661a58273217382a19671a621862176219840321084a76175a273827381732173807387a1973176219140321081732173914390434031321043a787a32173a37143717031 box27686_27_gram2204_run0_eq (box27686_27_gram2204_run32_eq)

def box27686_27_gram2204 : Tree 12 := .close 43 0x86b996b898b696718621762186b996b898b661a58273217382a19671a621862176219840321084a76175a273827381732173807387a1973176219140321081732173914390434031321043a787a32173a37143717031
private theorem box27686_27_gram2204_checked : box27686_27_gram2204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2203_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2204_run (by decide +kernel)

private def box27686_27_gram2205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2203_right.bind (run row27686Orientation.signs 32 0x76327681321086b963b996b8b39898b661759671637186217621984086b996b884a798b6617582738173217387a196719731862176219840321084a7617582738173217380739143904387a182a140317621321043a7617587a381732173a3714371703176213210))).map Grid.toRows)
private def box27686_27_gram2205_run0 : Option (Grid 12) := box27686_27_gram2205_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2205_run0_eq : (box27686_27_gram2203_right.bind (run row27686Orientation.signs 32 0x76327681321086b963b996b8b39898b661759671637186217621984086b996b884a798b6617582738173217387a196719731862176219840321084a7617582738173217380739143904387a182a140317621321043a7617587a381732173a3714371703176213210)) = box27686_27_gram2205_run0 := by decide +kernel

private def box27686_27_gram2205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2205_run0.bind (run row27686Orientation.signs 20 0x76327681321086b963b996b8b39898b661759671637186217621984086b996b884a798b661758273))).map Grid.toRows)
private def box27686_27_gram2205_run32 : Option (Grid 12) := box27686_27_gram2205_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2205_run32_eq : (box27686_27_gram2205_run0.bind (run row27686Orientation.signs 20 0x76327681321086b963b996b8b39898b661759671637186217621984086b996b884a798b661758273)) = box27686_27_gram2205_run32 := by decide +kernel

private theorem box27686_27_gram2205_run : box27686_27_gram2203_right.bind (run row27686Orientation.signs 52 0x76327681321086b963b996b8b39898b661759671637186217621984086b996b884a798b6617582738173217387a196719731862176219840321084a7617582738173217380739143904387a182a140317621321043a7617587a381732173a3714371703176213210) = box27686_27_gram2205_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x76327681321086b963b996b8b39898b661759671637186217621984086b996b884a798b6617582738173217387a196719731862176219840321084a7617582738173217380739143904387a182a140317621321043a7617587a381732173a3714371703176213210 box27686_27_gram2205_run0_eq (box27686_27_gram2205_run32_eq)

def box27686_27_gram2205 : Tree 12 := .close 52 0x76327681321086b963b996b8b39898b661759671637186217621984086b996b884a798b6617582738173217387a196719731862176219840321084a7617582738173217380739143904387a182a140317621321043a7617587a381732173a3714371703176213210
private theorem box27686_27_gram2205_checked : box27686_27_gram2205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2203_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2205_run (by decide +kernel)

def box27686_27_gram2203 : Tree 12 := .split 26 0x61757621617576212173321021733210217387a1321061a52173a653765363525371321043a787a35273217375a1a471a3715371 3 7 (49972887551607) box27686_27_gram2204 box27686_27_gram2205
private theorem box27686_27_gram2203_checked : box27686_27_gram2203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2202_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2203_run box27686_27_gram2203_left_eq box27686_27_gram2203_right_eq box27686_27_gram2204_checked box27686_27_gram2205_checked

private def box27686_27_gram2206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2202_right.bind (run row27686Orientation.signs 11 0x50316152537152732173765375a1a471547153714371))).map Grid.toRows)
private def box27686_27_gram2206_run0 : Option (Grid 12) := box27686_27_gram2206_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2206_run0_eq : (box27686_27_gram2202_right.bind (run row27686Orientation.signs 11 0x50316152537152732173765375a1a471547153714371)) = box27686_27_gram2206_run0 := by decide +kernel

private theorem box27686_27_gram2206_run : box27686_27_gram2202_right.bind (run row27686Orientation.signs 11 0x50316152537152732173765375a1a471547153714371) = box27686_27_gram2206_run0 :=
  box27686_27_gram2206_run0_eq

private def box27686_27_gram2206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2206_run0 0 0 3 7 (49972887551607) false).map Grid.toRows)
private def box27686_27_gram2206_left : Option (Grid 12) := box27686_27_gram2206_leftRows.map Grid.ofRows
private theorem box27686_27_gram2206_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2206_run0 0 0 3 7 (49972887551607) false = box27686_27_gram2206_left := by decide +kernel

private def box27686_27_gram2206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2206_run0 0 0 3 7 (49972887551607) true).map Grid.toRows)
private def box27686_27_gram2206_right : Option (Grid 12) := box27686_27_gram2206_rightRows.map Grid.ofRows
private theorem box27686_27_gram2206_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2206_run0 0 0 3 7 (49972887551607) true = box27686_27_gram2206_right := by decide +kernel

private def box27686_27_gram2207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2206_left.bind (run row27686Orientation.signs 32 0x64a56471a621762121303210617560527621213032106175a273527321737621213032102130321082738173217387a1503140312130321043a787a321735073a072a37153717031))).map Grid.toRows)
private def box27686_27_gram2207_run0 : Option (Grid 12) := box27686_27_gram2207_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2207_run0_eq : (box27686_27_gram2206_left.bind (run row27686Orientation.signs 32 0x64a56471a621762121303210617560527621213032106175a273527321737621213032102130321082738173217387a1503140312130321043a787a321735073a072a37153717031)) = box27686_27_gram2207_run0 := by decide +kernel

private def box27686_27_gram2207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2207_run0.bind (run row27686Orientation.signs 4 0x64a56471a6217621))).map Grid.toRows)
private def box27686_27_gram2207_run32 : Option (Grid 12) := box27686_27_gram2207_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2207_run32_eq : (box27686_27_gram2207_run0.bind (run row27686Orientation.signs 4 0x64a56471a6217621)) = box27686_27_gram2207_run32 := by decide +kernel

private theorem box27686_27_gram2207_run : box27686_27_gram2206_left.bind (run row27686Orientation.signs 36 0x64a56471a621762121303210617560527621213032106175a273527321737621213032102130321082738173217387a1503140312130321043a787a321735073a072a37153717031) = box27686_27_gram2207_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x64a56471a621762121303210617560527621213032106175a273527321737621213032102130321082738173217387a1503140312130321043a787a321735073a072a37153717031 box27686_27_gram2207_run0_eq (box27686_27_gram2207_run32_eq)

private def box27686_27_gram2207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2207_run32 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2207_left : Option (Grid 12) := box27686_27_gram2207_leftRows.map Grid.ofRows
private theorem box27686_27_gram2207_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2207_run32 0 0 1 10 (124242844696180) false = box27686_27_gram2207_left := by decide +kernel

private def box27686_27_gram2207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2207_run32 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2207_right : Option (Grid 12) := box27686_27_gram2207_rightRows.map Grid.ofRows
private theorem box27686_27_gram2207_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2207_run32 0 0 1 10 (124242844696180) true = box27686_27_gram2207_right := by decide +kernel

private def box27686_27_gram2208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2207_left.bind (run row27686Orientation.signs 32 0x86b996b898b686219840964096b898b6827381738073605287a184a16471403186219840964084a743a76475617587a382a380a3a27352738173a073807387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_27_gram2208_run0 : Option (Grid 12) := box27686_27_gram2208_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2208_run0_eq : (box27686_27_gram2207_left.bind (run row27686Orientation.signs 32 0x86b996b898b686219840964096b898b6827381738073605287a184a16471403186219840964084a743a76475617587a382a380a3a27352738173a073807387a175a154a182a1a471a371)) = box27686_27_gram2208_run0 := by decide +kernel

private def box27686_27_gram2208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2208_run0.bind (run row27686Orientation.signs 5 0x86b996b898b686219840))).map Grid.toRows)
private def box27686_27_gram2208_run32 : Option (Grid 12) := box27686_27_gram2208_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2208_run32_eq : (box27686_27_gram2208_run0.bind (run row27686Orientation.signs 5 0x86b996b898b686219840)) = box27686_27_gram2208_run32 := by decide +kernel

private theorem box27686_27_gram2208_run : box27686_27_gram2207_left.bind (run row27686Orientation.signs 37 0x86b996b898b686219840964096b898b6827381738073605287a184a16471403186219840964084a743a76475617587a382a380a3a27352738173a073807387a175a154a182a1a471a371) = box27686_27_gram2208_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b686219840964096b898b6827381738073605287a184a16471403186219840964084a743a76475617587a382a380a3a27352738173a073807387a175a154a182a1a471a371 box27686_27_gram2208_run0_eq (box27686_27_gram2208_run32_eq)

def box27686_27_gram2208 : Tree 12 := .close 37 0x86b996b898b686219840964096b898b6827381738073605287a184a16471403186219840964084a743a76475617587a382a380a3a27352738173a073807387a175a154a182a1a471a371
private theorem box27686_27_gram2208_checked : box27686_27_gram2208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2207_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2208_run (by decide +kernel)

private def box27686_27_gram2209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2207_right.bind (run row27686Orientation.signs 32 0xa965a974976497a396a395a36493a673a963a6536453a3829562a63276328261964086b963b996b8b39898b692a363526052503186216490a9409840964096b898b6527381738073605287a184a164715371403186219840964084a743a764756175a97487a382a3a27352738173a073807387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_27_gram2209_run0 : Option (Grid 12) := box27686_27_gram2209_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2209_run0_eq : (box27686_27_gram2207_right.bind (run row27686Orientation.signs 32 0xa965a974976497a396a395a36493a673a963a6536453a3829562a63276328261964086b963b996b8b39898b692a363526052503186216490a9409840964096b898b6527381738073605287a184a164715371403186219840964084a743a764756175a97487a382a3a27352738173a073807387a175a154a182a1a471a371)) = box27686_27_gram2209_run0 := by decide +kernel

private def box27686_27_gram2209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2209_run0.bind (run row27686Orientation.signs 31 0xa965a974976497a396a395a36493a673a963a6536453a3829562a63276328261964086b963b996b8b39898b692a363526052503186216490a94098409640))).map Grid.toRows)
private def box27686_27_gram2209_run32 : Option (Grid 12) := box27686_27_gram2209_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2209_run32_eq : (box27686_27_gram2209_run0.bind (run row27686Orientation.signs 31 0xa965a974976497a396a395a36493a673a963a6536453a3829562a63276328261964086b963b996b8b39898b692a363526052503186216490a94098409640)) = box27686_27_gram2209_run32 := by decide +kernel

private theorem box27686_27_gram2209_run : box27686_27_gram2207_right.bind (run row27686Orientation.signs 63 0xa965a974976497a396a395a36493a673a963a6536453a3829562a63276328261964086b963b996b8b39898b692a363526052503186216490a9409840964096b898b6527381738073605287a184a164715371403186219840964084a743a764756175a97487a382a3a27352738173a073807387a175a154a182a1a471a371) = box27686_27_gram2209_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xa965a974976497a396a395a36493a673a963a6536453a3829562a63276328261964086b963b996b8b39898b692a363526052503186216490a9409840964096b898b6527381738073605287a184a164715371403186219840964084a743a764756175a97487a382a3a27352738173a073807387a175a154a182a1a471a371 box27686_27_gram2209_run0_eq (box27686_27_gram2209_run32_eq)

def box27686_27_gram2209 : Tree 12 := .close 63 0xa965a974976497a396a395a36493a673a963a6536453a3829562a63276328261964086b963b996b8b39898b692a363526052503186216490a9409840964096b898b6527381738073605287a184a164715371403186219840964084a743a764756175a97487a382a3a27352738173a073807387a175a154a182a1a471a371
private theorem box27686_27_gram2209_checked : box27686_27_gram2209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2207_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2209_run (by decide +kernel)

def box27686_27_gram2207 : Tree 12 := .split 36 0x64a56471a621762121303210617560527621213032106175a273527321737621213032102130321082738173217387a1503140312130321043a787a321735073a072a37153717031 1 10 (124242844696180) box27686_27_gram2208 box27686_27_gram2209
private theorem box27686_27_gram2207_checked : box27686_27_gram2207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2206_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2207_run box27686_27_gram2207_left_eq box27686_27_gram2207_right_eq box27686_27_gram2208_checked box27686_27_gram2209_checked

private def box27686_27_gram2210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2206_right.bind (run row27686Orientation.signs 24 0x61752173762132106175762121733210217332109731a273827381732173914387a14031321043a787a3a37143717031))).map Grid.toRows)
private def box27686_27_gram2210_run0 : Option (Grid 12) := box27686_27_gram2210_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2210_run0_eq : (box27686_27_gram2206_right.bind (run row27686Orientation.signs 24 0x61752173762132106175762121733210217332109731a273827381732173914387a14031321043a787a3a37143717031)) = box27686_27_gram2210_run0 := by decide +kernel

private theorem box27686_27_gram2210_run : box27686_27_gram2206_right.bind (run row27686Orientation.signs 24 0x61752173762132106175762121733210217332109731a273827381732173914387a14031321043a787a3a37143717031) = box27686_27_gram2210_run0 :=
  box27686_27_gram2210_run0_eq

private def box27686_27_gram2210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2210_run0 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2210_left : Option (Grid 12) := box27686_27_gram2210_leftRows.map Grid.ofRows
private theorem box27686_27_gram2210_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2210_run0 0 0 1 10 (124242844696180) false = box27686_27_gram2210_left := by decide +kernel

private def box27686_27_gram2210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2210_run0 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2210_right : Option (Grid 12) := box27686_27_gram2210_rightRows.map Grid.ofRows
private theorem box27686_27_gram2210_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2210_run0 0 0 1 10 (124242844696180) true = box27686_27_gram2210_right := by decide +kernel

private def box27686_27_gram2211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2210_left.bind (run row27686Orientation.signs 32 0x86b996b898b686219840964096b898b6967564756175957482738173217380739753605287a184a1967164719541862176219840321084a764a5617587a382a3a2735273817321738073507387a175a154a182a1a371a6213210))).map Grid.toRows)
private def box27686_27_gram2211_run0 : Option (Grid 12) := box27686_27_gram2211_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2211_run0_eq : (box27686_27_gram2210_left.bind (run row27686Orientation.signs 32 0x86b996b898b686219840964096b898b6967564756175957482738173217380739753605287a184a1967164719541862176219840321084a764a5617587a382a3a2735273817321738073507387a175a154a182a1a371a6213210)) = box27686_27_gram2211_run0 := by decide +kernel

private def box27686_27_gram2211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2211_run0.bind (run row27686Orientation.signs 13 0x86b996b898b686219840964096b898b696756475617595748273))).map Grid.toRows)
private def box27686_27_gram2211_run32 : Option (Grid 12) := box27686_27_gram2211_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2211_run32_eq : (box27686_27_gram2211_run0.bind (run row27686Orientation.signs 13 0x86b996b898b686219840964096b898b696756475617595748273)) = box27686_27_gram2211_run32 := by decide +kernel

private theorem box27686_27_gram2211_run : box27686_27_gram2210_left.bind (run row27686Orientation.signs 45 0x86b996b898b686219840964096b898b6967564756175957482738173217380739753605287a184a1967164719541862176219840321084a764a5617587a382a3a2735273817321738073507387a175a154a182a1a371a6213210) = box27686_27_gram2211_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x86b996b898b686219840964096b898b6967564756175957482738173217380739753605287a184a1967164719541862176219840321084a764a5617587a382a3a2735273817321738073507387a175a154a182a1a371a6213210 box27686_27_gram2211_run0_eq (box27686_27_gram2211_run32_eq)

def box27686_27_gram2211 : Tree 12 := .close 45 0x86b996b898b686219840964096b898b6967564756175957482738173217380739753605287a184a1967164719541862176219840321084a764a5617587a382a3a2735273817321738073507387a175a154a182a1a371a6213210
private theorem box27686_27_gram2211_checked : box27686_27_gram2211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2210_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2211_run (by decide +kernel)

private def box27686_27_gram2212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2210_right.bind (run row27686Orientation.signs 32 0x7632768186b963b996b8b39898b66175862176219840964096b898b696756475957482a381732173807397539543605287a184a164716371537140318621762198409640321084a743a76175957487a382a3a27352738173217380735073605287a175a164a154a182a16471a371a62176213210))).map Grid.toRows)
private def box27686_27_gram2212_run0 : Option (Grid 12) := box27686_27_gram2212_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2212_run0_eq : (box27686_27_gram2210_right.bind (run row27686Orientation.signs 32 0x7632768186b963b996b8b39898b66175862176219840964096b898b696756475957482a381732173807397539543605287a184a164716371537140318621762198409640321084a743a76175957487a382a3a27352738173217380735073605287a175a164a154a182a16471a371a62176213210)) = box27686_27_gram2212_run0 := by decide +kernel

private def box27686_27_gram2212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2212_run0.bind (run row27686Orientation.signs 26 0x7632768186b963b996b8b39898b66175862176219840964096b898b696756475957482a381732173807397539543605287a184a1))).map Grid.toRows)
private def box27686_27_gram2212_run32 : Option (Grid 12) := box27686_27_gram2212_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2212_run32_eq : (box27686_27_gram2212_run0.bind (run row27686Orientation.signs 26 0x7632768186b963b996b8b39898b66175862176219840964096b898b696756475957482a381732173807397539543605287a184a1)) = box27686_27_gram2212_run32 := by decide +kernel

private theorem box27686_27_gram2212_run : box27686_27_gram2210_right.bind (run row27686Orientation.signs 58 0x7632768186b963b996b8b39898b66175862176219840964096b898b696756475957482a381732173807397539543605287a184a164716371537140318621762198409640321084a743a76175957487a382a3a27352738173217380735073605287a175a164a154a182a16471a371a62176213210) = box27686_27_gram2212_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x7632768186b963b996b8b39898b66175862176219840964096b898b696756475957482a381732173807397539543605287a184a164716371537140318621762198409640321084a743a76175957487a382a3a27352738173217380735073605287a175a164a154a182a16471a371a62176213210 box27686_27_gram2212_run0_eq (box27686_27_gram2212_run32_eq)

def box27686_27_gram2212 : Tree 12 := .close 58 0x7632768186b963b996b8b39898b66175862176219840964096b898b696756475957482a381732173807397539543605287a184a164716371537140318621762198409640321084a743a76175957487a382a3a27352738173217380735073605287a175a164a154a182a16471a371a62176213210
private theorem box27686_27_gram2212_checked : box27686_27_gram2212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2210_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2212_run (by decide +kernel)

def box27686_27_gram2210 : Tree 12 := .split 24 0x61752173762132106175762121733210217332109731a273827381732173914387a14031321043a787a3a37143717031 1 10 (124242844696180) box27686_27_gram2211 box27686_27_gram2212
private theorem box27686_27_gram2210_checked : box27686_27_gram2210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2206_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2210_run box27686_27_gram2210_left_eq box27686_27_gram2210_right_eq box27686_27_gram2211_checked box27686_27_gram2212_checked

def box27686_27_gram2206 : Tree 12 := .split 11 0x50316152537152732173765375a1a471547153714371 3 7 (49972887551607) box27686_27_gram2207 box27686_27_gram2210
private theorem box27686_27_gram2206_checked : box27686_27_gram2206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2202_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2206_run box27686_27_gram2206_left_eq box27686_27_gram2206_right_eq box27686_27_gram2207_checked box27686_27_gram2210_checked

def box27686_27_gram2202 : Tree 12 := .split 6 0x3210217375a154a121303210 1 7 (-39416545444152) box27686_27_gram2203 box27686_27_gram2206
theorem box27686_27_gram2202_checked : box27686_27_gram2202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2201_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2202_run box27686_27_gram2202_left_eq box27686_27_gram2202_right_eq box27686_27_gram2203_checked box27686_27_gram2206_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

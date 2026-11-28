module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram497_left.bind (run row27686Orientation.signs 5 0xa9414031437143a7a471))).map Grid.toRows)
private def box27686_28_gram498_run0 : Option (Grid 12) := box27686_28_gram498_run0Rows.map Grid.ofRows
private theorem box27686_28_gram498_run0_eq : (box27686_28_gram497_left.bind (run row27686Orientation.signs 5 0xa9414031437143a7a471)) = box27686_28_gram498_run0 := by decide +kernel

private theorem box27686_28_gram498_run : box27686_28_gram497_left.bind (run row27686Orientation.signs 5 0xa9414031437143a7a471) = box27686_28_gram498_run0 :=
  box27686_28_gram498_run0_eq

private def box27686_28_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram498_run0 0 0 3 7 (-14329785043531) false).map Grid.toRows)
private def box27686_28_gram498_left : Option (Grid 12) := box27686_28_gram498_leftRows.map Grid.ofRows
private theorem box27686_28_gram498_left_eq : splitChild? row27686Orientation.signs box27686_28_gram498_run0 0 0 3 7 (-14329785043531) false = box27686_28_gram498_left := by decide +kernel

private def box27686_28_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram498_run0 0 0 3 7 (-14329785043531) true).map Grid.toRows)
private def box27686_28_gram498_right : Option (Grid 12) := box27686_28_gram498_rightRows.map Grid.ofRows
private theorem box27686_28_gram498_right_eq : splitChild? row27686Orientation.signs box27686_28_gram498_run0 0 0 3 7 (-14329785043531) true = box27686_28_gram498_right := by decide +kernel

private def box27686_28_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram498_left.bind (run row27686Orientation.signs 13 0x21303210217332109731403121306320321075a3217353714371))).map Grid.toRows)
private def box27686_28_gram499_run0 : Option (Grid 12) := box27686_28_gram499_run0Rows.map Grid.ofRows
private theorem box27686_28_gram499_run0_eq : (box27686_28_gram498_left.bind (run row27686Orientation.signs 13 0x21303210217332109731403121306320321075a3217353714371)) = box27686_28_gram499_run0 := by decide +kernel

private theorem box27686_28_gram499_run : box27686_28_gram498_left.bind (run row27686Orientation.signs 13 0x21303210217332109731403121306320321075a3217353714371) = box27686_28_gram499_run0 :=
  box27686_28_gram499_run0_eq

private def box27686_28_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram499_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram499_left : Option (Grid 12) := box27686_28_gram499_leftRows.map Grid.ofRows
private theorem box27686_28_gram499_left_eq : splitChild? row27686Orientation.signs box27686_28_gram499_run0 0 0 1 10 (107688636678228) false = box27686_28_gram499_left := by decide +kernel

private def box27686_28_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram499_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram499_right : Option (Grid 12) := box27686_28_gram499_rightRows.map Grid.ofRows
private theorem box27686_28_gram499_right_eq : splitChild? row27686Orientation.signs box27686_28_gram499_run0 0 0 1 10 (107688636678228) true = box27686_28_gram499_right := by decide +kernel

private def box27686_28_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram499_left.bind (run row27686Orientation.signs 22 0x7653615284328273527385a153714231632121303210957475a385732173703287a175a154a1a37121303210))).map Grid.toRows)
private def box27686_28_gram500_run0 : Option (Grid 12) := box27686_28_gram500_run0Rows.map Grid.ofRows
private theorem box27686_28_gram500_run0_eq : (box27686_28_gram499_left.bind (run row27686Orientation.signs 22 0x7653615284328273527385a153714231632121303210957475a385732173703287a175a154a1a37121303210)) = box27686_28_gram500_run0 := by decide +kernel

private theorem box27686_28_gram500_run : box27686_28_gram499_left.bind (run row27686Orientation.signs 22 0x7653615284328273527385a153714231632121303210957475a385732173703287a175a154a1a37121303210) = box27686_28_gram500_run0 :=
  box27686_28_gram500_run0_eq

private def box27686_28_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram500_run0 0 0 1 7 (-64318806807591) false).map Grid.toRows)
private def box27686_28_gram500_left : Option (Grid 12) := box27686_28_gram500_leftRows.map Grid.ofRows
private theorem box27686_28_gram500_left_eq : splitChild? row27686Orientation.signs box27686_28_gram500_run0 0 0 1 7 (-64318806807591) false = box27686_28_gram500_left := by decide +kernel

private def box27686_28_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram500_run0 0 0 1 7 (-64318806807591) true).map Grid.toRows)
private def box27686_28_gram500_right : Option (Grid 12) := box27686_28_gram500_rightRows.map Grid.ofRows
private theorem box27686_28_gram500_right_eq : splitChild? row27686Orientation.signs box27686_28_gram500_run0 0 0 1 7 (-64318806807591) true = box27686_28_gram500_right := by decide +kernel

private def box27686_28_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram500_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a1a6218621a9409840914086b996b896a390a38493a98381738073a6536352615287a196a1847153714031a6218621a940984087a382a380a38493a27352738173a073807398539543914387a175a184a1a47184715471a371537143717031))).map Grid.toRows)
private def box27686_28_gram501_run0 : Option (Grid 12) := box27686_28_gram501_run0Rows.map Grid.ofRows
private theorem box27686_28_gram501_run0_eq : (box27686_28_gram500_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a1a6218621a9409840914086b996b896a390a38493a98381738073a6536352615287a196a1847153714031a6218621a940984087a382a380a38493a27352738173a073807398539543914387a175a184a1a47184715471a371537143717031)) = box27686_28_gram501_run0 := by decide +kernel

private def box27686_28_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram501_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b696a1a6218621a9409840914086b996b896a390a38493a98381738073a6536352))).map Grid.toRows)
private def box27686_28_gram501_run32 : Option (Grid 12) := box27686_28_gram501_run32Rows.map Grid.ofRows
private theorem box27686_28_gram501_run32_eq : (box27686_28_gram501_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b696a1a6218621a9409840914086b996b896a390a38493a98381738073a6536352)) = box27686_28_gram501_run32 := by decide +kernel

private theorem box27686_28_gram501_run : box27686_28_gram500_left.bind (run row27686Orientation.signs 52 0x63b996b8b39898b696a1a6218621a9409840914086b996b896a390a38493a98381738073a6536352615287a196a1847153714031a6218621a940984087a382a380a38493a27352738173a073807398539543914387a175a184a1a47184715471a371537143717031) = box27686_28_gram501_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x63b996b8b39898b696a1a6218621a9409840914086b996b896a390a38493a98381738073a6536352615287a196a1847153714031a6218621a940984087a382a380a38493a27352738173a073807398539543914387a175a184a1a47184715471a371537143717031 box27686_28_gram501_run0_eq (box27686_28_gram501_run32_eq)

def box27686_28_gram501 : Tree 12 := .close 52 0x63b996b8b39898b696a1a6218621a9409840914086b996b896a390a38493a98381738073a6536352615287a196a1847153714031a6218621a940984087a382a380a38493a27352738173a073807398539543914387a175a184a1a47184715471a371537143717031
private theorem box27686_28_gram501_checked : box27686_28_gram501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram500_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram501_run (by decide +kernel)

private def box27686_28_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram500_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a98363726352a3715371a621862176217321a94098402130321061a575a382a390a38493a983a2738273527381732173a073807361527132703287a18471a37153714371a271a07170314031a6217321a94098402130321087a380a38493a273527381732173a073807398539543843287a175a154a1a471a3715371437142717031))).map Grid.toRows)
private def box27686_28_gram502_run0 : Option (Grid 12) := box27686_28_gram502_run0Rows.map Grid.ofRows
private theorem box27686_28_gram502_run0_eq : (box27686_28_gram500_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a98363726352a3715371a621862176217321a94098402130321061a575a382a390a38493a983a2738273527381732173a073807361527132703287a18471a37153714371a271a07170314031a6217321a94098402130321087a380a38493a273527381732173a073807398539543843287a175a154a1a471a3715371437142717031)) = box27686_28_gram502_run0 := by decide +kernel

private def box27686_28_gram502_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram502_run0.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a98363726352a3715371a621862176217321a94098402130321061a575a382a390a38493a983a2738273527381732173a073807361527132703287a18471a3715371))).map Grid.toRows)
private def box27686_28_gram502_run32 : Option (Grid 12) := box27686_28_gram502_run32Rows.map Grid.ofRows
private theorem box27686_28_gram502_run32_eq : (box27686_28_gram502_run0.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a98363726352a3715371a621862176217321a94098402130321061a575a382a390a38493a983a2738273527381732173a073807361527132703287a18471a3715371)) = box27686_28_gram502_run32 := by decide +kernel

private def box27686_28_gram502_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram502_run32.bind (run row27686Orientation.signs 5 0x63a996b898b696a3a983))).map Grid.toRows)
private def box27686_28_gram502_run64 : Option (Grid 12) := box27686_28_gram502_run64Rows.map Grid.ofRows
private theorem box27686_28_gram502_run64_eq : (box27686_28_gram502_run32.bind (run row27686Orientation.signs 5 0x63a996b898b696a3a983)) = box27686_28_gram502_run64 := by decide +kernel

private theorem box27686_28_gram502_run : box27686_28_gram500_right.bind (run row27686Orientation.signs 69 0x63a996b898b696a3a98363726352a3715371a621862176217321a94098402130321061a575a382a390a38493a983a2738273527381732173a073807361527132703287a18471a37153714371a271a07170314031a6217321a94098402130321087a380a38493a273527381732173a073807398539543843287a175a154a1a471a3715371437142717031) = box27686_28_gram502_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x63a996b898b696a3a98363726352a3715371a621862176217321a94098402130321061a575a382a390a38493a983a2738273527381732173a073807361527132703287a18471a37153714371a271a07170314031a6217321a94098402130321087a380a38493a273527381732173a073807398539543843287a175a154a1a471a3715371437142717031 box27686_28_gram502_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x63a996b898b696a3a98363726352a3715371a621862176217321a94098402130321061a575a382a390a38493a983a2738273527381732173a073807361527132703287a18471a3715371 box27686_28_gram502_run32_eq (box27686_28_gram502_run64_eq))

def box27686_28_gram502 : Tree 12 := .close 69 0x63a996b898b696a3a98363726352a3715371a621862176217321a94098402130321061a575a382a390a38493a983a2738273527381732173a073807361527132703287a18471a37153714371a271a07170314031a6217321a94098402130321087a380a38493a273527381732173a073807398539543843287a175a154a1a471a3715371437142717031
private theorem box27686_28_gram502_checked : box27686_28_gram502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram500_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram502_run (by decide +kernel)

def box27686_28_gram500 : Tree 12 := .split 22 0x7653615284328273527385a153714231632121303210957475a385732173703287a175a154a1a37121303210 1 7 (-64318806807591) box27686_28_gram501 box27686_28_gram502
private theorem box27686_28_gram500_checked : box27686_28_gram500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram499_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram500_run box27686_28_gram500_left_eq box27686_28_gram500_right_eq box27686_28_gram501_checked box27686_28_gram502_checked

private def box27686_28_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram499_right.bind (run row27686Orientation.signs 11 0x7653635263212130321052732173703275a121303210))).map Grid.toRows)
private def box27686_28_gram503_run0 : Option (Grid 12) := box27686_28_gram503_run0Rows.map Grid.ofRows
private theorem box27686_28_gram503_run0_eq : (box27686_28_gram499_right.bind (run row27686Orientation.signs 11 0x7653635263212130321052732173703275a121303210)) = box27686_28_gram503_run0 := by decide +kernel

private theorem box27686_28_gram503_run : box27686_28_gram499_right.bind (run row27686Orientation.signs 11 0x7653635263212130321052732173703275a121303210) = box27686_28_gram503_run0 :=
  box27686_28_gram503_run0_eq

private def box27686_28_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram503_run0 0 0 1 7 (-64318806807591) false).map Grid.toRows)
private def box27686_28_gram503_left : Option (Grid 12) := box27686_28_gram503_leftRows.map Grid.ofRows
private theorem box27686_28_gram503_left_eq : splitChild? row27686Orientation.signs box27686_28_gram503_run0 0 0 1 7 (-64318806807591) false = box27686_28_gram503_left := by decide +kernel

private def box27686_28_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram503_run0 0 0 1 7 (-64318806807591) true).map Grid.toRows)
private def box27686_28_gram503_right : Option (Grid 12) := box27686_28_gram503_rightRows.map Grid.ofRows
private theorem box27686_28_gram503_right_eq : splitChild? row27686Orientation.signs box27686_28_gram503_run0 0 0 1 7 (-64318806807591) true = box27686_28_gram503_right := by decide +kernel

private def box27686_28_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram503_left.bind (run row27686Orientation.signs 32 0x98408493a940984080736352615287a18471a621849352739853954361529671857153714031762161a5957487a375a3a2735273a073a6539143635275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_28_gram504_run0 : Option (Grid 12) := box27686_28_gram504_run0Rows.map Grid.ofRows
private theorem box27686_28_gram504_run0_eq : (box27686_28_gram503_left.bind (run row27686Orientation.signs 32 0x98408493a940984080736352615287a18471a621849352739853954361529671857153714031762161a5957487a375a3a2735273a073a6539143635275a1a4715471a371537143717031)) = box27686_28_gram504_run0 := by decide +kernel

private def box27686_28_gram504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram504_run0.bind (run row27686Orientation.signs 5 0x98408493a94098408073))).map Grid.toRows)
private def box27686_28_gram504_run32 : Option (Grid 12) := box27686_28_gram504_run32Rows.map Grid.ofRows
private theorem box27686_28_gram504_run32_eq : (box27686_28_gram504_run0.bind (run row27686Orientation.signs 5 0x98408493a94098408073)) = box27686_28_gram504_run32 := by decide +kernel

private theorem box27686_28_gram504_run : box27686_28_gram503_left.bind (run row27686Orientation.signs 37 0x98408493a940984080736352615287a18471a621849352739853954361529671857153714031762161a5957487a375a3a2735273a073a6539143635275a1a4715471a371537143717031) = box27686_28_gram504_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98408493a940984080736352615287a18471a621849352739853954361529671857153714031762161a5957487a375a3a2735273a073a6539143635275a1a4715471a371537143717031 box27686_28_gram504_run0_eq (box27686_28_gram504_run32_eq)

private def box27686_28_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram504_run32 0 0 3 7 (-20210692644388) false).map Grid.toRows)
private def box27686_28_gram504_left : Option (Grid 12) := box27686_28_gram504_leftRows.map Grid.ofRows
private theorem box27686_28_gram504_left_eq : splitChild? row27686Orientation.signs box27686_28_gram504_run32 0 0 3 7 (-20210692644388) false = box27686_28_gram504_left := by decide +kernel

private def box27686_28_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram504_run32 0 0 3 7 (-20210692644388) true).map Grid.toRows)
private def box27686_28_gram504_right : Option (Grid 12) := box27686_28_gram504_rightRows.map Grid.ofRows
private theorem box27686_28_gram504_right_eq : splitChild? row27686Orientation.signs box27686_28_gram504_run32 0 0 3 7 (-20210692644388) true = box27686_28_gram504_right := by decide +kernel

private def box27686_28_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram504_left.bind (run row27686Orientation.signs 32 0x81626152813282612130321086b996b898b696a382a3a9839873a2738273527381732173a6536352615253719731a62186216321a940984091402130321086b987a396a375a390a3a983a2738273527381732173a0738073a6539143637263527032a371537143717031))).map Grid.toRows)
private def box27686_28_gram505_run0 : Option (Grid 12) := box27686_28_gram505_run0Rows.map Grid.ofRows
private theorem box27686_28_gram505_run0_eq : (box27686_28_gram504_left.bind (run row27686Orientation.signs 32 0x81626152813282612130321086b996b898b696a382a3a9839873a2738273527381732173a6536352615253719731a62186216321a940984091402130321086b987a396a375a390a3a983a2738273527381732173a0738073a6539143637263527032a371537143717031)) = box27686_28_gram505_run0 := by decide +kernel

private def box27686_28_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram505_run0.bind (run row27686Orientation.signs 21 0x81626152813282612130321086b996b898b696a382a3a9839873a2738273527381732173a65363526152))).map Grid.toRows)
private def box27686_28_gram505_run32 : Option (Grid 12) := box27686_28_gram505_run32Rows.map Grid.ofRows
private theorem box27686_28_gram505_run32_eq : (box27686_28_gram505_run0.bind (run row27686Orientation.signs 21 0x81626152813282612130321086b996b898b696a382a3a9839873a2738273527381732173a65363526152)) = box27686_28_gram505_run32 := by decide +kernel

private theorem box27686_28_gram505_run : box27686_28_gram504_left.bind (run row27686Orientation.signs 53 0x81626152813282612130321086b996b898b696a382a3a9839873a2738273527381732173a6536352615253719731a62186216321a940984091402130321086b987a396a375a390a3a983a2738273527381732173a0738073a6539143637263527032a371537143717031) = box27686_28_gram505_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x81626152813282612130321086b996b898b696a382a3a9839873a2738273527381732173a6536352615253719731a62186216321a940984091402130321086b987a396a375a390a3a983a2738273527381732173a0738073a6539143637263527032a371537143717031 box27686_28_gram505_run0_eq (box27686_28_gram505_run32_eq)

def box27686_28_gram505 : Tree 12 := .close 53 0x81626152813282612130321086b996b898b696a382a3a9839873a2738273527381732173a6536352615253719731a62186216321a940984091402130321086b987a396a375a390a3a983a2738273527381732173a0738073a6539143637263527032a371537143717031
private theorem box27686_28_gram505_checked : box27686_28_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram504_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram505_run (by decide +kernel)

private def box27686_28_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram504_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a9839873a65363529731a62186216321a94098402130321086b987a396a382a390a380a3a983a2738273527381732173a073a6539143a3714371))).map Grid.toRows)
private def box27686_28_gram506_run0 : Option (Grid 12) := box27686_28_gram506_run0Rows.map Grid.ofRows
private theorem box27686_28_gram506_run0_eq : (box27686_28_gram504_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a3a9839873a65363529731a62186216321a94098402130321086b987a396a382a390a380a3a983a2738273527381732173a073a6539143a3714371)) = box27686_28_gram506_run0 := by decide +kernel

private def box27686_28_gram506_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram506_run0.bind (run row27686Orientation.signs 1 0x63a9))).map Grid.toRows)
private def box27686_28_gram506_run32 : Option (Grid 12) := box27686_28_gram506_run32Rows.map Grid.ofRows
private theorem box27686_28_gram506_run32_eq : (box27686_28_gram506_run0.bind (run row27686Orientation.signs 1 0x63a9)) = box27686_28_gram506_run32 := by decide +kernel

private theorem box27686_28_gram506_run : box27686_28_gram504_right.bind (run row27686Orientation.signs 33 0x63a996b898b696a3a9839873a65363529731a62186216321a94098402130321086b987a396a382a390a380a3a983a2738273527381732173a073a6539143a3714371) = box27686_28_gram506_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x63a996b898b696a3a9839873a65363529731a62186216321a94098402130321086b987a396a382a390a380a3a983a2738273527381732173a073a6539143a3714371 box27686_28_gram506_run0_eq (box27686_28_gram506_run32_eq)

def box27686_28_gram506 : Tree 12 := .close 33 0x63a996b898b696a3a9839873a65363529731a62186216321a94098402130321086b987a396a382a390a380a3a983a2738273527381732173a073a6539143a3714371
private theorem box27686_28_gram506_checked : box27686_28_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram504_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram506_run (by decide +kernel)

def box27686_28_gram504 : Tree 12 := .split 37 0x98408493a940984080736352615287a18471a621849352739853954361529671857153714031762161a5957487a375a3a2735273a073a6539143635275a1a4715471a371537143717031 3 7 (-20210692644388) box27686_28_gram505 box27686_28_gram506
private theorem box27686_28_gram504_checked : box27686_28_gram504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram503_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram504_run box27686_28_gram504_left_eq box27686_28_gram504_right_eq box27686_28_gram505_checked box27686_28_gram506_checked

private def box27686_28_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram503_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a386736372a371a621762173216321a94098402130321086b998b661a587a396a390a380a38493a2732173807398539543637263526152843271328571a4715471a371537143714271423170314031a621862176217321a021a9402130321061a5957487a375a390a3a273827352732173a07361527132703275a1a4715471a3714371a6217321a021a9402130321087a375a3a27352732173a07361527132a37153717031403173212130321075a35273217387a175a1a471a37153714371))).map Grid.toRows)
private def box27686_28_gram507_run0 : Option (Grid 12) := box27686_28_gram507_run0Rows.map Grid.ofRows
private theorem box27686_28_gram507_run0_eq : (box27686_28_gram503_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a386736372a371a621762173216321a94098402130321086b998b661a587a396a390a380a38493a2732173807398539543637263526152843271328571a4715471a371537143714271423170314031a621862176217321a021a9402130321061a5957487a375a390a3a273827352732173a07361527132703275a1a4715471a3714371a6217321a021a9402130321087a375a3a27352732173a07361527132a37153717031403173212130321075a35273217387a175a1a471a37153714371)) = box27686_28_gram507_run0 := by decide +kernel

private def box27686_28_gram507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram507_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a386736372a371a621762173216321a94098402130321086b998b661a587a396a390a380a38493a2732173807398539543637263526152843271328571a4715471a371537143714271423170314031a621862176217321a021a9402130321061a5957487a375a390a3a273827352732173a07361527132703275a1a4715471))).map Grid.toRows)
private def box27686_28_gram507_run32 : Option (Grid 12) := box27686_28_gram507_run32Rows.map Grid.ofRows
private theorem box27686_28_gram507_run32_eq : (box27686_28_gram507_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a386736372a371a621762173216321a94098402130321086b998b661a587a396a390a380a38493a2732173807398539543637263526152843271328571a4715471a371537143714271423170314031a621862176217321a021a9402130321061a5957487a375a390a3a273827352732173a07361527132703275a1a4715471)) = box27686_28_gram507_run32 := by decide +kernel

private def box27686_28_gram507_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram507_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a386736372a371a621762173216321a94098402130321086b998b661a587a396a390a380a38493a2732173807398539543637263526152843271328571a471))).map Grid.toRows)
private def box27686_28_gram507_run64 : Option (Grid 12) := box27686_28_gram507_run64Rows.map Grid.ofRows
private theorem box27686_28_gram507_run64_eq : (box27686_28_gram507_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a386736372a371a621762173216321a94098402130321086b998b661a587a396a390a380a38493a2732173807398539543637263526152843271328571a471)) = box27686_28_gram507_run64 := by decide +kernel

private def box27686_28_gram507_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram507_run64.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6))).map Grid.toRows)
private def box27686_28_gram507_run96 : Option (Grid 12) := box27686_28_gram507_run96Rows.map Grid.ofRows
private theorem box27686_28_gram507_run96_eq : (box27686_28_gram507_run64.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6)) = box27686_28_gram507_run96 := by decide +kernel

private theorem box27686_28_gram507_run : box27686_28_gram503_right.bind (run row27686Orientation.signs 100 0x63b996b8b39898b696a386736372a371a621762173216321a94098402130321086b998b661a587a396a390a380a38493a2732173807398539543637263526152843271328571a4715471a371537143714271423170314031a621862176217321a021a9402130321061a5957487a375a390a3a273827352732173a07361527132703275a1a4715471a3714371a6217321a021a9402130321087a375a3a27352732173a07361527132a37153717031403173212130321075a35273217387a175a1a471a37153714371) = box27686_28_gram507_run96 :=
  run_from_eq row27686Orientation.signs 32 68 0x63b996b8b39898b696a386736372a371a621762173216321a94098402130321086b998b661a587a396a390a380a38493a2732173807398539543637263526152843271328571a4715471a371537143714271423170314031a621862176217321a021a9402130321061a5957487a375a390a3a273827352732173a07361527132703275a1a4715471a3714371a6217321a021a9402130321087a375a3a27352732173a07361527132a37153717031403173212130321075a35273217387a175a1a471a37153714371 box27686_28_gram507_run0_eq (run_from_eq row27686Orientation.signs 32 36 0x63b996b8b39898b696a386736372a371a621762173216321a94098402130321086b998b661a587a396a390a380a38493a2732173807398539543637263526152843271328571a4715471a371537143714271423170314031a621862176217321a021a9402130321061a5957487a375a390a3a273827352732173a07361527132703275a1a4715471 box27686_28_gram507_run32_eq (run_from_eq row27686Orientation.signs 32 4 0x63b996b8b39898b696a386736372a371a621762173216321a94098402130321086b998b661a587a396a390a380a38493a2732173807398539543637263526152843271328571a471 box27686_28_gram507_run64_eq (box27686_28_gram507_run96_eq)))

def box27686_28_gram507 : Tree 12 := .close 100 0x63b996b8b39898b696a386736372a371a621762173216321a94098402130321086b998b661a587a396a390a380a38493a2732173807398539543637263526152843271328571a4715471a371537143714271423170314031a621862176217321a021a9402130321061a5957487a375a390a3a273827352732173a07361527132703275a1a4715471a3714371a6217321a021a9402130321087a375a3a27352732173a07361527132a37153717031403173212130321075a35273217387a175a1a471a37153714371
private theorem box27686_28_gram507_checked : box27686_28_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram503_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram507_run (by decide +kernel)

def box27686_28_gram503 : Tree 12 := .split 11 0x7653635263212130321052732173703275a121303210 1 7 (-64318806807591) box27686_28_gram504 box27686_28_gram507
private theorem box27686_28_gram503_checked : box27686_28_gram503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram499_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram503_run box27686_28_gram503_left_eq box27686_28_gram503_right_eq box27686_28_gram504_checked box27686_28_gram507_checked

def box27686_28_gram499 : Tree 12 := .split 13 0x21303210217332109731403121306320321075a3217353714371 1 10 (107688636678228) box27686_28_gram500 box27686_28_gram503
private theorem box27686_28_gram499_checked : box27686_28_gram499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram498_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram499_run box27686_28_gram499_left_eq box27686_28_gram499_right_eq box27686_28_gram500_checked box27686_28_gram503_checked

private def box27686_28_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram498_right.bind (run row27686Orientation.signs 10 0x2173703221306320321075a321736072a3717031))).map Grid.toRows)
private def box27686_28_gram508_run0 : Option (Grid 12) := box27686_28_gram508_run0Rows.map Grid.ofRows
private theorem box27686_28_gram508_run0_eq : (box27686_28_gram498_right.bind (run row27686Orientation.signs 10 0x2173703221306320321075a321736072a3717031)) = box27686_28_gram508_run0 := by decide +kernel

private theorem box27686_28_gram508_run : box27686_28_gram498_right.bind (run row27686Orientation.signs 10 0x2173703221306320321075a321736072a3717031) = box27686_28_gram508_run0 :=
  box27686_28_gram508_run0_eq

private def box27686_28_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram508_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram508_left : Option (Grid 12) := box27686_28_gram508_leftRows.map Grid.ofRows
private theorem box27686_28_gram508_left_eq : splitChild? row27686Orientation.signs box27686_28_gram508_run0 0 0 1 10 (107688636678228) false = box27686_28_gram508_left := by decide +kernel

private def box27686_28_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram508_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram508_right : Option (Grid 12) := box27686_28_gram508_rightRows.map Grid.ofRows
private theorem box27686_28_gram508_right_eq : splitChild? row27686Orientation.signs box27686_28_gram508_run0 0 0 1 10 (107688636678228) true = box27686_28_gram508_right := by decide +kernel

private def box27686_28_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram508_left.bind (run row27686Orientation.signs 32 0x917497838273807387a18471817387a1817387a1817387a1817387a1817387a18493817387a1984081738073763287a184a18173765363526152843287a182735273817387a1537132108173217387a175a1a471423121303210))).map Grid.toRows)
private def box27686_28_gram509_run0 : Option (Grid 12) := box27686_28_gram509_run0Rows.map Grid.ofRows
private theorem box27686_28_gram509_run0_eq : (box27686_28_gram508_left.bind (run row27686Orientation.signs 32 0x917497838273807387a18471817387a1817387a1817387a1817387a1817387a18493817387a1984081738073763287a184a18173765363526152843287a182735273817387a1537132108173217387a175a1a471423121303210)) = box27686_28_gram509_run0 := by decide +kernel

private def box27686_28_gram509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram509_run0.bind (run row27686Orientation.signs 13 0x917497838273807387a18471817387a1817387a1817387a18173))).map Grid.toRows)
private def box27686_28_gram509_run32 : Option (Grid 12) := box27686_28_gram509_run32Rows.map Grid.ofRows
private theorem box27686_28_gram509_run32_eq : (box27686_28_gram509_run0.bind (run row27686Orientation.signs 13 0x917497838273807387a18471817387a1817387a1817387a18173)) = box27686_28_gram509_run32 := by decide +kernel

private theorem box27686_28_gram509_run : box27686_28_gram508_left.bind (run row27686Orientation.signs 45 0x917497838273807387a18471817387a1817387a1817387a1817387a1817387a18493817387a1984081738073763287a184a18173765363526152843287a182735273817387a1537132108173217387a175a1a471423121303210) = box27686_28_gram509_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x917497838273807387a18471817387a1817387a1817387a1817387a1817387a18493817387a1984081738073763287a184a18173765363526152843287a182735273817387a1537132108173217387a175a1a471423121303210 box27686_28_gram509_run0_eq (box27686_28_gram509_run32_eq)

private def box27686_28_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram509_run32 0 0 1 7 (-64318806807591) false).map Grid.toRows)
private def box27686_28_gram509_left : Option (Grid 12) := box27686_28_gram509_leftRows.map Grid.ofRows
private theorem box27686_28_gram509_left_eq : splitChild? row27686Orientation.signs box27686_28_gram509_run32 0 0 1 7 (-64318806807591) false = box27686_28_gram509_left := by decide +kernel

private def box27686_28_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram509_run32 0 0 1 7 (-64318806807591) true).map Grid.toRows)
private def box27686_28_gram509_right : Option (Grid 12) := box27686_28_gram509_rightRows.map Grid.ofRows
private theorem box27686_28_gram509_right_eq : splitChild? row27686Orientation.signs box27686_28_gram509_run32 0 0 1 7 (-64318806807591) true = box27686_28_gram509_right := by decide +kernel

private def box27686_28_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram509_left.bind (run row27686Orientation.signs 32 0x98b696a5a6759574a69397839573763287a196a15471a940984096b861a5a67591748493a98397838173a0738073a653635287a175a1a4718471a371637153714371703186219840))).map Grid.toRows)
private def box27686_28_gram510_run0 : Option (Grid 12) := box27686_28_gram510_run0Rows.map Grid.ofRows
private theorem box27686_28_gram510_run0_eq : (box27686_28_gram509_left.bind (run row27686Orientation.signs 32 0x98b696a5a6759574a69397839573763287a196a15471a940984096b861a5a67591748493a98397838173a0738073a653635287a175a1a4718471a371637153714371703186219840)) = box27686_28_gram510_run0 := by decide +kernel

private def box27686_28_gram510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram510_run0.bind (run row27686Orientation.signs 4 0x98b696a5a6759574))).map Grid.toRows)
private def box27686_28_gram510_run32 : Option (Grid 12) := box27686_28_gram510_run32Rows.map Grid.ofRows
private theorem box27686_28_gram510_run32_eq : (box27686_28_gram510_run0.bind (run row27686Orientation.signs 4 0x98b696a5a6759574)) = box27686_28_gram510_run32 := by decide +kernel

private theorem box27686_28_gram510_run : box27686_28_gram509_left.bind (run row27686Orientation.signs 36 0x98b696a5a6759574a69397839573763287a196a15471a940984096b861a5a67591748493a98397838173a0738073a653635287a175a1a4718471a371637153714371703186219840) = box27686_28_gram510_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b696a5a6759574a69397839573763287a196a15471a940984096b861a5a67591748493a98397838173a0738073a653635287a175a1a4718471a371637153714371703186219840 box27686_28_gram510_run0_eq (box27686_28_gram510_run32_eq)

def box27686_28_gram510 : Tree 12 := .close 36 0x98b696a5a6759574a69397839573763287a196a15471a940984096b861a5a67591748493a98397838173a0738073a653635287a175a1a4718471a371637153714371703186219840
private theorem box27686_28_gram510_checked : box27686_28_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram509_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram510_run (by decide +kernel)

private def box27686_28_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram509_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967197318621762198402130321086b996b861a584938273817321738073a6539143635287a196718471a3715371437197317031862176219840))).map Grid.toRows)
private def box27686_28_gram511_run0 : Option (Grid 12) := box27686_28_gram511_run0Rows.map Grid.ofRows
private theorem box27686_28_gram511_run0_eq : (box27686_28_gram509_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967197318621762198402130321086b996b861a584938273817321738073a6539143635287a196718471a3715371437197317031862176219840)) = box27686_28_gram511_run0 := by decide +kernel

private theorem box27686_28_gram511_run : box27686_28_gram509_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967197318621762198402130321086b996b861a584938273817321738073a6539143635287a196718471a3715371437197317031862176219840) = box27686_28_gram511_run0 :=
  box27686_28_gram511_run0_eq

def box27686_28_gram511 : Tree 12 := .close 32 0x86b996b898b6967197318621762198402130321086b996b861a584938273817321738073a6539143635287a196718471a3715371437197317031862176219840
private theorem box27686_28_gram511_checked : box27686_28_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram509_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram511_run (by decide +kernel)

def box27686_28_gram509 : Tree 12 := .split 45 0x917497838273807387a18471817387a1817387a1817387a1817387a1817387a18493817387a1984081738073763287a184a18173765363526152843287a182735273817387a1537132108173217387a175a1a471423121303210 1 7 (-64318806807591) box27686_28_gram510 box27686_28_gram511
private theorem box27686_28_gram509_checked : box27686_28_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram508_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram509_run box27686_28_gram509_left_eq box27686_28_gram509_right_eq box27686_28_gram510_checked box27686_28_gram511_checked

private def box27686_28_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram508_right.bind (run row27686Orientation.signs 7 0x527353713210217375a121303210))).map Grid.toRows)
private def box27686_28_gram512_run0 : Option (Grid 12) := box27686_28_gram512_run0Rows.map Grid.ofRows
private theorem box27686_28_gram512_run0_eq : (box27686_28_gram508_right.bind (run row27686Orientation.signs 7 0x527353713210217375a121303210)) = box27686_28_gram512_run0 := by decide +kernel

private theorem box27686_28_gram512_run : box27686_28_gram508_right.bind (run row27686Orientation.signs 7 0x527353713210217375a121303210) = box27686_28_gram512_run0 :=
  box27686_28_gram512_run0_eq

private def box27686_28_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram512_run0 0 0 1 7 (-64318806807591) false).map Grid.toRows)
private def box27686_28_gram512_left : Option (Grid 12) := box27686_28_gram512_leftRows.map Grid.ofRows
private theorem box27686_28_gram512_left_eq : splitChild? row27686Orientation.signs box27686_28_gram512_run0 0 0 1 7 (-64318806807591) false = box27686_28_gram512_left := by decide +kernel

private def box27686_28_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram512_run0 0 0 1 7 (-64318806807591) true).map Grid.toRows)
private def box27686_28_gram512_right : Option (Grid 12) := box27686_28_gram512_rightRows.map Grid.ofRows
private theorem box27686_28_gram512_right_eq : splitChild? row27686Orientation.signs box27686_28_gram512_run0 0 0 1 7 (-64318806807591) true = box27686_28_gram512_right := by decide +kernel

private def box27686_28_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram512_left.bind (run row27686Orientation.signs 32 0x529696a59574a69396839753956286b996b898b696a392a363718621a940984086b996b8a67596a390a38493a983827381736352763287a196a1847163718621a940984061a5a67582a390a38493a98382735273817380739853a6539543635276328571847154715371a0314031a94084a7957487a3a2735273a0739143635287a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_28_gram513_run0 : Option (Grid 12) := box27686_28_gram513_run0Rows.map Grid.ofRows
private theorem box27686_28_gram513_run0_eq : (box27686_28_gram512_left.bind (run row27686Orientation.signs 32 0x529696a59574a69396839753956286b996b898b696a392a363718621a940984086b996b8a67596a390a38493a983827381736352763287a196a1847163718621a940984061a5a67582a390a38493a98382735273817380739853a6539543635276328571847154715371a0314031a94084a7957487a3a2735273a0739143635287a175a1a4715471a371537143717031)) = box27686_28_gram513_run0 := by decide +kernel

private def box27686_28_gram513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram513_run0.bind (run row27686Orientation.signs 32 0x529696a59574a69396839753956286b996b898b696a392a363718621a940984086b996b8a67596a390a38493a983827381736352763287a196a1847163718621a940984061a5a67582a390a38493a983))).map Grid.toRows)
private def box27686_28_gram513_run32 : Option (Grid 12) := box27686_28_gram513_run32Rows.map Grid.ofRows
private theorem box27686_28_gram513_run32_eq : (box27686_28_gram513_run0.bind (run row27686Orientation.signs 32 0x529696a59574a69396839753956286b996b898b696a392a363718621a940984086b996b8a67596a390a38493a983827381736352763287a196a1847163718621a940984061a5a67582a390a38493a983)) = box27686_28_gram513_run32 := by decide +kernel

private def box27686_28_gram513_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram513_run32.bind (run row27686Orientation.signs 8 0x529696a59574a69396839753956286b9))).map Grid.toRows)
private def box27686_28_gram513_run64 : Option (Grid 12) := box27686_28_gram513_run64Rows.map Grid.ofRows
private theorem box27686_28_gram513_run64_eq : (box27686_28_gram513_run32.bind (run row27686Orientation.signs 8 0x529696a59574a69396839753956286b9)) = box27686_28_gram513_run64 := by decide +kernel

private theorem box27686_28_gram513_run : box27686_28_gram512_left.bind (run row27686Orientation.signs 72 0x529696a59574a69396839753956286b996b898b696a392a363718621a940984086b996b8a67596a390a38493a983827381736352763287a196a1847163718621a940984061a5a67582a390a38493a98382735273817380739853a6539543635276328571847154715371a0314031a94084a7957487a3a2735273a0739143635287a175a1a4715471a371537143717031) = box27686_28_gram513_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x529696a59574a69396839753956286b996b898b696a392a363718621a940984086b996b8a67596a390a38493a983827381736352763287a196a1847163718621a940984061a5a67582a390a38493a98382735273817380739853a6539543635276328571847154715371a0314031a94084a7957487a3a2735273a0739143635287a175a1a4715471a371537143717031 box27686_28_gram513_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x529696a59574a69396839753956286b996b898b696a392a363718621a940984086b996b8a67596a390a38493a983827381736352763287a196a1847163718621a940984061a5a67582a390a38493a983 box27686_28_gram513_run32_eq (box27686_28_gram513_run64_eq))

def box27686_28_gram513 : Tree 12 := .close 72 0x529696a59574a69396839753956286b996b898b696a392a363718621a940984086b996b8a67596a390a38493a983827381736352763287a196a1847163718621a940984061a5a67582a390a38493a98382735273817380739853a6539543635276328571847154715371a0314031a94084a7957487a3a2735273a0739143635287a175a1a4715471a371537143717031
private theorem box27686_28_gram513_checked : box27686_28_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram512_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram513_run (by decide +kernel)

private def box27686_28_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram512_right.bind (run row27686Orientation.signs 32 0x649096b898b664a596a390a3a983649260726352a6218621a94098402130321086b996b898b661a596a392a382a390a38493a983a2735273635261527632a6218621a94098402130321098b696a382a390a38493a983a2738273527381732173a0738073985363526152703287a184714231a62186216321a021a94021309610321082a385738473a273827352738173217395436152605254715371403121303210957487a375a352732173a0735073914387a175a1a4715471a3715371437197317031))).map Grid.toRows)
private def box27686_28_gram514_run0 : Option (Grid 12) := box27686_28_gram514_run0Rows.map Grid.ofRows
private theorem box27686_28_gram514_run0_eq : (box27686_28_gram512_right.bind (run row27686Orientation.signs 32 0x649096b898b664a596a390a3a983649260726352a6218621a94098402130321086b996b898b661a596a392a382a390a38493a983a2735273635261527632a6218621a94098402130321098b696a382a390a38493a983a2738273527381732173a0738073985363526152703287a184714231a62186216321a021a94021309610321082a385738473a273827352738173217395436152605254715371403121303210957487a375a352732173a0735073914387a175a1a4715471a3715371437197317031)) = box27686_28_gram514_run0 := by decide +kernel

private def box27686_28_gram514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram514_run0.bind (run row27686Orientation.signs 32 0x649096b898b664a596a390a3a983649260726352a6218621a94098402130321086b996b898b661a596a392a382a390a38493a983a2735273635261527632a6218621a94098402130321098b696a382a390a38493a983a2738273527381732173a0738073985363526152703287a184714231a62186216321a021a94021309610321082a3))).map Grid.toRows)
private def box27686_28_gram514_run32 : Option (Grid 12) := box27686_28_gram514_run32Rows.map Grid.ofRows
private theorem box27686_28_gram514_run32_eq : (box27686_28_gram514_run0.bind (run row27686Orientation.signs 32 0x649096b898b664a596a390a3a983649260726352a6218621a94098402130321086b996b898b661a596a392a382a390a38493a983a2735273635261527632a6218621a94098402130321098b696a382a390a38493a983a2738273527381732173a0738073985363526152703287a184714231a62186216321a021a94021309610321082a3)) = box27686_28_gram514_run32 := by decide +kernel

private def box27686_28_gram514_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram514_run32.bind (run row27686Orientation.signs 32 0x649096b898b664a596a390a3a983649260726352a6218621a94098402130321086b996b898b661a596a392a382a390a38493a983a2735273635261527632a6218621a940))).map Grid.toRows)
private def box27686_28_gram514_run64 : Option (Grid 12) := box27686_28_gram514_run64Rows.map Grid.ofRows
private theorem box27686_28_gram514_run64_eq : (box27686_28_gram514_run32.bind (run row27686Orientation.signs 32 0x649096b898b664a596a390a3a983649260726352a6218621a94098402130321086b996b898b661a596a392a382a390a38493a983a2735273635261527632a6218621a940)) = box27686_28_gram514_run64 := by decide +kernel

private def box27686_28_gram514_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram514_run64.bind (run row27686Orientation.signs 2 0x649096b8))).map Grid.toRows)
private def box27686_28_gram514_run96 : Option (Grid 12) := box27686_28_gram514_run96Rows.map Grid.ofRows
private theorem box27686_28_gram514_run96_eq : (box27686_28_gram514_run64.bind (run row27686Orientation.signs 2 0x649096b8)) = box27686_28_gram514_run96 := by decide +kernel

private theorem box27686_28_gram514_run : box27686_28_gram512_right.bind (run row27686Orientation.signs 98 0x649096b898b664a596a390a3a983649260726352a6218621a94098402130321086b996b898b661a596a392a382a390a38493a983a2735273635261527632a6218621a94098402130321098b696a382a390a38493a983a2738273527381732173a0738073985363526152703287a184714231a62186216321a021a94021309610321082a385738473a273827352738173217395436152605254715371403121303210957487a375a352732173a0735073914387a175a1a4715471a3715371437197317031) = box27686_28_gram514_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0x649096b898b664a596a390a3a983649260726352a6218621a94098402130321086b996b898b661a596a392a382a390a38493a983a2735273635261527632a6218621a94098402130321098b696a382a390a38493a983a2738273527381732173a0738073985363526152703287a184714231a62186216321a021a94021309610321082a385738473a273827352738173217395436152605254715371403121303210957487a375a352732173a0735073914387a175a1a4715471a3715371437197317031 box27686_28_gram514_run0_eq (run_from_eq row27686Orientation.signs 32 34 0x649096b898b664a596a390a3a983649260726352a6218621a94098402130321086b996b898b661a596a392a382a390a38493a983a2735273635261527632a6218621a94098402130321098b696a382a390a38493a983a2738273527381732173a0738073985363526152703287a184714231a62186216321a021a94021309610321082a3 box27686_28_gram514_run32_eq (run_from_eq row27686Orientation.signs 32 2 0x649096b898b664a596a390a3a983649260726352a6218621a94098402130321086b996b898b661a596a392a382a390a38493a983a2735273635261527632a6218621a940 box27686_28_gram514_run64_eq (box27686_28_gram514_run96_eq)))

def box27686_28_gram514 : Tree 12 := .close 98 0x649096b898b664a596a390a3a983649260726352a6218621a94098402130321086b996b898b661a596a392a382a390a38493a983a2735273635261527632a6218621a94098402130321098b696a382a390a38493a983a2738273527381732173a0738073985363526152703287a184714231a62186216321a021a94021309610321082a385738473a273827352738173217395436152605254715371403121303210957487a375a352732173a0735073914387a175a1a4715471a3715371437197317031
private theorem box27686_28_gram514_checked : box27686_28_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram512_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram514_run (by decide +kernel)

def box27686_28_gram512 : Tree 12 := .split 7 0x527353713210217375a121303210 1 7 (-64318806807591) box27686_28_gram513 box27686_28_gram514
private theorem box27686_28_gram512_checked : box27686_28_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram508_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram512_run box27686_28_gram512_left_eq box27686_28_gram512_right_eq box27686_28_gram513_checked box27686_28_gram514_checked

def box27686_28_gram508 : Tree 12 := .split 10 0x2173703221306320321075a321736072a3717031 1 10 (107688636678228) box27686_28_gram509 box27686_28_gram512
private theorem box27686_28_gram508_checked : box27686_28_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram498_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram508_run box27686_28_gram508_left_eq box27686_28_gram508_right_eq box27686_28_gram509_checked box27686_28_gram512_checked

def box27686_28_gram498 : Tree 12 := .split 5 0xa9414031437143a7a471 3 7 (-14329785043531) box27686_28_gram499 box27686_28_gram508
theorem box27686_28_gram498_checked : box27686_28_gram498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram497_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram498_run box27686_28_gram498_left_eq box27686_28_gram498_right_eq box27686_28_gram499_checked box27686_28_gram508_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram2710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2709_left.bind (run row27686Orientation.signs 3 0x6152527375a1))).map Grid.toRows)
private def box27686_31_gram2710_run0 : Option (Grid 12) := box27686_31_gram2710_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2710_run0_eq : (box27686_31_gram2709_left.bind (run row27686Orientation.signs 3 0x6152527375a1)) = box27686_31_gram2710_run0 := by decide +kernel

private theorem box27686_31_gram2710_run : box27686_31_gram2709_left.bind (run row27686Orientation.signs 3 0x6152527375a1) = box27686_31_gram2710_run0 :=
  box27686_31_gram2710_run0_eq

private def box27686_31_gram2710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2710_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram2710_left : Option (Grid 12) := box27686_31_gram2710_leftRows.map Grid.ofRows
private theorem box27686_31_gram2710_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2710_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram2710_left := by decide +kernel

private def box27686_31_gram2710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2710_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram2710_right : Option (Grid 12) := box27686_31_gram2710_rightRows.map Grid.ofRows
private theorem box27686_31_gram2710_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2710_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram2710_right := by decide +kernel

private def box27686_31_gram2711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2710_left.bind (run row27686Orientation.signs 7 0x527343a7765375a1a471a3715371))).map Grid.toRows)
private def box27686_31_gram2711_run0 : Option (Grid 12) := box27686_31_gram2711_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2711_run0_eq : (box27686_31_gram2710_left.bind (run row27686Orientation.signs 7 0x527343a7765375a1a471a3715371)) = box27686_31_gram2711_run0 := by decide +kernel

private theorem box27686_31_gram2711_run : box27686_31_gram2710_left.bind (run row27686Orientation.signs 7 0x527343a7765375a1a471a3715371) = box27686_31_gram2711_run0 :=
  box27686_31_gram2711_run0_eq

private def box27686_31_gram2711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2711_run0 0 0 3 7 (39811208868844) false).map Grid.toRows)
private def box27686_31_gram2711_left : Option (Grid 12) := box27686_31_gram2711_leftRows.map Grid.ofRows
private theorem box27686_31_gram2711_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2711_run0 0 0 3 7 (39811208868844) false = box27686_31_gram2711_left := by decide +kernel

private def box27686_31_gram2711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2711_run0 0 0 3 7 (39811208868844) true).map Grid.toRows)
private def box27686_31_gram2711_right : Option (Grid 12) := box27686_31_gram2711_rightRows.map Grid.ofRows
private theorem box27686_31_gram2711_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2711_run0 0 0 3 7 (39811208868844) true = box27686_31_gram2711_right := by decide +kernel

private def box27686_31_gram2712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2711_left.bind (run row27686Orientation.signs 31 0x61a5a2732173a621321061a521733210a273217332108173217387a197319140321081732173914390434031321043a787a32173a6536352a37143717031))).map Grid.toRows)
private def box27686_31_gram2712_run0 : Option (Grid 12) := box27686_31_gram2712_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2712_run0_eq : (box27686_31_gram2711_left.bind (run row27686Orientation.signs 31 0x61a5a2732173a621321061a521733210a273217332108173217387a197319140321081732173914390434031321043a787a32173a6536352a37143717031)) = box27686_31_gram2712_run0 := by decide +kernel

private theorem box27686_31_gram2712_run : box27686_31_gram2711_left.bind (run row27686Orientation.signs 31 0x61a5a2732173a621321061a521733210a273217332108173217387a197319140321081732173914390434031321043a787a32173a6536352a37143717031) = box27686_31_gram2712_run0 :=
  box27686_31_gram2712_run0_eq

private def box27686_31_gram2712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2712_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram2712_left : Option (Grid 12) := box27686_31_gram2712_leftRows.map Grid.ofRows
private theorem box27686_31_gram2712_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2712_run0 0 0 1 10 (125664754436259) false = box27686_31_gram2712_left := by decide +kernel

private def box27686_31_gram2712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2712_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram2712_right : Option (Grid 12) := box27686_31_gram2712_rightRows.map Grid.ofRows
private theorem box27686_31_gram2712_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2712_run0 0 0 1 10 (125664754436259) true = box27686_31_gram2712_right := by decide +kernel

private def box27686_31_gram2713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2712_left.bind (run row27686Orientation.signs 32 0x63b8b39898b66352967197318621762198409140321086b996b884a798b661a5827352738173217380739143904387a182a1967153714031a621862176219840321084a743a761a587a382a380a3a273827381732173a073807387a175a182a1a471a371a6213210))).map Grid.toRows)
private def box27686_31_gram2713_run0 : Option (Grid 12) := box27686_31_gram2713_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2713_run0_eq : (box27686_31_gram2712_left.bind (run row27686Orientation.signs 32 0x63b8b39898b66352967197318621762198409140321086b996b884a798b661a5827352738173217380739143904387a182a1967153714031a621862176219840321084a743a761a587a382a380a3a273827381732173a073807387a175a182a1a471a371a6213210)) = box27686_31_gram2713_run0 := by decide +kernel

private def box27686_31_gram2713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2713_run0.bind (run row27686Orientation.signs 20 0x63b8b39898b66352967197318621762198409140321086b996b884a798b661a58273527381732173))).map Grid.toRows)
private def box27686_31_gram2713_run32 : Option (Grid 12) := box27686_31_gram2713_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2713_run32_eq : (box27686_31_gram2713_run0.bind (run row27686Orientation.signs 20 0x63b8b39898b66352967197318621762198409140321086b996b884a798b661a58273527381732173)) = box27686_31_gram2713_run32 := by decide +kernel

private theorem box27686_31_gram2713_run : box27686_31_gram2712_left.bind (run row27686Orientation.signs 52 0x63b8b39898b66352967197318621762198409140321086b996b884a798b661a5827352738173217380739143904387a182a1967153714031a621862176219840321084a743a761a587a382a380a3a273827381732173a073807387a175a182a1a471a371a6213210) = box27686_31_gram2713_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x63b8b39898b66352967197318621762198409140321086b996b884a798b661a5827352738173217380739143904387a182a1967153714031a621862176219840321084a743a761a587a382a380a3a273827381732173a073807387a175a182a1a471a371a6213210 box27686_31_gram2713_run0_eq (box27686_31_gram2713_run32_eq)

def box27686_31_gram2713 : Tree 12 := .close 52 0x63b8b39898b66352967197318621762198409140321086b996b884a798b661a5827352738173217380739143904387a182a1967153714031a621862176219840321084a743a761a587a382a380a3a273827381732173a073807387a175a182a1a471a371a6213210
private theorem box27686_31_gram2713_checked : box27686_31_gram2713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2712_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2713_run (by decide +kernel)

private def box27686_31_gram2714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2712_right.bind (run row27686Orientation.signs 32 0x63a996b898b66375a963a653a382763296718261973186217621a94098409140321086b963b996b8b39898b682a390a3a2738173217380736352967186219840321086b996b884a798b661a587a182a196719731a62186217621a9409840914084a761a582a390a3a2735273817321738073914387a182a153714031a621a940321043a7a97487a3a273827381732173a07387a175a1a471a3713210))).map Grid.toRows)
private def box27686_31_gram2714_run0 : Option (Grid 12) := box27686_31_gram2714_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2714_run0_eq : (box27686_31_gram2712_right.bind (run row27686Orientation.signs 32 0x63a996b898b66375a963a653a382763296718261973186217621a94098409140321086b963b996b8b39898b682a390a3a2738173217380736352967186219840321086b996b884a798b661a587a182a196719731a62186217621a9409840914084a761a582a390a3a2735273817321738073914387a182a153714031a621a940321043a7a97487a3a273827381732173a07387a175a1a471a3713210)) = box27686_31_gram2714_run0 := by decide +kernel

private def box27686_31_gram2714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2714_run0.bind (run row27686Orientation.signs 32 0x63a996b898b66375a963a653a382763296718261973186217621a94098409140321086b963b996b8b39898b682a390a3a2738173217380736352967186219840321086b996b884a798b661a587a182a196719731a62186217621a940))).map Grid.toRows)
private def box27686_31_gram2714_run32 : Option (Grid 12) := box27686_31_gram2714_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2714_run32_eq : (box27686_31_gram2714_run0.bind (run row27686Orientation.signs 32 0x63a996b898b66375a963a653a382763296718261973186217621a94098409140321086b963b996b8b39898b682a390a3a2738173217380736352967186219840321086b996b884a798b661a587a182a196719731a62186217621a940)) = box27686_31_gram2714_run32 := by decide +kernel

private def box27686_31_gram2714_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2714_run32.bind (run row27686Orientation.signs 14 0x63a996b898b66375a963a653a382763296718261973186217621a940))).map Grid.toRows)
private def box27686_31_gram2714_run64 : Option (Grid 12) := box27686_31_gram2714_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2714_run64_eq : (box27686_31_gram2714_run32.bind (run row27686Orientation.signs 14 0x63a996b898b66375a963a653a382763296718261973186217621a940)) = box27686_31_gram2714_run64 := by decide +kernel

private theorem box27686_31_gram2714_run : box27686_31_gram2712_right.bind (run row27686Orientation.signs 78 0x63a996b898b66375a963a653a382763296718261973186217621a94098409140321086b963b996b8b39898b682a390a3a2738173217380736352967186219840321086b996b884a798b661a587a182a196719731a62186217621a9409840914084a761a582a390a3a2735273817321738073914387a182a153714031a621a940321043a7a97487a3a273827381732173a07387a175a1a471a3713210) = box27686_31_gram2714_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x63a996b898b66375a963a653a382763296718261973186217621a94098409140321086b963b996b8b39898b682a390a3a2738173217380736352967186219840321086b996b884a798b661a587a182a196719731a62186217621a9409840914084a761a582a390a3a2735273817321738073914387a182a153714031a621a940321043a7a97487a3a273827381732173a07387a175a1a471a3713210 box27686_31_gram2714_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x63a996b898b66375a963a653a382763296718261973186217621a94098409140321086b963b996b8b39898b682a390a3a2738173217380736352967186219840321086b996b884a798b661a587a182a196719731a62186217621a940 box27686_31_gram2714_run32_eq (box27686_31_gram2714_run64_eq))

def box27686_31_gram2714 : Tree 12 := .close 78 0x63a996b898b66375a963a653a382763296718261973186217621a94098409140321086b963b996b8b39898b682a390a3a2738173217380736352967186219840321086b996b884a798b661a587a182a196719731a62186217621a9409840914084a761a582a390a3a2735273817321738073914387a182a153714031a621a940321043a7a97487a3a273827381732173a07387a175a1a471a3713210
private theorem box27686_31_gram2714_checked : box27686_31_gram2714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2712_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2714_run (by decide +kernel)

def box27686_31_gram2712 : Tree 12 := .split 31 0x61a5a2732173a621321061a521733210a273217332108173217387a197319140321081732173914390434031321043a787a32173a6536352a37143717031 1 10 (125664754436259) box27686_31_gram2713 box27686_31_gram2714
private theorem box27686_31_gram2712_checked : box27686_31_gram2712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2711_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2712_run box27686_31_gram2712_left_eq box27686_31_gram2712_right_eq box27686_31_gram2713_checked box27686_31_gram2714_checked

private def box27686_31_gram2715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2711_right.bind (run row27686Orientation.signs 32 0x61a52173a621321061a52173a62132102173321061a521733210a273217332108173217387a132108173217387a132108273817321739731914032102173914390434031321043a787a32173a6536352a37143717031))).map Grid.toRows)
private def box27686_31_gram2715_run0 : Option (Grid 12) := box27686_31_gram2715_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2715_run0_eq : (box27686_31_gram2711_right.bind (run row27686Orientation.signs 32 0x61a52173a621321061a52173a62132102173321061a521733210a273217332108173217387a132108173217387a132108273817321739731914032102173914390434031321043a787a32173a6536352a37143717031)) = box27686_31_gram2715_run0 := by decide +kernel

private def box27686_31_gram2715_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2715_run0.bind (run row27686Orientation.signs 11 0x61a52173a621321061a52173a62132102173321061a5))).map Grid.toRows)
private def box27686_31_gram2715_run32 : Option (Grid 12) := box27686_31_gram2715_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2715_run32_eq : (box27686_31_gram2715_run0.bind (run row27686Orientation.signs 11 0x61a52173a621321061a52173a62132102173321061a5)) = box27686_31_gram2715_run32 := by decide +kernel

private theorem box27686_31_gram2715_run : box27686_31_gram2711_right.bind (run row27686Orientation.signs 43 0x61a52173a621321061a52173a62132102173321061a521733210a273217332108173217387a132108173217387a132108273817321739731914032102173914390434031321043a787a32173a6536352a37143717031) = box27686_31_gram2715_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x61a52173a621321061a52173a62132102173321061a521733210a273217332108173217387a132108173217387a132108273817321739731914032102173914390434031321043a787a32173a6536352a37143717031 box27686_31_gram2715_run0_eq (box27686_31_gram2715_run32_eq)

private def box27686_31_gram2715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2715_run32 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram2715_left : Option (Grid 12) := box27686_31_gram2715_leftRows.map Grid.ofRows
private theorem box27686_31_gram2715_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2715_run32 0 0 1 10 (125664754436259) false = box27686_31_gram2715_left := by decide +kernel

private def box27686_31_gram2715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2715_run32 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram2715_right : Option (Grid 12) := box27686_31_gram2715_rightRows.map Grid.ofRows
private theorem box27686_31_gram2715_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2715_run32 0 0 1 10 (125664754436259) true = box27686_31_gram2715_right := by decide +kernel

private def box27686_31_gram2716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2715_left.bind (run row27686Orientation.signs 32 0x2186216582a3a27352738173a38261828732826186b996b898b661a5827381739671a62186217621984084a761a587a382a380a3a273a073807387a175a182a1a471a371a621))).map Grid.toRows)
private def box27686_31_gram2716_run0 : Option (Grid 12) := box27686_31_gram2716_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2716_run0_eq : (box27686_31_gram2715_left.bind (run row27686Orientation.signs 32 0x2186216582a3a27352738173a38261828732826186b996b898b661a5827381739671a62186217621984084a761a587a382a380a3a273a073807387a175a182a1a471a371a621)) = box27686_31_gram2716_run0 := by decide +kernel

private def box27686_31_gram2716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2716_run0.bind (run row27686Orientation.signs 3 0x2186216582a3))).map Grid.toRows)
private def box27686_31_gram2716_run32 : Option (Grid 12) := box27686_31_gram2716_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2716_run32_eq : (box27686_31_gram2716_run0.bind (run row27686Orientation.signs 3 0x2186216582a3)) = box27686_31_gram2716_run32 := by decide +kernel

private theorem box27686_31_gram2716_run : box27686_31_gram2715_left.bind (run row27686Orientation.signs 35 0x2186216582a3a27352738173a38261828732826186b996b898b661a5827381739671a62186217621984084a761a587a382a380a3a273a073807387a175a182a1a471a371a621) = box27686_31_gram2716_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x2186216582a3a27352738173a38261828732826186b996b898b661a5827381739671a62186217621984084a761a587a382a380a3a273a073807387a175a182a1a471a371a621 box27686_31_gram2716_run0_eq (box27686_31_gram2716_run32_eq)

def box27686_31_gram2716 : Tree 12 := .close 35 0x2186216582a3a27352738173a38261828732826186b996b898b661a5827381739671a62186217621984084a761a587a382a380a3a273a073807387a175a182a1a471a371a621
private theorem box27686_31_gram2716_checked : box27686_31_gram2716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2715_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2716_run (by decide +kernel)

private def box27686_31_gram2717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2715_right.bind (run row27686Orientation.signs 32 0x7564765464937653645363727632768186b963b996b8b39898b664a5817387a196719731862176219840914086b996b884a798b661a58173217380739143904387a19671537153414031a62186219840321084a743a7617587a382a3a27381732173807387a175a154a182a1a471a37176213210))).map Grid.toRows)
private def box27686_31_gram2717_run0 : Option (Grid 12) := box27686_31_gram2717_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2717_run0_eq : (box27686_31_gram2715_right.bind (run row27686Orientation.signs 32 0x7564765464937653645363727632768186b963b996b8b39898b664a5817387a196719731862176219840914086b996b884a798b661a58173217380739143904387a19671537153414031a62186219840321084a743a7617587a382a3a27381732173807387a175a154a182a1a471a37176213210)) = box27686_31_gram2717_run0 := by decide +kernel

private def box27686_31_gram2717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2717_run0.bind (run row27686Orientation.signs 26 0x7564765464937653645363727632768186b963b996b8b39898b664a5817387a196719731862176219840914086b996b884a798b6))).map Grid.toRows)
private def box27686_31_gram2717_run32 : Option (Grid 12) := box27686_31_gram2717_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2717_run32_eq : (box27686_31_gram2717_run0.bind (run row27686Orientation.signs 26 0x7564765464937653645363727632768186b963b996b8b39898b664a5817387a196719731862176219840914086b996b884a798b6)) = box27686_31_gram2717_run32 := by decide +kernel

private theorem box27686_31_gram2717_run : box27686_31_gram2715_right.bind (run row27686Orientation.signs 58 0x7564765464937653645363727632768186b963b996b8b39898b664a5817387a196719731862176219840914086b996b884a798b661a58173217380739143904387a19671537153414031a62186219840321084a743a7617587a382a3a27381732173807387a175a154a182a1a471a37176213210) = box27686_31_gram2717_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x7564765464937653645363727632768186b963b996b8b39898b664a5817387a196719731862176219840914086b996b884a798b661a58173217380739143904387a19671537153414031a62186219840321084a743a7617587a382a3a27381732173807387a175a154a182a1a471a37176213210 box27686_31_gram2717_run0_eq (box27686_31_gram2717_run32_eq)

def box27686_31_gram2717 : Tree 12 := .close 58 0x7564765464937653645363727632768186b963b996b8b39898b664a5817387a196719731862176219840914086b996b884a798b661a58173217380739143904387a19671537153414031a62186219840321084a743a7617587a382a3a27381732173807387a175a154a182a1a471a37176213210
private theorem box27686_31_gram2717_checked : box27686_31_gram2717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2715_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2717_run (by decide +kernel)

def box27686_31_gram2715 : Tree 12 := .split 43 0x61a52173a621321061a52173a62132102173321061a521733210a273217332108173217387a132108173217387a132108273817321739731914032102173914390434031321043a787a32173a6536352a37143717031 1 10 (125664754436259) box27686_31_gram2716 box27686_31_gram2717
private theorem box27686_31_gram2715_checked : box27686_31_gram2715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2711_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2715_run box27686_31_gram2715_left_eq box27686_31_gram2715_right_eq box27686_31_gram2716_checked box27686_31_gram2717_checked

def box27686_31_gram2711 : Tree 12 := .split 7 0x527343a7765375a1a471a3715371 3 7 (39811208868844) box27686_31_gram2712 box27686_31_gram2715
private theorem box27686_31_gram2711_checked : box27686_31_gram2711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2710_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2711_run box27686_31_gram2711_left_eq box27686_31_gram2711_right_eq box27686_31_gram2712_checked box27686_31_gram2715_checked

private def box27686_31_gram2718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2710_right.bind (run row27686Orientation.signs 2 0xa4714371))).map Grid.toRows)
private def box27686_31_gram2718_run0 : Option (Grid 12) := box27686_31_gram2718_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2718_run0_eq : (box27686_31_gram2710_right.bind (run row27686Orientation.signs 2 0xa4714371)) = box27686_31_gram2718_run0 := by decide +kernel

private theorem box27686_31_gram2718_run : box27686_31_gram2710_right.bind (run row27686Orientation.signs 2 0xa4714371) = box27686_31_gram2718_run0 :=
  box27686_31_gram2718_run0_eq

private def box27686_31_gram2718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2718_run0 0 0 3 7 (39811208868844) false).map Grid.toRows)
private def box27686_31_gram2718_left : Option (Grid 12) := box27686_31_gram2718_leftRows.map Grid.ofRows
private theorem box27686_31_gram2718_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2718_run0 0 0 3 7 (39811208868844) false = box27686_31_gram2718_left := by decide +kernel

private def box27686_31_gram2718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2718_run0 0 0 3 7 (39811208868844) true).map Grid.toRows)
private def box27686_31_gram2718_right : Option (Grid 12) := box27686_31_gram2718_rightRows.map Grid.ofRows
private theorem box27686_31_gram2718_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2718_run0 0 0 3 7 (39811208868844) true = box27686_31_gram2718_right := by decide +kernel

private def box27686_31_gram2719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2718_left.bind (run row27686Orientation.signs 32 0x61a5a621321061a5a273a6212130321021732130321061a5a2732173703221303210217321303210b7949731a6219140213032102173914340312130321043a787a3a2732173a3717031))).map Grid.toRows)
private def box27686_31_gram2719_run0 : Option (Grid 12) := box27686_31_gram2719_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2719_run0_eq : (box27686_31_gram2718_left.bind (run row27686Orientation.signs 32 0x61a5a621321061a5a273a6212130321021732130321061a5a2732173703221303210217321303210b7949731a6219140213032102173914340312130321043a787a3a2732173a3717031)) = box27686_31_gram2719_run0 := by decide +kernel

private def box27686_31_gram2719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2719_run0.bind (run row27686Orientation.signs 5 0x61a5a621321061a5a273))).map Grid.toRows)
private def box27686_31_gram2719_run32 : Option (Grid 12) := box27686_31_gram2719_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2719_run32_eq : (box27686_31_gram2719_run0.bind (run row27686Orientation.signs 5 0x61a5a621321061a5a273)) = box27686_31_gram2719_run32 := by decide +kernel

private theorem box27686_31_gram2719_run : box27686_31_gram2718_left.bind (run row27686Orientation.signs 37 0x61a5a621321061a5a273a6212130321021732130321061a5a2732173703221303210217321303210b7949731a6219140213032102173914340312130321043a787a3a2732173a3717031) = box27686_31_gram2719_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x61a5a621321061a5a273a6212130321021732130321061a5a2732173703221303210217321303210b7949731a6219140213032102173914340312130321043a787a3a2732173a3717031 box27686_31_gram2719_run0_eq (box27686_31_gram2719_run32_eq)

private def box27686_31_gram2719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2719_run32 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram2719_left : Option (Grid 12) := box27686_31_gram2719_leftRows.map Grid.ofRows
private theorem box27686_31_gram2719_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2719_run32 0 0 1 10 (125664754436259) false = box27686_31_gram2719_left := by decide +kernel

private def box27686_31_gram2719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2719_run32 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram2719_right : Option (Grid 12) := box27686_31_gram2719_rightRows.map Grid.ofRows
private theorem box27686_31_gram2719_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2719_run32 0 0 1 10 (125664754436259) true = box27686_31_gram2719_right := by decide +kernel

private def box27686_31_gram2720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2719_left.bind (run row27686Orientation.signs 32 0xb265b593b2835263b37163b996b898b6b586b376b17661a5b375b193b783b781b38163718541a621862176219840964096b898b6b586b17664a561a5b785b175b165b78385738173607287a184a1847164718541a6218621762198409640b58664a561a58173807360726352605287a184a18471647185415031a6218621762184a761a5957482a3857382735273817350739753954387a15371a62161a5957487a3a273817387a175a154a182a1a471a371a621))).map Grid.toRows)
private def box27686_31_gram2720_run0 : Option (Grid 12) := box27686_31_gram2720_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2720_run0_eq : (box27686_31_gram2719_left.bind (run row27686Orientation.signs 32 0xb265b593b2835263b37163b996b898b6b586b376b17661a5b375b193b783b781b38163718541a621862176219840964096b898b6b586b17664a561a5b785b175b165b78385738173607287a184a1847164718541a6218621762198409640b58664a561a58173807360726352605287a184a18471647185415031a6218621762184a761a5957482a3857382735273817350739753954387a15371a62161a5957487a3a273817387a175a154a182a1a471a371a621)) = box27686_31_gram2720_run0 := by decide +kernel

private def box27686_31_gram2720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2720_run0.bind (run row27686Orientation.signs 32 0xb265b593b2835263b37163b996b898b6b586b376b17661a5b375b193b783b781b38163718541a621862176219840964096b898b6b586b17664a561a5b785b175b165b78385738173607287a184a1847164718541a6218621762198409640b58664a561a58173807360726352605287a184a18471))).map Grid.toRows)
private def box27686_31_gram2720_run32 : Option (Grid 12) := box27686_31_gram2720_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2720_run32_eq : (box27686_31_gram2720_run0.bind (run row27686Orientation.signs 32 0xb265b593b2835263b37163b996b898b6b586b376b17661a5b375b193b783b781b38163718541a621862176219840964096b898b6b586b17664a561a5b785b175b165b78385738173607287a184a1847164718541a6218621762198409640b58664a561a58173807360726352605287a184a18471)) = box27686_31_gram2720_run32 := by decide +kernel

private def box27686_31_gram2720_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2720_run32.bind (run row27686Orientation.signs 26 0xb265b593b2835263b37163b996b898b6b586b376b17661a5b375b193b783b781b38163718541a621862176219840964096b898b6))).map Grid.toRows)
private def box27686_31_gram2720_run64 : Option (Grid 12) := box27686_31_gram2720_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2720_run64_eq : (box27686_31_gram2720_run32.bind (run row27686Orientation.signs 26 0xb265b593b2835263b37163b996b898b6b586b376b17661a5b375b193b783b781b38163718541a621862176219840964096b898b6)) = box27686_31_gram2720_run64 := by decide +kernel

private theorem box27686_31_gram2720_run : box27686_31_gram2719_left.bind (run row27686Orientation.signs 90 0xb265b593b2835263b37163b996b898b6b586b376b17661a5b375b193b783b781b38163718541a621862176219840964096b898b6b586b17664a561a5b785b175b165b78385738173607287a184a1847164718541a6218621762198409640b58664a561a58173807360726352605287a184a18471647185415031a6218621762184a761a5957482a3857382735273817350739753954387a15371a62161a5957487a3a273817387a175a154a182a1a471a371a621) = box27686_31_gram2720_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0xb265b593b2835263b37163b996b898b6b586b376b17661a5b375b193b783b781b38163718541a621862176219840964096b898b6b586b17664a561a5b785b175b165b78385738173607287a184a1847164718541a6218621762198409640b58664a561a58173807360726352605287a184a18471647185415031a6218621762184a761a5957482a3857382735273817350739753954387a15371a62161a5957487a3a273817387a175a154a182a1a471a371a621 box27686_31_gram2720_run0_eq (run_from_eq row27686Orientation.signs 32 26 0xb265b593b2835263b37163b996b898b6b586b376b17661a5b375b193b783b781b38163718541a621862176219840964096b898b6b586b17664a561a5b785b175b165b78385738173607287a184a1847164718541a6218621762198409640b58664a561a58173807360726352605287a184a18471 box27686_31_gram2720_run32_eq (box27686_31_gram2720_run64_eq))

def box27686_31_gram2720 : Tree 12 := .close 90 0xb265b593b2835263b37163b996b898b6b586b376b17661a5b375b193b783b781b38163718541a621862176219840964096b898b6b586b17664a561a5b785b175b165b78385738173607287a184a1847164718541a6218621762198409640b58664a561a58173807360726352605287a184a18471647185415031a6218621762184a761a5957482a3857382735273817350739753954387a15371a62161a5957487a3a273817387a175a154a182a1a471a371a621
private theorem box27686_31_gram2720_checked : box27686_31_gram2720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2719_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2720_run (by decide +kernel)

private def box27686_31_gram2721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2719_right.bind (run row27686Orientation.signs 7 0x827387a1403143a754a182a1a371))).map Grid.toRows)
private def box27686_31_gram2721_run0 : Option (Grid 12) := box27686_31_gram2721_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2721_run0_eq : (box27686_31_gram2719_right.bind (run row27686Orientation.signs 7 0x827387a1403143a754a182a1a371)) = box27686_31_gram2721_run0 := by decide +kernel

private theorem box27686_31_gram2721_run : box27686_31_gram2719_right.bind (run row27686Orientation.signs 7 0x827387a1403143a754a182a1a371) = box27686_31_gram2721_run0 :=
  box27686_31_gram2721_run0_eq

private def box27686_31_gram2721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2721_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2721_left : Option (Grid 12) := box27686_31_gram2721_leftRows.map Grid.ofRows
private theorem box27686_31_gram2721_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2721_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram2721_left := by decide +kernel

private def box27686_31_gram2721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2721_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2721_right : Option (Grid 12) := box27686_31_gram2721_rightRows.map Grid.ofRows
private theorem box27686_31_gram2721_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2721_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram2721_right := by decide +kernel

private def box27686_31_gram2722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2721_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5617582a38173217396719731a621862176219840321084a7617587a382a380a3a27381732173a07380739143904375a1a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram2722_run0 : Option (Grid 12) := box27686_31_gram2722_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2722_run0_eq : (box27686_31_gram2721_left.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5617582a38173217396719731a621862176219840321084a7617587a382a380a3a27381732173a07380739143904375a1a471a371437170317621)) = box27686_31_gram2722_run0 := by decide +kernel

private def box27686_31_gram2722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2722_run0.bind (run row27686Orientation.signs 2 0x862186b9))).map Grid.toRows)
private def box27686_31_gram2722_run32 : Option (Grid 12) := box27686_31_gram2722_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2722_run32_eq : (box27686_31_gram2722_run0.bind (run row27686Orientation.signs 2 0x862186b9)) = box27686_31_gram2722_run32 := by decide +kernel

private theorem box27686_31_gram2722_run : box27686_31_gram2721_left.bind (run row27686Orientation.signs 34 0x862186b996b898b661a5617582a38173217396719731a621862176219840321084a7617587a382a380a3a27381732173a07380739143904375a1a471a371437170317621) = box27686_31_gram2722_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x862186b996b898b661a5617582a38173217396719731a621862176219840321084a7617587a382a380a3a27381732173a07380739143904375a1a471a371437170317621 box27686_31_gram2722_run0_eq (box27686_31_gram2722_run32_eq)

def box27686_31_gram2722 : Tree 12 := .close 34 0x862186b996b898b661a5617582a38173217396719731a621862176219840321084a7617587a382a380a3a27381732173a07380739143904375a1a471a371437170317621
private theorem box27686_31_gram2722_checked : box27686_31_gram2722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2721_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2722_run (by decide +kernel)

private def box27686_31_gram2723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2721_right.bind (run row27686Orientation.signs 30 0xb265b593b283827352739543b571b371537143a7b1766175b794b384b184957487a3b193b7839743914384a287a175a1a4715471a371437142717621))).map Grid.toRows)
private def box27686_31_gram2723_run0 : Option (Grid 12) := box27686_31_gram2723_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2723_run0_eq : (box27686_31_gram2721_right.bind (run row27686Orientation.signs 30 0xb265b593b283827352739543b571b371537143a7b1766175b794b384b184957487a3b193b7839743914384a287a175a1a4715471a371437142717621)) = box27686_31_gram2723_run0 := by decide +kernel

private theorem box27686_31_gram2723_run : box27686_31_gram2721_right.bind (run row27686Orientation.signs 30 0xb265b593b283827352739543b571b371537143a7b1766175b794b384b184957487a3b193b7839743914384a287a175a1a4715471a371437142717621) = box27686_31_gram2723_run0 :=
  box27686_31_gram2723_run0_eq

def box27686_31_gram2723 : Tree 12 := .close 30 0xb265b593b283827352739543b571b371537143a7b1766175b794b384b184957487a3b193b7839743914384a287a175a1a4715471a371437142717621
private theorem box27686_31_gram2723_checked : box27686_31_gram2723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2721_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2723_run (by decide +kernel)

def box27686_31_gram2721 : Tree 12 := .split 7 0x827387a1403143a754a182a1a371 1 7 (-35863253350089) box27686_31_gram2722 box27686_31_gram2723
private theorem box27686_31_gram2721_checked : box27686_31_gram2721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2719_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2721_run box27686_31_gram2721_left_eq box27686_31_gram2721_right_eq box27686_31_gram2722_checked box27686_31_gram2723_checked

def box27686_31_gram2719 : Tree 12 := .split 37 0x61a5a621321061a5a273a6212130321021732130321061a5a2732173703221303210217321303210b7949731a6219140213032102173914340312130321043a787a3a2732173a3717031 1 10 (125664754436259) box27686_31_gram2720 box27686_31_gram2721
private theorem box27686_31_gram2719_checked : box27686_31_gram2719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2718_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2719_run box27686_31_gram2719_left_eq box27686_31_gram2719_right_eq box27686_31_gram2720_checked box27686_31_gram2721_checked

private def box27686_31_gram2724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2718_right.bind (run row27686Orientation.signs 28 0x76212130321061a5a6212130321061a5a2732173a62161a5a62121303210a273827321303210b79421739731321087a321739143a3714371))).map Grid.toRows)
private def box27686_31_gram2724_run0 : Option (Grid 12) := box27686_31_gram2724_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2724_run0_eq : (box27686_31_gram2718_right.bind (run row27686Orientation.signs 28 0x76212130321061a5a6212130321061a5a2732173a62161a5a62121303210a273827321303210b79421739731321087a321739143a3714371)) = box27686_31_gram2724_run0 := by decide +kernel

private theorem box27686_31_gram2724_run : box27686_31_gram2718_right.bind (run row27686Orientation.signs 28 0x76212130321061a5a6212130321061a5a2732173a62161a5a62121303210a273827321303210b79421739731321087a321739143a3714371) = box27686_31_gram2724_run0 :=
  box27686_31_gram2724_run0_eq

private def box27686_31_gram2724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2724_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram2724_left : Option (Grid 12) := box27686_31_gram2724_leftRows.map Grid.ofRows
private theorem box27686_31_gram2724_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2724_run0 0 0 1 10 (125664754436259) false = box27686_31_gram2724_left := by decide +kernel

private def box27686_31_gram2724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2724_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram2724_right : Option (Grid 12) := box27686_31_gram2724_rightRows.map Grid.ofRows
private theorem box27686_31_gram2724_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2724_run0 0 0 1 10 (125664754436259) true = box27686_31_gram2724_right := by decide +kernel

private def box27686_31_gram2725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2724_left.bind (run row27686Orientation.signs 32 0x52b6b593b283b371b176b781b165b193b375b781b586854186218573817387a184a1957452738173975395439143537184a743a7b1756175957487a382a3b783a27387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2725_run0 : Option (Grid 12) := box27686_31_gram2725_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2725_run0_eq : (box27686_31_gram2724_left.bind (run row27686Orientation.signs 32 0x52b6b593b283b371b176b781b165b193b375b781b586854186218573817387a184a1957452738173975395439143537184a743a7b1756175957487a382a3b783a27387a175a154a182a1a471a371)) = box27686_31_gram2725_run0 := by decide +kernel

private def box27686_31_gram2725_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2725_run0.bind (run row27686Orientation.signs 7 0x52b6b593b283b371b176b781b165))).map Grid.toRows)
private def box27686_31_gram2725_run32 : Option (Grid 12) := box27686_31_gram2725_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2725_run32_eq : (box27686_31_gram2725_run0.bind (run row27686Orientation.signs 7 0x52b6b593b283b371b176b781b165)) = box27686_31_gram2725_run32 := by decide +kernel

private theorem box27686_31_gram2725_run : box27686_31_gram2724_left.bind (run row27686Orientation.signs 39 0x52b6b593b283b371b176b781b165b193b375b781b586854186218573817387a184a1957452738173975395439143537184a743a7b1756175957487a382a3b783a27387a175a154a182a1a471a371) = box27686_31_gram2725_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x52b6b593b283b371b176b781b165b193b375b781b586854186218573817387a184a1957452738173975395439143537184a743a7b1756175957487a382a3b783a27387a175a154a182a1a471a371 box27686_31_gram2725_run0_eq (box27686_31_gram2725_run32_eq)

def box27686_31_gram2725 : Tree 12 := .close 39 0x52b6b593b283b371b176b781b165b193b375b781b586854186218573817387a184a1957452738173975395439143537184a743a7b1756175957487a382a3b783a27387a175a154a182a1a471a371
private theorem box27686_31_gram2725_checked : box27686_31_gram2725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2724_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2725_run (by decide +kernel)

private def box27686_31_gram2726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2724_right.bind (run row27686Orientation.signs 12 0xa974817397319143403143a7957487a387a175a154a1a371))).map Grid.toRows)
private def box27686_31_gram2726_run0 : Option (Grid 12) := box27686_31_gram2726_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2726_run0_eq : (box27686_31_gram2724_right.bind (run row27686Orientation.signs 12 0xa974817397319143403143a7957487a387a175a154a1a371)) = box27686_31_gram2726_run0 := by decide +kernel

private theorem box27686_31_gram2726_run : box27686_31_gram2724_right.bind (run row27686Orientation.signs 12 0xa974817397319143403143a7957487a387a175a154a1a371) = box27686_31_gram2726_run0 :=
  box27686_31_gram2726_run0_eq

private def box27686_31_gram2726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2726_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2726_left : Option (Grid 12) := box27686_31_gram2726_leftRows.map Grid.ofRows
private theorem box27686_31_gram2726_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2726_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram2726_left := by decide +kernel

private def box27686_31_gram2726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2726_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2726_right : Option (Grid 12) := box27686_31_gram2726_rightRows.map Grid.ofRows
private theorem box27686_31_gram2726_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2726_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram2726_right := by decide +kernel

private def box27686_31_gram2727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2726_left.bind (run row27686Orientation.signs 25 0x86b996b898b69671973186217621984084a7617587a382a380a3a27381732173a07380739143904375a1a471a37143717031))).map Grid.toRows)
private def box27686_31_gram2727_run0 : Option (Grid 12) := box27686_31_gram2727_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2727_run0_eq : (box27686_31_gram2726_left.bind (run row27686Orientation.signs 25 0x86b996b898b69671973186217621984084a7617587a382a380a3a27381732173a07380739143904375a1a471a37143717031)) = box27686_31_gram2727_run0 := by decide +kernel

private theorem box27686_31_gram2727_run : box27686_31_gram2726_left.bind (run row27686Orientation.signs 25 0x86b996b898b69671973186217621984084a7617587a382a380a3a27381732173a07380739143904375a1a471a37143717031) = box27686_31_gram2727_run0 :=
  box27686_31_gram2727_run0_eq

def box27686_31_gram2727 : Tree 12 := .close 25 0x86b996b898b69671973186217621984084a7617587a382a380a3a27381732173a07380739143904375a1a471a37143717031
private theorem box27686_31_gram2727_checked : box27686_31_gram2727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2726_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2727_run (by decide +kernel)

private def box27686_31_gram2728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2726_right.bind (run row27686Orientation.signs 32 0x3261321063b996b898b6b37661a596756175b794b38421739753954398a282a1b7815371954153419731a6218621762192a02130321084a743a763756175a97482a390a3a273827381732173a07397539543914387a175a1a4715471a37163715371437170317621))).map Grid.toRows)
private def box27686_31_gram2728_run0 : Option (Grid 12) := box27686_31_gram2728_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2728_run0_eq : (box27686_31_gram2726_right.bind (run row27686Orientation.signs 32 0x3261321063b996b898b6b37661a596756175b794b38421739753954398a282a1b7815371954153419731a6218621762192a02130321084a743a763756175a97482a390a3a273827381732173a07397539543914387a175a1a4715471a37163715371437170317621)) = box27686_31_gram2728_run0 := by decide +kernel

private def box27686_31_gram2728_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2728_run0.bind (run row27686Orientation.signs 20 0x3261321063b996b898b6b37661a596756175b794b38421739753954398a282a1b781537195415341))).map Grid.toRows)
private def box27686_31_gram2728_run32 : Option (Grid 12) := box27686_31_gram2728_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2728_run32_eq : (box27686_31_gram2728_run0.bind (run row27686Orientation.signs 20 0x3261321063b996b898b6b37661a596756175b794b38421739753954398a282a1b781537195415341)) = box27686_31_gram2728_run32 := by decide +kernel

private theorem box27686_31_gram2728_run : box27686_31_gram2726_right.bind (run row27686Orientation.signs 52 0x3261321063b996b898b6b37661a596756175b794b38421739753954398a282a1b7815371954153419731a6218621762192a02130321084a743a763756175a97482a390a3a273827381732173a07397539543914387a175a1a4715471a37163715371437170317621) = box27686_31_gram2728_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x3261321063b996b898b6b37661a596756175b794b38421739753954398a282a1b7815371954153419731a6218621762192a02130321084a743a763756175a97482a390a3a273827381732173a07397539543914387a175a1a4715471a37163715371437170317621 box27686_31_gram2728_run0_eq (box27686_31_gram2728_run32_eq)

def box27686_31_gram2728 : Tree 12 := .close 52 0x3261321063b996b898b6b37661a596756175b794b38421739753954398a282a1b7815371954153419731a6218621762192a02130321084a743a763756175a97482a390a3a273827381732173a07397539543914387a175a1a4715471a37163715371437170317621
private theorem box27686_31_gram2728_checked : box27686_31_gram2728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2726_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2728_run (by decide +kernel)

def box27686_31_gram2726 : Tree 12 := .split 12 0xa974817397319143403143a7957487a387a175a154a1a371 1 7 (-35863253350089) box27686_31_gram2727 box27686_31_gram2728
private theorem box27686_31_gram2726_checked : box27686_31_gram2726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2724_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2726_run box27686_31_gram2726_left_eq box27686_31_gram2726_right_eq box27686_31_gram2727_checked box27686_31_gram2728_checked

def box27686_31_gram2724 : Tree 12 := .split 28 0x76212130321061a5a6212130321061a5a2732173a62161a5a62121303210a273827321303210b79421739731321087a321739143a3714371 1 10 (125664754436259) box27686_31_gram2725 box27686_31_gram2726
private theorem box27686_31_gram2724_checked : box27686_31_gram2724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2718_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2724_run box27686_31_gram2724_left_eq box27686_31_gram2724_right_eq box27686_31_gram2725_checked box27686_31_gram2726_checked

def box27686_31_gram2718 : Tree 12 := .split 2 0xa4714371 3 7 (39811208868844) box27686_31_gram2719 box27686_31_gram2724
private theorem box27686_31_gram2718_checked : box27686_31_gram2718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2710_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2718_run box27686_31_gram2718_left_eq box27686_31_gram2718_right_eq box27686_31_gram2719_checked box27686_31_gram2724_checked

def box27686_31_gram2710 : Tree 12 := .split 3 0x6152527375a1 1 7 (-41300402572187) box27686_31_gram2711 box27686_31_gram2718
theorem box27686_31_gram2710_checked : box27686_31_gram2710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2709_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2710_run box27686_31_gram2710_left_eq box27686_31_gram2710_right_eq box27686_31_gram2711_checked box27686_31_gram2718_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

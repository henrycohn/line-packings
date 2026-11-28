module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1845_right.bind (run row27686Orientation.signs 32 0x61a5a621321061a5a6212130321061a52173a6212130321061a5a273a6212130321061a5a2732173a6212130321061a5a621a2732173213032102173213032102173765363522130321043a752732173a371))).map Grid.toRows)
private def box27686_25_gram1857_run0 : Option (Grid 12) := box27686_25_gram1857_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1857_run0_eq : (box27686_25_gram1845_right.bind (run row27686Orientation.signs 32 0x61a5a621321061a5a6212130321061a52173a6212130321061a5a273a6212130321061a5a2732173a6212130321061a5a621a2732173213032102173213032102173765363522130321043a752732173a371)) = box27686_25_gram1857_run0 := by decide +kernel

private def box27686_25_gram1857_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1857_run0.bind (run row27686Orientation.signs 9 0x61a5a621321061a5a6212130321061a52173))).map Grid.toRows)
private def box27686_25_gram1857_run32 : Option (Grid 12) := box27686_25_gram1857_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1857_run32_eq : (box27686_25_gram1857_run0.bind (run row27686Orientation.signs 9 0x61a5a621321061a5a6212130321061a52173)) = box27686_25_gram1857_run32 := by decide +kernel

private theorem box27686_25_gram1857_run : box27686_25_gram1845_right.bind (run row27686Orientation.signs 41 0x61a5a621321061a5a6212130321061a52173a6212130321061a5a273a6212130321061a5a2732173a6212130321061a5a621a2732173213032102173213032102173765363522130321043a752732173a371) = box27686_25_gram1857_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x61a5a621321061a5a6212130321061a52173a6212130321061a5a273a6212130321061a5a2732173a6212130321061a5a621a2732173213032102173213032102173765363522130321043a752732173a371 box27686_25_gram1857_run0_eq (box27686_25_gram1857_run32_eq)

private def box27686_25_gram1857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1857_run32 0 0 1 7 (-38475957199676) false).map Grid.toRows)
private def box27686_25_gram1857_left : Option (Grid 12) := box27686_25_gram1857_leftRows.map Grid.ofRows
private theorem box27686_25_gram1857_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1857_run32 0 0 1 7 (-38475957199676) false = box27686_25_gram1857_left := by decide +kernel

private def box27686_25_gram1857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1857_run32 0 0 1 7 (-38475957199676) true).map Grid.toRows)
private def box27686_25_gram1857_right : Option (Grid 12) := box27686_25_gram1857_rightRows.map Grid.ofRows
private theorem box27686_25_gram1857_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1857_run32 0 0 1 7 (-38475957199676) true = box27686_25_gram1857_right := by decide +kernel

private def box27686_25_gram1858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1857_left.bind (run row27686Orientation.signs 2 0x43717621))).map Grid.toRows)
private def box27686_25_gram1858_run0 : Option (Grid 12) := box27686_25_gram1858_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1858_run0_eq : (box27686_25_gram1857_left.bind (run row27686Orientation.signs 2 0x43717621)) = box27686_25_gram1858_run0 := by decide +kernel

private theorem box27686_25_gram1858_run : box27686_25_gram1857_left.bind (run row27686Orientation.signs 2 0x43717621) = box27686_25_gram1858_run0 :=
  box27686_25_gram1858_run0_eq

private def box27686_25_gram1858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1858_run0 0 0 1 10 (128847213238437) false).map Grid.toRows)
private def box27686_25_gram1858_left : Option (Grid 12) := box27686_25_gram1858_leftRows.map Grid.ofRows
private theorem box27686_25_gram1858_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1858_run0 0 0 1 10 (128847213238437) false = box27686_25_gram1858_left := by decide +kernel

private def box27686_25_gram1858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1858_run0 0 0 1 10 (128847213238437) true).map Grid.toRows)
private def box27686_25_gram1858_right : Option (Grid 12) := box27686_25_gram1858_rightRows.map Grid.ofRows
private theorem box27686_25_gram1858_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1858_run0 0 0 1 10 (128847213238437) true = box27686_25_gram1858_right := by decide +kernel

private def box27686_25_gram1859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1858_left.bind (run row27686Orientation.signs 14 0x87a1817387a1817387a18173403143a7617587a387a175a1a471a371))).map Grid.toRows)
private def box27686_25_gram1859_run0 : Option (Grid 12) := box27686_25_gram1859_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1859_run0_eq : (box27686_25_gram1858_left.bind (run row27686Orientation.signs 14 0x87a1817387a1817387a18173403143a7617587a387a175a1a471a371)) = box27686_25_gram1859_run0 := by decide +kernel

private theorem box27686_25_gram1859_run : box27686_25_gram1858_left.bind (run row27686Orientation.signs 14 0x87a1817387a1817387a18173403143a7617587a387a175a1a471a371) = box27686_25_gram1859_run0 :=
  box27686_25_gram1859_run0_eq

private def box27686_25_gram1859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1859_run0 0 0 3 7 (37394360342500) false).map Grid.toRows)
private def box27686_25_gram1859_left : Option (Grid 12) := box27686_25_gram1859_leftRows.map Grid.ofRows
private theorem box27686_25_gram1859_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1859_run0 0 0 3 7 (37394360342500) false = box27686_25_gram1859_left := by decide +kernel

private def box27686_25_gram1859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1859_run0 0 0 3 7 (37394360342500) true).map Grid.toRows)
private def box27686_25_gram1859_right : Option (Grid 12) := box27686_25_gram1859_rightRows.map Grid.ofRows
private theorem box27686_25_gram1859_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1859_run0 0 0 3 7 (37394360342500) true = box27686_25_gram1859_right := by decide +kernel

private def box27686_25_gram1860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1859_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663529671973186217621984091402130321086b996b884a798b661a582a3a273827352738173217380739143904387a1967197314031a62186217621984091402130321084a743a787a382a3a273827381732173807391439043a371537143717031))).map Grid.toRows)
private def box27686_25_gram1860_run0 : Option (Grid 12) := box27686_25_gram1860_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1860_run0_eq : (box27686_25_gram1859_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663529671973186217621984091402130321086b996b884a798b661a582a3a273827352738173217380739143904387a1967197314031a62186217621984091402130321084a743a787a382a3a273827381732173807391439043a371537143717031)) = box27686_25_gram1860_run0 := by decide +kernel

private def box27686_25_gram1860_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1860_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b663529671973186217621984091402130321086b996b884a798b661a582a3a2738273))).map Grid.toRows)
private def box27686_25_gram1860_run32 : Option (Grid 12) := box27686_25_gram1860_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1860_run32_eq : (box27686_25_gram1860_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b663529671973186217621984091402130321086b996b884a798b661a582a3a2738273)) = box27686_25_gram1860_run32 := by decide +kernel

private theorem box27686_25_gram1860_run : box27686_25_gram1859_left.bind (run row27686Orientation.signs 53 0x63b996b8b39898b663529671973186217621984091402130321086b996b884a798b661a582a3a273827352738173217380739143904387a1967197314031a62186217621984091402130321084a743a787a382a3a273827381732173807391439043a371537143717031) = box27686_25_gram1860_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b996b8b39898b663529671973186217621984091402130321086b996b884a798b661a582a3a273827352738173217380739143904387a1967197314031a62186217621984091402130321084a743a787a382a3a273827381732173807391439043a371537143717031 box27686_25_gram1860_run0_eq (box27686_25_gram1860_run32_eq)

def box27686_25_gram1860 : Tree 12 := .close 53 0x63b996b8b39898b663529671973186217621984091402130321086b996b884a798b661a582a3a273827352738173217380739143904387a1967197314031a62186217621984091402130321084a743a787a382a3a273827381732173807391439043a371537143717031
private theorem box27686_25_gram1860_checked : box27686_25_gram1860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1859_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1860_run (by decide +kernel)

private def box27686_25_gram1861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1859_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671973186217621632198409140321086b996b898b661a582738173217380739143967197314031a621862176219840321084a743a787a382a3a27382738173217380739143a37143717031))).map Grid.toRows)
private def box27686_25_gram1861_run0 : Option (Grid 12) := box27686_25_gram1861_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1861_run0_eq : (box27686_25_gram1859_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671973186217621632198409140321086b996b898b661a582738173217380739143967197314031a621862176219840321084a743a787a382a3a27382738173217380739143a37143717031)) = box27686_25_gram1861_run0 := by decide +kernel

private def box27686_25_gram1861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1861_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6967197318621762163219840))).map Grid.toRows)
private def box27686_25_gram1861_run32 : Option (Grid 12) := box27686_25_gram1861_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1861_run32_eq : (box27686_25_gram1861_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6967197318621762163219840)) = box27686_25_gram1861_run32 := by decide +kernel

private theorem box27686_25_gram1861_run : box27686_25_gram1859_right.bind (run row27686Orientation.signs 42 0x63b996b8b39898b69671973186217621632198409140321086b996b898b661a582738173217380739143967197314031a621862176219840321084a743a787a382a3a27382738173217380739143a37143717031) = box27686_25_gram1861_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x63b996b8b39898b69671973186217621632198409140321086b996b898b661a582738173217380739143967197314031a621862176219840321084a743a787a382a3a27382738173217380739143a37143717031 box27686_25_gram1861_run0_eq (box27686_25_gram1861_run32_eq)

def box27686_25_gram1861 : Tree 12 := .close 42 0x63b996b8b39898b69671973186217621632198409140321086b996b898b661a582738173217380739143967197314031a621862176219840321084a743a787a382a3a27382738173217380739143a37143717031
private theorem box27686_25_gram1861_checked : box27686_25_gram1861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1859_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1861_run (by decide +kernel)

def box27686_25_gram1859 : Tree 12 := .split 14 0x87a1817387a1817387a18173403143a7617587a387a175a1a471a371 3 7 (37394360342500) box27686_25_gram1860 box27686_25_gram1861
private theorem box27686_25_gram1859_checked : box27686_25_gram1859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1858_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1859_run box27686_25_gram1859_left_eq box27686_25_gram1859_right_eq box27686_25_gram1860_checked box27686_25_gram1861_checked

private def box27686_25_gram1862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1858_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_25_gram1862_run0 : Option (Grid 12) := box27686_25_gram1862_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1862_run0_eq : (box27686_25_gram1858_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_25_gram1862_run0 := by decide +kernel

private theorem box27686_25_gram1862_run : box27686_25_gram1858_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_25_gram1862_run0 :=
  box27686_25_gram1862_run0_eq

private def box27686_25_gram1862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1862_run0 0 0 3 7 (37394360342500) false).map Grid.toRows)
private def box27686_25_gram1862_left : Option (Grid 12) := box27686_25_gram1862_leftRows.map Grid.ofRows
private theorem box27686_25_gram1862_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1862_run0 0 0 3 7 (37394360342500) false = box27686_25_gram1862_left := by decide +kernel

private def box27686_25_gram1862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1862_run0 0 0 3 7 (37394360342500) true).map Grid.toRows)
private def box27686_25_gram1862_right : Option (Grid 12) := box27686_25_gram1862_rightRows.map Grid.ofRows
private theorem box27686_25_gram1862_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1862_run0 0 0 3 7 (37394360342500) true = box27686_25_gram1862_right := by decide +kernel

private def box27686_25_gram1863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1862_left.bind (run row27686Orientation.signs 32 0x61a5a621862161a5a2738273a6212130321021732130321061a575a38573a2738173217387a1817387a182a15371914021303210957475a32173914390435471537140312130321043a787a375a32173a37153714371))).map Grid.toRows)
private def box27686_25_gram1863_run0 : Option (Grid 12) := box27686_25_gram1863_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1863_run0_eq : (box27686_25_gram1862_left.bind (run row27686Orientation.signs 32 0x61a5a621862161a5a2738273a6212130321021732130321061a575a38573a2738173217387a1817387a182a15371914021303210957475a32173914390435471537140312130321043a787a375a32173a37153714371)) = box27686_25_gram1863_run0 := by decide +kernel

private def box27686_25_gram1863_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1863_run0.bind (run row27686Orientation.signs 11 0x61a5a621862161a5a2738273a6212130321021732130))).map Grid.toRows)
private def box27686_25_gram1863_run32 : Option (Grid 12) := box27686_25_gram1863_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1863_run32_eq : (box27686_25_gram1863_run0.bind (run row27686Orientation.signs 11 0x61a5a621862161a5a2738273a6212130321021732130)) = box27686_25_gram1863_run32 := by decide +kernel

private theorem box27686_25_gram1863_run : box27686_25_gram1862_left.bind (run row27686Orientation.signs 43 0x61a5a621862161a5a2738273a6212130321021732130321061a575a38573a2738173217387a1817387a182a15371914021303210957475a32173914390435471537140312130321043a787a375a32173a37153714371) = box27686_25_gram1863_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x61a5a621862161a5a2738273a6212130321021732130321061a575a38573a2738173217387a1817387a182a15371914021303210957475a32173914390435471537140312130321043a787a375a32173a37153714371 box27686_25_gram1863_run0_eq (box27686_25_gram1863_run32_eq)

private def box27686_25_gram1863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1863_run32 0 0 1 7 (-44146443623975) false).map Grid.toRows)
private def box27686_25_gram1863_left : Option (Grid 12) := box27686_25_gram1863_leftRows.map Grid.ofRows
private theorem box27686_25_gram1863_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1863_run32 0 0 1 7 (-44146443623975) false = box27686_25_gram1863_left := by decide +kernel

private def box27686_25_gram1863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1863_run32 0 0 1 7 (-44146443623975) true).map Grid.toRows)
private def box27686_25_gram1863_right : Option (Grid 12) := box27686_25_gram1863_rightRows.map Grid.ofRows
private theorem box27686_25_gram1863_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1863_run32 0 0 1 7 (-44146443623975) true = box27686_25_gram1863_right := by decide +kernel

private def box27686_25_gram1864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1863_left.bind (run row27686Orientation.signs 32 0x6490648086b996b884a798b690a380736072605287a1967186719731503140317621a940984086b984a798b6617587a375a380a3527381732173a07380735073985395439143904375a164a196719571a47164715471a37153714371973170317621))).map Grid.toRows)
private def box27686_25_gram1864_run0 : Option (Grid 12) := box27686_25_gram1864_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1864_run0_eq : (box27686_25_gram1863_left.bind (run row27686Orientation.signs 32 0x6490648086b996b884a798b690a380736072605287a1967186719731503140317621a940984086b984a798b6617587a375a380a3527381732173a07380735073985395439143904375a164a196719571a47164715471a37153714371973170317621)) = box27686_25_gram1864_run0 := by decide +kernel

private def box27686_25_gram1864_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1864_run0.bind (run row27686Orientation.signs 17 0x6490648086b996b884a798b690a380736072605287a1967186719731503140317621))).map Grid.toRows)
private def box27686_25_gram1864_run32 : Option (Grid 12) := box27686_25_gram1864_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1864_run32_eq : (box27686_25_gram1864_run0.bind (run row27686Orientation.signs 17 0x6490648086b996b884a798b690a380736072605287a1967186719731503140317621)) = box27686_25_gram1864_run32 := by decide +kernel

private theorem box27686_25_gram1864_run : box27686_25_gram1863_left.bind (run row27686Orientation.signs 49 0x6490648086b996b884a798b690a380736072605287a1967186719731503140317621a940984086b984a798b6617587a375a380a3527381732173a07380735073985395439143904375a164a196719571a47164715471a37153714371973170317621) = box27686_25_gram1864_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x6490648086b996b884a798b690a380736072605287a1967186719731503140317621a940984086b984a798b6617587a375a380a3527381732173a07380735073985395439143904375a164a196719571a47164715471a37153714371973170317621 box27686_25_gram1864_run0_eq (box27686_25_gram1864_run32_eq)

def box27686_25_gram1864 : Tree 12 := .close 49 0x6490648086b996b884a798b690a380736072605287a1967186719731503140317621a940984086b984a798b6617587a375a380a3527381732173a07380735073985395439143904375a164a196719571a47164715471a37153714371973170317621
private theorem box27686_25_gram1864_checked : box27686_25_gram1864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1863_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1864_run (by decide +kernel)

private def box27686_25_gram1865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1863_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b193a653b162914063b9b39898b66175b79475a396715371973140318621762121303210617575a3b7838173217398539543914387a195715471a3715371437197317621))).map Grid.toRows)
private def box27686_25_gram1865_run0 : Option (Grid 12) := box27686_25_gram1865_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1865_run0_eq : (box27686_25_gram1863_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b193a653b162914063b9b39898b66175b79475a396715371973140318621762121303210617575a3b7838173217398539543914387a195715471a3715371437197317621)) = box27686_25_gram1865_run0 := by decide +kernel

private def box27686_25_gram1865_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1865_run0.bind (run row27686Orientation.signs 5 0x81b6b17661a5b193a653))).map Grid.toRows)
private def box27686_25_gram1865_run32 : Option (Grid 12) := box27686_25_gram1865_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1865_run32_eq : (box27686_25_gram1865_run0.bind (run row27686Orientation.signs 5 0x81b6b17661a5b193a653)) = box27686_25_gram1865_run32 := by decide +kernel

private theorem box27686_25_gram1865_run : box27686_25_gram1863_right.bind (run row27686Orientation.signs 37 0x81b6b17661a5b193a653b162914063b9b39898b66175b79475a396715371973140318621762121303210617575a3b7838173217398539543914387a195715471a3715371437197317621) = box27686_25_gram1865_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x81b6b17661a5b193a653b162914063b9b39898b66175b79475a396715371973140318621762121303210617575a3b7838173217398539543914387a195715471a3715371437197317621 box27686_25_gram1865_run0_eq (box27686_25_gram1865_run32_eq)

def box27686_25_gram1865 : Tree 12 := .close 37 0x81b6b17661a5b193a653b162914063b9b39898b66175b79475a396715371973140318621762121303210617575a3b7838173217398539543914387a195715471a3715371437197317621
private theorem box27686_25_gram1865_checked : box27686_25_gram1865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1863_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1865_run (by decide +kernel)

def box27686_25_gram1863 : Tree 12 := .split 43 0x61a5a621862161a5a2738273a6212130321021732130321061a575a38573a2738173217387a1817387a182a15371914021303210957475a32173914390435471537140312130321043a787a375a32173a37153714371 1 7 (-44146443623975) box27686_25_gram1864 box27686_25_gram1865
private theorem box27686_25_gram1863_checked : box27686_25_gram1863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1862_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1863_run box27686_25_gram1863_left_eq box27686_25_gram1863_right_eq box27686_25_gram1864_checked box27686_25_gram1865_checked

private def box27686_25_gram1866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1862_right.bind (run row27686Orientation.signs 8 0x61a521734031321043a787a32173a371))).map Grid.toRows)
private def box27686_25_gram1866_run0 : Option (Grid 12) := box27686_25_gram1866_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1866_run0_eq : (box27686_25_gram1862_right.bind (run row27686Orientation.signs 8 0x61a521734031321043a787a32173a371)) = box27686_25_gram1866_run0 := by decide +kernel

private theorem box27686_25_gram1866_run : box27686_25_gram1862_right.bind (run row27686Orientation.signs 8 0x61a521734031321043a787a32173a371) = box27686_25_gram1866_run0 :=
  box27686_25_gram1866_run0_eq

private def box27686_25_gram1866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1866_run0 0 0 1 7 (-44146443623975) false).map Grid.toRows)
private def box27686_25_gram1866_left : Option (Grid 12) := box27686_25_gram1866_leftRows.map Grid.ofRows
private theorem box27686_25_gram1866_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1866_run0 0 0 1 7 (-44146443623975) false = box27686_25_gram1866_left := by decide +kernel

private def box27686_25_gram1866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1866_run0 0 0 1 7 (-44146443623975) true).map Grid.toRows)
private def box27686_25_gram1866_right : Option (Grid 12) := box27686_25_gram1866_rightRows.map Grid.ofRows
private theorem box27686_25_gram1866_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1866_run0 0 0 1 7 (-44146443623975) true = box27686_25_gram1866_right := by decide +kernel

private def box27686_25_gram1867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1866_left.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637596718671537197317621984084a7617587a380a32173a0739143904375a1a471a3714371703176213210))).map Grid.toRows)
private def box27686_25_gram1867_run0 : Option (Grid 12) := box27686_25_gram1867_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1867_run0_eq : (box27686_25_gram1866_left.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637596718671537197317621984084a7617587a380a32173a0739143904375a1a471a3714371703176213210)) = box27686_25_gram1867_run0 := by decide +kernel

private theorem box27686_25_gram1867_run : box27686_25_gram1866_left.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637596718671537197317621984084a7617587a380a32173a0739143904375a1a471a3714371703176213210) = box27686_25_gram1867_run0 :=
  box27686_25_gram1867_run0_eq

def box27686_25_gram1867 : Tree 12 := .close 26 0x63b996b8b39898b6637596718671537197317621984084a7617587a380a32173a0739143904375a1a471a3714371703176213210
private theorem box27686_25_gram1867_checked : box27686_25_gram1867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1866_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1867_run (by decide +kernel)

private def box27686_25_gram1868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1866_right.bind (run row27686Orientation.signs 24 0x81628132826186b996b898b66175827398719671867197317621617587a381732173914387a175a1a371437176213210))).map Grid.toRows)
private def box27686_25_gram1868_run0 : Option (Grid 12) := box27686_25_gram1868_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1868_run0_eq : (box27686_25_gram1866_right.bind (run row27686Orientation.signs 24 0x81628132826186b996b898b66175827398719671867197317621617587a381732173914387a175a1a371437176213210)) = box27686_25_gram1868_run0 := by decide +kernel

private theorem box27686_25_gram1868_run : box27686_25_gram1866_right.bind (run row27686Orientation.signs 24 0x81628132826186b996b898b66175827398719671867197317621617587a381732173914387a175a1a371437176213210) = box27686_25_gram1868_run0 :=
  box27686_25_gram1868_run0_eq

def box27686_25_gram1868 : Tree 12 := .close 24 0x81628132826186b996b898b66175827398719671867197317621617587a381732173914387a175a1a371437176213210
private theorem box27686_25_gram1868_checked : box27686_25_gram1868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1866_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1868_run (by decide +kernel)

def box27686_25_gram1866 : Tree 12 := .split 8 0x61a521734031321043a787a32173a371 1 7 (-44146443623975) box27686_25_gram1867 box27686_25_gram1868
private theorem box27686_25_gram1866_checked : box27686_25_gram1866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1862_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1866_run box27686_25_gram1866_left_eq box27686_25_gram1866_right_eq box27686_25_gram1867_checked box27686_25_gram1868_checked

def box27686_25_gram1862 : Tree 12 := .split 1 0xa471 3 7 (37394360342500) box27686_25_gram1863 box27686_25_gram1866
private theorem box27686_25_gram1862_checked : box27686_25_gram1862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1858_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1862_run box27686_25_gram1862_left_eq box27686_25_gram1862_right_eq box27686_25_gram1863_checked box27686_25_gram1866_checked

def box27686_25_gram1858 : Tree 12 := .split 2 0x43717621 1 10 (128847213238437) box27686_25_gram1859 box27686_25_gram1862
private theorem box27686_25_gram1858_checked : box27686_25_gram1858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1857_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1858_run box27686_25_gram1858_left_eq box27686_25_gram1858_right_eq box27686_25_gram1859_checked box27686_25_gram1862_checked

private def box27686_25_gram1869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1857_right.bind (run row27686Orientation.signs 19 0x21303210a2732173762121303210617575a3217321303210217364715471a371537143717621))).map Grid.toRows)
private def box27686_25_gram1869_run0 : Option (Grid 12) := box27686_25_gram1869_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1869_run0_eq : (box27686_25_gram1857_right.bind (run row27686Orientation.signs 19 0x21303210a2732173762121303210617575a3217321303210217364715471a371537143717621)) = box27686_25_gram1869_run0 := by decide +kernel

private theorem box27686_25_gram1869_run : box27686_25_gram1857_right.bind (run row27686Orientation.signs 19 0x21303210a2732173762121303210617575a3217321303210217364715471a371537143717621) = box27686_25_gram1869_run0 :=
  box27686_25_gram1869_run0_eq

private def box27686_25_gram1869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1869_run0 0 0 1 10 (128847213238437) false).map Grid.toRows)
private def box27686_25_gram1869_left : Option (Grid 12) := box27686_25_gram1869_leftRows.map Grid.ofRows
private theorem box27686_25_gram1869_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1869_run0 0 0 1 10 (128847213238437) false = box27686_25_gram1869_left := by decide +kernel

private def box27686_25_gram1869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1869_run0 0 0 1 10 (128847213238437) true).map Grid.toRows)
private def box27686_25_gram1869_right : Option (Grid 12) := box27686_25_gram1869_rightRows.map Grid.ofRows
private theorem box27686_25_gram1869_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1869_run0 0 0 1 10 (128847213238437) true = box27686_25_gram1869_right := by decide +kernel

private def box27686_25_gram1870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1869_left.bind (run row27686Orientation.signs 8 0x9143617587a387a175a154a1a471a371))).map Grid.toRows)
private def box27686_25_gram1870_run0 : Option (Grid 12) := box27686_25_gram1870_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1870_run0_eq : (box27686_25_gram1869_left.bind (run row27686Orientation.signs 8 0x9143617587a387a175a154a1a471a371)) = box27686_25_gram1870_run0 := by decide +kernel

private theorem box27686_25_gram1870_run : box27686_25_gram1869_left.bind (run row27686Orientation.signs 8 0x9143617587a387a175a154a1a471a371) = box27686_25_gram1870_run0 :=
  box27686_25_gram1870_run0_eq

private def box27686_25_gram1870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1870_run0 0 0 3 7 (37394360342500) false).map Grid.toRows)
private def box27686_25_gram1870_left : Option (Grid 12) := box27686_25_gram1870_leftRows.map Grid.ofRows
private theorem box27686_25_gram1870_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1870_run0 0 0 3 7 (37394360342500) false = box27686_25_gram1870_left := by decide +kernel

private def box27686_25_gram1870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1870_run0 0 0 3 7 (37394360342500) true).map Grid.toRows)
private def box27686_25_gram1870_right : Option (Grid 12) := box27686_25_gram1870_rightRows.map Grid.ofRows
private theorem box27686_25_gram1870_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1870_run0 0 0 3 7 (37394360342500) true = box27686_25_gram1870_right := by decide +kernel

private def box27686_25_gram1871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1870_left.bind (run row27686Orientation.signs 32 0xb765b764b593b493b7639543b781b571b37163717621649095402130321063b996b8b39898b6b17664a561a5b193b7838173507387a1b781b381a6218621762160219840964021303210b17664a561a5b175b79482a3b783a27381732173807384a26072b1628432703282a1647197314231a6217621602191402130321061a582a3a273827391434031a6212130321043a76175957487a375a3a2732173a371537197317031))).map Grid.toRows)
private def box27686_25_gram1871_run0 : Option (Grid 12) := box27686_25_gram1871_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1871_run0_eq : (box27686_25_gram1870_left.bind (run row27686Orientation.signs 32 0xb765b764b593b493b7639543b781b571b37163717621649095402130321063b996b8b39898b6b17664a561a5b193b7838173507387a1b781b381a6218621762160219840964021303210b17664a561a5b175b79482a3b783a27381732173807384a26072b1628432703282a1647197314231a6217621602191402130321061a582a3a273827391434031a6212130321043a76175957487a375a3a2732173a371537197317031)) = box27686_25_gram1871_run0 := by decide +kernel

private def box27686_25_gram1871_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1871_run0.bind (run row27686Orientation.signs 32 0xb765b764b593b493b7639543b781b571b37163717621649095402130321063b996b8b39898b6b17664a561a5b193b7838173507387a1b781b381a6218621762160219840964021303210b17664a561a5b175b79482a3b783a27381732173807384a26072b162))).map Grid.toRows)
private def box27686_25_gram1871_run32 : Option (Grid 12) := box27686_25_gram1871_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1871_run32_eq : (box27686_25_gram1871_run0.bind (run row27686Orientation.signs 32 0xb765b764b593b493b7639543b781b571b37163717621649095402130321063b996b8b39898b6b17664a561a5b193b7838173507387a1b781b381a6218621762160219840964021303210b17664a561a5b175b79482a3b783a27381732173807384a26072b162)) = box27686_25_gram1871_run32 := by decide +kernel

private def box27686_25_gram1871_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1871_run32.bind (run row27686Orientation.signs 19 0xb765b764b593b493b7639543b781b571b37163717621649095402130321063b996b8b39898b6))).map Grid.toRows)
private def box27686_25_gram1871_run64 : Option (Grid 12) := box27686_25_gram1871_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1871_run64_eq : (box27686_25_gram1871_run32.bind (run row27686Orientation.signs 19 0xb765b764b593b493b7639543b781b571b37163717621649095402130321063b996b8b39898b6)) = box27686_25_gram1871_run64 := by decide +kernel

private theorem box27686_25_gram1871_run : box27686_25_gram1870_left.bind (run row27686Orientation.signs 83 0xb765b764b593b493b7639543b781b571b37163717621649095402130321063b996b8b39898b6b17664a561a5b193b7838173507387a1b781b381a6218621762160219840964021303210b17664a561a5b175b79482a3b783a27381732173807384a26072b1628432703282a1647197314231a6217621602191402130321061a582a3a273827391434031a6212130321043a76175957487a375a3a2732173a371537197317031) = box27686_25_gram1871_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0xb765b764b593b493b7639543b781b571b37163717621649095402130321063b996b8b39898b6b17664a561a5b193b7838173507387a1b781b381a6218621762160219840964021303210b17664a561a5b175b79482a3b783a27381732173807384a26072b1628432703282a1647197314231a6217621602191402130321061a582a3a273827391434031a6212130321043a76175957487a375a3a2732173a371537197317031 box27686_25_gram1871_run0_eq (run_from_eq row27686Orientation.signs 32 19 0xb765b764b593b493b7639543b781b571b37163717621649095402130321063b996b8b39898b6b17664a561a5b193b7838173507387a1b781b381a6218621762160219840964021303210b17664a561a5b175b79482a3b783a27381732173807384a26072b162 box27686_25_gram1871_run32_eq (box27686_25_gram1871_run64_eq))

def box27686_25_gram1871 : Tree 12 := .close 83 0xb765b764b593b493b7639543b781b571b37163717621649095402130321063b996b8b39898b6b17664a561a5b193b7838173507387a1b781b381a6218621762160219840964021303210b17664a561a5b175b79482a3b783a27381732173807384a26072b1628432703282a1647197314231a6217621602191402130321061a582a3a273827391434031a6212130321043a76175957487a375a3a2732173a371537197317031
private theorem box27686_25_gram1871_checked : box27686_25_gram1871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1870_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1871_run (by decide +kernel)

private def box27686_25_gram1872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1870_right.bind (run row27686Orientation.signs 32 0x763163b996b8b39898b66175763263718621984096402130321086b963b996b8b39898b664a561a582a3a27381732173807384a2607287a182a16471a621862176216021984096402130321096b898b664a561a582a3a27381732173807384a26072703287a182a164714231a621862176216021984096402130321084a764a561a582a3a27382738173217380736072703287a182a164714031a621762160212130321043a787a3a27381732173a37143717031))).map Grid.toRows)
private def box27686_25_gram1872_run0 : Option (Grid 12) := box27686_25_gram1872_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1872_run0_eq : (box27686_25_gram1870_right.bind (run row27686Orientation.signs 32 0x763163b996b8b39898b66175763263718621984096402130321086b963b996b8b39898b664a561a582a3a27381732173807384a2607287a182a16471a621862176216021984096402130321096b898b664a561a582a3a27381732173807384a26072703287a182a164714231a621862176216021984096402130321084a764a561a582a3a27382738173217380736072703287a182a164714031a621762160212130321043a787a3a27381732173a37143717031)) = box27686_25_gram1872_run0 := by decide +kernel

private def box27686_25_gram1872_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1872_run0.bind (run row27686Orientation.signs 32 0x763163b996b8b39898b66175763263718621984096402130321086b963b996b8b39898b664a561a582a3a27381732173807384a2607287a182a16471a621862176216021984096402130321096b898b664a561a582a3a27381732173807384a26072703287a182a164714231a621862176216021))).map Grid.toRows)
private def box27686_25_gram1872_run32 : Option (Grid 12) := box27686_25_gram1872_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1872_run32_eq : (box27686_25_gram1872_run0.bind (run row27686Orientation.signs 32 0x763163b996b8b39898b66175763263718621984096402130321086b963b996b8b39898b664a561a582a3a27381732173807384a2607287a182a16471a621862176216021984096402130321096b898b664a561a582a3a27381732173807384a26072703287a182a164714231a621862176216021)) = box27686_25_gram1872_run32 := by decide +kernel

private def box27686_25_gram1872_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1872_run32.bind (run row27686Orientation.signs 26 0x763163b996b8b39898b66175763263718621984096402130321086b963b996b8b39898b664a561a582a3a27381732173807384a2))).map Grid.toRows)
private def box27686_25_gram1872_run64 : Option (Grid 12) := box27686_25_gram1872_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1872_run64_eq : (box27686_25_gram1872_run32.bind (run row27686Orientation.signs 26 0x763163b996b8b39898b66175763263718621984096402130321086b963b996b8b39898b664a561a582a3a27381732173807384a2)) = box27686_25_gram1872_run64 := by decide +kernel

private theorem box27686_25_gram1872_run : box27686_25_gram1870_right.bind (run row27686Orientation.signs 90 0x763163b996b8b39898b66175763263718621984096402130321086b963b996b8b39898b664a561a582a3a27381732173807384a2607287a182a16471a621862176216021984096402130321096b898b664a561a582a3a27381732173807384a26072703287a182a164714231a621862176216021984096402130321084a764a561a582a3a27382738173217380736072703287a182a164714031a621762160212130321043a787a3a27381732173a37143717031) = box27686_25_gram1872_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x763163b996b8b39898b66175763263718621984096402130321086b963b996b8b39898b664a561a582a3a27381732173807384a2607287a182a16471a621862176216021984096402130321096b898b664a561a582a3a27381732173807384a26072703287a182a164714231a621862176216021984096402130321084a764a561a582a3a27382738173217380736072703287a182a164714031a621762160212130321043a787a3a27381732173a37143717031 box27686_25_gram1872_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x763163b996b8b39898b66175763263718621984096402130321086b963b996b8b39898b664a561a582a3a27381732173807384a2607287a182a16471a621862176216021984096402130321096b898b664a561a582a3a27381732173807384a26072703287a182a164714231a621862176216021 box27686_25_gram1872_run32_eq (box27686_25_gram1872_run64_eq))

def box27686_25_gram1872 : Tree 12 := .close 90 0x763163b996b8b39898b66175763263718621984096402130321086b963b996b8b39898b664a561a582a3a27381732173807384a2607287a182a16471a621862176216021984096402130321096b898b664a561a582a3a27381732173807384a26072703287a182a164714231a621862176216021984096402130321084a764a561a582a3a27382738173217380736072703287a182a164714031a621762160212130321043a787a3a27381732173a37143717031
private theorem box27686_25_gram1872_checked : box27686_25_gram1872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1870_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1872_run (by decide +kernel)

def box27686_25_gram1870 : Tree 12 := .split 8 0x9143617587a387a175a154a1a471a371 3 7 (37394360342500) box27686_25_gram1871 box27686_25_gram1872
private theorem box27686_25_gram1870_checked : box27686_25_gram1870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1869_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1870_run box27686_25_gram1870_left_eq box27686_25_gram1870_right_eq box27686_25_gram1871_checked box27686_25_gram1872_checked

private def box27686_25_gram1873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1869_right.bind (run row27686Orientation.signs 8 0x403143a787a164a154a1a371a451a621))).map Grid.toRows)
private def box27686_25_gram1873_run0 : Option (Grid 12) := box27686_25_gram1873_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1873_run0_eq : (box27686_25_gram1869_right.bind (run row27686Orientation.signs 8 0x403143a787a164a154a1a371a451a621)) = box27686_25_gram1873_run0 := by decide +kernel

private theorem box27686_25_gram1873_run : box27686_25_gram1869_right.bind (run row27686Orientation.signs 8 0x403143a787a164a154a1a371a451a621) = box27686_25_gram1873_run0 :=
  box27686_25_gram1873_run0_eq

private def box27686_25_gram1873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1873_run0 0 0 3 7 (37394360342500) false).map Grid.toRows)
private def box27686_25_gram1873_left : Option (Grid 12) := box27686_25_gram1873_leftRows.map Grid.ofRows
private theorem box27686_25_gram1873_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1873_run0 0 0 3 7 (37394360342500) false = box27686_25_gram1873_left := by decide +kernel

private def box27686_25_gram1873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1873_run0 0 0 3 7 (37394360342500) true).map Grid.toRows)
private def box27686_25_gram1873_right : Option (Grid 12) := box27686_25_gram1873_rightRows.map Grid.ofRows
private theorem box27686_25_gram1873_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1873_run0 0 0 3 7 (37394360342500) true = box27686_25_gram1873_right := by decide +kernel

private def box27686_25_gram1874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1873_left.bind (run row27686Orientation.signs 32 0x76327631321063b9b376b375b783217387a1b781b381b57176216321964021303210b17664756175b79475a390a3b193817391436072b16264715371973140317621a0216021a94091402130321043a7617587a375a3b7832173a0737032a37153717031))).map Grid.toRows)
private def box27686_25_gram1874_run0 : Option (Grid 12) := box27686_25_gram1874_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1874_run0_eq : (box27686_25_gram1873_left.bind (run row27686Orientation.signs 32 0x76327631321063b9b376b375b783217387a1b781b381b57176216321964021303210b17664756175b79475a390a3b193817391436072b16264715371973140317621a0216021a94091402130321043a7617587a375a3b7832173a0737032a37153717031)) = box27686_25_gram1874_run0 := by decide +kernel

private def box27686_25_gram1874_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1874_run0.bind (run row27686Orientation.signs 18 0x76327631321063b9b376b375b783217387a1b781b381b57176216321964021303210b176))).map Grid.toRows)
private def box27686_25_gram1874_run32 : Option (Grid 12) := box27686_25_gram1874_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1874_run32_eq : (box27686_25_gram1874_run0.bind (run row27686Orientation.signs 18 0x76327631321063b9b376b375b783217387a1b781b381b57176216321964021303210b176)) = box27686_25_gram1874_run32 := by decide +kernel

private theorem box27686_25_gram1874_run : box27686_25_gram1873_left.bind (run row27686Orientation.signs 50 0x76327631321063b9b376b375b783217387a1b781b381b57176216321964021303210b17664756175b79475a390a3b193817391436072b16264715371973140317621a0216021a94091402130321043a7617587a375a3b7832173a0737032a37153717031) = box27686_25_gram1874_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x76327631321063b9b376b375b783217387a1b781b381b57176216321964021303210b17664756175b79475a390a3b193817391436072b16264715371973140317621a0216021a94091402130321043a7617587a375a3b7832173a0737032a37153717031 box27686_25_gram1874_run0_eq (box27686_25_gram1874_run32_eq)

def box27686_25_gram1874 : Tree 12 := .close 50 0x76327631321063b9b376b375b783217387a1b781b381b57176216321964021303210b17664756175b79475a390a3b193817391436072b16264715371973140317621a0216021a94091402130321043a7617587a375a3b7832173a0737032a37153717031
private theorem box27686_25_gram1874_checked : box27686_25_gram1874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1873_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1874_run (by decide +kernel)

private def box27686_25_gram1875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1873_right.bind (run row27686Orientation.signs 26 0x91402130321090a3b7838273a073b162703282a14031a9402130321084a743a76175a97487a375a32173a073a072a37143717031))).map Grid.toRows)
private def box27686_25_gram1875_run0 : Option (Grid 12) := box27686_25_gram1875_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1875_run0_eq : (box27686_25_gram1873_right.bind (run row27686Orientation.signs 26 0x91402130321090a3b7838273a073b162703282a14031a9402130321084a743a76175a97487a375a32173a073a072a37143717031)) = box27686_25_gram1875_run0 := by decide +kernel

private theorem box27686_25_gram1875_run : box27686_25_gram1873_right.bind (run row27686Orientation.signs 26 0x91402130321090a3b7838273a073b162703282a14031a9402130321084a743a76175a97487a375a32173a073a072a37143717031) = box27686_25_gram1875_run0 :=
  box27686_25_gram1875_run0_eq

private def box27686_25_gram1875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1875_run0 0 0 1 7 (-32805470775377) false).map Grid.toRows)
private def box27686_25_gram1875_left : Option (Grid 12) := box27686_25_gram1875_leftRows.map Grid.ofRows
private theorem box27686_25_gram1875_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1875_run0 0 0 1 7 (-32805470775377) false = box27686_25_gram1875_left := by decide +kernel

private def box27686_25_gram1875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1875_run0 0 0 1 7 (-32805470775377) true).map Grid.toRows)
private def box27686_25_gram1875_right : Option (Grid 12) := box27686_25_gram1875_rightRows.map Grid.ofRows
private theorem box27686_25_gram1875_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1875_run0 0 0 1 7 (-32805470775377) true = box27686_25_gram1875_right := by decide +kernel

private def box27686_25_gram1876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1875_left.bind (run row27686Orientation.signs 22 0x21b6b265b593b193b2835273b371b1766175b794b384957475a3b19391438432a37153714371427197317621))).map Grid.toRows)
private def box27686_25_gram1876_run0 : Option (Grid 12) := box27686_25_gram1876_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1876_run0_eq : (box27686_25_gram1875_left.bind (run row27686Orientation.signs 22 0x21b6b265b593b193b2835273b371b1766175b794b384957475a3b19391438432a37153714371427197317621)) = box27686_25_gram1876_run0 := by decide +kernel

private theorem box27686_25_gram1876_run : box27686_25_gram1875_left.bind (run row27686Orientation.signs 22 0x21b6b265b593b193b2835273b371b1766175b794b384957475a3b19391438432a37153714371427197317621) = box27686_25_gram1876_run0 :=
  box27686_25_gram1876_run0_eq

def box27686_25_gram1876 : Tree 12 := .close 22 0x21b6b265b593b193b2835273b371b1766175b794b384957475a3b19391438432a37153714371427197317621
private theorem box27686_25_gram1876_checked : box27686_25_gram1876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1875_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1876_run (by decide +kernel)

private def box27686_25_gram1877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1875_right.bind (run row27686Orientation.signs 21 0xb173b763b791b371637197317621b1766175b794b38475a3b19397439143843253714371427197317621))).map Grid.toRows)
private def box27686_25_gram1877_run0 : Option (Grid 12) := box27686_25_gram1877_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1877_run0_eq : (box27686_25_gram1875_right.bind (run row27686Orientation.signs 21 0xb173b763b791b371637197317621b1766175b794b38475a3b19397439143843253714371427197317621)) = box27686_25_gram1877_run0 := by decide +kernel

private theorem box27686_25_gram1877_run : box27686_25_gram1875_right.bind (run row27686Orientation.signs 21 0xb173b763b791b371637197317621b1766175b794b38475a3b19397439143843253714371427197317621) = box27686_25_gram1877_run0 :=
  box27686_25_gram1877_run0_eq

def box27686_25_gram1877 : Tree 12 := .close 21 0xb173b763b791b371637197317621b1766175b794b38475a3b19397439143843253714371427197317621
private theorem box27686_25_gram1877_checked : box27686_25_gram1877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1875_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1877_run (by decide +kernel)

def box27686_25_gram1875 : Tree 12 := .split 26 0x91402130321090a3b7838273a073b162703282a14031a9402130321084a743a76175a97487a375a32173a073a072a37143717031 1 7 (-32805470775377) box27686_25_gram1876 box27686_25_gram1877
private theorem box27686_25_gram1875_checked : box27686_25_gram1875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1873_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1875_run box27686_25_gram1875_left_eq box27686_25_gram1875_right_eq box27686_25_gram1876_checked box27686_25_gram1877_checked

def box27686_25_gram1873 : Tree 12 := .split 8 0x403143a787a164a154a1a371a451a621 3 7 (37394360342500) box27686_25_gram1874 box27686_25_gram1875
private theorem box27686_25_gram1873_checked : box27686_25_gram1873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1869_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1873_run box27686_25_gram1873_left_eq box27686_25_gram1873_right_eq box27686_25_gram1874_checked box27686_25_gram1875_checked

def box27686_25_gram1869 : Tree 12 := .split 19 0x21303210a2732173762121303210617575a3217321303210217364715471a371537143717621 1 10 (128847213238437) box27686_25_gram1870 box27686_25_gram1873
private theorem box27686_25_gram1869_checked : box27686_25_gram1869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1857_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1869_run box27686_25_gram1869_left_eq box27686_25_gram1869_right_eq box27686_25_gram1870_checked box27686_25_gram1873_checked

def box27686_25_gram1857 : Tree 12 := .split 41 0x61a5a621321061a5a6212130321061a52173a6212130321061a5a273a6212130321061a5a2732173a6212130321061a5a621a2732173213032102173213032102173765363522130321043a752732173a371 1 7 (-38475957199676) box27686_25_gram1858 box27686_25_gram1869
theorem box27686_25_gram1857_checked : box27686_25_gram1857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1845_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1857_run box27686_25_gram1857_left_eq box27686_25_gram1857_right_eq box27686_25_gram1858_checked box27686_25_gram1869_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

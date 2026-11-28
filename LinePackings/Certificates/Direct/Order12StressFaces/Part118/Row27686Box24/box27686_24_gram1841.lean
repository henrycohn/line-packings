module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1840_left.bind (run row27686Orientation.signs 12 0x217321303210923021306320321043a721736072a3717031))).map Grid.toRows)
private def box27686_24_gram1841_run0 : Option (Grid 12) := box27686_24_gram1841_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1841_run0_eq : (box27686_24_gram1840_left.bind (run row27686Orientation.signs 12 0x217321303210923021306320321043a721736072a3717031)) = box27686_24_gram1841_run0 := by decide +kernel

private theorem box27686_24_gram1841_run : box27686_24_gram1840_left.bind (run row27686Orientation.signs 12 0x217321303210923021306320321043a721736072a3717031) = box27686_24_gram1841_run0 :=
  box27686_24_gram1841_run0_eq

private def box27686_24_gram1841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1841_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
private def box27686_24_gram1841_left : Option (Grid 12) := box27686_24_gram1841_leftRows.map Grid.ofRows
private theorem box27686_24_gram1841_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1841_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram1841_left := by decide +kernel

private def box27686_24_gram1841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1841_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
private def box27686_24_gram1841_right : Option (Grid 12) := box27686_24_gram1841_rightRows.map Grid.ofRows
private theorem box27686_24_gram1841_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1841_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram1841_right := by decide +kernel

private def box27686_24_gram1842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1841_left.bind (run row27686Orientation.signs 13 0x61a5a2732173a65363523210527375a1a3715371437121303210))).map Grid.toRows)
private def box27686_24_gram1842_run0 : Option (Grid 12) := box27686_24_gram1842_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1842_run0_eq : (box27686_24_gram1841_left.bind (run row27686Orientation.signs 13 0x61a5a2732173a65363523210527375a1a3715371437121303210)) = box27686_24_gram1842_run0 := by decide +kernel

private theorem box27686_24_gram1842_run : box27686_24_gram1841_left.bind (run row27686Orientation.signs 13 0x61a5a2732173a65363523210527375a1a3715371437121303210) = box27686_24_gram1842_run0 :=
  box27686_24_gram1842_run0_eq

private def box27686_24_gram1842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1842_run0 0 0 1 10 (128537770835581) false).map Grid.toRows)
private def box27686_24_gram1842_left : Option (Grid 12) := box27686_24_gram1842_leftRows.map Grid.ofRows
private theorem box27686_24_gram1842_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1842_run0 0 0 1 10 (128537770835581) false = box27686_24_gram1842_left := by decide +kernel

private def box27686_24_gram1842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1842_run0 0 0 1 10 (128537770835581) true).map Grid.toRows)
private def box27686_24_gram1842_right : Option (Grid 12) := box27686_24_gram1842_rightRows.map Grid.ofRows
private theorem box27686_24_gram1842_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1842_run0 0 0 1 10 (128537770835581) true = box27686_24_gram1842_right := by decide +kernel

private def box27686_24_gram1843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1842_left.bind (run row27686Orientation.signs 20 0x617587a1762161757621817321734031321043a761a587a321737653635275a1a471a371a6213210))).map Grid.toRows)
private def box27686_24_gram1843_run0 : Option (Grid 12) := box27686_24_gram1843_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1843_run0_eq : (box27686_24_gram1842_left.bind (run row27686Orientation.signs 20 0x617587a1762161757621817321734031321043a761a587a321737653635275a1a471a371a6213210)) = box27686_24_gram1843_run0 := by decide +kernel

private theorem box27686_24_gram1843_run : box27686_24_gram1842_left.bind (run row27686Orientation.signs 20 0x617587a1762161757621817321734031321043a761a587a321737653635275a1a471a371a6213210) = box27686_24_gram1843_run0 :=
  box27686_24_gram1843_run0_eq

private def box27686_24_gram1843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1843_run0 0 0 3 7 (48816410066278) false).map Grid.toRows)
private def box27686_24_gram1843_left : Option (Grid 12) := box27686_24_gram1843_leftRows.map Grid.ofRows
private theorem box27686_24_gram1843_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1843_run0 0 0 3 7 (48816410066278) false = box27686_24_gram1843_left := by decide +kernel

private def box27686_24_gram1843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1843_run0 0 0 3 7 (48816410066278) true).map Grid.toRows)
private def box27686_24_gram1843_right : Option (Grid 12) := box27686_24_gram1843_rightRows.map Grid.ofRows
private theorem box27686_24_gram1843_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1843_run0 0 0 3 7 (48816410066278) true = box27686_24_gram1843_right := by decide +kernel

private def box27686_24_gram1844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1843_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6635296718621762198409140321086b996b884a798b66175827352738173217380739143904387a196719731403186217621984091402130321084a743a787a382a3a27382738173217380739143a371537143717031))).map Grid.toRows)
private def box27686_24_gram1844_run0 : Option (Grid 12) := box27686_24_gram1844_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1844_run0_eq : (box27686_24_gram1843_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6635296718621762198409140321086b996b884a798b66175827352738173217380739143904387a196719731403186217621984091402130321084a743a787a382a3a27382738173217380739143a371537143717031)) = box27686_24_gram1844_run0 := by decide +kernel

private def box27686_24_gram1844_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1844_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b6635296718621762198409140321086b996b884a798b6))).map Grid.toRows)
private def box27686_24_gram1844_run32 : Option (Grid 12) := box27686_24_gram1844_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1844_run32_eq : (box27686_24_gram1844_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b6635296718621762198409140321086b996b884a798b6)) = box27686_24_gram1844_run32 := by decide +kernel

private theorem box27686_24_gram1844_run : box27686_24_gram1843_left.bind (run row27686Orientation.signs 47 0x63b996b8b39898b6635296718621762198409140321086b996b884a798b66175827352738173217380739143904387a196719731403186217621984091402130321084a743a787a382a3a27382738173217380739143a371537143717031) = box27686_24_gram1844_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x63b996b8b39898b6635296718621762198409140321086b996b884a798b66175827352738173217380739143904387a196719731403186217621984091402130321084a743a787a382a3a27382738173217380739143a371537143717031 box27686_24_gram1844_run0_eq (box27686_24_gram1844_run32_eq)

def box27686_24_gram1844 : Tree 12 := .close 47 0x63b996b8b39898b6635296718621762198409140321086b996b884a798b66175827352738173217380739143904387a196719731403186217621984091402130321084a743a787a382a3a27382738173217380739143a371537143717031
private theorem box27686_24_gram1844_checked : box27686_24_gram1844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1843_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1844_run (by decide +kernel)

private def box27686_24_gram1845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1843_right.bind (run row27686Orientation.signs 32 0x96b898b69671973186217621984086b996b884a798b6617582738173217380739143904387a1967197314031862176219840321084a743a787a382a3a27382738173217380739143a37143717031))).map Grid.toRows)
private def box27686_24_gram1845_run0 : Option (Grid 12) := box27686_24_gram1845_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1845_run0_eq : (box27686_24_gram1843_right.bind (run row27686Orientation.signs 32 0x96b898b69671973186217621984086b996b884a798b6617582738173217380739143904387a1967197314031862176219840321084a743a787a382a3a27382738173217380739143a37143717031)) = box27686_24_gram1845_run0 := by decide +kernel

private def box27686_24_gram1845_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1845_run0.bind (run row27686Orientation.signs 7 0x96b898b696719731862176219840))).map Grid.toRows)
private def box27686_24_gram1845_run32 : Option (Grid 12) := box27686_24_gram1845_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1845_run32_eq : (box27686_24_gram1845_run0.bind (run row27686Orientation.signs 7 0x96b898b696719731862176219840)) = box27686_24_gram1845_run32 := by decide +kernel

private theorem box27686_24_gram1845_run : box27686_24_gram1843_right.bind (run row27686Orientation.signs 39 0x96b898b69671973186217621984086b996b884a798b6617582738173217380739143904387a1967197314031862176219840321084a743a787a382a3a27382738173217380739143a37143717031) = box27686_24_gram1845_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x96b898b69671973186217621984086b996b884a798b6617582738173217380739143904387a1967197314031862176219840321084a743a787a382a3a27382738173217380739143a37143717031 box27686_24_gram1845_run0_eq (box27686_24_gram1845_run32_eq)

def box27686_24_gram1845 : Tree 12 := .close 39 0x96b898b69671973186217621984086b996b884a798b6617582738173217380739143904387a1967197314031862176219840321084a743a787a382a3a27382738173217380739143a37143717031
private theorem box27686_24_gram1845_checked : box27686_24_gram1845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1843_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1845_run (by decide +kernel)

def box27686_24_gram1843 : Tree 12 := .split 20 0x617587a1762161757621817321734031321043a761a587a321737653635275a1a471a371a6213210 3 7 (48816410066278) box27686_24_gram1844 box27686_24_gram1845
private theorem box27686_24_gram1843_checked : box27686_24_gram1843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1842_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1843_run box27686_24_gram1843_left_eq box27686_24_gram1843_right_eq box27686_24_gram1844_checked box27686_24_gram1845_checked

private def box27686_24_gram1846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1842_right.bind (run row27686Orientation.signs 4 0x765375a154a1a471))).map Grid.toRows)
private def box27686_24_gram1846_run0 : Option (Grid 12) := box27686_24_gram1846_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1846_run0_eq : (box27686_24_gram1842_right.bind (run row27686Orientation.signs 4 0x765375a154a1a471)) = box27686_24_gram1846_run0 := by decide +kernel

private theorem box27686_24_gram1846_run : box27686_24_gram1842_right.bind (run row27686Orientation.signs 4 0x765375a154a1a471) = box27686_24_gram1846_run0 :=
  box27686_24_gram1846_run0_eq

private def box27686_24_gram1846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1846_run0 0 0 3 7 (48816410066278) false).map Grid.toRows)
private def box27686_24_gram1846_left : Option (Grid 12) := box27686_24_gram1846_leftRows.map Grid.ofRows
private theorem box27686_24_gram1846_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1846_run0 0 0 3 7 (48816410066278) false = box27686_24_gram1846_left := by decide +kernel

private def box27686_24_gram1846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1846_run0 0 0 3 7 (48816410066278) true).map Grid.toRows)
private def box27686_24_gram1846_right : Option (Grid 12) := box27686_24_gram1846_rightRows.map Grid.ofRows
private theorem box27686_24_gram1846_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1846_run0 0 0 3 7 (48816410066278) true = box27686_24_gram1846_right := by decide +kernel

private def box27686_24_gram1847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1846_left.bind (run row27686Orientation.signs 9 0x6175217387a1762132102173321021734031))).map Grid.toRows)
private def box27686_24_gram1847_run0 : Option (Grid 12) := box27686_24_gram1847_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1847_run0_eq : (box27686_24_gram1846_left.bind (run row27686Orientation.signs 9 0x6175217387a1762132102173321021734031)) = box27686_24_gram1847_run0 := by decide +kernel

private theorem box27686_24_gram1847_run : box27686_24_gram1846_left.bind (run row27686Orientation.signs 9 0x6175217387a1762132102173321021734031) = box27686_24_gram1847_run0 :=
  box27686_24_gram1847_run0_eq

private def box27686_24_gram1847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1847_run0 0 0 1 7 (-43633568092963) false).map Grid.toRows)
private def box27686_24_gram1847_left : Option (Grid 12) := box27686_24_gram1847_leftRows.map Grid.ofRows
private theorem box27686_24_gram1847_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1847_run0 0 0 1 7 (-43633568092963) false = box27686_24_gram1847_left := by decide +kernel

private def box27686_24_gram1847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1847_run0 0 0 1 7 (-43633568092963) true).map Grid.toRows)
private def box27686_24_gram1847_right : Option (Grid 12) := box27686_24_gram1847_rightRows.map Grid.ofRows
private theorem box27686_24_gram1847_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1847_run0 0 0 1 7 (-43633568092963) true = box27686_24_gram1847_right := by decide +kernel

private def box27686_24_gram1848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1847_left.bind (run row27686Orientation.signs 26 0x63b8b39898b66375987396718671537197317621984084a7617587a380a32173a0739143904375a1a471a3714371703176213210))).map Grid.toRows)
private def box27686_24_gram1848_run0 : Option (Grid 12) := box27686_24_gram1848_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1848_run0_eq : (box27686_24_gram1847_left.bind (run row27686Orientation.signs 26 0x63b8b39898b66375987396718671537197317621984084a7617587a380a32173a0739143904375a1a471a3714371703176213210)) = box27686_24_gram1848_run0 := by decide +kernel

private theorem box27686_24_gram1848_run : box27686_24_gram1847_left.bind (run row27686Orientation.signs 26 0x63b8b39898b66375987396718671537197317621984084a7617587a380a32173a0739143904375a1a471a3714371703176213210) = box27686_24_gram1848_run0 :=
  box27686_24_gram1848_run0_eq

def box27686_24_gram1848 : Tree 12 := .close 26 0x63b8b39898b66375987396718671537197317621984084a7617587a380a32173a0739143904375a1a471a3714371703176213210
private theorem box27686_24_gram1848_checked : box27686_24_gram1848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1847_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1848_run (by decide +kernel)

private def box27686_24_gram1849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1847_right.bind (run row27686Orientation.signs 16 0x63b996b8b39898b698719671867163719731617587a3914375a1a37143717621))).map Grid.toRows)
private def box27686_24_gram1849_run0 : Option (Grid 12) := box27686_24_gram1849_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1849_run0_eq : (box27686_24_gram1847_right.bind (run row27686Orientation.signs 16 0x63b996b8b39898b698719671867163719731617587a3914375a1a37143717621)) = box27686_24_gram1849_run0 := by decide +kernel

private theorem box27686_24_gram1849_run : box27686_24_gram1847_right.bind (run row27686Orientation.signs 16 0x63b996b8b39898b698719671867163719731617587a3914375a1a37143717621) = box27686_24_gram1849_run0 :=
  box27686_24_gram1849_run0_eq

def box27686_24_gram1849 : Tree 12 := .close 16 0x63b996b8b39898b698719671867163719731617587a3914375a1a37143717621
private theorem box27686_24_gram1849_checked : box27686_24_gram1849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1847_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1849_run (by decide +kernel)

def box27686_24_gram1847 : Tree 12 := .split 9 0x6175217387a1762132102173321021734031 1 7 (-43633568092963) box27686_24_gram1848 box27686_24_gram1849
private theorem box27686_24_gram1847_checked : box27686_24_gram1847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1846_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1847_run box27686_24_gram1847_left_eq box27686_24_gram1847_right_eq box27686_24_gram1848_checked box27686_24_gram1849_checked

private def box27686_24_gram1850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1846_right.bind (run row27686Orientation.signs 32 0x61758273217382a176213210617521737621321085738173217387a19140321095748173217391439731403132a043a787a3a273a0739143a072a37153717031))).map Grid.toRows)
private def box27686_24_gram1850_run0 : Option (Grid 12) := box27686_24_gram1850_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1850_run0_eq : (box27686_24_gram1846_right.bind (run row27686Orientation.signs 32 0x61758273217382a176213210617521737621321085738173217387a19140321095748173217391439731403132a043a787a3a273a0739143a072a37153717031)) = box27686_24_gram1850_run0 := by decide +kernel

private theorem box27686_24_gram1850_run : box27686_24_gram1846_right.bind (run row27686Orientation.signs 32 0x61758273217382a176213210617521737621321085738173217387a19140321095748173217391439731403132a043a787a3a273a0739143a072a37153717031) = box27686_24_gram1850_run0 :=
  box27686_24_gram1850_run0_eq

private def box27686_24_gram1850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1850_run0 0 0 1 7 (-43633568092963) false).map Grid.toRows)
private def box27686_24_gram1850_left : Option (Grid 12) := box27686_24_gram1850_leftRows.map Grid.ofRows
private theorem box27686_24_gram1850_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1850_run0 0 0 1 7 (-43633568092963) false = box27686_24_gram1850_left := by decide +kernel

private def box27686_24_gram1850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1850_run0 0 0 1 7 (-43633568092963) true).map Grid.toRows)
private def box27686_24_gram1850_right : Option (Grid 12) := box27686_24_gram1850_rightRows.map Grid.ofRows
private theorem box27686_24_gram1850_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1850_run0 0 0 1 7 (-43633568092963) true = box27686_24_gram1850_right := by decide +kernel

private def box27686_24_gram1851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1850_left.bind (run row27686Orientation.signs 32 0x98b69873984396718471973186217621984086b984a798b6617587a382a3a273817321738073985395439143904375a19671a4715471a37153714371973186217621))).map Grid.toRows)
private def box27686_24_gram1851_run0 : Option (Grid 12) := box27686_24_gram1851_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1851_run0_eq : (box27686_24_gram1850_left.bind (run row27686Orientation.signs 32 0x98b69873984396718471973186217621984086b984a798b6617587a382a3a273817321738073985395439143904375a19671a4715471a37153714371973186217621)) = box27686_24_gram1851_run0 := by decide +kernel

private def box27686_24_gram1851_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1851_run0.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_24_gram1851_run32 : Option (Grid 12) := box27686_24_gram1851_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1851_run32_eq : (box27686_24_gram1851_run0.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_24_gram1851_run32 := by decide +kernel

private theorem box27686_24_gram1851_run : box27686_24_gram1850_left.bind (run row27686Orientation.signs 33 0x98b69873984396718471973186217621984086b984a798b6617587a382a3a273817321738073985395439143904375a19671a4715471a37153714371973186217621) = box27686_24_gram1851_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x98b69873984396718471973186217621984086b984a798b6617587a382a3a273817321738073985395439143904375a19671a4715471a37153714371973186217621 box27686_24_gram1851_run0_eq (box27686_24_gram1851_run32_eq)

def box27686_24_gram1851 : Tree 12 := .close 33 0x98b69873984396718471973186217621984086b984a798b6617587a382a3a273817321738073985395439143904375a19671a4715471a37153714371973186217621
private theorem box27686_24_gram1851_checked : box27686_24_gram1851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1850_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1851_run (by decide +kernel)

private def box27686_24_gram1852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1850_right.bind (run row27686Orientation.signs 15 0x96b898b69871967197318621617587a382a3a2732173914375a1a3714371))).map Grid.toRows)
private def box27686_24_gram1852_run0 : Option (Grid 12) := box27686_24_gram1852_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1852_run0_eq : (box27686_24_gram1850_right.bind (run row27686Orientation.signs 15 0x96b898b69871967197318621617587a382a3a2732173914375a1a3714371)) = box27686_24_gram1852_run0 := by decide +kernel

private theorem box27686_24_gram1852_run : box27686_24_gram1850_right.bind (run row27686Orientation.signs 15 0x96b898b69871967197318621617587a382a3a2732173914375a1a3714371) = box27686_24_gram1852_run0 :=
  box27686_24_gram1852_run0_eq

def box27686_24_gram1852 : Tree 12 := .close 15 0x96b898b69871967197318621617587a382a3a2732173914375a1a3714371
private theorem box27686_24_gram1852_checked : box27686_24_gram1852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1850_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1852_run (by decide +kernel)

def box27686_24_gram1850 : Tree 12 := .split 32 0x61758273217382a176213210617521737621321085738173217387a19140321095748173217391439731403132a043a787a3a273a0739143a072a37153717031 1 7 (-43633568092963) box27686_24_gram1851 box27686_24_gram1852
private theorem box27686_24_gram1850_checked : box27686_24_gram1850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1846_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1850_run box27686_24_gram1850_left_eq box27686_24_gram1850_right_eq box27686_24_gram1851_checked box27686_24_gram1852_checked

def box27686_24_gram1846 : Tree 12 := .split 4 0x765375a154a1a471 3 7 (48816410066278) box27686_24_gram1847 box27686_24_gram1850
private theorem box27686_24_gram1846_checked : box27686_24_gram1846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1842_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1846_run box27686_24_gram1846_left_eq box27686_24_gram1846_right_eq box27686_24_gram1847_checked box27686_24_gram1850_checked

def box27686_24_gram1842 : Tree 12 := .split 13 0x61a5a2732173a65363523210527375a1a3715371437121303210 1 10 (128537770835581) box27686_24_gram1843 box27686_24_gram1846
private theorem box27686_24_gram1842_checked : box27686_24_gram1842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1841_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1842_run box27686_24_gram1842_left_eq box27686_24_gram1842_right_eq box27686_24_gram1843_checked box27686_24_gram1846_checked

private def box27686_24_gram1853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1841_right.bind (run row27686Orientation.signs 27 0x76212130321061752173762121303210217321303210213032102173321061522130321052732173765375a154715371437121303210))).map Grid.toRows)
private def box27686_24_gram1853_run0 : Option (Grid 12) := box27686_24_gram1853_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1853_run0_eq : (box27686_24_gram1841_right.bind (run row27686Orientation.signs 27 0x76212130321061752173762121303210217321303210213032102173321061522130321052732173765375a154715371437121303210)) = box27686_24_gram1853_run0 := by decide +kernel

private theorem box27686_24_gram1853_run : box27686_24_gram1841_right.bind (run row27686Orientation.signs 27 0x76212130321061752173762121303210217321303210213032102173321061522130321052732173765375a154715371437121303210) = box27686_24_gram1853_run0 :=
  box27686_24_gram1853_run0_eq

private def box27686_24_gram1853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1853_run0 0 0 1 10 (128537770835581) false).map Grid.toRows)
private def box27686_24_gram1853_left : Option (Grid 12) := box27686_24_gram1853_leftRows.map Grid.ofRows
private theorem box27686_24_gram1853_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1853_run0 0 0 1 10 (128537770835581) false = box27686_24_gram1853_left := by decide +kernel

private def box27686_24_gram1853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1853_run0 0 0 1 10 (128537770835581) true).map Grid.toRows)
private def box27686_24_gram1853_right : Option (Grid 12) := box27686_24_gram1853_rightRows.map Grid.ofRows
private theorem box27686_24_gram1853_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1853_run0 0 0 1 10 (128537770835581) true = box27686_24_gram1853_right := by decide +kernel

private def box27686_24_gram1854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1853_left.bind (run row27686Orientation.signs 13 0x87a1817387a1503181735371617587a387a175a154a1a471a371))).map Grid.toRows)
private def box27686_24_gram1854_run0 : Option (Grid 12) := box27686_24_gram1854_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1854_run0_eq : (box27686_24_gram1853_left.bind (run row27686Orientation.signs 13 0x87a1817387a1503181735371617587a387a175a154a1a471a371)) = box27686_24_gram1854_run0 := by decide +kernel

private theorem box27686_24_gram1854_run : box27686_24_gram1853_left.bind (run row27686Orientation.signs 13 0x87a1817387a1503181735371617587a387a175a154a1a471a371) = box27686_24_gram1854_run0 :=
  box27686_24_gram1854_run0_eq

private def box27686_24_gram1854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1854_run0 0 0 3 7 (48816410066278) false).map Grid.toRows)
private def box27686_24_gram1854_left : Option (Grid 12) := box27686_24_gram1854_leftRows.map Grid.ofRows
private theorem box27686_24_gram1854_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1854_run0 0 0 3 7 (48816410066278) false = box27686_24_gram1854_left := by decide +kernel

private def box27686_24_gram1854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1854_run0 0 0 3 7 (48816410066278) true).map Grid.toRows)
private def box27686_24_gram1854_right : Option (Grid 12) := box27686_24_gram1854_rightRows.map Grid.ofRows
private theorem box27686_24_gram1854_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1854_run0 0 0 3 7 (48816410066278) true = box27686_24_gram1854_right := by decide +kernel

private def box27686_24_gram1855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1854_left.bind (run row27686Orientation.signs 32 0xa3b6b3a6ba86637575a3a673a653a3827632826186b963b996b8b39898b661a5a6218621984096402130321096b898b661a5647582a3a27381732173807384a287a182a1647163714231a621862176216021984096402130321084a76475617582a3a2738273817321738073703287a164a182a164714031a621762160212130321043a787a3a27381732173a37153717031))).map Grid.toRows)
private def box27686_24_gram1855_run0 : Option (Grid 12) := box27686_24_gram1855_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1855_run0_eq : (box27686_24_gram1854_left.bind (run row27686Orientation.signs 32 0xa3b6b3a6ba86637575a3a673a653a3827632826186b963b996b8b39898b661a5a6218621984096402130321096b898b661a5647582a3a27381732173807384a287a182a1647163714231a621862176216021984096402130321084a76475617582a3a2738273817321738073703287a164a182a164714031a621762160212130321043a787a3a27381732173a37153717031)) = box27686_24_gram1855_run0 := by decide +kernel

private def box27686_24_gram1855_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1855_run0.bind (run row27686Orientation.signs 32 0xa3b6b3a6ba86637575a3a673a653a3827632826186b963b996b8b39898b661a5a6218621984096402130321096b898b661a5647582a3a27381732173807384a287a182a1647163714231a621862176216021))).map Grid.toRows)
private def box27686_24_gram1855_run32 : Option (Grid 12) := box27686_24_gram1855_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1855_run32_eq : (box27686_24_gram1855_run0.bind (run row27686Orientation.signs 32 0xa3b6b3a6ba86637575a3a673a653a3827632826186b963b996b8b39898b661a5a6218621984096402130321096b898b661a5647582a3a27381732173807384a287a182a1647163714231a621862176216021)) = box27686_24_gram1855_run32 := by decide +kernel

private def box27686_24_gram1855_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1855_run32.bind (run row27686Orientation.signs 9 0xa3b6b3a6ba86637575a3a673a653a3827632))).map Grid.toRows)
private def box27686_24_gram1855_run64 : Option (Grid 12) := box27686_24_gram1855_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1855_run64_eq : (box27686_24_gram1855_run32.bind (run row27686Orientation.signs 9 0xa3b6b3a6ba86637575a3a673a653a3827632)) = box27686_24_gram1855_run64 := by decide +kernel

private theorem box27686_24_gram1855_run : box27686_24_gram1854_left.bind (run row27686Orientation.signs 73 0xa3b6b3a6ba86637575a3a673a653a3827632826186b963b996b8b39898b661a5a6218621984096402130321096b898b661a5647582a3a27381732173807384a287a182a1647163714231a621862176216021984096402130321084a76475617582a3a2738273817321738073703287a164a182a164714031a621762160212130321043a787a3a27381732173a37153717031) = box27686_24_gram1855_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0xa3b6b3a6ba86637575a3a673a653a3827632826186b963b996b8b39898b661a5a6218621984096402130321096b898b661a5647582a3a27381732173807384a287a182a1647163714231a621862176216021984096402130321084a76475617582a3a2738273817321738073703287a164a182a164714031a621762160212130321043a787a3a27381732173a37153717031 box27686_24_gram1855_run0_eq (run_from_eq row27686Orientation.signs 32 9 0xa3b6b3a6ba86637575a3a673a653a3827632826186b963b996b8b39898b661a5a6218621984096402130321096b898b661a5647582a3a27381732173807384a287a182a1647163714231a621862176216021 box27686_24_gram1855_run32_eq (box27686_24_gram1855_run64_eq))

def box27686_24_gram1855 : Tree 12 := .close 73 0xa3b6b3a6ba86637575a3a673a653a3827632826186b963b996b8b39898b661a5a6218621984096402130321096b898b661a5647582a3a27381732173807384a287a182a1647163714231a621862176216021984096402130321084a76475617582a3a2738273817321738073703287a164a182a164714031a621762160212130321043a787a3a27381732173a37153717031
private theorem box27686_24_gram1855_checked : box27686_24_gram1855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1854_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1855_run (by decide +kernel)

private def box27686_24_gram1856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1854_right.bind (run row27686Orientation.signs 32 0x54939563965396436372956253627632768163416431649086b963b996b8b39898b69671862192a098402130321086b996b898b664a5617592a382a3a27381738073605287a184a19671a6218621762198402130321096b898b66175a97482a3a273527381738073975387a184a19671954197318621762198402130321084a7617582a3a27382738173807397539543914387a182a19541403176212130321043a787a381732173a0735073a072a37143717031))).map Grid.toRows)
private def box27686_24_gram1856_run0 : Option (Grid 12) := box27686_24_gram1856_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1856_run0_eq : (box27686_24_gram1854_right.bind (run row27686Orientation.signs 32 0x54939563965396436372956253627632768163416431649086b963b996b8b39898b69671862192a098402130321086b996b898b664a5617592a382a3a27381738073605287a184a19671a6218621762198402130321096b898b66175a97482a3a273527381738073975387a184a19671954197318621762198402130321084a7617582a3a27382738173807397539543914387a182a19541403176212130321043a787a381732173a0735073a072a37143717031)) = box27686_24_gram1856_run0 := by decide +kernel

private def box27686_24_gram1856_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1856_run0.bind (run row27686Orientation.signs 32 0x54939563965396436372956253627632768163416431649086b963b996b8b39898b69671862192a098402130321086b996b898b664a5617592a382a3a27381738073605287a184a19671a6218621762198402130321096b898b66175a97482a3a273527381738073975387a184a1967195419731))).map Grid.toRows)
private def box27686_24_gram1856_run32 : Option (Grid 12) := box27686_24_gram1856_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1856_run32_eq : (box27686_24_gram1856_run0.bind (run row27686Orientation.signs 32 0x54939563965396436372956253627632768163416431649086b963b996b8b39898b69671862192a098402130321086b996b898b664a5617592a382a3a27381738073605287a184a19671a6218621762198402130321096b898b66175a97482a3a273527381738073975387a184a1967195419731)) = box27686_24_gram1856_run32 := by decide +kernel

private def box27686_24_gram1856_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1856_run32.bind (run row27686Orientation.signs 26 0x54939563965396436372956253627632768163416431649086b963b996b8b39898b69671862192a098402130321086b996b898b6))).map Grid.toRows)
private def box27686_24_gram1856_run64 : Option (Grid 12) := box27686_24_gram1856_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1856_run64_eq : (box27686_24_gram1856_run32.bind (run row27686Orientation.signs 26 0x54939563965396436372956253627632768163416431649086b963b996b8b39898b69671862192a098402130321086b996b898b6)) = box27686_24_gram1856_run64 := by decide +kernel

private theorem box27686_24_gram1856_run : box27686_24_gram1854_right.bind (run row27686Orientation.signs 90 0x54939563965396436372956253627632768163416431649086b963b996b8b39898b69671862192a098402130321086b996b898b664a5617592a382a3a27381738073605287a184a19671a6218621762198402130321096b898b66175a97482a3a273527381738073975387a184a19671954197318621762198402130321084a7617582a3a27382738173807397539543914387a182a19541403176212130321043a787a381732173a0735073a072a37143717031) = box27686_24_gram1856_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x54939563965396436372956253627632768163416431649086b963b996b8b39898b69671862192a098402130321086b996b898b664a5617592a382a3a27381738073605287a184a19671a6218621762198402130321096b898b66175a97482a3a273527381738073975387a184a19671954197318621762198402130321084a7617582a3a27382738173807397539543914387a182a19541403176212130321043a787a381732173a0735073a072a37143717031 box27686_24_gram1856_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x54939563965396436372956253627632768163416431649086b963b996b8b39898b69671862192a098402130321086b996b898b664a5617592a382a3a27381738073605287a184a19671a6218621762198402130321096b898b66175a97482a3a273527381738073975387a184a1967195419731 box27686_24_gram1856_run32_eq (box27686_24_gram1856_run64_eq))

def box27686_24_gram1856 : Tree 12 := .close 90 0x54939563965396436372956253627632768163416431649086b963b996b8b39898b69671862192a098402130321086b996b898b664a5617592a382a3a27381738073605287a184a19671a6218621762198402130321096b898b66175a97482a3a273527381738073975387a184a19671954197318621762198402130321084a7617582a3a27382738173807397539543914387a182a19541403176212130321043a787a381732173a0735073a072a37143717031
private theorem box27686_24_gram1856_checked : box27686_24_gram1856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1854_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1856_run (by decide +kernel)

def box27686_24_gram1854 : Tree 12 := .split 13 0x87a1817387a1503181735371617587a387a175a154a1a471a371 3 7 (48816410066278) box27686_24_gram1855 box27686_24_gram1856
private theorem box27686_24_gram1854_checked : box27686_24_gram1854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1853_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1854_run box27686_24_gram1854_left_eq box27686_24_gram1854_right_eq box27686_24_gram1855_checked box27686_24_gram1856_checked

private def box27686_24_gram1857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1853_right.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_24_gram1857_run0 : Option (Grid 12) := box27686_24_gram1857_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1857_run0_eq : (box27686_24_gram1853_right.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_24_gram1857_run0 := by decide +kernel

private theorem box27686_24_gram1857_run : box27686_24_gram1853_right.bind (run row27686Orientation.signs 1 0x54a1) = box27686_24_gram1857_run0 :=
  box27686_24_gram1857_run0_eq

private def box27686_24_gram1857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1857_run0 0 0 3 7 (48816410066278) false).map Grid.toRows)
private def box27686_24_gram1857_left : Option (Grid 12) := box27686_24_gram1857_leftRows.map Grid.ofRows
private theorem box27686_24_gram1857_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1857_run0 0 0 3 7 (48816410066278) false = box27686_24_gram1857_left := by decide +kernel

private def box27686_24_gram1857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1857_run0 0 0 3 7 (48816410066278) true).map Grid.toRows)
private def box27686_24_gram1857_right : Option (Grid 12) := box27686_24_gram1857_rightRows.map Grid.ofRows
private theorem box27686_24_gram1857_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1857_run0 0 0 3 7 (48816410066278) true = box27686_24_gram1857_right := by decide +kernel

private def box27686_24_gram1858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1857_left.bind (run row27686Orientation.signs 20 0x21303210957475a32173b16287a1537197312130321043a76175917487a375a32173a37153719731))).map Grid.toRows)
private def box27686_24_gram1858_run0 : Option (Grid 12) := box27686_24_gram1858_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1858_run0_eq : (box27686_24_gram1857_left.bind (run row27686Orientation.signs 20 0x21303210957475a32173b16287a1537197312130321043a76175917487a375a32173a37153719731)) = box27686_24_gram1858_run0 := by decide +kernel

private theorem box27686_24_gram1858_run : box27686_24_gram1857_left.bind (run row27686Orientation.signs 20 0x21303210957475a32173b16287a1537197312130321043a76175917487a375a32173a37153719731) = box27686_24_gram1858_run0 :=
  box27686_24_gram1858_run0_eq

private def box27686_24_gram1858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1858_run0 0 0 1 7 (-32269963687293) false).map Grid.toRows)
private def box27686_24_gram1858_left : Option (Grid 12) := box27686_24_gram1858_leftRows.map Grid.ofRows
private theorem box27686_24_gram1858_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1858_run0 0 0 1 7 (-32269963687293) false = box27686_24_gram1858_left := by decide +kernel

private def box27686_24_gram1858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1858_run0 0 0 1 7 (-32269963687293) true).map Grid.toRows)
private def box27686_24_gram1858_right : Option (Grid 12) := box27686_24_gram1858_rightRows.map Grid.ofRows
private theorem box27686_24_gram1858_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1858_run0 0 0 1 7 (-32269963687293) true = box27686_24_gram1858_right := by decide +kernel

private def box27686_24_gram1859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1858_left.bind (run row27686Orientation.signs 25 0x5362321063b996b8b39898b6527321739871967186715371973176213210617587a375a3817321739143a371537143717621))).map Grid.toRows)
private def box27686_24_gram1859_run0 : Option (Grid 12) := box27686_24_gram1859_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1859_run0_eq : (box27686_24_gram1858_left.bind (run row27686Orientation.signs 25 0x5362321063b996b8b39898b6527321739871967186715371973176213210617587a375a3817321739143a371537143717621)) = box27686_24_gram1859_run0 := by decide +kernel

private theorem box27686_24_gram1859_run : box27686_24_gram1858_left.bind (run row27686Orientation.signs 25 0x5362321063b996b8b39898b6527321739871967186715371973176213210617587a375a3817321739143a371537143717621) = box27686_24_gram1859_run0 :=
  box27686_24_gram1859_run0_eq

def box27686_24_gram1859 : Tree 12 := .close 25 0x5362321063b996b8b39898b6527321739871967186715371973176213210617587a375a3817321739143a371537143717621
private theorem box27686_24_gram1859_checked : box27686_24_gram1859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1858_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1859_run (by decide +kernel)

private def box27686_24_gram1860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1858_right.bind (run row27686Orientation.signs 28 0xb765b794b573b763b791b781b381b571637197317621b1766175b79475a3b193b783217397539543914387a175a15471a371537143717621))).map Grid.toRows)
private def box27686_24_gram1860_run0 : Option (Grid 12) := box27686_24_gram1860_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1860_run0_eq : (box27686_24_gram1858_right.bind (run row27686Orientation.signs 28 0xb765b794b573b763b791b781b381b571637197317621b1766175b79475a3b193b783217397539543914387a175a15471a371537143717621)) = box27686_24_gram1860_run0 := by decide +kernel

private theorem box27686_24_gram1860_run : box27686_24_gram1858_right.bind (run row27686Orientation.signs 28 0xb765b794b573b763b791b781b381b571637197317621b1766175b79475a3b193b783217397539543914387a175a15471a371537143717621) = box27686_24_gram1860_run0 :=
  box27686_24_gram1860_run0_eq

def box27686_24_gram1860 : Tree 12 := .close 28 0xb765b794b573b763b791b781b381b571637197317621b1766175b79475a3b193b783217397539543914387a175a15471a371537143717621
private theorem box27686_24_gram1860_checked : box27686_24_gram1860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1858_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1860_run (by decide +kernel)

def box27686_24_gram1858 : Tree 12 := .split 20 0x21303210957475a32173b16287a1537197312130321043a76175917487a375a32173a37153719731 1 7 (-32269963687293) box27686_24_gram1859 box27686_24_gram1860
private theorem box27686_24_gram1858_checked : box27686_24_gram1858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1857_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1858_run box27686_24_gram1858_left_eq box27686_24_gram1858_right_eq box27686_24_gram1859_checked box27686_24_gram1860_checked

private def box27686_24_gram1861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1857_right.bind (run row27686Orientation.signs 9 0x87a182a14031321043a787a32173a3714371))).map Grid.toRows)
private def box27686_24_gram1861_run0 : Option (Grid 12) := box27686_24_gram1861_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1861_run0_eq : (box27686_24_gram1857_right.bind (run row27686Orientation.signs 9 0x87a182a14031321043a787a32173a3714371)) = box27686_24_gram1861_run0 := by decide +kernel

private theorem box27686_24_gram1861_run : box27686_24_gram1857_right.bind (run row27686Orientation.signs 9 0x87a182a14031321043a787a32173a3714371) = box27686_24_gram1861_run0 :=
  box27686_24_gram1861_run0_eq

private def box27686_24_gram1861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1861_run0 0 0 1 7 (-32269963687293) false).map Grid.toRows)
private def box27686_24_gram1861_left : Option (Grid 12) := box27686_24_gram1861_leftRows.map Grid.ofRows
private theorem box27686_24_gram1861_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1861_run0 0 0 1 7 (-32269963687293) false = box27686_24_gram1861_left := by decide +kernel

private def box27686_24_gram1861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1861_run0 0 0 1 7 (-32269963687293) true).map Grid.toRows)
private def box27686_24_gram1861_right : Option (Grid 12) := box27686_24_gram1861_rightRows.map Grid.ofRows
private theorem box27686_24_gram1861_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1861_run0 0 0 1 7 (-32269963687293) true = box27686_24_gram1861_right := by decide +kernel

private def box27686_24_gram1862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1861_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6617582a3a273827381732173967186719731762132a0984084a7617587a380a3a27381732173a073807391439043a07275a1a371437170317621))).map Grid.toRows)
private def box27686_24_gram1862_run0 : Option (Grid 12) := box27686_24_gram1862_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1862_run0_eq : (box27686_24_gram1861_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6617582a3a273827381732173967186719731762132a0984084a7617587a380a3a27381732173a073807391439043a07275a1a371437170317621)) = box27686_24_gram1862_run0 := by decide +kernel

private def box27686_24_gram1862_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1862_run0.bind (run row27686Orientation.signs 1 0x8621))).map Grid.toRows)
private def box27686_24_gram1862_run32 : Option (Grid 12) := box27686_24_gram1862_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1862_run32_eq : (box27686_24_gram1862_run0.bind (run row27686Orientation.signs 1 0x8621)) = box27686_24_gram1862_run32 := by decide +kernel

private theorem box27686_24_gram1862_run : box27686_24_gram1861_left.bind (run row27686Orientation.signs 33 0x862186b996b898b6617582a3a273827381732173967186719731762132a0984084a7617587a380a3a27381732173a073807391439043a07275a1a371437170317621) = box27686_24_gram1862_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x862186b996b898b6617582a3a273827381732173967186719731762132a0984084a7617587a380a3a27381732173a073807391439043a07275a1a371437170317621 box27686_24_gram1862_run0_eq (box27686_24_gram1862_run32_eq)

def box27686_24_gram1862 : Tree 12 := .close 33 0x862186b996b898b6617582a3a273827381732173967186719731762132a0984084a7617587a380a3a27381732173a073807391439043a07275a1a371437170317621
private theorem box27686_24_gram1862_checked : box27686_24_gram1862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1861_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1862_run (by decide +kernel)

private def box27686_24_gram1863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1861_right.bind (run row27686Orientation.signs 32 0xb791b731b1766175b794b193975395439143b16275a1b78195415341973176212130321043a76175b384a17484a3b19381732173914387a175a1a471a371537143717621))).map Grid.toRows)
private def box27686_24_gram1863_run0 : Option (Grid 12) := box27686_24_gram1863_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1863_run0_eq : (box27686_24_gram1861_right.bind (run row27686Orientation.signs 32 0xb791b731b1766175b794b193975395439143b16275a1b78195415341973176212130321043a76175b384a17484a3b19381732173914387a175a1a471a371537143717621)) = box27686_24_gram1863_run0 := by decide +kernel

private def box27686_24_gram1863_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1863_run0.bind (run row27686Orientation.signs 2 0xb791b731))).map Grid.toRows)
private def box27686_24_gram1863_run32 : Option (Grid 12) := box27686_24_gram1863_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1863_run32_eq : (box27686_24_gram1863_run0.bind (run row27686Orientation.signs 2 0xb791b731)) = box27686_24_gram1863_run32 := by decide +kernel

private theorem box27686_24_gram1863_run : box27686_24_gram1861_right.bind (run row27686Orientation.signs 34 0xb791b731b1766175b794b193975395439143b16275a1b78195415341973176212130321043a76175b384a17484a3b19381732173914387a175a1a471a371537143717621) = box27686_24_gram1863_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb791b731b1766175b794b193975395439143b16275a1b78195415341973176212130321043a76175b384a17484a3b19381732173914387a175a1a471a371537143717621 box27686_24_gram1863_run0_eq (box27686_24_gram1863_run32_eq)

def box27686_24_gram1863 : Tree 12 := .close 34 0xb791b731b1766175b794b193975395439143b16275a1b78195415341973176212130321043a76175b384a17484a3b19381732173914387a175a1a471a371537143717621
private theorem box27686_24_gram1863_checked : box27686_24_gram1863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1861_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1863_run (by decide +kernel)

def box27686_24_gram1861 : Tree 12 := .split 9 0x87a182a14031321043a787a32173a3714371 1 7 (-32269963687293) box27686_24_gram1862 box27686_24_gram1863
private theorem box27686_24_gram1861_checked : box27686_24_gram1861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1857_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1861_run box27686_24_gram1861_left_eq box27686_24_gram1861_right_eq box27686_24_gram1862_checked box27686_24_gram1863_checked

def box27686_24_gram1857 : Tree 12 := .split 1 0x54a1 3 7 (48816410066278) box27686_24_gram1858 box27686_24_gram1861
private theorem box27686_24_gram1857_checked : box27686_24_gram1857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1853_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1857_run box27686_24_gram1857_left_eq box27686_24_gram1857_right_eq box27686_24_gram1858_checked box27686_24_gram1861_checked

def box27686_24_gram1853 : Tree 12 := .split 27 0x76212130321061752173762121303210217321303210213032102173321061522130321052732173765375a154715371437121303210 1 10 (128537770835581) box27686_24_gram1854 box27686_24_gram1857
private theorem box27686_24_gram1853_checked : box27686_24_gram1853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1841_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1853_run box27686_24_gram1853_left_eq box27686_24_gram1853_right_eq box27686_24_gram1854_checked box27686_24_gram1857_checked

def box27686_24_gram1841 : Tree 12 := .split 12 0x217321303210923021306320321043a721736072a3717031 1 7 (-37951765890128) box27686_24_gram1842 box27686_24_gram1853
theorem box27686_24_gram1841_checked : box27686_24_gram1841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1840_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1841_run box27686_24_gram1841_left_eq box27686_24_gram1841_right_eq box27686_24_gram1842_checked box27686_24_gram1853_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

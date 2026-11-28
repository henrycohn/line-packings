module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box253.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box253.Bounds

/-! # Motion replay on coherence interval 253
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box253_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram118_left.bind (run (encodedSigns sides) 1 0x6310))).map Grid.toRows)
private def box253_gram119_run0 : Option (Grid 12) := box253_gram119_run0Rows.map Grid.ofRows
private theorem box253_gram119_run0_eq : (box253_gram118_left.bind (run (encodedSigns sides) 1 0x6310)) = box253_gram119_run0 := by decide +kernel

private theorem box253_gram119_run : box253_gram118_left.bind (run (encodedSigns sides) 1 0x6310) = box253_gram119_run0 :=
  box253_gram119_run0_eq

private def box253_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram119_run0 0 0 3 5 (-82548197809894) false).map Grid.toRows)
private def box253_gram119_left : Option (Grid 12) := box253_gram119_leftRows.map Grid.ofRows
private theorem box253_gram119_left_eq : splitChild? (encodedSigns sides) box253_gram119_run0 0 0 3 5 (-82548197809894) false = box253_gram119_left := by decide +kernel

private def box253_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram119_run0 0 0 3 5 (-82548197809894) true).map Grid.toRows)
private def box253_gram119_right : Option (Grid 12) := box253_gram119_rightRows.map Grid.ofRows
private theorem box253_gram119_right_eq : splitChild? (encodedSigns sides) box253_gram119_run0 0 0 3 5 (-82548197809894) true = box253_gram119_right := by decide +kernel

private def box253_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram119_left.bind (run (encodedSigns sides) 3 0x809598539053))).map Grid.toRows)
private def box253_gram120_run0 : Option (Grid 12) := box253_gram120_run0Rows.map Grid.ofRows
private theorem box253_gram120_run0_eq : (box253_gram119_left.bind (run (encodedSigns sides) 3 0x809598539053)) = box253_gram120_run0 := by decide +kernel

private theorem box253_gram120_run : box253_gram119_left.bind (run (encodedSigns sides) 3 0x809598539053) = box253_gram120_run0 :=
  box253_gram120_run0_eq

private def box253_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram120_run0 0 0 1 3 (82162647483305) false).map Grid.toRows)
private def box253_gram120_left : Option (Grid 12) := box253_gram120_leftRows.map Grid.ofRows
private theorem box253_gram120_left_eq : splitChild? (encodedSigns sides) box253_gram120_run0 0 0 1 3 (82162647483305) false = box253_gram120_left := by decide +kernel

private def box253_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram120_run0 0 0 1 3 (82162647483305) true).map Grid.toRows)
private def box253_gram120_right : Option (Grid 12) := box253_gram120_rightRows.map Grid.ofRows
private theorem box253_gram120_right_eq : splitChild? (encodedSigns sides) box253_gram120_run0 0 0 1 3 (82162647483305) true = box253_gram120_right := by decide +kernel

private def box253_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram120_left.bind (run (encodedSigns sides) 16 0xa73173a47394a731945040316310a98573949183908360838053435150317310))).map Grid.toRows)
private def box253_gram121_run0 : Option (Grid 12) := box253_gram121_run0Rows.map Grid.ofRows
private theorem box253_gram121_run0_eq : (box253_gram120_left.bind (run (encodedSigns sides) 16 0xa73173a47394a731945040316310a98573949183908360838053435150317310)) = box253_gram121_run0 := by decide +kernel

private theorem box253_gram121_run : box253_gram120_left.bind (run (encodedSigns sides) 16 0xa73173a47394a731945040316310a98573949183908360838053435150317310) = box253_gram121_run0 :=
  box253_gram121_run0_eq

private def box253_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram121_run0 0 0 3 5 (-91244067165369) false).map Grid.toRows)
private def box253_gram121_left : Option (Grid 12) := box253_gram121_leftRows.map Grid.ofRows
private theorem box253_gram121_left_eq : splitChild? (encodedSigns sides) box253_gram121_run0 0 0 3 5 (-91244067165369) false = box253_gram121_left := by decide +kernel

private def box253_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram121_run0 0 0 3 5 (-91244067165369) true).map Grid.toRows)
private def box253_gram121_right : Option (Grid 12) := box253_gram121_rightRows.map Grid.ofRows
private theorem box253_gram121_right_eq : splitChild? (encodedSigns sides) box253_gram121_run0 0 0 3 5 (-91244067165369) true = box253_gram121_right := by decide +kernel

private def box253_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram121_left.bind (run (encodedSigns sides) 19 0x71547590708287317154759070828731b3a5819573a490839853a1539153a053805343515031))).map Grid.toRows)
private def box253_gram122_run0 : Option (Grid 12) := box253_gram122_run0Rows.map Grid.ofRows
private theorem box253_gram122_run0_eq : (box253_gram121_left.bind (run (encodedSigns sides) 19 0x71547590708287317154759070828731b3a5819573a490839853a1539153a053805343515031)) = box253_gram122_run0 := by decide +kernel

private theorem box253_gram122_run : box253_gram121_left.bind (run (encodedSigns sides) 19 0x71547590708287317154759070828731b3a5819573a490839853a1539153a053805343515031) = box253_gram122_run0 :=
  box253_gram122_run0_eq

private def box253_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram122_run0 0 0 1 3 (76983680902679) false).map Grid.toRows)
private def box253_gram122_left : Option (Grid 12) := box253_gram122_leftRows.map Grid.ofRows
private theorem box253_gram122_left_eq : splitChild? (encodedSigns sides) box253_gram122_run0 0 0 1 3 (76983680902679) false = box253_gram122_left := by decide +kernel

private def box253_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram122_run0 0 0 1 3 (76983680902679) true).map Grid.toRows)
private def box253_gram122_right : Option (Grid 12) := box253_gram122_rightRows.map Grid.ofRows
private theorem box253_gram122_right_eq : splitChild? (encodedSigns sides) box253_gram122_run0 0 0 1 3 (76983680902679) true = box253_gram122_right := by decide +kernel

private def box253_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram122_left.bind (run (encodedSigns sides) 32 0x91b7b197b18681957154b893b17391738672b3717631975075407310b3a9a9b7b186a985a5747154a893a95370828672b891873176317590a750975075407310b186a5747154b893708286726381a73187317631a03180314031759075407310b1a8819573a490839153a14370824351a7318731803150314031))).map Grid.toRows)
private def box253_gram123_run0 : Option (Grid 12) := box253_gram123_run0Rows.map Grid.ofRows
private theorem box253_gram123_run0_eq : (box253_gram122_left.bind (run (encodedSigns sides) 32 0x91b7b197b18681957154b893b17391738672b3717631975075407310b3a9a9b7b186a985a5747154a893a95370828672b891873176317590a750975075407310b186a5747154b893708286726381a73187317631a03180314031759075407310b1a8819573a490839153a14370824351a7318731803150314031)) = box253_gram123_run0 := by decide +kernel

private def box253_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram123_run0.bind (run (encodedSigns sides) 29 0x91b7b197b18681957154b893b17391738672b3717631975075407310b3a9a9b7b186a985a5747154a893a95370828672b891873176317590a750))).map Grid.toRows)
private def box253_gram123_run32 : Option (Grid 12) := box253_gram123_run32Rows.map Grid.ofRows
private theorem box253_gram123_run32_eq : (box253_gram123_run0.bind (run (encodedSigns sides) 29 0x91b7b197b18681957154b893b17391738672b3717631975075407310b3a9a9b7b186a985a5747154a893a95370828672b891873176317590a750)) = box253_gram123_run32 := by decide +kernel

private theorem box253_gram123_run : box253_gram122_left.bind (run (encodedSigns sides) 61 0x91b7b197b18681957154b893b17391738672b3717631975075407310b3a9a9b7b186a985a5747154a893a95370828672b891873176317590a750975075407310b186a5747154b893708286726381a73187317631a03180314031759075407310b1a8819573a490839153a14370824351a7318731803150314031) = box253_gram123_run32 :=
  run_from_eq (encodedSigns sides) 32 29 0x91b7b197b18681957154b893b17391738672b3717631975075407310b3a9a9b7b186a985a5747154a893a95370828672b891873176317590a750975075407310b186a5747154b893708286726381a73187317631a03180314031759075407310b1a8819573a490839153a14370824351a7318731803150314031 box253_gram123_run0_eq (box253_gram123_run32_eq)

def box253_gram123 : Tree 12 := .close 61 0x91b7b197b18681957154b893b17391738672b3717631975075407310b3a9a9b7b186a985a5747154a893a95370828672b891873176317590a750975075407310b186a5747154b893708286726381a73187317631a03180314031759075407310b1a8819573a490839153a14370824351a7318731803150314031
private theorem box253_gram123_checked : box253_gram123.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram122_left = true :=
  Tree.checkToFrom_close_eq box253_gram123_run (by decide +kernel)

private def box253_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram122_right.bind (run (encodedSigns sides) 32 0x75417590713097ba73baa7b9b3a9a9b77154a953a75097507540a564a0437082873165316431403175907310819573a4908391538053708263814351a73187315031))).map Grid.toRows)
private def box253_gram124_run0 : Option (Grid 12) := box253_gram124_run0Rows.map Grid.ofRows
private theorem box253_gram124_run0_eq : (box253_gram122_right.bind (run (encodedSigns sides) 32 0x75417590713097ba73baa7b9b3a9a9b77154a953a75097507540a564a0437082873165316431403175907310819573a4908391538053708263814351a73187315031)) = box253_gram124_run0 := by decide +kernel

private def box253_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram124_run0.bind (run (encodedSigns sides) 1 0x7541))).map Grid.toRows)
private def box253_gram124_run32 : Option (Grid 12) := box253_gram124_run32Rows.map Grid.ofRows
private theorem box253_gram124_run32_eq : (box253_gram124_run0.bind (run (encodedSigns sides) 1 0x7541)) = box253_gram124_run32 := by decide +kernel

private theorem box253_gram124_run : box253_gram122_right.bind (run (encodedSigns sides) 33 0x75417590713097ba73baa7b9b3a9a9b77154a953a75097507540a564a0437082873165316431403175907310819573a4908391538053708263814351a73187315031) = box253_gram124_run32 :=
  run_from_eq (encodedSigns sides) 32 1 0x75417590713097ba73baa7b9b3a9a9b77154a953a75097507540a564a0437082873165316431403175907310819573a4908391538053708263814351a73187315031 box253_gram124_run0_eq (box253_gram124_run32_eq)

def box253_gram124 : Tree 12 := .close 33 0x75417590713097ba73baa7b9b3a9a9b77154a953a75097507540a564a0437082873165316431403175907310819573a4908391538053708263814351a73187315031
private theorem box253_gram124_checked : box253_gram124.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram122_right = true :=
  Tree.checkToFrom_close_eq box253_gram124_run (by decide +kernel)

def box253_gram122 : Tree 12 := .split 19 0x71547590708287317154759070828731b3a5819573a490839853a1539153a053805343515031 1 3 (76983680902679) box253_gram123 box253_gram124
private theorem box253_gram122_checked : box253_gram122.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram121_left = true :=
  Tree.checkToFrom_split_eq box253_gram122_run box253_gram122_left_eq box253_gram122_right_eq box253_gram123_checked box253_gram124_checked

private def box253_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram121_right.bind (run (encodedSigns sides) 17 0x43a671547531643173a4a75043a673946381643175908153a0539053805343515031))).map Grid.toRows)
private def box253_gram125_run0 : Option (Grid 12) := box253_gram125_run0Rows.map Grid.ofRows
private theorem box253_gram125_run0_eq : (box253_gram121_right.bind (run (encodedSigns sides) 17 0x43a671547531643173a4a75043a673946381643175908153a0539053805343515031)) = box253_gram125_run0 := by decide +kernel

private theorem box253_gram125_run : box253_gram121_right.bind (run (encodedSigns sides) 17 0x43a671547531643173a4a75043a673946381643175908153a0539053805343515031) = box253_gram125_run0 :=
  box253_gram125_run0_eq

private def box253_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram125_run0 0 0 1 3 (76983680902679) false).map Grid.toRows)
private def box253_gram125_left : Option (Grid 12) := box253_gram125_leftRows.map Grid.ofRows
private theorem box253_gram125_left_eq : splitChild? (encodedSigns sides) box253_gram125_run0 0 0 1 3 (76983680902679) false = box253_gram125_left := by decide +kernel

private def box253_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram125_run0 0 0 1 3 (76983680902679) true).map Grid.toRows)
private def box253_gram125_right : Option (Grid 12) := box253_gram125_rightRows.map Grid.ofRows
private theorem box253_gram125_right_eq : splitChild? (encodedSigns sides) box253_gram125_run0 0 0 1 3 (76983680902679) true = box253_gram125_right := by decide +kernel

private def box253_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram125_left.bind (run (encodedSigns sides) 21 0x70414031713043a673a471547082873175316431731043a673a463a48153805370824351873164315031))).map Grid.toRows)
private def box253_gram126_run0 : Option (Grid 12) := box253_gram126_run0Rows.map Grid.ofRows
private theorem box253_gram126_run0_eq : (box253_gram125_left.bind (run (encodedSigns sides) 21 0x70414031713043a673a471547082873175316431731043a673a463a48153805370824351873164315031)) = box253_gram126_run0 := by decide +kernel

private theorem box253_gram126_run : box253_gram125_left.bind (run (encodedSigns sides) 21 0x70414031713043a673a471547082873175316431731043a673a463a48153805370824351873164315031) = box253_gram126_run0 :=
  box253_gram126_run0_eq

def box253_gram126 : Tree 12 := .close 21 0x70414031713043a673a471547082873175316431731043a673a463a48153805370824351873164315031
private theorem box253_gram126_checked : box253_gram126.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram125_left = true :=
  Tree.checkToFrom_close_eq box253_gram126_run (by decide +kernel)

private def box253_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram125_right.bind (run (encodedSigns sides) 23 0x743143707130731073a4715470828731753140317540731043a673a4815380537082435187316431503140316310))).map Grid.toRows)
private def box253_gram127_run0 : Option (Grid 12) := box253_gram127_run0Rows.map Grid.ofRows
private theorem box253_gram127_run0_eq : (box253_gram125_right.bind (run (encodedSigns sides) 23 0x743143707130731073a4715470828731753140317540731043a673a4815380537082435187316431503140316310)) = box253_gram127_run0 := by decide +kernel

private theorem box253_gram127_run : box253_gram125_right.bind (run (encodedSigns sides) 23 0x743143707130731073a4715470828731753140317540731043a673a4815380537082435187316431503140316310) = box253_gram127_run0 :=
  box253_gram127_run0_eq

def box253_gram127 : Tree 12 := .close 23 0x743143707130731073a4715470828731753140317540731043a673a4815380537082435187316431503140316310
private theorem box253_gram127_checked : box253_gram127.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram125_right = true :=
  Tree.checkToFrom_close_eq box253_gram127_run (by decide +kernel)

def box253_gram125 : Tree 12 := .split 17 0x43a671547531643173a4a75043a673946381643175908153a0539053805343515031 1 3 (76983680902679) box253_gram126 box253_gram127
private theorem box253_gram125_checked : box253_gram125.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram121_right = true :=
  Tree.checkToFrom_split_eq box253_gram125_run box253_gram125_left_eq box253_gram125_right_eq box253_gram126_checked box253_gram127_checked

def box253_gram121 : Tree 12 := .split 16 0xa73173a47394a731945040316310a98573949183908360838053435150317310 3 5 (-91244067165369) box253_gram122 box253_gram125
private theorem box253_gram121_checked : box253_gram121.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram120_left = true :=
  Tree.checkToFrom_split_eq box253_gram121_run box253_gram121_left_eq box253_gram121_right_eq box253_gram122_checked box253_gram125_checked

private def box253_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram120_right.bind (run (encodedSigns sides) 13 0xa750a98591838153a031759063108163a1539053503160212130))).map Grid.toRows)
private def box253_gram128_run0 : Option (Grid 12) := box253_gram128_run0Rows.map Grid.ofRows
private theorem box253_gram128_run0_eq : (box253_gram120_right.bind (run (encodedSigns sides) 13 0xa750a98591838153a031759063108163a1539053503160212130)) = box253_gram128_run0 := by decide +kernel

private theorem box253_gram128_run : box253_gram120_right.bind (run (encodedSigns sides) 13 0xa750a98591838153a031759063108163a1539053503160212130) = box253_gram128_run0 :=
  box253_gram128_run0_eq

private def box253_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram128_run0 0 0 3 5 (-91244067165369) false).map Grid.toRows)
private def box253_gram128_left : Option (Grid 12) := box253_gram128_leftRows.map Grid.ofRows
private theorem box253_gram128_left_eq : splitChild? (encodedSigns sides) box253_gram128_run0 0 0 3 5 (-91244067165369) false = box253_gram128_left := by decide +kernel

private def box253_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram128_run0 0 0 3 5 (-91244067165369) true).map Grid.toRows)
private def box253_gram128_right : Option (Grid 12) := box253_gram128_rightRows.map Grid.ofRows
private theorem box253_gram128_right_eq : splitChild? (encodedSigns sides) box253_gram128_run0 0 0 3 5 (-91244067165369) true = box253_gram128_right := by decide +kernel

private def box253_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram128_left.bind (run (encodedSigns sides) 32 0x40977154706276317590945073507540731040977154706276317590735075407310409771547062763175909450735075407310715470627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073507540731070627631759073507310715475407082603140318790759043a6708263818790908398538153805343515031))).map Grid.toRows)
private def box253_gram129_run0 : Option (Grid 12) := box253_gram129_run0Rows.map Grid.ofRows
private theorem box253_gram129_run0_eq : (box253_gram128_left.bind (run (encodedSigns sides) 32 0x40977154706276317590945073507540731040977154706276317590735075407310409771547062763175909450735075407310715470627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073507540731070627631759073507310715475407082603140318790759043a6708263818790908398538153805343515031)) = box253_gram129_run0 := by decide +kernel

private def box253_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram129_run0.bind (run (encodedSigns sides) 32 0x40977154706276317590945073507540731040977154706276317590735075407310409771547062763175909450735075407310715470627631759073507540731071547062763175907350754073107154706276317590))).map Grid.toRows)
private def box253_gram129_run32 : Option (Grid 12) := box253_gram129_run32Rows.map Grid.ofRows
private theorem box253_gram129_run32_eq : (box253_gram129_run0.bind (run (encodedSigns sides) 32 0x40977154706276317590945073507540731040977154706276317590735075407310409771547062763175909450735075407310715470627631759073507540731071547062763175907350754073107154706276317590)) = box253_gram129_run32 := by decide +kernel

private def box253_gram129_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram129_run32.bind (run (encodedSigns sides) 12 0x409771547062763175909450735075407310409771547062))).map Grid.toRows)
private def box253_gram129_run64 : Option (Grid 12) := box253_gram129_run64Rows.map Grid.ofRows
private theorem box253_gram129_run64_eq : (box253_gram129_run32.bind (run (encodedSigns sides) 12 0x409771547062763175909450735075407310409771547062)) = box253_gram129_run64 := by decide +kernel

private theorem box253_gram129_run : box253_gram128_left.bind (run (encodedSigns sides) 76 0x40977154706276317590945073507540731040977154706276317590735075407310409771547062763175909450735075407310715470627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073507540731070627631759073507310715475407082603140318790759043a6708263818790908398538153805343515031) = box253_gram129_run64 :=
  run_from_eq (encodedSigns sides) 32 44 0x40977154706276317590945073507540731040977154706276317590735075407310409771547062763175909450735075407310715470627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073507540731070627631759073507310715475407082603140318790759043a6708263818790908398538153805343515031 box253_gram129_run0_eq (run_from_eq (encodedSigns sides) 32 12 0x40977154706276317590945073507540731040977154706276317590735075407310409771547062763175909450735075407310715470627631759073507540731071547062763175907350754073107154706276317590 box253_gram129_run32_eq (box253_gram129_run64_eq))

private def box253_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram129_run64 0 0 1 3 (87341614063931) false).map Grid.toRows)
private def box253_gram129_left : Option (Grid 12) := box253_gram129_leftRows.map Grid.ofRows
private theorem box253_gram129_left_eq : splitChild? (encodedSigns sides) box253_gram129_run64 0 0 1 3 (87341614063931) false = box253_gram129_left := by decide +kernel

private def box253_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram129_run64 0 0 1 3 (87341614063931) true).map Grid.toRows)
private def box253_gram129_right : Option (Grid 12) := box253_gram129_rightRows.map Grid.ofRows
private theorem box253_gram129_right_eq : splitChild? (encodedSigns sides) box253_gram129_run64 0 0 1 3 (87341614063931) true = box253_gram129_right := by decide +kernel

private def box253_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram129_left.bind (run (encodedSigns sides) 32 0x96b7968386727631975075407310409771547054879370626381763140317590975094507540731073a4715490838153805370624351a73176315031403175907350754073106310))).map Grid.toRows)
private def box253_gram130_run0 : Option (Grid 12) := box253_gram130_run0Rows.map Grid.ofRows
private theorem box253_gram130_run0_eq : (box253_gram129_left.bind (run (encodedSigns sides) 32 0x96b7968386727631975075407310409771547054879370626381763140317590975094507540731073a4715490838153805370624351a73176315031403175907350754073106310)) = box253_gram130_run0 := by decide +kernel

private def box253_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram130_run0.bind (run (encodedSigns sides) 4 0x96b7968386727631))).map Grid.toRows)
private def box253_gram130_run32 : Option (Grid 12) := box253_gram130_run32Rows.map Grid.ofRows
private theorem box253_gram130_run32_eq : (box253_gram130_run0.bind (run (encodedSigns sides) 4 0x96b7968386727631)) = box253_gram130_run32 := by decide +kernel

private theorem box253_gram130_run : box253_gram129_left.bind (run (encodedSigns sides) 36 0x96b7968386727631975075407310409771547054879370626381763140317590975094507540731073a4715490838153805370624351a73176315031403175907350754073106310) = box253_gram130_run32 :=
  run_from_eq (encodedSigns sides) 32 4 0x96b7968386727631975075407310409771547054879370626381763140317590975094507540731073a4715490838153805370624351a73176315031403175907350754073106310 box253_gram130_run0_eq (box253_gram130_run32_eq)

def box253_gram130 : Tree 12 := .close 36 0x96b7968386727631975075407310409771547054879370626381763140317590975094507540731073a4715490838153805370624351a73176315031403175907350754073106310
private theorem box253_gram130_checked : box253_gram130.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram129_left = true :=
  Tree.checkToFrom_close_eq box253_gram130_run (by decide +kernel)

private def box253_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram129_right.bind (run (encodedSigns sides) 32 0x9750754097baa7b9a9b7409750747054a793a95370828791a5414031759091709750945075407310409743a6a186948571a490838463a153915380537062638164514351a7318631763165315031403173106310))).map Grid.toRows)
private def box253_gram131_run0 : Option (Grid 12) := box253_gram131_run0Rows.map Grid.ofRows
private theorem box253_gram131_run0_eq : (box253_gram129_right.bind (run (encodedSigns sides) 32 0x9750754097baa7b9a9b7409750747054a793a95370828791a5414031759091709750945075407310409743a6a186948571a490838463a153915380537062638164514351a7318631763165315031403173106310)) = box253_gram131_run0 := by decide +kernel

private def box253_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram131_run0.bind (run (encodedSigns sides) 10 0x9750754097baa7b9a9b7409750747054a793a953))).map Grid.toRows)
private def box253_gram131_run32 : Option (Grid 12) := box253_gram131_run32Rows.map Grid.ofRows
private theorem box253_gram131_run32_eq : (box253_gram131_run0.bind (run (encodedSigns sides) 10 0x9750754097baa7b9a9b7409750747054a793a953)) = box253_gram131_run32 := by decide +kernel

private theorem box253_gram131_run : box253_gram129_right.bind (run (encodedSigns sides) 42 0x9750754097baa7b9a9b7409750747054a793a95370828791a5414031759091709750945075407310409743a6a186948571a490838463a153915380537062638164514351a7318631763165315031403173106310) = box253_gram131_run32 :=
  run_from_eq (encodedSigns sides) 32 10 0x9750754097baa7b9a9b7409750747054a793a95370828791a5414031759091709750945075407310409743a6a186948571a490838463a153915380537062638164514351a7318631763165315031403173106310 box253_gram131_run0_eq (box253_gram131_run32_eq)

def box253_gram131 : Tree 12 := .close 42 0x9750754097baa7b9a9b7409750747054a793a95370828791a5414031759091709750945075407310409743a6a186948571a490838463a153915380537062638164514351a7318631763165315031403173106310
private theorem box253_gram131_checked : box253_gram131.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram129_right = true :=
  Tree.checkToFrom_close_eq box253_gram131_run (by decide +kernel)

def box253_gram129 : Tree 12 := .split 76 0x40977154706276317590945073507540731040977154706276317590735075407310409771547062763175909450735075407310715470627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073507540731070627631759073507310715475407082603140318790759043a6708263818790908398538153805343515031 1 3 (87341614063931) box253_gram130 box253_gram131
private theorem box253_gram129_checked : box253_gram129.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram128_left = true :=
  Tree.checkToFrom_split_eq box253_gram129_run box253_gram129_left_eq box253_gram129_right_eq box253_gram130_checked box253_gram131_checked

private def box253_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram128_right.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907310715470627631759075407310715470627631759075407310706276317310706276317310719470627631603194506381403173a473949083985391538153a0538053a14343515031))).map Grid.toRows)
private def box253_gram132_run0 : Option (Grid 12) := box253_gram132_run0Rows.map Grid.ofRows
private theorem box253_gram132_run0_eq : (box253_gram128_right.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907310715470627631759075407310715470627631759075407310706276317310706276317310719470627631603194506381403173a473949083985391538153a0538053a14343515031)) = box253_gram132_run0 := by decide +kernel

private def box253_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram132_run0.bind (run (encodedSigns sides) 15 0x715470627631759075407310715470627631759073107154706276317590))).map Grid.toRows)
private def box253_gram132_run32 : Option (Grid 12) := box253_gram132_run32Rows.map Grid.ofRows
private theorem box253_gram132_run32_eq : (box253_gram132_run0.bind (run (encodedSigns sides) 15 0x715470627631759075407310715470627631759073107154706276317590)) = box253_gram132_run32 := by decide +kernel

private theorem box253_gram132_run : box253_gram128_right.bind (run (encodedSigns sides) 47 0x71547062763175907540731071547062763175907310715470627631759075407310715470627631759075407310706276317310706276317310719470627631603194506381403173a473949083985391538153a0538053a14343515031) = box253_gram132_run32 :=
  run_from_eq (encodedSigns sides) 32 15 0x71547062763175907540731071547062763175907310715470627631759075407310715470627631759075407310706276317310706276317310719470627631603194506381403173a473949083985391538153a0538053a14343515031 box253_gram132_run0_eq (box253_gram132_run32_eq)

private def box253_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram132_run32 0 0 1 3 (87341614063931) false).map Grid.toRows)
private def box253_gram132_left : Option (Grid 12) := box253_gram132_leftRows.map Grid.ofRows
private theorem box253_gram132_left_eq : splitChild? (encodedSigns sides) box253_gram132_run32 0 0 1 3 (87341614063931) false = box253_gram132_left := by decide +kernel

private def box253_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram132_run32 0 0 1 3 (87341614063931) true).map Grid.toRows)
private def box253_gram132_right : Option (Grid 12) := box253_gram132_rightRows.map Grid.ofRows
private theorem box253_gram132_right_eq : splitChild? (encodedSigns sides) box253_gram132_run32 0 0 1 3 (87341614063931) true = box253_gram132_right := by decide +kernel

private def box253_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram132_left.bind (run (encodedSigns sides) 13 0x7341713073107082873173a47194879391538153805343515031))).map Grid.toRows)
private def box253_gram133_run0 : Option (Grid 12) := box253_gram133_run0Rows.map Grid.ofRows
private theorem box253_gram133_run0_eq : (box253_gram132_left.bind (run (encodedSigns sides) 13 0x7341713073107082873173a47194879391538153805343515031)) = box253_gram133_run0 := by decide +kernel

private theorem box253_gram133_run : box253_gram132_left.bind (run (encodedSigns sides) 13 0x7341713073107082873173a47194879391538153805343515031) = box253_gram133_run0 :=
  box253_gram133_run0_eq

def box253_gram133 : Tree 12 := .close 13 0x7341713073107082873173a47194879391538153805343515031
private theorem box253_gram133_checked : box253_gram133.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram132_left = true :=
  Tree.checkToFrom_close_eq box253_gram133_run (by decide +kernel)

private def box253_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram132_right.bind (run (encodedSigns sides) 32 0x63b9b3a9a9b796b7a793a973a9537643a5417631643197507540a13071307310a0747154968370826381873140317590754073a471a4a15381538053a14370624351a7318631763150314031a13073106310))).map Grid.toRows)
private def box253_gram134_run0 : Option (Grid 12) := box253_gram134_run0Rows.map Grid.ofRows
private theorem box253_gram134_run0_eq : (box253_gram132_right.bind (run (encodedSigns sides) 32 0x63b9b3a9a9b796b7a793a973a9537643a5417631643197507540a13071307310a0747154968370826381873140317590754073a471a4a15381538053a14370624351a7318631763150314031a13073106310)) = box253_gram134_run0 := by decide +kernel

private def box253_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram134_run0.bind (run (encodedSigns sides) 9 0x63b9b3a9a9b796b7a793a973a9537643a541))).map Grid.toRows)
private def box253_gram134_run32 : Option (Grid 12) := box253_gram134_run32Rows.map Grid.ofRows
private theorem box253_gram134_run32_eq : (box253_gram134_run0.bind (run (encodedSigns sides) 9 0x63b9b3a9a9b796b7a793a973a9537643a541)) = box253_gram134_run32 := by decide +kernel

private theorem box253_gram134_run : box253_gram132_right.bind (run (encodedSigns sides) 41 0x63b9b3a9a9b796b7a793a973a9537643a5417631643197507540a13071307310a0747154968370826381873140317590754073a471a4a15381538053a14370624351a7318631763150314031a13073106310) = box253_gram134_run32 :=
  run_from_eq (encodedSigns sides) 32 9 0x63b9b3a9a9b796b7a793a973a9537643a5417631643197507540a13071307310a0747154968370826381873140317590754073a471a4a15381538053a14370624351a7318631763150314031a13073106310 box253_gram134_run0_eq (box253_gram134_run32_eq)

def box253_gram134 : Tree 12 := .close 41 0x63b9b3a9a9b796b7a793a973a9537643a5417631643197507540a13071307310a0747154968370826381873140317590754073a471a4a15381538053a14370624351a7318631763150314031a13073106310
private theorem box253_gram134_checked : box253_gram134.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram132_right = true :=
  Tree.checkToFrom_close_eq box253_gram134_run (by decide +kernel)

def box253_gram132 : Tree 12 := .split 47 0x71547062763175907540731071547062763175907310715470627631759075407310715470627631759075407310706276317310706276317310719470627631603194506381403173a473949083985391538153a0538053a14343515031 1 3 (87341614063931) box253_gram133 box253_gram134
private theorem box253_gram132_checked : box253_gram132.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram128_right = true :=
  Tree.checkToFrom_split_eq box253_gram132_run box253_gram132_left_eq box253_gram132_right_eq box253_gram133_checked box253_gram134_checked

def box253_gram128 : Tree 12 := .split 13 0xa750a98591838153a031759063108163a1539053503160212130 3 5 (-91244067165369) box253_gram129 box253_gram132
private theorem box253_gram128_checked : box253_gram128.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram120_right = true :=
  Tree.checkToFrom_split_eq box253_gram128_run box253_gram128_left_eq box253_gram128_right_eq box253_gram129_checked box253_gram132_checked

def box253_gram120 : Tree 12 := .split 3 0x809598539053 1 3 (82162647483305) box253_gram121 box253_gram128
private theorem box253_gram120_checked : box253_gram120.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram119_left = true :=
  Tree.checkToFrom_split_eq box253_gram120_run box253_gram120_left_eq box253_gram120_right_eq box253_gram121_checked box253_gram128_checked

private def box253_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram119_right.bind (run (encodedSigns sides) 19 0x43a6643143a6643143a673a463816431a75063108095918398538153a0536053435165315031))).map Grid.toRows)
private def box253_gram135_run0 : Option (Grid 12) := box253_gram135_run0Rows.map Grid.ofRows
private theorem box253_gram135_run0_eq : (box253_gram119_right.bind (run (encodedSigns sides) 19 0x43a6643143a6643143a673a463816431a75063108095918398538153a0536053435165315031)) = box253_gram135_run0 := by decide +kernel

private theorem box253_gram135_run : box253_gram119_right.bind (run (encodedSigns sides) 19 0x43a6643143a6643143a673a463816431a75063108095918398538153a0536053435165315031) = box253_gram135_run0 :=
  box253_gram135_run0_eq

private def box253_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram135_run0 0 0 1 3 (82162647483305) false).map Grid.toRows)
private def box253_gram135_left : Option (Grid 12) := box253_gram135_leftRows.map Grid.ofRows
private theorem box253_gram135_left_eq : splitChild? (encodedSigns sides) box253_gram135_run0 0 0 1 3 (82162647483305) false = box253_gram135_left := by decide +kernel

private def box253_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box253_gram135_run0 0 0 1 3 (82162647483305) true).map Grid.toRows)
private def box253_gram135_right : Option (Grid 12) := box253_gram135_rightRows.map Grid.ofRows
private theorem box253_gram135_right_eq : splitChild? (encodedSigns sides) box253_gram135_run0 0 0 1 3 (82162647483305) true = box253_gram135_right := by decide +kernel

private def box253_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram135_left.bind (run (encodedSigns sides) 32 0x50a990a7a097a9b6a7b6a574a79396839083a9539853a05380539743a64370828672534150418731763175316431403143a68195a98573a463a47394a57471549473917398539153805353415041a731753164314031759043a673a463a47394715490838053a14343517531643150316310))).map Grid.toRows)
private def box253_gram136_run0 : Option (Grid 12) := box253_gram136_run0Rows.map Grid.ofRows
private theorem box253_gram136_run0_eq : (box253_gram135_left.bind (run (encodedSigns sides) 32 0x50a990a7a097a9b6a7b6a574a79396839083a9539853a05380539743a64370828672534150418731763175316431403143a68195a98573a463a47394a57471549473917398539153805353415041a731753164314031759043a673a463a47394715490838053a14343517531643150316310)) = box253_gram136_run0 := by decide +kernel

private def box253_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram136_run0.bind (run (encodedSigns sides) 25 0x50a990a7a097a9b6a7b6a574a79396839083a9539853a05380539743a64370828672534150418731763175316431403143a6))).map Grid.toRows)
private def box253_gram136_run32 : Option (Grid 12) := box253_gram136_run32Rows.map Grid.ofRows
private theorem box253_gram136_run32_eq : (box253_gram136_run0.bind (run (encodedSigns sides) 25 0x50a990a7a097a9b6a7b6a574a79396839083a9539853a05380539743a64370828672534150418731763175316431403143a6)) = box253_gram136_run32 := by decide +kernel

private theorem box253_gram136_run : box253_gram135_left.bind (run (encodedSigns sides) 57 0x50a990a7a097a9b6a7b6a574a79396839083a9539853a05380539743a64370828672534150418731763175316431403143a68195a98573a463a47394a57471549473917398539153805353415041a731753164314031759043a673a463a47394715490838053a14343517531643150316310) = box253_gram136_run32 :=
  run_from_eq (encodedSigns sides) 32 25 0x50a990a7a097a9b6a7b6a574a79396839083a9539853a05380539743a64370828672534150418731763175316431403143a68195a98573a463a47394a57471549473917398539153805353415041a731753164314031759043a673a463a47394715490838053a14343517531643150316310 box253_gram136_run0_eq (box253_gram136_run32_eq)

def box253_gram136 : Tree 12 := .close 57 0x50a990a7a097a9b6a7b6a574a79396839083a9539853a05380539743a64370828672534150418731763175316431403143a68195a98573a463a47394a57471549473917398539153805353415041a731753164314031759043a673a463a47394715490838053a14343517531643150316310
private theorem box253_gram136_checked : box253_gram136.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram135_left = true :=
  Tree.checkToFrom_close_eq box253_gram136_run (by decide +kernel)

private def box253_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram135_right.bind (run (encodedSigns sides) 32 0x73417130731043a673a47154706276317531643175407130731043a673a47154708263818731753164314031754043a6819573a4715491739853915380537062534150417631753164314031754043a673a471547062a7317631753164316031403143a673a473946381435164316310))).map Grid.toRows)
private def box253_gram137_run0 : Option (Grid 12) := box253_gram137_run0Rows.map Grid.ofRows
private theorem box253_gram137_run0_eq : (box253_gram135_right.bind (run (encodedSigns sides) 32 0x73417130731043a673a47154706276317531643175407130731043a673a47154708263818731753164314031754043a6819573a4715491739853915380537062534150417631753164314031754043a673a471547062a7317631753164316031403143a673a473946381435164316310)) = box253_gram137_run0 := by decide +kernel

private def box253_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram137_run0.bind (run (encodedSigns sides) 24 0x73417130731043a673a47154706276317531643175407130731043a673a47154708263818731753164314031754043a6))).map Grid.toRows)
private def box253_gram137_run32 : Option (Grid 12) := box253_gram137_run32Rows.map Grid.ofRows
private theorem box253_gram137_run32_eq : (box253_gram137_run0.bind (run (encodedSigns sides) 24 0x73417130731043a673a47154706276317531643175407130731043a673a47154708263818731753164314031754043a6)) = box253_gram137_run32 := by decide +kernel

private theorem box253_gram137_run : box253_gram135_right.bind (run (encodedSigns sides) 56 0x73417130731043a673a47154706276317531643175407130731043a673a47154708263818731753164314031754043a6819573a4715491739853915380537062534150417631753164314031754043a673a471547062a7317631753164316031403143a673a473946381435164316310) = box253_gram137_run32 :=
  run_from_eq (encodedSigns sides) 32 24 0x73417130731043a673a47154706276317531643175407130731043a673a47154708263818731753164314031754043a6819573a4715491739853915380537062534150417631753164314031754043a673a471547062a7317631753164316031403143a673a473946381435164316310 box253_gram137_run0_eq (box253_gram137_run32_eq)

def box253_gram137 : Tree 12 := .close 56 0x73417130731043a673a47154706276317531643175407130731043a673a47154708263818731753164314031754043a6819573a4715491739853915380537062534150417631753164314031754043a673a471547062a7317631753164316031403143a673a473946381435164316310
private theorem box253_gram137_checked : box253_gram137.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram135_right = true :=
  Tree.checkToFrom_close_eq box253_gram137_run (by decide +kernel)

def box253_gram135 : Tree 12 := .split 19 0x43a6643143a6643143a673a463816431a75063108095918398538153a0536053435165315031 1 3 (82162647483305) box253_gram136 box253_gram137
private theorem box253_gram135_checked : box253_gram135.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram119_right = true :=
  Tree.checkToFrom_split_eq box253_gram135_run box253_gram135_left_eq box253_gram135_right_eq box253_gram136_checked box253_gram137_checked

def box253_gram119 : Tree 12 := .split 1 0x6310 3 5 (-82548197809894) box253_gram120 box253_gram135
theorem box253_gram119_checked : box253_gram119.checkToFrom (encodedSigns sides) (finish box253Bounds) box253_gram118_left = true :=
  Tree.checkToFrom_split_eq box253_gram119_run box253_gram119_left_eq box253_gram119_right_eq box253_gram120_checked box253_gram135_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768

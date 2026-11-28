module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box252.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box252.Bounds

/-! # Motion replay on coherence interval 252
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box252_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram118_left.bind (run (encodedSigns sides) 1 0x6310))).map Grid.toRows)
private def box252_gram119_run0 : Option (Grid 12) := box252_gram119_run0Rows.map Grid.ofRows
private theorem box252_gram119_run0_eq : (box252_gram118_left.bind (run (encodedSigns sides) 1 0x6310)) = box252_gram119_run0 := by decide +kernel

private theorem box252_gram119_run : box252_gram118_left.bind (run (encodedSigns sides) 1 0x6310) = box252_gram119_run0 :=
  box252_gram119_run0_eq

private def box252_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram119_run0 0 0 3 5 (-82545135379608) false).map Grid.toRows)
private def box252_gram119_left : Option (Grid 12) := box252_gram119_leftRows.map Grid.ofRows
private theorem box252_gram119_left_eq : splitChild? (encodedSigns sides) box252_gram119_run0 0 0 3 5 (-82545135379608) false = box252_gram119_left := by decide +kernel

private def box252_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram119_run0 0 0 3 5 (-82545135379608) true).map Grid.toRows)
private def box252_gram119_right : Option (Grid 12) := box252_gram119_rightRows.map Grid.ofRows
private theorem box252_gram119_right_eq : splitChild? (encodedSigns sides) box252_gram119_run0 0 0 3 5 (-82545135379608) true = box252_gram119_right := by decide +kernel

private def box252_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram119_left.bind (run (encodedSigns sides) 4 0x80959853a1539053))).map Grid.toRows)
private def box252_gram120_run0 : Option (Grid 12) := box252_gram120_run0Rows.map Grid.ofRows
private theorem box252_gram120_run0_eq : (box252_gram119_left.bind (run (encodedSigns sides) 4 0x80959853a1539053)) = box252_gram120_run0 := by decide +kernel

private theorem box252_gram120_run : box252_gram119_left.bind (run (encodedSigns sides) 4 0x80959853a1539053) = box252_gram120_run0 :=
  box252_gram120_run0_eq

private def box252_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram120_run0 0 0 1 3 (82134844880945) false).map Grid.toRows)
private def box252_gram120_left : Option (Grid 12) := box252_gram120_leftRows.map Grid.ofRows
private theorem box252_gram120_left_eq : splitChild? (encodedSigns sides) box252_gram120_run0 0 0 1 3 (82134844880945) false = box252_gram120_left := by decide +kernel

private def box252_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram120_run0 0 0 1 3 (82134844880945) true).map Grid.toRows)
private def box252_gram120_right : Option (Grid 12) := box252_gram120_rightRows.map Grid.ofRows
private theorem box252_gram120_right_eq : splitChild? (encodedSigns sides) box252_gram120_run0 0 0 1 3 (82134844880945) true = box252_gram120_right := by decide +kernel

private def box252_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram120_left.bind (run (encodedSigns sides) 10 0xa7316310a9857394918360838053435150317310))).map Grid.toRows)
private def box252_gram121_run0 : Option (Grid 12) := box252_gram121_run0Rows.map Grid.ofRows
private theorem box252_gram121_run0_eq : (box252_gram120_left.bind (run (encodedSigns sides) 10 0xa7316310a9857394918360838053435150317310)) = box252_gram121_run0 := by decide +kernel

private theorem box252_gram121_run : box252_gram120_left.bind (run (encodedSigns sides) 10 0xa7316310a9857394918360838053435150317310) = box252_gram121_run0 :=
  box252_gram121_run0_eq

private def box252_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram121_run0 0 0 3 5 (-91251689142817) false).map Grid.toRows)
private def box252_gram121_left : Option (Grid 12) := box252_gram121_leftRows.map Grid.ofRows
private theorem box252_gram121_left_eq : splitChild? (encodedSigns sides) box252_gram121_run0 0 0 3 5 (-91251689142817) false = box252_gram121_left := by decide +kernel

private def box252_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram121_run0 0 0 3 5 (-91251689142817) true).map Grid.toRows)
private def box252_gram121_right : Option (Grid 12) := box252_gram121_rightRows.map Grid.ofRows
private theorem box252_gram121_right_eq : splitChild? (encodedSigns sides) box252_gram121_run0 0 0 3 5 (-91251689142817) true = box252_gram121_right := by decide +kernel

private def box252_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram121_left.bind (run (encodedSigns sides) 19 0x715475907082873171547590b89370828731b3a5819573a490839853a1539153805343515031))).map Grid.toRows)
private def box252_gram122_run0 : Option (Grid 12) := box252_gram122_run0Rows.map Grid.ofRows
private theorem box252_gram122_run0_eq : (box252_gram121_left.bind (run (encodedSigns sides) 19 0x715475907082873171547590b89370828731b3a5819573a490839853a1539153805343515031)) = box252_gram122_run0 := by decide +kernel

private theorem box252_gram122_run : box252_gram121_left.bind (run (encodedSigns sides) 19 0x715475907082873171547590b89370828731b3a5819573a490839853a1539153805343515031) = box252_gram122_run0 :=
  box252_gram122_run0_eq

private def box252_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram122_run0 0 0 1 3 (76951941672886) false).map Grid.toRows)
private def box252_gram122_left : Option (Grid 12) := box252_gram122_leftRows.map Grid.ofRows
private theorem box252_gram122_left_eq : splitChild? (encodedSigns sides) box252_gram122_run0 0 0 1 3 (76951941672886) false = box252_gram122_left := by decide +kernel

private def box252_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram122_run0 0 0 1 3 (76951941672886) true).map Grid.toRows)
private def box252_gram122_right : Option (Grid 12) := box252_gram122_rightRows.map Grid.ofRows
private theorem box252_gram122_right_eq : splitChild? (encodedSigns sides) box252_gram122_run0 0 0 1 3 (76951941672886) true = box252_gram122_right := by decide +kernel

private def box252_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram122_left.bind (run (encodedSigns sides) 32 0x10b7b197b097b1868195715497a3b0a3b893b173917370828672b371b07187317631759075407310b3a9b0a9a9b7b1867154a95370828672b891873176317590a750975075407310b186a5747154908370828672b8916381a73187317631a03180314031759075407310b1a8819573a49153a1437082435187318031503140316310))).map Grid.toRows)
private def box252_gram123_run0 : Option (Grid 12) := box252_gram123_run0Rows.map Grid.ofRows
private theorem box252_gram123_run0_eq : (box252_gram122_left.bind (run (encodedSigns sides) 32 0x10b7b197b097b1868195715497a3b0a3b893b173917370828672b371b07187317631759075407310b3a9b0a9a9b7b1867154a95370828672b891873176317590a750975075407310b186a5747154908370828672b8916381a73187317631a03180314031759075407310b1a8819573a49153a1437082435187318031503140316310)) = box252_gram123_run0 := by decide +kernel

private def box252_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram123_run0.bind (run (encodedSigns sides) 32 0x10b7b197b097b1868195715497a3b0a3b893b173917370828672b371b07187317631759075407310b3a9b0a9a9b7b1867154a95370828672b891873176317590a750))).map Grid.toRows)
private def box252_gram123_run32 : Option (Grid 12) := box252_gram123_run32Rows.map Grid.ofRows
private theorem box252_gram123_run32_eq : (box252_gram123_run0.bind (run (encodedSigns sides) 32 0x10b7b197b097b1868195715497a3b0a3b893b173917370828672b371b07187317631759075407310b3a9b0a9a9b7b1867154a95370828672b891873176317590a750)) = box252_gram123_run32 := by decide +kernel

private def box252_gram123_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram123_run32.bind (run (encodedSigns sides) 1 0x10b7))).map Grid.toRows)
private def box252_gram123_run64 : Option (Grid 12) := box252_gram123_run64Rows.map Grid.ofRows
private theorem box252_gram123_run64_eq : (box252_gram123_run32.bind (run (encodedSigns sides) 1 0x10b7)) = box252_gram123_run64 := by decide +kernel

private theorem box252_gram123_run : box252_gram122_left.bind (run (encodedSigns sides) 65 0x10b7b197b097b1868195715497a3b0a3b893b173917370828672b371b07187317631759075407310b3a9b0a9a9b7b1867154a95370828672b891873176317590a750975075407310b186a5747154908370828672b8916381a73187317631a03180314031759075407310b1a8819573a49153a1437082435187318031503140316310) = box252_gram123_run64 :=
  run_from_eq (encodedSigns sides) 32 33 0x10b7b197b097b1868195715497a3b0a3b893b173917370828672b371b07187317631759075407310b3a9b0a9a9b7b1867154a95370828672b891873176317590a750975075407310b186a5747154908370828672b8916381a73187317631a03180314031759075407310b1a8819573a49153a1437082435187318031503140316310 box252_gram123_run0_eq (run_from_eq (encodedSigns sides) 32 1 0x10b7b197b097b1868195715497a3b0a3b893b173917370828672b371b07187317631759075407310b3a9b0a9a9b7b1867154a95370828672b891873176317590a750 box252_gram123_run32_eq (box252_gram123_run64_eq))

def box252_gram123 : Tree 12 := .close 65 0x10b7b197b097b1868195715497a3b0a3b893b173917370828672b371b07187317631759075407310b3a9b0a9a9b7b1867154a95370828672b891873176317590a750975075407310b186a5747154908370828672b8916381a73187317631a03180314031759075407310b1a8819573a49153a1437082435187318031503140316310
private theorem box252_gram123_checked : box252_gram123.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram122_left = true :=
  Tree.checkToFrom_close_eq box252_gram123_run (by decide +kernel)

private def box252_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram122_right.bind (run (encodedSigns sides) 26 0x73417130731073bab3a9a9b77154a953a75097507540a574a0437082a7318731403175907310819573a491538053a14343515031))).map Grid.toRows)
private def box252_gram124_run0 : Option (Grid 12) := box252_gram124_run0Rows.map Grid.ofRows
private theorem box252_gram124_run0_eq : (box252_gram122_right.bind (run (encodedSigns sides) 26 0x73417130731073bab3a9a9b77154a953a75097507540a574a0437082a7318731403175907310819573a491538053a14343515031)) = box252_gram124_run0 := by decide +kernel

private theorem box252_gram124_run : box252_gram122_right.bind (run (encodedSigns sides) 26 0x73417130731073bab3a9a9b77154a953a75097507540a574a0437082a7318731403175907310819573a491538053a14343515031) = box252_gram124_run0 :=
  box252_gram124_run0_eq

def box252_gram124 : Tree 12 := .close 26 0x73417130731073bab3a9a9b77154a953a75097507540a574a0437082a7318731403175907310819573a491538053a14343515031
private theorem box252_gram124_checked : box252_gram124.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram122_right = true :=
  Tree.checkToFrom_close_eq box252_gram124_run (by decide +kernel)

def box252_gram122 : Tree 12 := .split 19 0x715475907082873171547590b89370828731b3a5819573a490839853a1539153805343515031 1 3 (76951941672886) box252_gram123 box252_gram124
private theorem box252_gram122_checked : box252_gram122.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram121_left = true :=
  Tree.checkToFrom_split_eq box252_gram122_run box252_gram122_left_eq box252_gram122_right_eq box252_gram123_checked box252_gram124_checked

private def box252_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram121_right.bind (run (encodedSigns sides) 16 0x731043a673a47154708287317531643143a673a4643163817590815390534351))).map Grid.toRows)
private def box252_gram125_run0 : Option (Grid 12) := box252_gram125_run0Rows.map Grid.ofRows
private theorem box252_gram125_run0_eq : (box252_gram121_right.bind (run (encodedSigns sides) 16 0x731043a673a47154708287317531643143a673a4643163817590815390534351)) = box252_gram125_run0 := by decide +kernel

private theorem box252_gram125_run : box252_gram121_right.bind (run (encodedSigns sides) 16 0x731043a673a47154708287317531643143a673a4643163817590815390534351) = box252_gram125_run0 :=
  box252_gram125_run0_eq

private def box252_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram125_run0 0 0 1 3 (76951941672886) false).map Grid.toRows)
private def box252_gram125_left : Option (Grid 12) := box252_gram125_leftRows.map Grid.ofRows
private theorem box252_gram125_left_eq : splitChild? (encodedSigns sides) box252_gram125_run0 0 0 1 3 (76951941672886) false = box252_gram125_left := by decide +kernel

private def box252_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram125_run0 0 0 1 3 (76951941672886) true).map Grid.toRows)
private def box252_gram125_right : Option (Grid 12) := box252_gram125_rightRows.map Grid.ofRows
private theorem box252_gram125_right_eq : splitChild? (encodedSigns sides) box252_gram125_run0 0 0 1 3 (76951941672886) true = box252_gram125_right := by decide +kernel

private def box252_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram125_left.bind (run (encodedSigns sides) 27 0x743143707130731073a47154708287317531803140317540731043a673a4715481538053708243518731753164318031503140316310))).map Grid.toRows)
private def box252_gram126_run0 : Option (Grid 12) := box252_gram126_run0Rows.map Grid.ofRows
private theorem box252_gram126_run0_eq : (box252_gram125_left.bind (run (encodedSigns sides) 27 0x743143707130731073a47154708287317531803140317540731043a673a4715481538053708243518731753164318031503140316310)) = box252_gram126_run0 := by decide +kernel

private theorem box252_gram126_run : box252_gram125_left.bind (run (encodedSigns sides) 27 0x743143707130731073a47154708287317531803140317540731043a673a4715481538053708243518731753164318031503140316310) = box252_gram126_run0 :=
  box252_gram126_run0_eq

def box252_gram126 : Tree 12 := .close 27 0x743143707130731073a47154708287317531803140317540731043a673a4715481538053708243518731753164318031503140316310
private theorem box252_gram126_checked : box252_gram126.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram125_left = true :=
  Tree.checkToFrom_close_eq box252_gram126_run (by decide +kernel)

private def box252_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram125_right.bind (run (encodedSigns sides) 23 0x743143707130731073a4715470828731753140317540731043a673a4815380537082435164318031503140316310))).map Grid.toRows)
private def box252_gram127_run0 : Option (Grid 12) := box252_gram127_run0Rows.map Grid.ofRows
private theorem box252_gram127_run0_eq : (box252_gram125_right.bind (run (encodedSigns sides) 23 0x743143707130731073a4715470828731753140317540731043a673a4815380537082435164318031503140316310)) = box252_gram127_run0 := by decide +kernel

private theorem box252_gram127_run : box252_gram125_right.bind (run (encodedSigns sides) 23 0x743143707130731073a4715470828731753140317540731043a673a4815380537082435164318031503140316310) = box252_gram127_run0 :=
  box252_gram127_run0_eq

def box252_gram127 : Tree 12 := .close 23 0x743143707130731073a4715470828731753140317540731043a673a4815380537082435164318031503140316310
private theorem box252_gram127_checked : box252_gram127.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram125_right = true :=
  Tree.checkToFrom_close_eq box252_gram127_run (by decide +kernel)

def box252_gram125 : Tree 12 := .split 16 0x731043a673a47154708287317531643143a673a4643163817590815390534351 1 3 (76951941672886) box252_gram126 box252_gram127
private theorem box252_gram125_checked : box252_gram125.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram121_right = true :=
  Tree.checkToFrom_split_eq box252_gram125_run box252_gram125_left_eq box252_gram125_right_eq box252_gram126_checked box252_gram127_checked

def box252_gram121 : Tree 12 := .split 10 0xa7316310a9857394918360838053435150317310 3 5 (-91251689142817) box252_gram122 box252_gram125
private theorem box252_gram121_checked : box252_gram121.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram120_left = true :=
  Tree.checkToFrom_split_eq box252_gram121_run box252_gram121_left_eq box252_gram121_right_eq box252_gram122_checked box252_gram125_checked

private def box252_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram120_right.bind (run (encodedSigns sides) 12 0xa750a98591838163a03175906310a1539053503160212130))).map Grid.toRows)
private def box252_gram128_run0 : Option (Grid 12) := box252_gram128_run0Rows.map Grid.ofRows
private theorem box252_gram128_run0_eq : (box252_gram120_right.bind (run (encodedSigns sides) 12 0xa750a98591838163a03175906310a1539053503160212130)) = box252_gram128_run0 := by decide +kernel

private theorem box252_gram128_run : box252_gram120_right.bind (run (encodedSigns sides) 12 0xa750a98591838163a03175906310a1539053503160212130) = box252_gram128_run0 :=
  box252_gram128_run0_eq

private def box252_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram128_run0 0 0 3 5 (-91251689142817) false).map Grid.toRows)
private def box252_gram128_left : Option (Grid 12) := box252_gram128_leftRows.map Grid.ofRows
private theorem box252_gram128_left_eq : splitChild? (encodedSigns sides) box252_gram128_run0 0 0 3 5 (-91251689142817) false = box252_gram128_left := by decide +kernel

private def box252_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram128_run0 0 0 3 5 (-91251689142817) true).map Grid.toRows)
private def box252_gram128_right : Option (Grid 12) := box252_gram128_rightRows.map Grid.ofRows
private theorem box252_gram128_right_eq : splitChild? (encodedSigns sides) box252_gram128_run0 0 0 3 5 (-91251689142817) true = box252_gram128_right := by decide +kernel

private def box252_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram128_left.bind (run (encodedSigns sides) 32 0xb1a840977154706276317590735075407310409771547062b89176317590945073507540731040977154706276317590735075407310b1a8409771547062b891763175909450735075407310b1a87154b89370627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073107154735075407082603140318790759043a6708263818790b3a5918390839853a15391538153805343515031))).map Grid.toRows)
private def box252_gram129_run0 : Option (Grid 12) := box252_gram129_run0Rows.map Grid.ofRows
private theorem box252_gram129_run0_eq : (box252_gram128_left.bind (run (encodedSigns sides) 32 0xb1a840977154706276317590735075407310409771547062b89176317590945073507540731040977154706276317590735075407310b1a8409771547062b891763175909450735075407310b1a87154b89370627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073107154735075407082603140318790759043a6708263818790b3a5918390839853a15391538153805343515031)) = box252_gram129_run0 := by decide +kernel

private def box252_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram129_run0.bind (run (encodedSigns sides) 32 0xb1a840977154706276317590735075407310409771547062b89176317590945073507540731040977154706276317590735075407310b1a8409771547062b891763175909450735075407310b1a87154b893706276317590735075407310715470627631759073507540731071547062))).map Grid.toRows)
private def box252_gram129_run32 : Option (Grid 12) := box252_gram129_run32Rows.map Grid.ofRows
private theorem box252_gram129_run32_eq : (box252_gram129_run0.bind (run (encodedSigns sides) 32 0xb1a840977154706276317590735075407310409771547062b89176317590945073507540731040977154706276317590735075407310b1a8409771547062b891763175909450735075407310b1a87154b893706276317590735075407310715470627631759073507540731071547062)) = box252_gram129_run32 := by decide +kernel

private def box252_gram129_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram129_run32.bind (run (encodedSigns sides) 24 0xb1a840977154706276317590735075407310409771547062b89176317590945073507540731040977154706276317590))).map Grid.toRows)
private def box252_gram129_run64 : Option (Grid 12) := box252_gram129_run64Rows.map Grid.ofRows
private theorem box252_gram129_run64_eq : (box252_gram129_run32.bind (run (encodedSigns sides) 24 0xb1a840977154706276317590735075407310409771547062b89176317590945073507540731040977154706276317590)) = box252_gram129_run64 := by decide +kernel

private theorem box252_gram129_run : box252_gram128_left.bind (run (encodedSigns sides) 88 0xb1a840977154706276317590735075407310409771547062b89176317590945073507540731040977154706276317590735075407310b1a8409771547062b891763175909450735075407310b1a87154b89370627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073107154735075407082603140318790759043a6708263818790b3a5918390839853a15391538153805343515031) = box252_gram129_run64 :=
  run_from_eq (encodedSigns sides) 32 56 0xb1a840977154706276317590735075407310409771547062b89176317590945073507540731040977154706276317590735075407310b1a8409771547062b891763175909450735075407310b1a87154b89370627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073107154735075407082603140318790759043a6708263818790b3a5918390839853a15391538153805343515031 box252_gram129_run0_eq (run_from_eq (encodedSigns sides) 32 24 0xb1a840977154706276317590735075407310409771547062b89176317590945073507540731040977154706276317590735075407310b1a8409771547062b891763175909450735075407310b1a87154b893706276317590735075407310715470627631759073507540731071547062 box252_gram129_run32_eq (box252_gram129_run64_eq))

private def box252_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram129_run64 0 0 1 3 (87317748089004) false).map Grid.toRows)
private def box252_gram129_left : Option (Grid 12) := box252_gram129_leftRows.map Grid.ofRows
private theorem box252_gram129_left_eq : splitChild? (encodedSigns sides) box252_gram129_run64 0 0 1 3 (87317748089004) false = box252_gram129_left := by decide +kernel

private def box252_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram129_run64 0 0 1 3 (87317748089004) true).map Grid.toRows)
private def box252_gram129_right : Option (Grid 12) := box252_gram129_rightRows.map Grid.ofRows
private theorem box252_gram129_right_eq : splitChild? (encodedSigns sides) box252_gram129_run64 0 0 1 3 (87317748089004) true = box252_gram129_right := by decide +kernel

private def box252_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram129_left.bind (run (encodedSigns sides) 32 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b891638176314031759097509450754073104097b186948573a47154908384639153815380537062b8914351a7318631763164315031403175907350754073106310))).map Grid.toRows)
private def box252_gram130_run0 : Option (Grid 12) := box252_gram130_run0Rows.map Grid.ofRows
private theorem box252_gram130_run0_eq : (box252_gram129_left.bind (run (encodedSigns sides) 32 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b891638176314031759097509450754073104097b186948573a47154908384639153815380537062b8914351a7318631763164315031403175907350754073106310)) = box252_gram130_run0 := by decide +kernel

private def box252_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram130_run0.bind (run (encodedSigns sides) 19 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b891))).map Grid.toRows)
private def box252_gram130_run32 : Option (Grid 12) := box252_gram130_run32Rows.map Grid.ofRows
private theorem box252_gram130_run32_eq : (box252_gram130_run0.bind (run (encodedSigns sides) 19 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b891)) = box252_gram130_run32 := by decide +kernel

private theorem box252_gram130_run : box252_gram129_left.bind (run (encodedSigns sides) 51 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b891638176314031759097509450754073104097b186948573a47154908384639153815380537062b8914351a7318631763164315031403175907350754073106310) = box252_gram130_run32 :=
  run_from_eq (encodedSigns sides) 32 19 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b891638176314031759097509450754073104097b186948573a47154908384639153815380537062b8914351a7318631763164315031403175907350754073106310 box252_gram130_run0_eq (box252_gram130_run32_eq)

def box252_gram130 : Tree 12 := .close 51 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b891638176314031759097509450754073104097b186948573a47154908384639153815380537062b8914351a7318631763164315031403175907350754073106310
private theorem box252_gram130_checked : box252_gram130.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram129_left = true :=
  Tree.checkToFrom_close_eq box252_gram130_run (by decide +kernel)

private def box252_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram129_right.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b77154a793a95370828791a541759091709750754073104097a186948571a4739490838463a153915380537062638164514351a73186317631653150314031735073106310))).map Grid.toRows)
private def box252_gram131_run0 : Option (Grid 12) := box252_gram131_run0Rows.map Grid.ofRows
private theorem box252_gram131_run0_eq : (box252_gram129_right.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b77154a793a95370828791a541759091709750754073104097a186948571a4739490838463a153915380537062638164514351a73186317631653150314031735073106310)) = box252_gram131_run0 := by decide +kernel

private def box252_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram131_run0.bind (run (encodedSigns sides) 6 0x731073bab3a9a9b77154a793))).map Grid.toRows)
private def box252_gram131_run32 : Option (Grid 12) := box252_gram131_run32Rows.map Grid.ofRows
private theorem box252_gram131_run32_eq : (box252_gram131_run0.bind (run (encodedSigns sides) 6 0x731073bab3a9a9b77154a793)) = box252_gram131_run32 := by decide +kernel

private theorem box252_gram131_run : box252_gram129_right.bind (run (encodedSigns sides) 38 0x731073bab3a9a9b77154a793a95370828791a541759091709750754073104097a186948571a4739490838463a153915380537062638164514351a73186317631653150314031735073106310) = box252_gram131_run32 :=
  run_from_eq (encodedSigns sides) 32 6 0x731073bab3a9a9b77154a793a95370828791a541759091709750754073104097a186948571a4739490838463a153915380537062638164514351a73186317631653150314031735073106310 box252_gram131_run0_eq (box252_gram131_run32_eq)

def box252_gram131 : Tree 12 := .close 38 0x731073bab3a9a9b77154a793a95370828791a541759091709750754073104097a186948571a4739490838463a153915380537062638164514351a73186317631653150314031735073106310
private theorem box252_gram131_checked : box252_gram131.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram129_right = true :=
  Tree.checkToFrom_close_eq box252_gram131_run (by decide +kernel)

def box252_gram129 : Tree 12 := .split 88 0xb1a840977154706276317590735075407310409771547062b89176317590945073507540731040977154706276317590735075407310b1a8409771547062b891763175909450735075407310b1a87154b89370627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073107154735075407082603140318790759043a6708263818790b3a5918390839853a15391538153805343515031 1 3 (87317748089004) box252_gram130 box252_gram131
private theorem box252_gram129_checked : box252_gram129.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram128_left = true :=
  Tree.checkToFrom_split_eq box252_gram129_run box252_gram129_left_eq box252_gram129_right_eq box252_gram130_checked box252_gram131_checked

private def box252_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram128_right.bind (run (encodedSigns sides) 32 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631759075407310715470627631759075407310715470627631759075407310706276317310706276317310719460319450708263818731403173a473949083985391538153a0538053a14343515031))).map Grid.toRows)
private def box252_gram132_run0 : Option (Grid 12) := box252_gram132_run0Rows.map Grid.ofRows
private theorem box252_gram132_run0_eq : (box252_gram128_right.bind (run (encodedSigns sides) 32 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631759075407310715470627631759075407310715470627631759075407310706276317310706276317310719460319450708263818731403173a473949083985391538153a0538053a14343515031)) = box252_gram132_run0 := by decide +kernel

private def box252_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram132_run0.bind (run (encodedSigns sides) 28 0x7154706276317590754073107154706276317590754073107154706276317590754073107154706276317590754073107154706276317590))).map Grid.toRows)
private def box252_gram132_run32 : Option (Grid 12) := box252_gram132_run32Rows.map Grid.ofRows
private theorem box252_gram132_run32_eq : (box252_gram132_run0.bind (run (encodedSigns sides) 28 0x7154706276317590754073107154706276317590754073107154706276317590754073107154706276317590754073107154706276317590)) = box252_gram132_run32 := by decide +kernel

private theorem box252_gram132_run : box252_gram128_right.bind (run (encodedSigns sides) 60 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631759075407310715470627631759075407310715470627631759075407310706276317310706276317310719460319450708263818731403173a473949083985391538153a0538053a14343515031) = box252_gram132_run32 :=
  run_from_eq (encodedSigns sides) 32 28 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631759075407310715470627631759075407310715470627631759075407310706276317310706276317310719460319450708263818731403173a473949083985391538153a0538053a14343515031 box252_gram132_run0_eq (box252_gram132_run32_eq)

private def box252_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram132_run32 0 0 1 3 (87317748089004) false).map Grid.toRows)
private def box252_gram132_left : Option (Grid 12) := box252_gram132_leftRows.map Grid.ofRows
private theorem box252_gram132_left_eq : splitChild? (encodedSigns sides) box252_gram132_run32 0 0 1 3 (87317748089004) false = box252_gram132_left := by decide +kernel

private def box252_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram132_run32 0 0 1 3 (87317748089004) true).map Grid.toRows)
private def box252_gram132_right : Option (Grid 12) := box252_gram132_rightRows.map Grid.ofRows
private theorem box252_gram132_right_eq : splitChild? (encodedSigns sides) box252_gram132_run32 0 0 1 3 (87317748089004) true = box252_gram132_right := by decide +kernel

private def box252_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram132_left.bind (run (encodedSigns sides) 13 0x73414370713073107154708287317531403173a481534351a731))).map Grid.toRows)
private def box252_gram133_run0 : Option (Grid 12) := box252_gram133_run0Rows.map Grid.ofRows
private theorem box252_gram133_run0_eq : (box252_gram132_left.bind (run (encodedSigns sides) 13 0x73414370713073107154708287317531403173a481534351a731)) = box252_gram133_run0 := by decide +kernel

private theorem box252_gram133_run : box252_gram132_left.bind (run (encodedSigns sides) 13 0x73414370713073107154708287317531403173a481534351a731) = box252_gram133_run0 :=
  box252_gram133_run0_eq

def box252_gram133 : Tree 12 := .close 13 0x73414370713073107154708287317531403173a481534351a731
private theorem box252_gram133_checked : box252_gram133.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram132_left = true :=
  Tree.checkToFrom_close_eq box252_gram133_run (by decide +kernel)

private def box252_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram132_right.bind (run (encodedSigns sides) 32 0x31a4a1747154a793a173a9537541a73175909750754071307310a5647154708287316531643140317590754073a471a4a15381538053706263814351a731763150314031a13073106310))).map Grid.toRows)
private def box252_gram134_run0 : Option (Grid 12) := box252_gram134_run0Rows.map Grid.ofRows
private theorem box252_gram134_run0_eq : (box252_gram132_right.bind (run (encodedSigns sides) 32 0x31a4a1747154a793a173a9537541a73175909750754071307310a5647154708287316531643140317590754073a471a4a15381538053706263814351a731763150314031a13073106310)) = box252_gram134_run0 := by decide +kernel

private def box252_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram134_run0.bind (run (encodedSigns sides) 5 0x31a4a1747154a793a173))).map Grid.toRows)
private def box252_gram134_run32 : Option (Grid 12) := box252_gram134_run32Rows.map Grid.ofRows
private theorem box252_gram134_run32_eq : (box252_gram134_run0.bind (run (encodedSigns sides) 5 0x31a4a1747154a793a173)) = box252_gram134_run32 := by decide +kernel

private theorem box252_gram134_run : box252_gram132_right.bind (run (encodedSigns sides) 37 0x31a4a1747154a793a173a9537541a73175909750754071307310a5647154708287316531643140317590754073a471a4a15381538053706263814351a731763150314031a13073106310) = box252_gram134_run32 :=
  run_from_eq (encodedSigns sides) 32 5 0x31a4a1747154a793a173a9537541a73175909750754071307310a5647154708287316531643140317590754073a471a4a15381538053706263814351a731763150314031a13073106310 box252_gram134_run0_eq (box252_gram134_run32_eq)

def box252_gram134 : Tree 12 := .close 37 0x31a4a1747154a793a173a9537541a73175909750754071307310a5647154708287316531643140317590754073a471a4a15381538053706263814351a731763150314031a13073106310
private theorem box252_gram134_checked : box252_gram134.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram132_right = true :=
  Tree.checkToFrom_close_eq box252_gram134_run (by decide +kernel)

def box252_gram132 : Tree 12 := .split 60 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631759075407310715470627631759075407310715470627631759075407310706276317310706276317310719460319450708263818731403173a473949083985391538153a0538053a14343515031 1 3 (87317748089004) box252_gram133 box252_gram134
private theorem box252_gram132_checked : box252_gram132.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram128_right = true :=
  Tree.checkToFrom_split_eq box252_gram132_run box252_gram132_left_eq box252_gram132_right_eq box252_gram133_checked box252_gram134_checked

def box252_gram128 : Tree 12 := .split 12 0xa750a98591838163a03175906310a1539053503160212130 3 5 (-91251689142817) box252_gram129 box252_gram132
private theorem box252_gram128_checked : box252_gram128.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram120_right = true :=
  Tree.checkToFrom_split_eq box252_gram128_run box252_gram128_left_eq box252_gram128_right_eq box252_gram129_checked box252_gram132_checked

def box252_gram120 : Tree 12 := .split 4 0x80959853a1539053 1 3 (82134844880945) box252_gram121 box252_gram128
private theorem box252_gram120_checked : box252_gram120.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram119_left = true :=
  Tree.checkToFrom_split_eq box252_gram120_run box252_gram120_left_eq box252_gram120_right_eq box252_gram121_checked box252_gram128_checked

private def box252_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram119_right.bind (run (encodedSigns sides) 24 0x43a6643173a443a6a7316431759043a673a4908380536381a73164316310809573a47394a15381536053435165315031))).map Grid.toRows)
private def box252_gram135_run0 : Option (Grid 12) := box252_gram135_run0Rows.map Grid.ofRows
private theorem box252_gram135_run0_eq : (box252_gram119_right.bind (run (encodedSigns sides) 24 0x43a6643173a443a6a7316431759043a673a4908380536381a73164316310809573a47394a15381536053435165315031)) = box252_gram135_run0 := by decide +kernel

private theorem box252_gram135_run : box252_gram119_right.bind (run (encodedSigns sides) 24 0x43a6643173a443a6a7316431759043a673a4908380536381a73164316310809573a47394a15381536053435165315031) = box252_gram135_run0 :=
  box252_gram135_run0_eq

private def box252_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram135_run0 0 0 1 3 (82134844880945) false).map Grid.toRows)
private def box252_gram135_left : Option (Grid 12) := box252_gram135_leftRows.map Grid.ofRows
private theorem box252_gram135_left_eq : splitChild? (encodedSigns sides) box252_gram135_run0 0 0 1 3 (82134844880945) false = box252_gram135_left := by decide +kernel

private def box252_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram135_run0 0 0 1 3 (82134844880945) true).map Grid.toRows)
private def box252_gram135_right : Option (Grid 12) := box252_gram135_rightRows.map Grid.ofRows
private theorem box252_gram135_right_eq : splitChild? (encodedSigns sides) box252_gram135_run0 0 0 1 3 (82134844880945) true = box252_gram135_right := by decide +kernel

private def box252_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram135_left.bind (run (encodedSigns sides) 32 0x90a7a9b6a7b696839083a0538053a6437082867253415041873176316431403176ba43a6819573a463a4a5749173a953985391538053a64353415041a731763175316431403143a673a463a4739471549173a163a1434351753164316310))).map Grid.toRows)
private def box252_gram136_run0 : Option (Grid 12) := box252_gram136_run0Rows.map Grid.ofRows
private theorem box252_gram136_run0_eq : (box252_gram135_left.bind (run (encodedSigns sides) 32 0x90a7a9b6a7b696839083a0538053a6437082867253415041873176316431403176ba43a6819573a463a4a5749173a953985391538053a64353415041a731763175316431403143a673a463a4739471549173a163a1434351753164316310)) = box252_gram136_run0 := by decide +kernel

private def box252_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram136_run0.bind (run (encodedSigns sides) 15 0x90a7a9b6a7b696839083a0538053a6437082867253415041873176316431))).map Grid.toRows)
private def box252_gram136_run32 : Option (Grid 12) := box252_gram136_run32Rows.map Grid.ofRows
private theorem box252_gram136_run32_eq : (box252_gram136_run0.bind (run (encodedSigns sides) 15 0x90a7a9b6a7b696839083a0538053a6437082867253415041873176316431)) = box252_gram136_run32 := by decide +kernel

private theorem box252_gram136_run : box252_gram135_left.bind (run (encodedSigns sides) 47 0x90a7a9b6a7b696839083a0538053a6437082867253415041873176316431403176ba43a6819573a463a4a5749173a953985391538053a64353415041a731763175316431403143a673a463a4739471549173a163a1434351753164316310) = box252_gram136_run32 :=
  run_from_eq (encodedSigns sides) 32 15 0x90a7a9b6a7b696839083a0538053a6437082867253415041873176316431403176ba43a6819573a463a4a5749173a953985391538053a64353415041a731763175316431403143a673a463a4739471549173a163a1434351753164316310 box252_gram136_run0_eq (box252_gram136_run32_eq)

def box252_gram136 : Tree 12 := .close 47 0x90a7a9b6a7b696839083a0538053a6437082867253415041873176316431403176ba43a6819573a463a4a5749173a953985391538053a64353415041a731763175316431403143a673a463a4739471549173a163a1434351753164316310
private theorem box252_gram136_checked : box252_gram136.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram135_left = true :=
  Tree.checkToFrom_close_eq box252_gram136_run (by decide +kernel)

private def box252_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram135_right.bind (run (encodedSigns sides) 32 0x705470627541763175317130731073a47154708287317531754043a6819573a47154917398539153805370625341504176317531643140317540731043a673a4715491737062638176317531643160314031759043a673a473947154908381538053638143517531643150316310))).map Grid.toRows)
private def box252_gram137_run0 : Option (Grid 12) := box252_gram137_run0Rows.map Grid.ofRows
private theorem box252_gram137_run0_eq : (box252_gram135_right.bind (run (encodedSigns sides) 32 0x705470627541763175317130731073a47154708287317531754043a6819573a47154917398539153805370625341504176317531643140317540731043a673a4715491737062638176317531643160314031759043a673a473947154908381538053638143517531643150316310)) = box252_gram137_run0 := by decide +kernel

private def box252_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram137_run0.bind (run (encodedSigns sides) 23 0x705470627541763175317130731073a47154708287317531754043a6819573a47154917398539153805370625341))).map Grid.toRows)
private def box252_gram137_run32 : Option (Grid 12) := box252_gram137_run32Rows.map Grid.ofRows
private theorem box252_gram137_run32_eq : (box252_gram137_run0.bind (run (encodedSigns sides) 23 0x705470627541763175317130731073a47154708287317531754043a6819573a47154917398539153805370625341)) = box252_gram137_run32 := by decide +kernel

private theorem box252_gram137_run : box252_gram135_right.bind (run (encodedSigns sides) 55 0x705470627541763175317130731073a47154708287317531754043a6819573a47154917398539153805370625341504176317531643140317540731043a673a4715491737062638176317531643160314031759043a673a473947154908381538053638143517531643150316310) = box252_gram137_run32 :=
  run_from_eq (encodedSigns sides) 32 23 0x705470627541763175317130731073a47154708287317531754043a6819573a47154917398539153805370625341504176317531643140317540731043a673a4715491737062638176317531643160314031759043a673a473947154908381538053638143517531643150316310 box252_gram137_run0_eq (box252_gram137_run32_eq)

def box252_gram137 : Tree 12 := .close 55 0x705470627541763175317130731073a47154708287317531754043a6819573a47154917398539153805370625341504176317531643140317540731043a673a4715491737062638176317531643160314031759043a673a473947154908381538053638143517531643150316310
private theorem box252_gram137_checked : box252_gram137.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram135_right = true :=
  Tree.checkToFrom_close_eq box252_gram137_run (by decide +kernel)

def box252_gram135 : Tree 12 := .split 24 0x43a6643173a443a6a7316431759043a673a4908380536381a73164316310809573a47394a15381536053435165315031 1 3 (82134844880945) box252_gram136 box252_gram137
private theorem box252_gram135_checked : box252_gram135.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram119_right = true :=
  Tree.checkToFrom_split_eq box252_gram135_run box252_gram135_left_eq box252_gram135_right_eq box252_gram136_checked box252_gram137_checked

def box252_gram119 : Tree 12 := .split 1 0x6310 3 5 (-82545135379608) box252_gram120 box252_gram135
theorem box252_gram119_checked : box252_gram119.checkToFrom (encodedSigns sides) (finish box252Bounds) box252_gram118_left = true :=
  Tree.checkToFrom_split_eq box252_gram119_run box252_gram119_left_eq box252_gram119_right_eq box252_gram120_checked box252_gram135_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768

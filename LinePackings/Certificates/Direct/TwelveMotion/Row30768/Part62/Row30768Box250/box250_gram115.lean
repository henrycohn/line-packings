module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.Bounds

/-! # Motion replay on coherence interval 250
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box250_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram114_left.bind (run (encodedSigns sides) 1 0x6310))).map Grid.toRows)
private def box250_gram115_run0 : Option (Grid 12) := box250_gram115_run0Rows.map Grid.ofRows
private theorem box250_gram115_run0_eq : (box250_gram114_left.bind (run (encodedSigns sides) 1 0x6310)) = box250_gram115_run0 := by decide +kernel

private theorem box250_gram115_run : box250_gram114_left.bind (run (encodedSigns sides) 1 0x6310) = box250_gram115_run0 :=
  box250_gram115_run0_eq

private def box250_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram115_run0 0 0 3 5 (-82538975274315) false).map Grid.toRows)
private def box250_gram115_left : Option (Grid 12) := box250_gram115_leftRows.map Grid.ofRows
private theorem box250_gram115_left_eq : splitChild? (encodedSigns sides) box250_gram115_run0 0 0 3 5 (-82538975274315) false = box250_gram115_left := by decide +kernel

private def box250_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram115_run0 0 0 3 5 (-82538975274315) true).map Grid.toRows)
private def box250_gram115_right : Option (Grid 12) := box250_gram115_rightRows.map Grid.ofRows
private theorem box250_gram115_right_eq : splitChild? (encodedSigns sides) box250_gram115_run0 0 0 3 5 (-82538975274315) true = box250_gram115_right := by decide +kernel

private def box250_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram115_left.bind (run (encodedSigns sides) 4 0x80959853a1539053))).map Grid.toRows)
private def box250_gram116_run0 : Option (Grid 12) := box250_gram116_run0Rows.map Grid.ofRows
private theorem box250_gram116_run0_eq : (box250_gram115_left.bind (run (encodedSigns sides) 4 0x80959853a1539053)) = box250_gram116_run0 := by decide +kernel

private theorem box250_gram116_run : box250_gram115_left.bind (run (encodedSigns sides) 4 0x80959853a1539053) = box250_gram116_run0 :=
  box250_gram116_run0_eq

private def box250_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram116_run0 0 0 1 3 (82079203122988) false).map Grid.toRows)
private def box250_gram116_left : Option (Grid 12) := box250_gram116_leftRows.map Grid.ofRows
private theorem box250_gram116_left_eq : splitChild? (encodedSigns sides) box250_gram116_run0 0 0 1 3 (82079203122988) false = box250_gram116_left := by decide +kernel

private def box250_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram116_run0 0 0 1 3 (82079203122988) true).map Grid.toRows)
private def box250_gram116_right : Option (Grid 12) := box250_gram116_rightRows.map Grid.ofRows
private theorem box250_gram116_right_eq : splitChild? (encodedSigns sides) box250_gram116_run0 0 0 1 3 (82079203122988) true = box250_gram116_right := by decide +kernel

private def box250_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram116_left.bind (run (encodedSigns sides) 10 0xa7316310a9857394918360838053435150317310))).map Grid.toRows)
private def box250_gram117_run0 : Option (Grid 12) := box250_gram117_run0Rows.map Grid.ofRows
private theorem box250_gram117_run0_eq : (box250_gram116_left.bind (run (encodedSigns sides) 10 0xa7316310a9857394918360838053435150317310)) = box250_gram117_run0 := by decide +kernel

private theorem box250_gram117_run : box250_gram116_left.bind (run (encodedSigns sides) 10 0xa7316310a9857394918360838053435150317310) = box250_gram117_run0 :=
  box250_gram117_run0_eq

private def box250_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram117_run0 0 0 3 5 (-91266888361610) false).map Grid.toRows)
private def box250_gram117_left : Option (Grid 12) := box250_gram117_leftRows.map Grid.ofRows
private theorem box250_gram117_left_eq : splitChild? (encodedSigns sides) box250_gram117_run0 0 0 3 5 (-91266888361610) false = box250_gram117_left := by decide +kernel

private def box250_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram117_run0 0 0 3 5 (-91266888361610) true).map Grid.toRows)
private def box250_gram117_right : Option (Grid 12) := box250_gram117_rightRows.map Grid.ofRows
private theorem box250_gram117_right_eq : splitChild? (encodedSigns sides) box250_gram117_run0 0 0 3 5 (-91266888361610) true = box250_gram117_right := by decide +kernel

private def box250_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram117_left.bind (run (encodedSigns sides) 17 0x71547590b893708263818731b3a5819573a49083a8539853a1539153805343515031))).map Grid.toRows)
private def box250_gram118_run0 : Option (Grid 12) := box250_gram118_run0Rows.map Grid.ofRows
private theorem box250_gram118_run0_eq : (box250_gram117_left.bind (run (encodedSigns sides) 17 0x71547590b893708263818731b3a5819573a49083a8539853a1539153805343515031)) = box250_gram118_run0 := by decide +kernel

private theorem box250_gram118_run : box250_gram117_left.bind (run (encodedSigns sides) 17 0x71547590b893708263818731b3a5819573a49083a8539853a1539153805343515031) = box250_gram118_run0 :=
  box250_gram118_run0_eq

private def box250_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram118_run0 0 0 1 3 (76888432485743) false).map Grid.toRows)
private def box250_gram118_left : Option (Grid 12) := box250_gram118_leftRows.map Grid.ofRows
private theorem box250_gram118_left_eq : splitChild? (encodedSigns sides) box250_gram118_run0 0 0 1 3 (76888432485743) false = box250_gram118_left := by decide +kernel

private def box250_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram118_run0 0 0 1 3 (76888432485743) true).map Grid.toRows)
private def box250_gram118_right : Option (Grid 12) := box250_gram118_rightRows.map Grid.ofRows
private theorem box250_gram118_right_eq : splitChild? (encodedSigns sides) box250_gram118_run0 0 0 1 3 (76888432485743) true = box250_gram118_right := by decide +kernel

private def box250_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram118_left.bind (run (encodedSigns sides) 32 0xb09797a390a3a973a0737082b07187317310b0a9a9b7b1867154a95370828672b891873176317590a750975075407310b186a574a0747154908370828672b8916381a73187317631a03180314031759075407310b1a8819573a49153a143708243518731803150314031))).map Grid.toRows)
private def box250_gram119_run0 : Option (Grid 12) := box250_gram119_run0Rows.map Grid.ofRows
private theorem box250_gram119_run0_eq : (box250_gram118_left.bind (run (encodedSigns sides) 32 0xb09797a390a3a973a0737082b07187317310b0a9a9b7b1867154a95370828672b891873176317590a750975075407310b186a574a0747154908370828672b8916381a73187317631a03180314031759075407310b1a8819573a49153a143708243518731803150314031)) = box250_gram119_run0 := by decide +kernel

private def box250_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram119_run0.bind (run (encodedSigns sides) 21 0xb09797a390a3a973a0737082b07187317310b0a9a9b7b1867154a95370828672b891873176317590a750))).map Grid.toRows)
private def box250_gram119_run32 : Option (Grid 12) := box250_gram119_run32Rows.map Grid.ofRows
private theorem box250_gram119_run32_eq : (box250_gram119_run0.bind (run (encodedSigns sides) 21 0xb09797a390a3a973a0737082b07187317310b0a9a9b7b1867154a95370828672b891873176317590a750)) = box250_gram119_run32 := by decide +kernel

private theorem box250_gram119_run : box250_gram118_left.bind (run (encodedSigns sides) 53 0xb09797a390a3a973a0737082b07187317310b0a9a9b7b1867154a95370828672b891873176317590a750975075407310b186a574a0747154908370828672b8916381a73187317631a03180314031759075407310b1a8819573a49153a143708243518731803150314031) = box250_gram119_run32 :=
  run_from_eq (encodedSigns sides) 32 21 0xb09797a390a3a973a0737082b07187317310b0a9a9b7b1867154a95370828672b891873176317590a750975075407310b186a574a0747154908370828672b8916381a73187317631a03180314031759075407310b1a8819573a49153a143708243518731803150314031 box250_gram119_run0_eq (box250_gram119_run32_eq)

def box250_gram119 : Tree 12 := .close 53 0xb09797a390a3a973a0737082b07187317310b0a9a9b7b1867154a95370828672b891873176317590a750975075407310b186a574a0747154908370828672b8916381a73187317631a03180314031759075407310b1a8819573a49153a143708243518731803150314031
private theorem box250_gram119_checked : box250_gram119.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram118_left = true :=
  Tree.checkToFrom_close_eq box250_gram119_run (by decide +kernel)

private def box250_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram118_right.bind (run (encodedSigns sides) 32 0x7431437031707130731073bab3a9a9b77154a953708287317590a75097507540a5747154a0437082a73187314031759075407310819573a491538053a143435150314031))).map Grid.toRows)
private def box250_gram120_run0 : Option (Grid 12) := box250_gram120_run0Rows.map Grid.ofRows
private theorem box250_gram120_run0_eq : (box250_gram118_right.bind (run (encodedSigns sides) 32 0x7431437031707130731073bab3a9a9b77154a953708287317590a75097507540a5747154a0437082a73187314031759075407310819573a491538053a143435150314031)) = box250_gram120_run0 := by decide +kernel

private def box250_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram120_run0.bind (run (encodedSigns sides) 2 0x74314370))).map Grid.toRows)
private def box250_gram120_run32 : Option (Grid 12) := box250_gram120_run32Rows.map Grid.ofRows
private theorem box250_gram120_run32_eq : (box250_gram120_run0.bind (run (encodedSigns sides) 2 0x74314370)) = box250_gram120_run32 := by decide +kernel

private theorem box250_gram120_run : box250_gram118_right.bind (run (encodedSigns sides) 34 0x7431437031707130731073bab3a9a9b77154a953708287317590a75097507540a5747154a0437082a73187314031759075407310819573a491538053a143435150314031) = box250_gram120_run32 :=
  run_from_eq (encodedSigns sides) 32 2 0x7431437031707130731073bab3a9a9b77154a953708287317590a75097507540a5747154a0437082a73187314031759075407310819573a491538053a143435150314031 box250_gram120_run0_eq (box250_gram120_run32_eq)

def box250_gram120 : Tree 12 := .close 34 0x7431437031707130731073bab3a9a9b77154a953708287317590a75097507540a5747154a0437082a73187314031759075407310819573a491538053a143435150314031
private theorem box250_gram120_checked : box250_gram120.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram118_right = true :=
  Tree.checkToFrom_close_eq box250_gram120_run (by decide +kernel)

def box250_gram118 : Tree 12 := .split 17 0x71547590b893708263818731b3a5819573a49083a8539853a1539153805343515031 1 3 (76888432485743) box250_gram119 box250_gram120
private theorem box250_gram118_checked : box250_gram118.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram117_left = true :=
  Tree.checkToFrom_split_eq box250_gram118_run box250_gram118_left_eq box250_gram118_right_eq box250_gram119_checked box250_gram120_checked

private def box250_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram117_right.bind (run (encodedSigns sides) 25 0x708273a471548731753143a673a47154643143a67531643143a67394638164317590819573a4908398539153805343515031))).map Grid.toRows)
private def box250_gram121_run0 : Option (Grid 12) := box250_gram121_run0Rows.map Grid.ofRows
private theorem box250_gram121_run0_eq : (box250_gram117_right.bind (run (encodedSigns sides) 25 0x708273a471548731753143a673a47154643143a67531643143a67394638164317590819573a4908398539153805343515031)) = box250_gram121_run0 := by decide +kernel

private theorem box250_gram121_run : box250_gram117_right.bind (run (encodedSigns sides) 25 0x708273a471548731753143a673a47154643143a67531643143a67394638164317590819573a4908398539153805343515031) = box250_gram121_run0 :=
  box250_gram121_run0_eq

private def box250_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram121_run0 0 0 1 3 (76888432485743) false).map Grid.toRows)
private def box250_gram121_left : Option (Grid 12) := box250_gram121_leftRows.map Grid.ofRows
private theorem box250_gram121_left_eq : splitChild? (encodedSigns sides) box250_gram121_run0 0 0 1 3 (76888432485743) false = box250_gram121_left := by decide +kernel

private def box250_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram121_run0 0 0 1 3 (76888432485743) true).map Grid.toRows)
private def box250_gram121_right : Option (Grid 12) := box250_gram121_rightRows.map Grid.ofRows
private theorem box250_gram121_right_eq : splitChild? (encodedSigns sides) box250_gram121_run0 0 0 1 3 (76888432485743) true = box250_gram121_right := by decide +kernel

private def box250_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram121_left.bind (run (encodedSigns sides) 19 0x743143707130731073a4715470828731753180314031731043a6819573a49153435164316310))).map Grid.toRows)
private def box250_gram122_run0 : Option (Grid 12) := box250_gram122_run0Rows.map Grid.ofRows
private theorem box250_gram122_run0_eq : (box250_gram121_left.bind (run (encodedSigns sides) 19 0x743143707130731073a4715470828731753180314031731043a6819573a49153435164316310)) = box250_gram122_run0 := by decide +kernel

private theorem box250_gram122_run : box250_gram121_left.bind (run (encodedSigns sides) 19 0x743143707130731073a4715470828731753180314031731043a6819573a49153435164316310) = box250_gram122_run0 :=
  box250_gram122_run0_eq

def box250_gram122 : Tree 12 := .close 19 0x743143707130731073a4715470828731753180314031731043a6819573a49153435164316310
private theorem box250_gram122_checked : box250_gram122.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram121_left = true :=
  Tree.checkToFrom_close_eq box250_gram122_run (by decide +kernel)

private def box250_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram121_right.bind (run (encodedSigns sides) 22 0x7310715470827341873175317540713043a673a4815380537143708243518731643180315031403173106310))).map Grid.toRows)
private def box250_gram123_run0 : Option (Grid 12) := box250_gram123_run0Rows.map Grid.ofRows
private theorem box250_gram123_run0_eq : (box250_gram121_right.bind (run (encodedSigns sides) 22 0x7310715470827341873175317540713043a673a4815380537143708243518731643180315031403173106310)) = box250_gram123_run0 := by decide +kernel

private theorem box250_gram123_run : box250_gram121_right.bind (run (encodedSigns sides) 22 0x7310715470827341873175317540713043a673a4815380537143708243518731643180315031403173106310) = box250_gram123_run0 :=
  box250_gram123_run0_eq

def box250_gram123 : Tree 12 := .close 22 0x7310715470827341873175317540713043a673a4815380537143708243518731643180315031403173106310
private theorem box250_gram123_checked : box250_gram123.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram121_right = true :=
  Tree.checkToFrom_close_eq box250_gram123_run (by decide +kernel)

def box250_gram121 : Tree 12 := .split 25 0x708273a471548731753143a673a47154643143a67531643143a67394638164317590819573a4908398539153805343515031 1 3 (76888432485743) box250_gram122 box250_gram123
private theorem box250_gram121_checked : box250_gram121.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram117_right = true :=
  Tree.checkToFrom_split_eq box250_gram121_run box250_gram121_left_eq box250_gram121_right_eq box250_gram122_checked box250_gram123_checked

def box250_gram117 : Tree 12 := .split 10 0xa7316310a9857394918360838053435150317310 3 5 (-91266888361610) box250_gram118 box250_gram121
private theorem box250_gram117_checked : box250_gram117.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram116_left = true :=
  Tree.checkToFrom_split_eq box250_gram117_run box250_gram117_left_eq box250_gram117_right_eq box250_gram118_checked box250_gram121_checked

private def box250_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram116_right.bind (run (encodedSigns sides) 6 0x6310a985a731602121307310))).map Grid.toRows)
private def box250_gram124_run0 : Option (Grid 12) := box250_gram124_run0Rows.map Grid.ofRows
private theorem box250_gram124_run0_eq : (box250_gram116_right.bind (run (encodedSigns sides) 6 0x6310a985a731602121307310)) = box250_gram124_run0 := by decide +kernel

private theorem box250_gram124_run : box250_gram116_right.bind (run (encodedSigns sides) 6 0x6310a985a731602121307310) = box250_gram124_run0 :=
  box250_gram124_run0_eq

private def box250_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram124_run0 0 0 3 5 (-91266888361610) false).map Grid.toRows)
private def box250_gram124_left : Option (Grid 12) := box250_gram124_leftRows.map Grid.ofRows
private theorem box250_gram124_left_eq : splitChild? (encodedSigns sides) box250_gram124_run0 0 0 3 5 (-91266888361610) false = box250_gram124_left := by decide +kernel

private def box250_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram124_run0 0 0 3 5 (-91266888361610) true).map Grid.toRows)
private def box250_gram124_right : Option (Grid 12) := box250_gram124_rightRows.map Grid.ofRows
private theorem box250_gram124_right_eq : splitChild? (encodedSigns sides) box250_gram124_run0 0 0 3 5 (-91266888361610) true = box250_gram124_right := by decide +kernel

private def box250_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram124_left.bind (run (encodedSigns sides) 32 0x4097715475909450754070627631735073107154706276317590735075407310715470627631759073507540731071547062763160314031759073507540731043a6715470826381879075907540708240318790b1a3918390839853a1538153805343515031))).map Grid.toRows)
private def box250_gram125_run0 : Option (Grid 12) := box250_gram125_run0Rows.map Grid.ofRows
private theorem box250_gram125_run0_eq : (box250_gram124_left.bind (run (encodedSigns sides) 32 0x4097715475909450754070627631735073107154706276317590735075407310715470627631759073507540731071547062763160314031759073507540731043a6715470826381879075907540708240318790b1a3918390839853a1538153805343515031)) = box250_gram125_run0 := by decide +kernel

private def box250_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram125_run0.bind (run (encodedSigns sides) 19 0x4097715475909450754070627631735073107154706276317590735075407310715470627631))).map Grid.toRows)
private def box250_gram125_run32 : Option (Grid 12) := box250_gram125_run32Rows.map Grid.ofRows
private theorem box250_gram125_run32_eq : (box250_gram125_run0.bind (run (encodedSigns sides) 19 0x4097715475909450754070627631735073107154706276317590735075407310715470627631)) = box250_gram125_run32 := by decide +kernel

private theorem box250_gram125_run : box250_gram124_left.bind (run (encodedSigns sides) 51 0x4097715475909450754070627631735073107154706276317590735075407310715470627631759073507540731071547062763160314031759073507540731043a6715470826381879075907540708240318790b1a3918390839853a1538153805343515031) = box250_gram125_run32 :=
  run_from_eq (encodedSigns sides) 32 19 0x4097715475909450754070627631735073107154706276317590735075407310715470627631759073507540731071547062763160314031759073507540731043a6715470826381879075907540708240318790b1a3918390839853a1538153805343515031 box250_gram125_run0_eq (box250_gram125_run32_eq)

private def box250_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram125_run32 0 0 1 3 (87269973760233) false).map Grid.toRows)
private def box250_gram125_left : Option (Grid 12) := box250_gram125_leftRows.map Grid.ofRows
private theorem box250_gram125_left_eq : splitChild? (encodedSigns sides) box250_gram125_run32 0 0 1 3 (87269973760233) false = box250_gram125_left := by decide +kernel

private def box250_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram125_run32 0 0 1 3 (87269973760233) true).map Grid.toRows)
private def box250_gram125_right : Option (Grid 12) := box250_gram125_rightRows.map Grid.ofRows
private theorem box250_gram125_right_eq : splitChild? (encodedSigns sides) box250_gram125_run32 0 0 1 3 (87269973760233) true = box250_gram125_right := by decide +kernel

private def box250_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram125_left.bind (run (encodedSigns sides) 32 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b8916381b87176314031759097509450754073104097948573a471549083846391538153805370624351a731863176316431503140317350754073106310))).map Grid.toRows)
private def box250_gram126_run0 : Option (Grid 12) := box250_gram126_run0Rows.map Grid.ofRows
private theorem box250_gram126_run0_eq : (box250_gram125_left.bind (run (encodedSigns sides) 32 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b8916381b87176314031759097509450754073104097948573a471549083846391538153805370624351a731863176316431503140317350754073106310)) = box250_gram126_run0 := by decide +kernel

private def box250_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram126_run0.bind (run (encodedSigns sides) 17 0x91b7b186819571548672b8917631759091709750754073104097b186715470548793))).map Grid.toRows)
private def box250_gram126_run32 : Option (Grid 12) := box250_gram126_run32Rows.map Grid.ofRows
private theorem box250_gram126_run32_eq : (box250_gram126_run0.bind (run (encodedSigns sides) 17 0x91b7b186819571548672b8917631759091709750754073104097b186715470548793)) = box250_gram126_run32 := by decide +kernel

private theorem box250_gram126_run : box250_gram125_left.bind (run (encodedSigns sides) 49 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b8916381b87176314031759097509450754073104097948573a471549083846391538153805370624351a731863176316431503140317350754073106310) = box250_gram126_run32 :=
  run_from_eq (encodedSigns sides) 32 17 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b8916381b87176314031759097509450754073104097948573a471549083846391538153805370624351a731863176316431503140317350754073106310 box250_gram126_run0_eq (box250_gram126_run32_eq)

def box250_gram126 : Tree 12 := .close 49 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b8916381b87176314031759097509450754073104097948573a471549083846391538153805370624351a731863176316431503140317350754073106310
private theorem box250_gram126_checked : box250_gram126.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram125_left = true :=
  Tree.checkToFrom_close_eq box250_gram126_run (by decide +kernel)

private def box250_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram125_right.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b77154a793a95370828791759091709750754073104097948571a47394a57490838463a153915380537062638164514351a73186317631653150314031735073106310))).map Grid.toRows)
private def box250_gram127_run0 : Option (Grid 12) := box250_gram127_run0Rows.map Grid.ofRows
private theorem box250_gram127_run0_eq : (box250_gram125_right.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b77154a793a95370828791759091709750754073104097948571a47394a57490838463a153915380537062638164514351a73186317631653150314031735073106310)) = box250_gram127_run0 := by decide +kernel

private def box250_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram127_run0.bind (run (encodedSigns sides) 5 0x731073bab3a9a9b77154))).map Grid.toRows)
private def box250_gram127_run32 : Option (Grid 12) := box250_gram127_run32Rows.map Grid.ofRows
private theorem box250_gram127_run32_eq : (box250_gram127_run0.bind (run (encodedSigns sides) 5 0x731073bab3a9a9b77154)) = box250_gram127_run32 := by decide +kernel

private theorem box250_gram127_run : box250_gram125_right.bind (run (encodedSigns sides) 37 0x731073bab3a9a9b77154a793a95370828791759091709750754073104097948571a47394a57490838463a153915380537062638164514351a73186317631653150314031735073106310) = box250_gram127_run32 :=
  run_from_eq (encodedSigns sides) 32 5 0x731073bab3a9a9b77154a793a95370828791759091709750754073104097948571a47394a57490838463a153915380537062638164514351a73186317631653150314031735073106310 box250_gram127_run0_eq (box250_gram127_run32_eq)

def box250_gram127 : Tree 12 := .close 37 0x731073bab3a9a9b77154a793a95370828791759091709750754073104097948571a47394a57490838463a153915380537062638164514351a73186317631653150314031735073106310
private theorem box250_gram127_checked : box250_gram127.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram125_right = true :=
  Tree.checkToFrom_close_eq box250_gram127_run (by decide +kernel)

def box250_gram125 : Tree 12 := .split 51 0x4097715475909450754070627631735073107154706276317590735075407310715470627631759073507540731071547062763160314031759073507540731043a6715470826381879075907540708240318790b1a3918390839853a1538153805343515031 1 3 (87269973760233) box250_gram126 box250_gram127
private theorem box250_gram125_checked : box250_gram125.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram124_left = true :=
  Tree.checkToFrom_split_eq box250_gram125_run box250_gram125_left_eq box250_gram125_right_eq box250_gram126_checked box250_gram127_checked

private def box250_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram124_right.bind (run (encodedSigns sides) 32 0x7154706276317590754073107154706276317590754073107154706276317590754073107154a14370627631403175907540731071547062763175907540731043a673a47154706276316431759075407310706276314031731043a673a471547062763164317590731043a673a47062a7317631643171546031759070826381873173a47394908398538153a053805343515031))).map Grid.toRows)
private def box250_gram128_run0 : Option (Grid 12) := box250_gram128_run0Rows.map Grid.ofRows
private theorem box250_gram128_run0_eq : (box250_gram124_right.bind (run (encodedSigns sides) 32 0x7154706276317590754073107154706276317590754073107154706276317590754073107154a14370627631403175907540731071547062763175907540731043a673a47154706276316431759075407310706276314031731043a673a471547062763164317590731043a673a47062a7317631643171546031759070826381873173a47394908398538153a053805343515031)) = box250_gram128_run0 := by decide +kernel

private def box250_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram128_run0.bind (run (encodedSigns sides) 32 0x7154706276317590754073107154706276317590754073107154706276317590754073107154a14370627631403175907540731071547062763175907540731043a673a471547062763164317590754073107062))).map Grid.toRows)
private def box250_gram128_run32 : Option (Grid 12) := box250_gram128_run32Rows.map Grid.ofRows
private theorem box250_gram128_run32_eq : (box250_gram128_run0.bind (run (encodedSigns sides) 32 0x7154706276317590754073107154706276317590754073107154706276317590754073107154a14370627631403175907540731071547062763175907540731043a673a471547062763164317590754073107062)) = box250_gram128_run32 := by decide +kernel

private def box250_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram128_run32.bind (run (encodedSigns sides) 10 0x7154706276317590754073107154706276317590))).map Grid.toRows)
private def box250_gram128_run64 : Option (Grid 12) := box250_gram128_run64Rows.map Grid.ofRows
private theorem box250_gram128_run64_eq : (box250_gram128_run32.bind (run (encodedSigns sides) 10 0x7154706276317590754073107154706276317590)) = box250_gram128_run64 := by decide +kernel

private theorem box250_gram128_run : box250_gram124_right.bind (run (encodedSigns sides) 74 0x7154706276317590754073107154706276317590754073107154706276317590754073107154a14370627631403175907540731071547062763175907540731043a673a47154706276316431759075407310706276314031731043a673a471547062763164317590731043a673a47062a7317631643171546031759070826381873173a47394908398538153a053805343515031) = box250_gram128_run64 :=
  run_from_eq (encodedSigns sides) 32 42 0x7154706276317590754073107154706276317590754073107154706276317590754073107154a14370627631403175907540731071547062763175907540731043a673a47154706276316431759075407310706276314031731043a673a471547062763164317590731043a673a47062a7317631643171546031759070826381873173a47394908398538153a053805343515031 box250_gram128_run0_eq (run_from_eq (encodedSigns sides) 32 10 0x7154706276317590754073107154706276317590754073107154706276317590754073107154a14370627631403175907540731071547062763175907540731043a673a471547062763164317590754073107062 box250_gram128_run32_eq (box250_gram128_run64_eq))

private def box250_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram128_run64 0 0 1 3 (87269973760233) false).map Grid.toRows)
private def box250_gram128_left : Option (Grid 12) := box250_gram128_leftRows.map Grid.ofRows
private theorem box250_gram128_left_eq : splitChild? (encodedSigns sides) box250_gram128_run64 0 0 1 3 (87269973760233) false = box250_gram128_left := by decide +kernel

private def box250_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram128_run64 0 0 1 3 (87269973760233) true).map Grid.toRows)
private def box250_gram128_right : Option (Grid 12) := box250_gram128_rightRows.map Grid.ofRows
private theorem box250_gram128_right_eq : splitChild? (encodedSigns sides) box250_gram128_run64 0 0 1 3 (87269973760233) true = box250_gram128_right := by decide +kernel

private def box250_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram128_left.bind (run (encodedSigns sides) 16 0x7041403143707130708287317350754073a48153805370624351763150314031))).map Grid.toRows)
private def box250_gram129_run0 : Option (Grid 12) := box250_gram129_run0Rows.map Grid.ofRows
private theorem box250_gram129_run0_eq : (box250_gram128_left.bind (run (encodedSigns sides) 16 0x7041403143707130708287317350754073a48153805370624351763150314031)) = box250_gram129_run0 := by decide +kernel

private theorem box250_gram129_run : box250_gram128_left.bind (run (encodedSigns sides) 16 0x7041403143707130708287317350754073a48153805370624351763150314031) = box250_gram129_run0 :=
  box250_gram129_run0_eq

def box250_gram129 : Tree 12 := .close 16 0x7041403143707130708287317350754073a48153805370624351763150314031
private theorem box250_gram129_checked : box250_gram129.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram128_left = true :=
  Tree.checkToFrom_close_eq box250_gram129_run (by decide +kernel)

private def box250_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram128_right.bind (run (encodedSigns sides) 32 0x10a3a173a073a743a1437062437173417631437071307310715470826381873140317590754073a471a4a1538153805370624351a731763150314031a13073106310))).map Grid.toRows)
private def box250_gram130_run0 : Option (Grid 12) := box250_gram130_run0Rows.map Grid.ofRows
private theorem box250_gram130_run0_eq : (box250_gram128_right.bind (run (encodedSigns sides) 32 0x10a3a173a073a743a1437062437173417631437071307310715470826381873140317590754073a471a4a1538153805370624351a731763150314031a13073106310)) = box250_gram130_run0 := by decide +kernel

private def box250_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram130_run0.bind (run (encodedSigns sides) 1 0x10a3))).map Grid.toRows)
private def box250_gram130_run32 : Option (Grid 12) := box250_gram130_run32Rows.map Grid.ofRows
private theorem box250_gram130_run32_eq : (box250_gram130_run0.bind (run (encodedSigns sides) 1 0x10a3)) = box250_gram130_run32 := by decide +kernel

private theorem box250_gram130_run : box250_gram128_right.bind (run (encodedSigns sides) 33 0x10a3a173a073a743a1437062437173417631437071307310715470826381873140317590754073a471a4a1538153805370624351a731763150314031a13073106310) = box250_gram130_run32 :=
  run_from_eq (encodedSigns sides) 32 1 0x10a3a173a073a743a1437062437173417631437071307310715470826381873140317590754073a471a4a1538153805370624351a731763150314031a13073106310 box250_gram130_run0_eq (box250_gram130_run32_eq)

def box250_gram130 : Tree 12 := .close 33 0x10a3a173a073a743a1437062437173417631437071307310715470826381873140317590754073a471a4a1538153805370624351a731763150314031a13073106310
private theorem box250_gram130_checked : box250_gram130.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram128_right = true :=
  Tree.checkToFrom_close_eq box250_gram130_run (by decide +kernel)

def box250_gram128 : Tree 12 := .split 74 0x7154706276317590754073107154706276317590754073107154706276317590754073107154a14370627631403175907540731071547062763175907540731043a673a47154706276316431759075407310706276314031731043a673a471547062763164317590731043a673a47062a7317631643171546031759070826381873173a47394908398538153a053805343515031 1 3 (87269973760233) box250_gram129 box250_gram130
private theorem box250_gram128_checked : box250_gram128.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram124_right = true :=
  Tree.checkToFrom_split_eq box250_gram128_run box250_gram128_left_eq box250_gram128_right_eq box250_gram129_checked box250_gram130_checked

def box250_gram124 : Tree 12 := .split 6 0x6310a985a731602121307310 3 5 (-91266888361610) box250_gram125 box250_gram128
private theorem box250_gram124_checked : box250_gram124.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram116_right = true :=
  Tree.checkToFrom_split_eq box250_gram124_run box250_gram124_left_eq box250_gram124_right_eq box250_gram125_checked box250_gram128_checked

def box250_gram116 : Tree 12 := .split 4 0x80959853a1539053 1 3 (82079203122988) box250_gram117 box250_gram124
private theorem box250_gram116_checked : box250_gram116.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram115_left = true :=
  Tree.checkToFrom_split_eq box250_gram116_run box250_gram116_left_eq box250_gram116_right_eq box250_gram117_checked box250_gram124_checked

private def box250_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram115_right.bind (run (encodedSigns sides) 20 0x43a6643143a673a4638164317590a750631043a68095918398538153a05390536053435165315031))).map Grid.toRows)
private def box250_gram131_run0 : Option (Grid 12) := box250_gram131_run0Rows.map Grid.ofRows
private theorem box250_gram131_run0_eq : (box250_gram115_right.bind (run (encodedSigns sides) 20 0x43a6643143a673a4638164317590a750631043a68095918398538153a05390536053435165315031)) = box250_gram131_run0 := by decide +kernel

private theorem box250_gram131_run : box250_gram115_right.bind (run (encodedSigns sides) 20 0x43a6643143a673a4638164317590a750631043a68095918398538153a05390536053435165315031) = box250_gram131_run0 :=
  box250_gram131_run0_eq

private def box250_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram131_run0 0 0 1 3 (82079203122988) false).map Grid.toRows)
private def box250_gram131_left : Option (Grid 12) := box250_gram131_leftRows.map Grid.ofRows
private theorem box250_gram131_left_eq : splitChild? (encodedSigns sides) box250_gram131_run0 0 0 1 3 (82079203122988) false = box250_gram131_left := by decide +kernel

private def box250_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram131_run0 0 0 1 3 (82079203122988) true).map Grid.toRows)
private def box250_gram131_right : Option (Grid 12) := box250_gram131_rightRows.map Grid.ofRows
private theorem box250_gram131_right_eq : splitChild? (encodedSigns sides) box250_gram131_run0 0 0 1 3 (82079203122988) true = box250_gram131_right := by decide +kernel

private def box250_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram131_left.bind (run (encodedSigns sides) 32 0xa9b69683a9539853a64386725341873176316431731043a68195a98573a463a4a574715491739853915370625341a731763175316431759043a673a463a4739471549083a1638053a143435175316431603150316310))).map Grid.toRows)
private def box250_gram132_run0 : Option (Grid 12) := box250_gram132_run0Rows.map Grid.ofRows
private theorem box250_gram132_run0_eq : (box250_gram131_left.bind (run (encodedSigns sides) 32 0xa9b69683a9539853a64386725341873176316431731043a68195a98573a463a4a574715491739853915370625341a731763175316431759043a673a463a4739471549083a1638053a143435175316431603150316310)) = box250_gram132_run0 := by decide +kernel

private def box250_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram132_run0.bind (run (encodedSigns sides) 11 0xa9b69683a9539853a643867253418731763164317310))).map Grid.toRows)
private def box250_gram132_run32 : Option (Grid 12) := box250_gram132_run32Rows.map Grid.ofRows
private theorem box250_gram132_run32_eq : (box250_gram132_run0.bind (run (encodedSigns sides) 11 0xa9b69683a9539853a643867253418731763164317310)) = box250_gram132_run32 := by decide +kernel

private theorem box250_gram132_run : box250_gram131_left.bind (run (encodedSigns sides) 43 0xa9b69683a9539853a64386725341873176316431731043a68195a98573a463a4a574715491739853915370625341a731763175316431759043a673a463a4739471549083a1638053a143435175316431603150316310) = box250_gram132_run32 :=
  run_from_eq (encodedSigns sides) 32 11 0xa9b69683a9539853a64386725341873176316431731043a68195a98573a463a4a574715491739853915370625341a731763175316431759043a673a463a4739471549083a1638053a143435175316431603150316310 box250_gram132_run0_eq (box250_gram132_run32_eq)

def box250_gram132 : Tree 12 := .close 43 0xa9b69683a9539853a64386725341873176316431731043a68195a98573a463a4a574715491739853915370625341a731763175316431759043a673a463a4739471549083a1638053a143435175316431603150316310
private theorem box250_gram132_checked : box250_gram132.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram131_left = true :=
  Tree.checkToFrom_close_eq box250_gram132_run (by decide +kernel)

private def box250_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram131_right.bind (run (encodedSigns sides) 32 0x73417130731043a673a471547082873175316431754043a6819573a47154917398539153805370626381534150417631753164316031403143a673a473946431945043a6908381538053638143516431503140316310))).map Grid.toRows)
private def box250_gram133_run0 : Option (Grid 12) := box250_gram133_run0Rows.map Grid.ofRows
private theorem box250_gram133_run0_eq : (box250_gram131_right.bind (run (encodedSigns sides) 32 0x73417130731043a673a471547082873175316431754043a6819573a47154917398539153805370626381534150417631753164316031403143a673a473946431945043a6908381538053638143516431503140316310)) = box250_gram133_run0 := by decide +kernel

private def box250_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram133_run0.bind (run (encodedSigns sides) 11 0x73417130731043a673a4715470828731753164317540))).map Grid.toRows)
private def box250_gram133_run32 : Option (Grid 12) := box250_gram133_run32Rows.map Grid.ofRows
private theorem box250_gram133_run32_eq : (box250_gram133_run0.bind (run (encodedSigns sides) 11 0x73417130731043a673a4715470828731753164317540)) = box250_gram133_run32 := by decide +kernel

private theorem box250_gram133_run : box250_gram131_right.bind (run (encodedSigns sides) 43 0x73417130731043a673a471547082873175316431754043a6819573a47154917398539153805370626381534150417631753164316031403143a673a473946431945043a6908381538053638143516431503140316310) = box250_gram133_run32 :=
  run_from_eq (encodedSigns sides) 32 11 0x73417130731043a673a471547082873175316431754043a6819573a47154917398539153805370626381534150417631753164316031403143a673a473946431945043a6908381538053638143516431503140316310 box250_gram133_run0_eq (box250_gram133_run32_eq)

def box250_gram133 : Tree 12 := .close 43 0x73417130731043a673a471547082873175316431754043a6819573a47154917398539153805370626381534150417631753164316031403143a673a473946431945043a6908381538053638143516431503140316310
private theorem box250_gram133_checked : box250_gram133.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram131_right = true :=
  Tree.checkToFrom_close_eq box250_gram133_run (by decide +kernel)

def box250_gram131 : Tree 12 := .split 20 0x43a6643143a673a4638164317590a750631043a68095918398538153a05390536053435165315031 1 3 (82079203122988) box250_gram132 box250_gram133
private theorem box250_gram131_checked : box250_gram131.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram115_right = true :=
  Tree.checkToFrom_split_eq box250_gram131_run box250_gram131_left_eq box250_gram131_right_eq box250_gram132_checked box250_gram133_checked

def box250_gram115 : Tree 12 := .split 1 0x6310 3 5 (-82538975274315) box250_gram116 box250_gram131
theorem box250_gram115_checked : box250_gram115.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram114_left = true :=
  Tree.checkToFrom_split_eq box250_gram115_run box250_gram115_left_eq box250_gram115_right_eq box250_gram116_checked box250_gram131_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.Bounds

/-! # Motion replay on coherence interval 249
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box249_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram112_left.bind (run (encodedSigns sides) 1 0x6310))).map Grid.toRows)
private def box249_gram113_run0 : Option (Grid 12) := box249_gram113_run0Rows.map Grid.ofRows
private theorem box249_gram113_run0_eq : (box249_gram112_left.bind (run (encodedSigns sides) 1 0x6310)) = box249_gram113_run0 := by decide +kernel

private theorem box249_gram113_run : box249_gram112_left.bind (run (encodedSigns sides) 1 0x6310) = box249_gram113_run0 :=
  box249_gram113_run0_eq

private def box249_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram113_run0 0 0 3 5 (-82535877613766) false).map Grid.toRows)
private def box249_gram113_left : Option (Grid 12) := box249_gram113_leftRows.map Grid.ofRows
private theorem box249_gram113_left_eq : splitChild? (encodedSigns sides) box249_gram113_run0 0 0 3 5 (-82535877613766) false = box249_gram113_left := by decide +kernel

private def box249_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram113_run0 0 0 3 5 (-82535877613766) true).map Grid.toRows)
private def box249_gram113_right : Option (Grid 12) := box249_gram113_rightRows.map Grid.ofRows
private theorem box249_gram113_right_eq : splitChild? (encodedSigns sides) box249_gram113_run0 0 0 3 5 (-82535877613766) true = box249_gram113_right := by decide +kernel

private def box249_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram113_left.bind (run (encodedSigns sides) 3 0x809598539053))).map Grid.toRows)
private def box249_gram114_run0 : Option (Grid 12) := box249_gram114_run0Rows.map Grid.ofRows
private theorem box249_gram114_run0_eq : (box249_gram113_left.bind (run (encodedSigns sides) 3 0x809598539053)) = box249_gram114_run0 := by decide +kernel

private theorem box249_gram114_run : box249_gram113_left.bind (run (encodedSigns sides) 3 0x809598539053) = box249_gram114_run0 :=
  box249_gram114_run0_eq

private def box249_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram114_run0 0 0 1 3 (82051364016950) false).map Grid.toRows)
private def box249_gram114_left : Option (Grid 12) := box249_gram114_leftRows.map Grid.ofRows
private theorem box249_gram114_left_eq : splitChild? (encodedSigns sides) box249_gram114_run0 0 0 1 3 (82051364016950) false = box249_gram114_left := by decide +kernel

private def box249_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram114_run0 0 0 1 3 (82051364016950) true).map Grid.toRows)
private def box249_gram114_right : Option (Grid 12) := box249_gram114_rightRows.map Grid.ofRows
private theorem box249_gram114_right_eq : splitChild? (encodedSigns sides) box249_gram114_run0 0 0 1 3 (82051364016950) true = box249_gram114_right := by decide +kernel

private def box249_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram114_left.bind (run (encodedSigns sides) 10 0xa7316310a9857394918360838053435150317310))).map Grid.toRows)
private def box249_gram115_run0 : Option (Grid 12) := box249_gram115_run0Rows.map Grid.ofRows
private theorem box249_gram115_run0_eq : (box249_gram114_left.bind (run (encodedSigns sides) 10 0xa7316310a9857394918360838053435150317310)) = box249_gram115_run0 := by decide +kernel

private theorem box249_gram115_run : box249_gram114_left.bind (run (encodedSigns sides) 10 0xa7316310a9857394918360838053435150317310) = box249_gram115_run0 :=
  box249_gram115_run0_eq

private def box249_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram115_run0 0 0 3 5 (-91274465619823) false).map Grid.toRows)
private def box249_gram115_left : Option (Grid 12) := box249_gram115_leftRows.map Grid.ofRows
private theorem box249_gram115_left_eq : splitChild? (encodedSigns sides) box249_gram115_run0 0 0 3 5 (-91274465619823) false = box249_gram115_left := by decide +kernel

private def box249_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram115_run0 0 0 3 5 (-91274465619823) true).map Grid.toRows)
private def box249_gram115_right : Option (Grid 12) := box249_gram115_rightRows.map Grid.ofRows
private theorem box249_gram115_right_eq : splitChild? (encodedSigns sides) box249_gram115_run0 0 0 3 5 (-91274465619823) true = box249_gram115_right := by decide +kernel

private def box249_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram115_left.bind (run (encodedSigns sides) 12 0x7154759070828731819573a4908398539153805343515031))).map Grid.toRows)
private def box249_gram116_run0 : Option (Grid 12) := box249_gram116_run0Rows.map Grid.ofRows
private theorem box249_gram116_run0_eq : (box249_gram115_left.bind (run (encodedSigns sides) 12 0x7154759070828731819573a4908398539153805343515031)) = box249_gram116_run0 := by decide +kernel

private theorem box249_gram116_run : box249_gram115_left.bind (run (encodedSigns sides) 12 0x7154759070828731819573a4908398539153805343515031) = box249_gram116_run0 :=
  box249_gram116_run0_eq

private def box249_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram116_run0 0 0 1 3 (76856662572997) false).map Grid.toRows)
private def box249_gram116_left : Option (Grid 12) := box249_gram116_leftRows.map Grid.ofRows
private theorem box249_gram116_left_eq : splitChild? (encodedSigns sides) box249_gram116_run0 0 0 1 3 (76856662572997) false = box249_gram116_left := by decide +kernel

private def box249_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram116_run0 0 0 1 3 (76856662572997) true).map Grid.toRows)
private def box249_gram116_right : Option (Grid 12) := box249_gram116_rightRows.map Grid.ofRows
private theorem box249_gram116_right_eq : splitChild? (encodedSigns sides) box249_gram116_run0 0 0 1 3 (76856662572997) true = box249_gram116_right := by decide +kernel

private def box249_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram116_left.bind (run (encodedSigns sides) 32 0x31a4a154a593a973a173a7317310a9b7a5747154a953708287317590a750975075407310a5747154908370828731803140317590a75075407310819573a49153a143a04370824351a7318731803150314031))).map Grid.toRows)
private def box249_gram117_run0 : Option (Grid 12) := box249_gram117_run0Rows.map Grid.ofRows
private theorem box249_gram117_run0_eq : (box249_gram116_left.bind (run (encodedSigns sides) 32 0x31a4a154a593a973a173a7317310a9b7a5747154a953708287317590a750975075407310a5747154908370828731803140317590a75075407310819573a49153a143a04370824351a7318731803150314031)) = box249_gram117_run0 := by decide +kernel

private def box249_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram117_run0.bind (run (encodedSigns sides) 9 0x31a4a154a593a973a173a7317310a9b7a574))).map Grid.toRows)
private def box249_gram117_run32 : Option (Grid 12) := box249_gram117_run32Rows.map Grid.ofRows
private theorem box249_gram117_run32_eq : (box249_gram117_run0.bind (run (encodedSigns sides) 9 0x31a4a154a593a973a173a7317310a9b7a574)) = box249_gram117_run32 := by decide +kernel

private theorem box249_gram117_run : box249_gram116_left.bind (run (encodedSigns sides) 41 0x31a4a154a593a973a173a7317310a9b7a5747154a953708287317590a750975075407310a5747154908370828731803140317590a75075407310819573a49153a143a04370824351a7318731803150314031) = box249_gram117_run32 :=
  run_from_eq (encodedSigns sides) 32 9 0x31a4a154a593a973a173a7317310a9b7a5747154a953708287317590a750975075407310a5747154908370828731803140317590a75075407310819573a49153a143a04370824351a7318731803150314031 box249_gram117_run0_eq (box249_gram117_run32_eq)

def box249_gram117 : Tree 12 := .close 41 0x31a4a154a593a973a173a7317310a9b7a5747154a953708287317590a750975075407310a5747154908370828731803140317590a75075407310819573a49153a143a04370824351a7318731803150314031
private theorem box249_gram117_checked : box249_gram117.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram116_left = true :=
  Tree.checkToFrom_close_eq box249_gram117_run (by decide +kernel)

private def box249_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram116_right.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b77154a953708287317590a75097507540a574a0747154a0437082a73187314031759075407310819573a4a15391538053a14370824351a731873150314031))).map Grid.toRows)
private def box249_gram118_run0 : Option (Grid 12) := box249_gram118_run0Rows.map Grid.ofRows
private theorem box249_gram118_run0_eq : (box249_gram116_right.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b77154a953708287317590a75097507540a574a0747154a0437082a73187314031759075407310819573a4a15391538053a14370824351a731873150314031)) = box249_gram118_run0 := by decide +kernel

private def box249_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram118_run0.bind (run (encodedSigns sides) 3 0x731073bab3a9))).map Grid.toRows)
private def box249_gram118_run32 : Option (Grid 12) := box249_gram118_run32Rows.map Grid.ofRows
private theorem box249_gram118_run32_eq : (box249_gram118_run0.bind (run (encodedSigns sides) 3 0x731073bab3a9)) = box249_gram118_run32 := by decide +kernel

private theorem box249_gram118_run : box249_gram116_right.bind (run (encodedSigns sides) 35 0x731073bab3a9a9b77154a953708287317590a75097507540a574a0747154a0437082a73187314031759075407310819573a4a15391538053a14370824351a731873150314031) = box249_gram118_run32 :=
  run_from_eq (encodedSigns sides) 32 3 0x731073bab3a9a9b77154a953708287317590a75097507540a574a0747154a0437082a73187314031759075407310819573a4a15391538053a14370824351a731873150314031 box249_gram118_run0_eq (box249_gram118_run32_eq)

def box249_gram118 : Tree 12 := .close 35 0x731073bab3a9a9b77154a953708287317590a75097507540a574a0747154a0437082a73187314031759075407310819573a4a15391538053a14370824351a731873150314031
private theorem box249_gram118_checked : box249_gram118.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram116_right = true :=
  Tree.checkToFrom_close_eq box249_gram118_run (by decide +kernel)

def box249_gram116 : Tree 12 := .split 12 0x7154759070828731819573a4908398539153805343515031 1 3 (76856662572997) box249_gram117 box249_gram118
private theorem box249_gram116_checked : box249_gram116.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram115_left = true :=
  Tree.checkToFrom_split_eq box249_gram116_run box249_gram116_left_eq box249_gram116_right_eq box249_gram117_checked box249_gram118_checked

private def box249_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram115_right.bind (run (encodedSigns sides) 28 0x7082873173a4715443a67531643143a673a471547531643143a673946381945164317590a750819573a4908398539153a053805343515031))).map Grid.toRows)
private def box249_gram119_run0 : Option (Grid 12) := box249_gram119_run0Rows.map Grid.ofRows
private theorem box249_gram119_run0_eq : (box249_gram115_right.bind (run (encodedSigns sides) 28 0x7082873173a4715443a67531643143a673a471547531643143a673946381945164317590a750819573a4908398539153a053805343515031)) = box249_gram119_run0 := by decide +kernel

private theorem box249_gram119_run : box249_gram115_right.bind (run (encodedSigns sides) 28 0x7082873173a4715443a67531643143a673a471547531643143a673946381945164317590a750819573a4908398539153a053805343515031) = box249_gram119_run0 :=
  box249_gram119_run0_eq

private def box249_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram119_run0 0 0 1 3 (76856662572997) false).map Grid.toRows)
private def box249_gram119_left : Option (Grid 12) := box249_gram119_leftRows.map Grid.ofRows
private theorem box249_gram119_left_eq : splitChild? (encodedSigns sides) box249_gram119_run0 0 0 1 3 (76856662572997) false = box249_gram119_left := by decide +kernel

private def box249_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram119_run0 0 0 1 3 (76856662572997) true).map Grid.toRows)
private def box249_gram119_right : Option (Grid 12) := box249_gram119_rightRows.map Grid.ofRows
private theorem box249_gram119_right_eq : splitChild? (encodedSigns sides) box249_gram119_run0 0 0 1 3 (76856662572997) true = box249_gram119_right := by decide +kernel

private def box249_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram119_left.bind (run (encodedSigns sides) 20 0x743143707130731073a4715470828731753180314031731043a6819573a471549153435175316431))).map Grid.toRows)
private def box249_gram120_run0 : Option (Grid 12) := box249_gram120_run0Rows.map Grid.ofRows
private theorem box249_gram120_run0_eq : (box249_gram119_left.bind (run (encodedSigns sides) 20 0x743143707130731073a4715470828731753180314031731043a6819573a471549153435175316431)) = box249_gram120_run0 := by decide +kernel

private theorem box249_gram120_run : box249_gram119_left.bind (run (encodedSigns sides) 20 0x743143707130731073a4715470828731753180314031731043a6819573a471549153435175316431) = box249_gram120_run0 :=
  box249_gram120_run0_eq

def box249_gram120 : Tree 12 := .close 20 0x743143707130731073a4715470828731753180314031731043a6819573a471549153435175316431
private theorem box249_gram120_checked : box249_gram120.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram119_left = true :=
  Tree.checkToFrom_close_eq box249_gram120_run (by decide +kernel)

private def box249_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram119_right.bind (run (encodedSigns sides) 14 0x705470827541873175314031713073a4714370824351873180317310))).map Grid.toRows)
private def box249_gram121_run0 : Option (Grid 12) := box249_gram121_run0Rows.map Grid.ofRows
private theorem box249_gram121_run0_eq : (box249_gram119_right.bind (run (encodedSigns sides) 14 0x705470827541873175314031713073a4714370824351873180317310)) = box249_gram121_run0 := by decide +kernel

private theorem box249_gram121_run : box249_gram119_right.bind (run (encodedSigns sides) 14 0x705470827541873175314031713073a4714370824351873180317310) = box249_gram121_run0 :=
  box249_gram121_run0_eq

def box249_gram121 : Tree 12 := .close 14 0x705470827541873175314031713073a4714370824351873180317310
private theorem box249_gram121_checked : box249_gram121.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram119_right = true :=
  Tree.checkToFrom_close_eq box249_gram121_run (by decide +kernel)

def box249_gram119 : Tree 12 := .split 28 0x7082873173a4715443a67531643143a673a471547531643143a673946381945164317590a750819573a4908398539153a053805343515031 1 3 (76856662572997) box249_gram120 box249_gram121
private theorem box249_gram119_checked : box249_gram119.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram115_right = true :=
  Tree.checkToFrom_split_eq box249_gram119_run box249_gram119_left_eq box249_gram119_right_eq box249_gram120_checked box249_gram121_checked

def box249_gram115 : Tree 12 := .split 10 0xa7316310a9857394918360838053435150317310 3 5 (-91274465619823) box249_gram116 box249_gram119
private theorem box249_gram115_checked : box249_gram115.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram114_left = true :=
  Tree.checkToFrom_split_eq box249_gram115_run box249_gram115_left_eq box249_gram115_right_eq box249_gram116_checked box249_gram119_checked

private def box249_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram114_right.bind (run (encodedSigns sides) 4 0xa985631060212130))).map Grid.toRows)
private def box249_gram122_run0 : Option (Grid 12) := box249_gram122_run0Rows.map Grid.ofRows
private theorem box249_gram122_run0_eq : (box249_gram114_right.bind (run (encodedSigns sides) 4 0xa985631060212130)) = box249_gram122_run0 := by decide +kernel

private theorem box249_gram122_run : box249_gram114_right.bind (run (encodedSigns sides) 4 0xa985631060212130) = box249_gram122_run0 :=
  box249_gram122_run0_eq

private def box249_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram122_run0 0 0 3 5 (-91274465619823) false).map Grid.toRows)
private def box249_gram122_left : Option (Grid 12) := box249_gram122_leftRows.map Grid.ofRows
private theorem box249_gram122_left_eq : splitChild? (encodedSigns sides) box249_gram122_run0 0 0 3 5 (-91274465619823) false = box249_gram122_left := by decide +kernel

private def box249_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram122_run0 0 0 3 5 (-91274465619823) true).map Grid.toRows)
private def box249_gram122_right : Option (Grid 12) := box249_gram122_rightRows.map Grid.ofRows
private theorem box249_gram122_right_eq : splitChild? (encodedSigns sides) box249_gram122_run0 0 0 3 5 (-91274465619823) true = box249_gram122_right := by decide +kernel

private def box249_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram122_left.bind (run (encodedSigns sides) 32 0x71547590754040977062763173507310715475909450754070627631735073107154603140317590754043a67082638140318790b1a3918390839853a1538153a053805343515031))).map Grid.toRows)
private def box249_gram123_run0 : Option (Grid 12) := box249_gram123_run0Rows.map Grid.ofRows
private theorem box249_gram123_run0_eq : (box249_gram122_left.bind (run (encodedSigns sides) 32 0x71547590754040977062763173507310715475909450754070627631735073107154603140317590754043a67082638140318790b1a3918390839853a1538153a053805343515031)) = box249_gram123_run0 := by decide +kernel

private def box249_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram123_run0.bind (run (encodedSigns sides) 4 0x7154759075404097))).map Grid.toRows)
private def box249_gram123_run32 : Option (Grid 12) := box249_gram123_run32Rows.map Grid.ofRows
private theorem box249_gram123_run32_eq : (box249_gram123_run0.bind (run (encodedSigns sides) 4 0x7154759075404097)) = box249_gram123_run32 := by decide +kernel

private theorem box249_gram123_run : box249_gram122_left.bind (run (encodedSigns sides) 36 0x71547590754040977062763173507310715475909450754070627631735073107154603140317590754043a67082638140318790b1a3918390839853a1538153a053805343515031) = box249_gram123_run32 :=
  run_from_eq (encodedSigns sides) 32 4 0x71547590754040977062763173507310715475909450754070627631735073107154603140317590754043a67082638140318790b1a3918390839853a1538153a053805343515031 box249_gram123_run0_eq (box249_gram123_run32_eq)

private def box249_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram123_run32 0 0 1 3 (87246065460902) false).map Grid.toRows)
private def box249_gram123_left : Option (Grid 12) := box249_gram123_leftRows.map Grid.ofRows
private theorem box249_gram123_left_eq : splitChild? (encodedSigns sides) box249_gram123_run32 0 0 1 3 (87246065460902) false = box249_gram123_left := by decide +kernel

private def box249_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram123_run32 0 0 1 3 (87246065460902) true).map Grid.toRows)
private def box249_gram123_right : Option (Grid 12) := box249_gram123_rightRows.map Grid.ofRows
private theorem box249_gram123_right_eq : splitChild? (encodedSigns sides) box249_gram123_run32 0 0 1 3 (87246065460902) true = box249_gram123_right := by decide +kernel

private def box249_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram123_left.bind (run (encodedSigns sides) 32 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b891b871763140317590975094507540731073a4908391538153805370624351a731863176315031403173106310))).map Grid.toRows)
private def box249_gram124_run0 : Option (Grid 12) := box249_gram124_run0Rows.map Grid.ofRows
private theorem box249_gram124_run0_eq : (box249_gram123_left.bind (run (encodedSigns sides) 32 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b891b871763140317590975094507540731073a4908391538153805370624351a731863176315031403173106310)) = box249_gram124_run0 := by decide +kernel

private def box249_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram124_run0.bind (run (encodedSigns sides) 9 0x91b7b186819571548672b891763175909170))).map Grid.toRows)
private def box249_gram124_run32 : Option (Grid 12) := box249_gram124_run32Rows.map Grid.ofRows
private theorem box249_gram124_run32_eq : (box249_gram124_run0.bind (run (encodedSigns sides) 9 0x91b7b186819571548672b891763175909170)) = box249_gram124_run32 := by decide +kernel

private theorem box249_gram124_run : box249_gram123_left.bind (run (encodedSigns sides) 41 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b891b871763140317590975094507540731073a4908391538153805370624351a731863176315031403173106310) = box249_gram124_run32 :=
  run_from_eq (encodedSigns sides) 32 9 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b891b871763140317590975094507540731073a4908391538153805370624351a731863176315031403173106310 box249_gram124_run0_eq (box249_gram124_run32_eq)

def box249_gram124 : Tree 12 := .close 41 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b891b871763140317590975094507540731073a4908391538153805370624351a731863176315031403173106310
private theorem box249_gram124_checked : box249_gram124.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram123_left = true :=
  Tree.checkToFrom_close_eq box249_gram124_run (by decide +kernel)

private def box249_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram123_right.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b77154a793a95370828791759091709750754073104097948571a47394a57490838463a15391538053706263814351a731863176316431503140317350a13073106310))).map Grid.toRows)
private def box249_gram125_run0 : Option (Grid 12) := box249_gram125_run0Rows.map Grid.ofRows
private theorem box249_gram125_run0_eq : (box249_gram123_right.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b77154a793a95370828791759091709750754073104097948571a47394a57490838463a15391538053706263814351a731863176316431503140317350a13073106310)) = box249_gram125_run0 := by decide +kernel

private def box249_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram125_run0.bind (run (encodedSigns sides) 5 0x731073bab3a9a9b77154))).map Grid.toRows)
private def box249_gram125_run32 : Option (Grid 12) := box249_gram125_run32Rows.map Grid.ofRows
private theorem box249_gram125_run32_eq : (box249_gram125_run0.bind (run (encodedSigns sides) 5 0x731073bab3a9a9b77154)) = box249_gram125_run32 := by decide +kernel

private theorem box249_gram125_run : box249_gram123_right.bind (run (encodedSigns sides) 37 0x731073bab3a9a9b77154a793a95370828791759091709750754073104097948571a47394a57490838463a15391538053706263814351a731863176316431503140317350a13073106310) = box249_gram125_run32 :=
  run_from_eq (encodedSigns sides) 32 5 0x731073bab3a9a9b77154a793a95370828791759091709750754073104097948571a47394a57490838463a15391538053706263814351a731863176316431503140317350a13073106310 box249_gram125_run0_eq (box249_gram125_run32_eq)

def box249_gram125 : Tree 12 := .close 37 0x731073bab3a9a9b77154a793a95370828791759091709750754073104097948571a47394a57490838463a15391538053706263814351a731863176316431503140317350a13073106310
private theorem box249_gram125_checked : box249_gram125.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram123_right = true :=
  Tree.checkToFrom_close_eq box249_gram125_run (by decide +kernel)

def box249_gram123 : Tree 12 := .split 36 0x71547590754040977062763173507310715475909450754070627631735073107154603140317590754043a67082638140318790b1a3918390839853a1538153a053805343515031 1 3 (87246065460902) box249_gram124 box249_gram125
private theorem box249_gram123_checked : box249_gram123.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram122_left = true :=
  Tree.checkToFrom_split_eq box249_gram123_run box249_gram123_left_eq box249_gram123_right_eq box249_gram124_checked box249_gram125_checked

private def box249_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram122_right.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a673a471547062763175407310715470627631643140317590731043a6a143706276317310715475907062763173a471546431603163817590a7507394908398538153a053805343515031))).map Grid.toRows)
private def box249_gram126_run0 : Option (Grid 12) := box249_gram126_run0Rows.map Grid.ofRows
private theorem box249_gram126_run0_eq : (box249_gram122_right.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a673a471547062763175407310715470627631643140317590731043a6a143706276317310715475907062763173a471546431603163817590a7507394908398538153a053805343515031)) = box249_gram126_run0 := by decide +kernel

private def box249_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram126_run0.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a673a47154706276317540))).map Grid.toRows)
private def box249_gram126_run32 : Option (Grid 12) := box249_gram126_run32Rows.map Grid.ofRows
private theorem box249_gram126_run32_eq : (box249_gram126_run0.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a673a47154706276317540)) = box249_gram126_run32 := by decide +kernel

private theorem box249_gram126_run : box249_gram122_right.bind (run (encodedSigns sides) 64 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a673a471547062763175407310715470627631643140317590731043a6a143706276317310715475907062763173a471546431603163817590a7507394908398538153a053805343515031) = box249_gram126_run32 :=
  run_from_eq (encodedSigns sides) 32 32 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a673a471547062763175407310715470627631643140317590731043a6a143706276317310715475907062763173a471546431603163817590a7507394908398538153a053805343515031 box249_gram126_run0_eq (box249_gram126_run32_eq)

private def box249_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram126_run32 0 0 1 3 (87246065460902) false).map Grid.toRows)
private def box249_gram126_left : Option (Grid 12) := box249_gram126_leftRows.map Grid.ofRows
private theorem box249_gram126_left_eq : splitChild? (encodedSigns sides) box249_gram126_run32 0 0 1 3 (87246065460902) false = box249_gram126_left := by decide +kernel

private def box249_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram126_run32 0 0 1 3 (87246065460902) true).map Grid.toRows)
private def box249_gram126_right : Option (Grid 12) := box249_gram126_rightRows.map Grid.ofRows
private theorem box249_gram126_right_eq : splitChild? (encodedSigns sides) box249_gram126_run32 0 0 1 3 (87246065460902) true = box249_gram126_right := by decide +kernel

private def box249_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram126_left.bind (run (encodedSigns sides) 27 0x743143707130731073a4715470828731403175907540731043a673a47154815380537062435176316431503140317590754073106310))).map Grid.toRows)
private def box249_gram127_run0 : Option (Grid 12) := box249_gram127_run0Rows.map Grid.ofRows
private theorem box249_gram127_run0_eq : (box249_gram126_left.bind (run (encodedSigns sides) 27 0x743143707130731073a4715470828731403175907540731043a673a47154815380537062435176316431503140317590754073106310)) = box249_gram127_run0 := by decide +kernel

private theorem box249_gram127_run : box249_gram126_left.bind (run (encodedSigns sides) 27 0x743143707130731073a4715470828731403175907540731043a673a47154815380537062435176316431503140317590754073106310) = box249_gram127_run0 :=
  box249_gram127_run0_eq

def box249_gram127 : Tree 12 := .close 27 0x743143707130731073a4715470828731403175907540731043a673a47154815380537062435176316431503140317590754073106310
private theorem box249_gram127_checked : box249_gram127.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram126_left = true :=
  Tree.checkToFrom_close_eq box249_gram127_run (by decide +kernel)

private def box249_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram126_right.bind (run (encodedSigns sides) 28 0xa073a04370624371734176317130731071547082873140317590754073a471a4a15381538053706263814351a731763150314031a1307310))).map Grid.toRows)
private def box249_gram128_run0 : Option (Grid 12) := box249_gram128_run0Rows.map Grid.ofRows
private theorem box249_gram128_run0_eq : (box249_gram126_right.bind (run (encodedSigns sides) 28 0xa073a04370624371734176317130731071547082873140317590754073a471a4a15381538053706263814351a731763150314031a1307310)) = box249_gram128_run0 := by decide +kernel

private theorem box249_gram128_run : box249_gram126_right.bind (run (encodedSigns sides) 28 0xa073a04370624371734176317130731071547082873140317590754073a471a4a15381538053706263814351a731763150314031a1307310) = box249_gram128_run0 :=
  box249_gram128_run0_eq

def box249_gram128 : Tree 12 := .close 28 0xa073a04370624371734176317130731071547082873140317590754073a471a4a15381538053706263814351a731763150314031a1307310
private theorem box249_gram128_checked : box249_gram128.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram126_right = true :=
  Tree.checkToFrom_close_eq box249_gram128_run (by decide +kernel)

def box249_gram126 : Tree 12 := .split 64 0x71547062763175907540731071547062763175907540731071547062763175907540731073a4715470627631403175907540731043a673a471547062763175407310715470627631643140317590731043a6a143706276317310715475907062763173a471546431603163817590a7507394908398538153a053805343515031 1 3 (87246065460902) box249_gram127 box249_gram128
private theorem box249_gram126_checked : box249_gram126.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram122_right = true :=
  Tree.checkToFrom_split_eq box249_gram126_run box249_gram126_left_eq box249_gram126_right_eq box249_gram127_checked box249_gram128_checked

def box249_gram122 : Tree 12 := .split 4 0xa985631060212130 3 5 (-91274465619823) box249_gram123 box249_gram126
private theorem box249_gram122_checked : box249_gram122.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram114_right = true :=
  Tree.checkToFrom_split_eq box249_gram122_run box249_gram122_left_eq box249_gram122_right_eq box249_gram123_checked box249_gram126_checked

def box249_gram114 : Tree 12 := .split 3 0x809598539053 1 3 (82051364016950) box249_gram115 box249_gram122
private theorem box249_gram114_checked : box249_gram114.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram113_left = true :=
  Tree.checkToFrom_split_eq box249_gram114_run box249_gram114_left_eq box249_gram114_right_eq box249_gram115_checked box249_gram122_checked

private def box249_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram113_right.bind (run (encodedSigns sides) 20 0x43a673a4a731643143a673a463816431a750631043a68095a9857394985381536053435165315031))).map Grid.toRows)
private def box249_gram129_run0 : Option (Grid 12) := box249_gram129_run0Rows.map Grid.ofRows
private theorem box249_gram129_run0_eq : (box249_gram113_right.bind (run (encodedSigns sides) 20 0x43a673a4a731643143a673a463816431a750631043a68095a9857394985381536053435165315031)) = box249_gram129_run0 := by decide +kernel

private theorem box249_gram129_run : box249_gram113_right.bind (run (encodedSigns sides) 20 0x43a673a4a731643143a673a463816431a750631043a68095a9857394985381536053435165315031) = box249_gram129_run0 :=
  box249_gram129_run0_eq

private def box249_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram129_run0 0 0 1 3 (82051364016950) false).map Grid.toRows)
private def box249_gram129_left : Option (Grid 12) := box249_gram129_leftRows.map Grid.ofRows
private theorem box249_gram129_left_eq : splitChild? (encodedSigns sides) box249_gram129_run0 0 0 1 3 (82051364016950) false = box249_gram129_left := by decide +kernel

private def box249_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram129_run0 0 0 1 3 (82051364016950) true).map Grid.toRows)
private def box249_gram129_right : Option (Grid 12) := box249_gram129_rightRows.map Grid.ofRows
private theorem box249_gram129_right_eq : splitChild? (encodedSigns sides) box249_gram129_run0 0 0 1 3 (82051364016950) true = box249_gram129_right := by decide +kernel

private def box249_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram129_left.bind (run (encodedSigns sides) 32 0x95b6b5a6b596a6859685a564a8936583a953a64386725341873176316531643196ba76baa7b643a68195a98573a463a4a5747154a893879396839173a95398539153a6435341a731763175316431759043a673a463a47394a5647154908391738053a1434351a7317531653164316310))).map Grid.toRows)
private def box249_gram130_run0 : Option (Grid 12) := box249_gram130_run0Rows.map Grid.ofRows
private theorem box249_gram130_run0_eq : (box249_gram129_left.bind (run (encodedSigns sides) 32 0x95b6b5a6b596a6859685a564a8936583a953a64386725341873176316531643196ba76baa7b643a68195a98573a463a4a5747154a893879396839173a95398539153a6435341a731763175316431759043a673a463a47394a5647154908391738053a1434351a7317531653164316310)) = box249_gram130_run0 := by decide +kernel

private def box249_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram130_run0.bind (run (encodedSigns sides) 24 0x95b6b5a6b596a6859685a564a8936583a953a64386725341873176316531643196ba76baa7b643a68195a98573a463a4))).map Grid.toRows)
private def box249_gram130_run32 : Option (Grid 12) := box249_gram130_run32Rows.map Grid.ofRows
private theorem box249_gram130_run32_eq : (box249_gram130_run0.bind (run (encodedSigns sides) 24 0x95b6b5a6b596a6859685a564a8936583a953a64386725341873176316531643196ba76baa7b643a68195a98573a463a4)) = box249_gram130_run32 := by decide +kernel

private theorem box249_gram130_run : box249_gram129_left.bind (run (encodedSigns sides) 56 0x95b6b5a6b596a6859685a564a8936583a953a64386725341873176316531643196ba76baa7b643a68195a98573a463a4a5747154a893879396839173a95398539153a6435341a731763175316431759043a673a463a47394a5647154908391738053a1434351a7317531653164316310) = box249_gram130_run32 :=
  run_from_eq (encodedSigns sides) 32 24 0x95b6b5a6b596a6859685a564a8936583a953a64386725341873176316531643196ba76baa7b643a68195a98573a463a4a5747154a893879396839173a95398539153a6435341a731763175316431759043a673a463a47394a5647154908391738053a1434351a7317531653164316310 box249_gram130_run0_eq (box249_gram130_run32_eq)

def box249_gram130 : Tree 12 := .close 56 0x95b6b5a6b596a6859685a564a8936583a953a64386725341873176316531643196ba76baa7b643a68195a98573a463a4a5747154a893879396839173a95398539153a6435341a731763175316431759043a673a463a47394a5647154908391738053a1434351a7317531653164316310
private theorem box249_gram130_checked : box249_gram130.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram129_left = true :=
  Tree.checkToFrom_close_eq box249_gram130_run (by decide +kernel)

private def box249_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram129_right.bind (run (encodedSigns sides) 32 0x7041703140313170713073a4715440737082873175317540731043a6819573a4715491739853915380537062534150417631753164314031731043a673a471549173706263817631753164316031759043a673a4739490838153805363814351a73164316310))).map Grid.toRows)
private def box249_gram131_run0 : Option (Grid 12) := box249_gram131_run0Rows.map Grid.ofRows
private theorem box249_gram131_run0_eq : (box249_gram129_right.bind (run (encodedSigns sides) 32 0x7041703140313170713073a4715440737082873175317540731043a6819573a4715491739853915380537062534150417631753164314031731043a673a471549173706263817631753164316031759043a673a4739490838153805363814351a73164316310)) = box249_gram131_run0 := by decide +kernel

private def box249_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram131_run0.bind (run (encodedSigns sides) 19 0x7041703140313170713073a4715440737082873175317540731043a6819573a4715491739853))).map Grid.toRows)
private def box249_gram131_run32 : Option (Grid 12) := box249_gram131_run32Rows.map Grid.ofRows
private theorem box249_gram131_run32_eq : (box249_gram131_run0.bind (run (encodedSigns sides) 19 0x7041703140313170713073a4715440737082873175317540731043a6819573a4715491739853)) = box249_gram131_run32 := by decide +kernel

private theorem box249_gram131_run : box249_gram129_right.bind (run (encodedSigns sides) 51 0x7041703140313170713073a4715440737082873175317540731043a6819573a4715491739853915380537062534150417631753164314031731043a673a471549173706263817631753164316031759043a673a4739490838153805363814351a73164316310) = box249_gram131_run32 :=
  run_from_eq (encodedSigns sides) 32 19 0x7041703140313170713073a4715440737082873175317540731043a6819573a4715491739853915380537062534150417631753164314031731043a673a471549173706263817631753164316031759043a673a4739490838153805363814351a73164316310 box249_gram131_run0_eq (box249_gram131_run32_eq)

def box249_gram131 : Tree 12 := .close 51 0x7041703140313170713073a4715440737082873175317540731043a6819573a4715491739853915380537062534150417631753164314031731043a673a471549173706263817631753164316031759043a673a4739490838153805363814351a73164316310
private theorem box249_gram131_checked : box249_gram131.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram129_right = true :=
  Tree.checkToFrom_close_eq box249_gram131_run (by decide +kernel)

def box249_gram129 : Tree 12 := .split 20 0x43a673a4a731643143a673a463816431a750631043a68095a9857394985381536053435165315031 1 3 (82051364016950) box249_gram130 box249_gram131
private theorem box249_gram129_checked : box249_gram129.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram113_right = true :=
  Tree.checkToFrom_split_eq box249_gram129_run box249_gram129_left_eq box249_gram129_right_eq box249_gram130_checked box249_gram131_checked

def box249_gram113 : Tree 12 := .split 1 0x6310 3 5 (-82535877613766) box249_gram114 box249_gram129
theorem box249_gram113_checked : box249_gram113.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram112_left = true :=
  Tree.checkToFrom_split_eq box249_gram113_run box249_gram113_left_eq box249_gram113_right_eq box249_gram114_checked box249_gram129_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768

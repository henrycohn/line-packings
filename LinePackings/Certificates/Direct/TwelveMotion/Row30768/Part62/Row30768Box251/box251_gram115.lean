module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box251.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box251.Bounds

/-! # Motion replay on coherence interval 251
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box251_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram114_left.bind (run (encodedSigns sides) 1 0x6310))).map Grid.toRows)
private def box251_gram115_run0 : Option (Grid 12) := box251_gram115_run0Rows.map Grid.ofRows
private theorem box251_gram115_run0_eq : (box251_gram114_left.bind (run (encodedSigns sides) 1 0x6310)) = box251_gram115_run0 := by decide +kernel

private theorem box251_gram115_run : box251_gram114_left.bind (run (encodedSigns sides) 1 0x6310) = box251_gram115_run0 :=
  box251_gram115_run0_eq

private def box251_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram115_run0 0 0 3 5 (-82542061198670) false).map Grid.toRows)
private def box251_gram115_left : Option (Grid 12) := box251_gram115_leftRows.map Grid.ofRows
private theorem box251_gram115_left_eq : splitChild? (encodedSigns sides) box251_gram115_run0 0 0 3 5 (-82542061198670) false = box251_gram115_left := by decide +kernel

private def box251_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram115_run0 0 0 3 5 (-82542061198670) true).map Grid.toRows)
private def box251_gram115_right : Option (Grid 12) := box251_gram115_rightRows.map Grid.ofRows
private theorem box251_gram115_right_eq : splitChild? (encodedSigns sides) box251_gram115_run0 0 0 3 5 (-82542061198670) true = box251_gram115_right := by decide +kernel

private def box251_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram115_left.bind (run (encodedSigns sides) 1 0x8095))).map Grid.toRows)
private def box251_gram116_run0 : Option (Grid 12) := box251_gram116_run0Rows.map Grid.ofRows
private theorem box251_gram116_run0_eq : (box251_gram115_left.bind (run (encodedSigns sides) 1 0x8095)) = box251_gram116_run0 := by decide +kernel

private theorem box251_gram116_run : box251_gram115_left.bind (run (encodedSigns sides) 1 0x8095) = box251_gram116_run0 :=
  box251_gram116_run0_eq

private def box251_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram116_run0 0 0 1 3 (82107030085902) false).map Grid.toRows)
private def box251_gram116_left : Option (Grid 12) := box251_gram116_leftRows.map Grid.ofRows
private theorem box251_gram116_left_eq : splitChild? (encodedSigns sides) box251_gram116_run0 0 0 1 3 (82107030085902) false = box251_gram116_left := by decide +kernel

private def box251_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram116_run0 0 0 1 3 (82107030085902) true).map Grid.toRows)
private def box251_gram116_right : Option (Grid 12) := box251_gram116_rightRows.map Grid.ofRows
private theorem box251_gram116_right_eq : splitChild? (encodedSigns sides) box251_gram116_run0 0 0 1 3 (82107030085902) true = box251_gram116_right := by decide +kernel

private def box251_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram116_left.bind (run (encodedSigns sides) 11 0xa731a98573a4a7316310739491836043435140317310))).map Grid.toRows)
private def box251_gram117_run0 : Option (Grid 12) := box251_gram117_run0Rows.map Grid.ofRows
private theorem box251_gram117_run0_eq : (box251_gram116_left.bind (run (encodedSigns sides) 11 0xa731a98573a4a7316310739491836043435140317310)) = box251_gram117_run0 := by decide +kernel

private theorem box251_gram117_run : box251_gram116_left.bind (run (encodedSigns sides) 11 0xa731a98573a4a7316310739491836043435140317310) = box251_gram117_run0 :=
  box251_gram117_run0_eq

private def box251_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram117_run0 0 0 3 5 (-91259296205418) false).map Grid.toRows)
private def box251_gram117_left : Option (Grid 12) := box251_gram117_leftRows.map Grid.ofRows
private theorem box251_gram117_left_eq : splitChild? (encodedSigns sides) box251_gram117_run0 0 0 3 5 (-91259296205418) false = box251_gram117_left := by decide +kernel

private def box251_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram117_run0 0 0 3 5 (-91259296205418) true).map Grid.toRows)
private def box251_gram117_right : Option (Grid 12) := box251_gram117_rightRows.map Grid.ofRows
private theorem box251_gram117_right_eq : splitChild? (encodedSigns sides) box251_gram117_run0 0 0 3 5 (-91259296205418) true = box251_gram117_right := by decide +kernel

private def box251_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram117_left.bind (run (encodedSigns sides) 19 0x715475907082873171547590b89370828731b3a5819573a490839853a1539153805343515031))).map Grid.toRows)
private def box251_gram118_run0 : Option (Grid 12) := box251_gram118_run0Rows.map Grid.ofRows
private theorem box251_gram118_run0_eq : (box251_gram117_left.bind (run (encodedSigns sides) 19 0x715475907082873171547590b89370828731b3a5819573a490839853a1539153805343515031)) = box251_gram118_run0 := by decide +kernel

private theorem box251_gram118_run : box251_gram117_left.bind (run (encodedSigns sides) 19 0x715475907082873171547590b89370828731b3a5819573a490839853a1539153805343515031) = box251_gram118_run0 :=
  box251_gram118_run0_eq

private def box251_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram118_run0 0 0 1 3 (76920192193130) false).map Grid.toRows)
private def box251_gram118_left : Option (Grid 12) := box251_gram118_leftRows.map Grid.ofRows
private theorem box251_gram118_left_eq : splitChild? (encodedSigns sides) box251_gram118_run0 0 0 1 3 (76920192193130) false = box251_gram118_left := by decide +kernel

private def box251_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram118_run0 0 0 1 3 (76920192193130) true).map Grid.toRows)
private def box251_gram118_right : Option (Grid 12) := box251_gram118_rightRows.map Grid.ofRows
private theorem box251_gram118_right_eq : splitChild? (encodedSigns sides) box251_gram118_run0 0 0 1 3 (76920192193130) true = box251_gram118_right := by decide +kernel

private def box251_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram118_left.bind (run (encodedSigns sides) 32 0xb197b1868195715497a3b89391738672b37187317631759075407310b3a9a9b7b1867154a95370828672b891873176317590a750975075407310b186a574715470828672b8916381a73187317631a03180314031759075407310b1a8819573a490839153a14370824351a7318731803150314031))).map Grid.toRows)
private def box251_gram119_run0 : Option (Grid 12) := box251_gram119_run0Rows.map Grid.ofRows
private theorem box251_gram119_run0_eq : (box251_gram118_left.bind (run (encodedSigns sides) 32 0xb197b1868195715497a3b89391738672b37187317631759075407310b3a9a9b7b1867154a95370828672b891873176317590a750975075407310b186a574715470828672b8916381a73187317631a03180314031759075407310b1a8819573a490839153a14370824351a7318731803150314031)) = box251_gram119_run0 := by decide +kernel

private def box251_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram119_run0.bind (run (encodedSigns sides) 26 0xb197b1868195715497a3b89391738672b37187317631759075407310b3a9a9b7b1867154a95370828672b891873176317590a750))).map Grid.toRows)
private def box251_gram119_run32 : Option (Grid 12) := box251_gram119_run32Rows.map Grid.ofRows
private theorem box251_gram119_run32_eq : (box251_gram119_run0.bind (run (encodedSigns sides) 26 0xb197b1868195715497a3b89391738672b37187317631759075407310b3a9a9b7b1867154a95370828672b891873176317590a750)) = box251_gram119_run32 := by decide +kernel

private theorem box251_gram119_run : box251_gram118_left.bind (run (encodedSigns sides) 58 0xb197b1868195715497a3b89391738672b37187317631759075407310b3a9a9b7b1867154a95370828672b891873176317590a750975075407310b186a574715470828672b8916381a73187317631a03180314031759075407310b1a8819573a490839153a14370824351a7318731803150314031) = box251_gram119_run32 :=
  run_from_eq (encodedSigns sides) 32 26 0xb197b1868195715497a3b89391738672b37187317631759075407310b3a9a9b7b1867154a95370828672b891873176317590a750975075407310b186a574715470828672b8916381a73187317631a03180314031759075407310b1a8819573a490839153a14370824351a7318731803150314031 box251_gram119_run0_eq (box251_gram119_run32_eq)

def box251_gram119 : Tree 12 := .close 58 0xb197b1868195715497a3b89391738672b37187317631759075407310b3a9a9b7b1867154a95370828672b891873176317590a750975075407310b186a574715470828672b8916381a73187317631a03180314031759075407310b1a8819573a490839153a14370824351a7318731803150314031
private theorem box251_gram119_checked : box251_gram119.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram118_left = true :=
  Tree.checkToFrom_close_eq box251_gram119_run (by decide +kernel)

private def box251_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram118_right.bind (run (encodedSigns sides) 32 0x704170313170713073bab3a9a9b77154a953708287317590a75097507540a5747154a0437082a73187314031759075407310819573a491538053a14370824351a7318731803150314031))).map Grid.toRows)
private def box251_gram120_run0 : Option (Grid 12) := box251_gram120_run0Rows.map Grid.ofRows
private theorem box251_gram120_run0_eq : (box251_gram118_right.bind (run (encodedSigns sides) 32 0x704170313170713073bab3a9a9b77154a953708287317590a75097507540a5747154a0437082a73187314031759075407310819573a491538053a14370824351a7318731803150314031)) = box251_gram120_run0 := by decide +kernel

private def box251_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram120_run0.bind (run (encodedSigns sides) 5 0x704170313170713073ba))).map Grid.toRows)
private def box251_gram120_run32 : Option (Grid 12) := box251_gram120_run32Rows.map Grid.ofRows
private theorem box251_gram120_run32_eq : (box251_gram120_run0.bind (run (encodedSigns sides) 5 0x704170313170713073ba)) = box251_gram120_run32 := by decide +kernel

private theorem box251_gram120_run : box251_gram118_right.bind (run (encodedSigns sides) 37 0x704170313170713073bab3a9a9b77154a953708287317590a75097507540a5747154a0437082a73187314031759075407310819573a491538053a14370824351a7318731803150314031) = box251_gram120_run32 :=
  run_from_eq (encodedSigns sides) 32 5 0x704170313170713073bab3a9a9b77154a953708287317590a75097507540a5747154a0437082a73187314031759075407310819573a491538053a14370824351a7318731803150314031 box251_gram120_run0_eq (box251_gram120_run32_eq)

def box251_gram120 : Tree 12 := .close 37 0x704170313170713073bab3a9a9b77154a953708287317590a75097507540a5747154a0437082a73187314031759075407310819573a491538053a14370824351a7318731803150314031
private theorem box251_gram120_checked : box251_gram120.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram118_right = true :=
  Tree.checkToFrom_close_eq box251_gram120_run (by decide +kernel)

def box251_gram118 : Tree 12 := .split 19 0x715475907082873171547590b89370828731b3a5819573a490839853a1539153805343515031 1 3 (76920192193130) box251_gram119 box251_gram120
private theorem box251_gram118_checked : box251_gram118.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram117_left = true :=
  Tree.checkToFrom_split_eq box251_gram118_run box251_gram118_left_eq box251_gram118_right_eq box251_gram119_checked box251_gram120_checked

private def box251_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram117_right.bind (run (encodedSigns sides) 17 0x43a671547531643173a46031a75043a673946381643175908153a053905343515031))).map Grid.toRows)
private def box251_gram121_run0 : Option (Grid 12) := box251_gram121_run0Rows.map Grid.ofRows
private theorem box251_gram121_run0_eq : (box251_gram117_right.bind (run (encodedSigns sides) 17 0x43a671547531643173a46031a75043a673946381643175908153a053905343515031)) = box251_gram121_run0 := by decide +kernel

private theorem box251_gram121_run : box251_gram117_right.bind (run (encodedSigns sides) 17 0x43a671547531643173a46031a75043a673946381643175908153a053905343515031) = box251_gram121_run0 :=
  box251_gram121_run0_eq

private def box251_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram121_run0 0 0 1 3 (76920192193130) false).map Grid.toRows)
private def box251_gram121_left : Option (Grid 12) := box251_gram121_leftRows.map Grid.ofRows
private theorem box251_gram121_left_eq : splitChild? (encodedSigns sides) box251_gram121_run0 0 0 1 3 (76920192193130) false = box251_gram121_left := by decide +kernel

private def box251_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram121_run0 0 0 1 3 (76920192193130) true).map Grid.toRows)
private def box251_gram121_right : Option (Grid 12) := box251_gram121_rightRows.map Grid.ofRows
private theorem box251_gram121_right_eq : splitChild? (encodedSigns sides) box251_gram121_run0 0 0 1 3 (76920192193130) true = box251_gram121_right := by decide +kernel

private def box251_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram121_left.bind (run (encodedSigns sides) 27 0x743143707130731073a47154708287317531803140317540731043a673a4715481538053708243518731753164318031503140316310))).map Grid.toRows)
private def box251_gram122_run0 : Option (Grid 12) := box251_gram122_run0Rows.map Grid.ofRows
private theorem box251_gram122_run0_eq : (box251_gram121_left.bind (run (encodedSigns sides) 27 0x743143707130731073a47154708287317531803140317540731043a673a4715481538053708243518731753164318031503140316310)) = box251_gram122_run0 := by decide +kernel

private theorem box251_gram122_run : box251_gram121_left.bind (run (encodedSigns sides) 27 0x743143707130731073a47154708287317531803140317540731043a673a4715481538053708243518731753164318031503140316310) = box251_gram122_run0 :=
  box251_gram122_run0_eq

def box251_gram122 : Tree 12 := .close 27 0x743143707130731073a47154708287317531803140317540731043a673a4715481538053708243518731753164318031503140316310
private theorem box251_gram122_checked : box251_gram122.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram121_left = true :=
  Tree.checkToFrom_close_eq box251_gram122_run (by decide +kernel)

private def box251_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram121_right.bind (run (encodedSigns sides) 21 0x743143707130731073a47143708287314031731043a673a4815380537082435187316431803150316310))).map Grid.toRows)
private def box251_gram123_run0 : Option (Grid 12) := box251_gram123_run0Rows.map Grid.ofRows
private theorem box251_gram123_run0_eq : (box251_gram121_right.bind (run (encodedSigns sides) 21 0x743143707130731073a47143708287314031731043a673a4815380537082435187316431803150316310)) = box251_gram123_run0 := by decide +kernel

private theorem box251_gram123_run : box251_gram121_right.bind (run (encodedSigns sides) 21 0x743143707130731073a47143708287314031731043a673a4815380537082435187316431803150316310) = box251_gram123_run0 :=
  box251_gram123_run0_eq

def box251_gram123 : Tree 12 := .close 21 0x743143707130731073a47143708287314031731043a673a4815380537082435187316431803150316310
private theorem box251_gram123_checked : box251_gram123.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram121_right = true :=
  Tree.checkToFrom_close_eq box251_gram123_run (by decide +kernel)

def box251_gram121 : Tree 12 := .split 17 0x43a671547531643173a46031a75043a673946381643175908153a053905343515031 1 3 (76920192193130) box251_gram122 box251_gram123
private theorem box251_gram121_checked : box251_gram121.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram117_right = true :=
  Tree.checkToFrom_split_eq box251_gram121_run box251_gram121_left_eq box251_gram121_right_eq box251_gram122_checked box251_gram123_checked

def box251_gram117 : Tree 12 := .split 11 0xa731a98573a4a7316310739491836043435140317310 3 5 (-91259296205418) box251_gram118 box251_gram121
private theorem box251_gram117_checked : box251_gram117.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram116_left = true :=
  Tree.checkToFrom_split_eq box251_gram117_run box251_gram117_left_eq box251_gram117_right_eq box251_gram118_checked box251_gram121_checked

private def box251_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram116_right.bind (run (encodedSigns sides) 11 0xa750a9859183a8638163a0316310a153503160212130))).map Grid.toRows)
private def box251_gram124_run0 : Option (Grid 12) := box251_gram124_run0Rows.map Grid.ofRows
private theorem box251_gram124_run0_eq : (box251_gram116_right.bind (run (encodedSigns sides) 11 0xa750a9859183a8638163a0316310a153503160212130)) = box251_gram124_run0 := by decide +kernel

private theorem box251_gram124_run : box251_gram116_right.bind (run (encodedSigns sides) 11 0xa750a9859183a8638163a0316310a153503160212130) = box251_gram124_run0 :=
  box251_gram124_run0_eq

private def box251_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram124_run0 0 0 3 5 (-91259296205418) false).map Grid.toRows)
private def box251_gram124_left : Option (Grid 12) := box251_gram124_leftRows.map Grid.ofRows
private theorem box251_gram124_left_eq : splitChild? (encodedSigns sides) box251_gram124_run0 0 0 3 5 (-91259296205418) false = box251_gram124_left := by decide +kernel

private def box251_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram124_run0 0 0 3 5 (-91259296205418) true).map Grid.toRows)
private def box251_gram124_right : Option (Grid 12) := box251_gram124_rightRows.map Grid.ofRows
private theorem box251_gram124_right_eq : splitChild? (encodedSigns sides) box251_gram124_run0 0 0 3 5 (-91259296205418) true = box251_gram124_right := by decide +kernel

private def box251_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram124_left.bind (run (encodedSigns sides) 32 0x71547062763175907540731065a84097715470627631759094507350754073107154706276317590735075407310715470627631759073507540731071547062763175907540731070627631735073107154a89370826031403187907590754043a6b1969683708263814031879091839083a953985391538153805343515031))).map Grid.toRows)
private def box251_gram125_run0 : Option (Grid 12) := box251_gram125_run0Rows.map Grid.ofRows
private theorem box251_gram125_run0_eq : (box251_gram124_left.bind (run (encodedSigns sides) 32 0x71547062763175907540731065a84097715470627631759094507350754073107154706276317590735075407310715470627631759073507540731071547062763175907540731070627631735073107154a89370826031403187907590754043a6b1969683708263814031879091839083a953985391538153805343515031)) = box251_gram125_run0 := by decide +kernel

private def box251_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram125_run0.bind (run (encodedSigns sides) 32 0x71547062763175907540731065a84097715470627631759094507350754073107154706276317590735075407310715470627631759073507540731071547062))).map Grid.toRows)
private def box251_gram125_run32 : Option (Grid 12) := box251_gram125_run32Rows.map Grid.ofRows
private theorem box251_gram125_run32_eq : (box251_gram125_run0.bind (run (encodedSigns sides) 32 0x71547062763175907540731065a84097715470627631759094507350754073107154706276317590735075407310715470627631759073507540731071547062)) = box251_gram125_run32 := by decide +kernel

private theorem box251_gram125_run : box251_gram124_left.bind (run (encodedSigns sides) 64 0x71547062763175907540731065a84097715470627631759094507350754073107154706276317590735075407310715470627631759073507540731071547062763175907540731070627631735073107154a89370826031403187907590754043a6b1969683708263814031879091839083a953985391538153805343515031) = box251_gram125_run32 :=
  run_from_eq (encodedSigns sides) 32 32 0x71547062763175907540731065a84097715470627631759094507350754073107154706276317590735075407310715470627631759073507540731071547062763175907540731070627631735073107154a89370826031403187907590754043a6b1969683708263814031879091839083a953985391538153805343515031 box251_gram125_run0_eq (box251_gram125_run32_eq)

private def box251_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram125_run32 0 0 1 3 (87293867978674) false).map Grid.toRows)
private def box251_gram125_left : Option (Grid 12) := box251_gram125_leftRows.map Grid.ofRows
private theorem box251_gram125_left_eq : splitChild? (encodedSigns sides) box251_gram125_run32 0 0 1 3 (87293867978674) false = box251_gram125_left := by decide +kernel

private def box251_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram125_run32 0 0 1 3 (87293867978674) true).map Grid.toRows)
private def box251_gram125_right : Option (Grid 12) := box251_gram125_rightRows.map Grid.ofRows
private theorem box251_gram125_right_eq : splitChild? (encodedSigns sides) box251_gram125_run32 0 0 1 3 (87293867978674) true = box251_gram125_right := by decide +kernel

private def box251_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram125_left.bind (run (encodedSigns sides) 32 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b8916381b871763140317590975094507540731073a47154908391538153805370624351a731863176315031403175907350754073106310))).map Grid.toRows)
private def box251_gram126_run0 : Option (Grid 12) := box251_gram126_run0Rows.map Grid.ofRows
private theorem box251_gram126_run0_eq : (box251_gram125_left.bind (run (encodedSigns sides) 32 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b8916381b871763140317590975094507540731073a47154908391538153805370624351a731863176315031403175907350754073106310)) = box251_gram126_run0 := by decide +kernel

private def box251_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram126_run0.bind (run (encodedSigns sides) 14 0x91b7b186819571548672b8917631759091709750754073104097b186))).map Grid.toRows)
private def box251_gram126_run32 : Option (Grid 12) := box251_gram126_run32Rows.map Grid.ofRows
private theorem box251_gram126_run32_eq : (box251_gram126_run0.bind (run (encodedSigns sides) 14 0x91b7b186819571548672b8917631759091709750754073104097b186)) = box251_gram126_run32 := by decide +kernel

private theorem box251_gram126_run : box251_gram125_left.bind (run (encodedSigns sides) 46 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b8916381b871763140317590975094507540731073a47154908391538153805370624351a731863176315031403175907350754073106310) = box251_gram126_run32 :=
  run_from_eq (encodedSigns sides) 32 14 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b8916381b871763140317590975094507540731073a47154908391538153805370624351a731863176315031403175907350754073106310 box251_gram126_run0_eq (box251_gram126_run32_eq)

def box251_gram126 : Tree 12 := .close 46 0x91b7b186819571548672b8917631759091709750754073104097b1867154705487937062b8916381b871763140317590975094507540731073a47154908391538153805370624351a731863176315031403175907350754073106310
private theorem box251_gram126_checked : box251_gram126.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram125_left = true :=
  Tree.checkToFrom_close_eq box251_gram126_run (by decide +kernel)

private def box251_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram125_right.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b77154a793a95370828791a541759091709750754073104097a186948571a4739490838463a153915380537062638164514351a73186317631653150314031735073106310))).map Grid.toRows)
private def box251_gram127_run0 : Option (Grid 12) := box251_gram127_run0Rows.map Grid.ofRows
private theorem box251_gram127_run0_eq : (box251_gram125_right.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b77154a793a95370828791a541759091709750754073104097a186948571a4739490838463a153915380537062638164514351a73186317631653150314031735073106310)) = box251_gram127_run0 := by decide +kernel

private def box251_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram127_run0.bind (run (encodedSigns sides) 6 0x731073bab3a9a9b77154a793))).map Grid.toRows)
private def box251_gram127_run32 : Option (Grid 12) := box251_gram127_run32Rows.map Grid.ofRows
private theorem box251_gram127_run32_eq : (box251_gram127_run0.bind (run (encodedSigns sides) 6 0x731073bab3a9a9b77154a793)) = box251_gram127_run32 := by decide +kernel

private theorem box251_gram127_run : box251_gram125_right.bind (run (encodedSigns sides) 38 0x731073bab3a9a9b77154a793a95370828791a541759091709750754073104097a186948571a4739490838463a153915380537062638164514351a73186317631653150314031735073106310) = box251_gram127_run32 :=
  run_from_eq (encodedSigns sides) 32 6 0x731073bab3a9a9b77154a793a95370828791a541759091709750754073104097a186948571a4739490838463a153915380537062638164514351a73186317631653150314031735073106310 box251_gram127_run0_eq (box251_gram127_run32_eq)

def box251_gram127 : Tree 12 := .close 38 0x731073bab3a9a9b77154a793a95370828791a541759091709750754073104097a186948571a4739490838463a153915380537062638164514351a73186317631653150314031735073106310
private theorem box251_gram127_checked : box251_gram127.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram125_right = true :=
  Tree.checkToFrom_close_eq box251_gram127_run (by decide +kernel)

def box251_gram125 : Tree 12 := .split 64 0x71547062763175907540731065a84097715470627631759094507350754073107154706276317590735075407310715470627631759073507540731071547062763175907540731070627631735073107154a89370826031403187907590754043a6b1969683708263814031879091839083a953985391538153805343515031 1 3 (87293867978674) box251_gram126 box251_gram127
private theorem box251_gram125_checked : box251_gram125.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram124_left = true :=
  Tree.checkToFrom_split_eq box251_gram125_run box251_gram125_left_eq box251_gram125_right_eq box251_gram126_checked box251_gram127_checked

private def box251_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram124_right.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731071547062763175907540731071547062763175907540715470627631759075407310706276317310706276317310719470627631603194506381403173a473949083985391538153a0538053a14343515031))).map Grid.toRows)
private def box251_gram128_run0 : Option (Grid 12) := box251_gram128_run0Rows.map Grid.ofRows
private theorem box251_gram128_run0_eq : (box251_gram124_right.bind (run (encodedSigns sides) 32 0x71547062763175907540731071547062763175907540731071547062763175907540731071547062763175907540731071547062763175907540715470627631759075407310706276317310706276317310719470627631603194506381403173a473949083985391538153a0538053a14343515031)) = box251_gram128_run0 := by decide +kernel

private def box251_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram128_run0.bind (run (encodedSigns sides) 27 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631759075407310715470627631))).map Grid.toRows)
private def box251_gram128_run32 : Option (Grid 12) := box251_gram128_run32Rows.map Grid.ofRows
private theorem box251_gram128_run32_eq : (box251_gram128_run0.bind (run (encodedSigns sides) 27 0x715470627631759075407310715470627631759075407310715470627631759075407310715470627631759075407310715470627631)) = box251_gram128_run32 := by decide +kernel

private theorem box251_gram128_run : box251_gram124_right.bind (run (encodedSigns sides) 59 0x71547062763175907540731071547062763175907540731071547062763175907540731071547062763175907540731071547062763175907540715470627631759075407310706276317310706276317310719470627631603194506381403173a473949083985391538153a0538053a14343515031) = box251_gram128_run32 :=
  run_from_eq (encodedSigns sides) 32 27 0x71547062763175907540731071547062763175907540731071547062763175907540731071547062763175907540731071547062763175907540715470627631759075407310706276317310706276317310719470627631603194506381403173a473949083985391538153a0538053a14343515031 box251_gram128_run0_eq (box251_gram128_run32_eq)

private def box251_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram128_run32 0 0 1 3 (87293867978674) false).map Grid.toRows)
private def box251_gram128_left : Option (Grid 12) := box251_gram128_leftRows.map Grid.ofRows
private theorem box251_gram128_left_eq : splitChild? (encodedSigns sides) box251_gram128_run32 0 0 1 3 (87293867978674) false = box251_gram128_left := by decide +kernel

private def box251_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram128_run32 0 0 1 3 (87293867978674) true).map Grid.toRows)
private def box251_gram128_right : Option (Grid 12) := box251_gram128_rightRows.map Grid.ofRows
private theorem box251_gram128_right_eq : splitChild? (encodedSigns sides) box251_gram128_run32 0 0 1 3 (87293867978674) true = box251_gram128_right := by decide +kernel

private def box251_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram128_left.bind (run (encodedSigns sides) 23 0x704170314031713073a471547082873175317350754043a673a48153805370624351a73176316431503140316310))).map Grid.toRows)
private def box251_gram129_run0 : Option (Grid 12) := box251_gram129_run0Rows.map Grid.ofRows
private theorem box251_gram129_run0_eq : (box251_gram128_left.bind (run (encodedSigns sides) 23 0x704170314031713073a471547082873175317350754043a673a48153805370624351a73176316431503140316310)) = box251_gram129_run0 := by decide +kernel

private theorem box251_gram129_run : box251_gram128_left.bind (run (encodedSigns sides) 23 0x704170314031713073a471547082873175317350754043a673a48153805370624351a73176316431503140316310) = box251_gram129_run0 :=
  box251_gram129_run0_eq

def box251_gram129 : Tree 12 := .close 23 0x704170314031713073a471547082873175317350754043a673a48153805370624351a73176316431503140316310
private theorem box251_gram129_checked : box251_gram129.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram128_left = true :=
  Tree.checkToFrom_close_eq box251_gram129_run (by decide +kernel)

private def box251_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram128_right.bind (run (encodedSigns sides) 26 0x74a3a793a953a5417341a13071307310a0747154708287314031754073a471a4a15381538053a1434351a73150314031a1307310))).map Grid.toRows)
private def box251_gram130_run0 : Option (Grid 12) := box251_gram130_run0Rows.map Grid.ofRows
private theorem box251_gram130_run0_eq : (box251_gram128_right.bind (run (encodedSigns sides) 26 0x74a3a793a953a5417341a13071307310a0747154708287314031754073a471a4a15381538053a1434351a73150314031a1307310)) = box251_gram130_run0 := by decide +kernel

private theorem box251_gram130_run : box251_gram128_right.bind (run (encodedSigns sides) 26 0x74a3a793a953a5417341a13071307310a0747154708287314031754073a471a4a15381538053a1434351a73150314031a1307310) = box251_gram130_run0 :=
  box251_gram130_run0_eq

def box251_gram130 : Tree 12 := .close 26 0x74a3a793a953a5417341a13071307310a0747154708287314031754073a471a4a15381538053a1434351a73150314031a1307310
private theorem box251_gram130_checked : box251_gram130.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram128_right = true :=
  Tree.checkToFrom_close_eq box251_gram130_run (by decide +kernel)

def box251_gram128 : Tree 12 := .split 59 0x71547062763175907540731071547062763175907540731071547062763175907540731071547062763175907540731071547062763175907540715470627631759075407310706276317310706276317310719470627631603194506381403173a473949083985391538153a0538053a14343515031 1 3 (87293867978674) box251_gram129 box251_gram130
private theorem box251_gram128_checked : box251_gram128.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram124_right = true :=
  Tree.checkToFrom_split_eq box251_gram128_run box251_gram128_left_eq box251_gram128_right_eq box251_gram129_checked box251_gram130_checked

def box251_gram124 : Tree 12 := .split 11 0xa750a9859183a8638163a0316310a153503160212130 3 5 (-91259296205418) box251_gram125 box251_gram128
private theorem box251_gram124_checked : box251_gram124.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram116_right = true :=
  Tree.checkToFrom_split_eq box251_gram124_run box251_gram124_left_eq box251_gram124_right_eq box251_gram125_checked box251_gram128_checked

def box251_gram116 : Tree 12 := .split 1 0x8095 1 3 (82107030085902) box251_gram117 box251_gram124
private theorem box251_gram116_checked : box251_gram116.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram115_left = true :=
  Tree.checkToFrom_split_eq box251_gram116_run box251_gram116_left_eq box251_gram116_right_eq box251_gram117_checked box251_gram124_checked

private def box251_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram115_right.bind (run (encodedSigns sides) 20 0x43a673a4643143a6643143a6638164317590a7506310809573948153a05390536053435165315031))).map Grid.toRows)
private def box251_gram131_run0 : Option (Grid 12) := box251_gram131_run0Rows.map Grid.ofRows
private theorem box251_gram131_run0_eq : (box251_gram115_right.bind (run (encodedSigns sides) 20 0x43a673a4643143a6643143a6638164317590a7506310809573948153a05390536053435165315031)) = box251_gram131_run0 := by decide +kernel

private theorem box251_gram131_run : box251_gram115_right.bind (run (encodedSigns sides) 20 0x43a673a4643143a6643143a6638164317590a7506310809573948153a05390536053435165315031) = box251_gram131_run0 :=
  box251_gram131_run0_eq

private def box251_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram131_run0 0 0 1 3 (82107030085902) false).map Grid.toRows)
private def box251_gram131_left : Option (Grid 12) := box251_gram131_leftRows.map Grid.ofRows
private theorem box251_gram131_left_eq : splitChild? (encodedSigns sides) box251_gram131_run0 0 0 1 3 (82107030085902) false = box251_gram131_left := by decide +kernel

private def box251_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram131_run0 0 0 1 3 (82107030085902) true).map Grid.toRows)
private def box251_gram131_right : Option (Grid 12) := box251_gram131_rightRows.map Grid.ofRows
private theorem box251_gram131_right_eq : splitChild? (encodedSigns sides) box251_gram131_run0 0 0 1 3 (82107030085902) true = box251_gram131_right := by decide +kernel

private def box251_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram131_left.bind (run (encodedSigns sides) 32 0xa9b69683a953a6438672534187317631643176ba43a68195a98573a463a4a5747154879398539153a6435341a731763175316431759043a673a463a47394715490839173a1638053a1434351753164316310))).map Grid.toRows)
private def box251_gram132_run0 : Option (Grid 12) := box251_gram132_run0Rows.map Grid.ofRows
private theorem box251_gram132_run0_eq : (box251_gram131_left.bind (run (encodedSigns sides) 32 0xa9b69683a953a6438672534187317631643176ba43a68195a98573a463a4a5747154879398539153a6435341a731763175316431759043a673a463a47394715490839173a1638053a1434351753164316310)) = box251_gram132_run0 := by decide +kernel

private def box251_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram132_run0.bind (run (encodedSigns sides) 9 0xa9b69683a953a64386725341873176316431))).map Grid.toRows)
private def box251_gram132_run32 : Option (Grid 12) := box251_gram132_run32Rows.map Grid.ofRows
private theorem box251_gram132_run32_eq : (box251_gram132_run0.bind (run (encodedSigns sides) 9 0xa9b69683a953a64386725341873176316431)) = box251_gram132_run32 := by decide +kernel

private theorem box251_gram132_run : box251_gram131_left.bind (run (encodedSigns sides) 41 0xa9b69683a953a6438672534187317631643176ba43a68195a98573a463a4a5747154879398539153a6435341a731763175316431759043a673a463a47394715490839173a1638053a1434351753164316310) = box251_gram132_run32 :=
  run_from_eq (encodedSigns sides) 32 9 0xa9b69683a953a6438672534187317631643176ba43a68195a98573a463a4a5747154879398539153a6435341a731763175316431759043a673a463a47394715490839173a1638053a1434351753164316310 box251_gram132_run0_eq (box251_gram132_run32_eq)

def box251_gram132 : Tree 12 := .close 41 0xa9b69683a953a6438672534187317631643176ba43a68195a98573a463a4a5747154879398539153a6435341a731763175316431759043a673a463a47394715490839173a1638053a1434351753164316310
private theorem box251_gram132_checked : box251_gram132.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram131_left = true :=
  Tree.checkToFrom_close_eq box251_gram132_run (by decide +kernel)

private def box251_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram131_right.bind (run (encodedSigns sides) 32 0x73417130731073a47154708287317531754043a6819573a47154917398539153805370625341504176317531643140317540731043a673a4715491737062638176317531643160314031759043a673a47394715490838153805363814351753164316310))).map Grid.toRows)
private def box251_gram133_run0 : Option (Grid 12) := box251_gram133_run0Rows.map Grid.ofRows
private theorem box251_gram133_run0_eq : (box251_gram131_right.bind (run (encodedSigns sides) 32 0x73417130731073a47154708287317531754043a6819573a47154917398539153805370625341504176317531643140317540731043a673a4715491737062638176317531643160314031759043a673a47394715490838153805363814351753164316310)) = box251_gram133_run0 := by decide +kernel

private def box251_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram133_run0.bind (run (encodedSigns sides) 18 0x73417130731073a47154708287317531754043a6819573a4715491739853915380537062))).map Grid.toRows)
private def box251_gram133_run32 : Option (Grid 12) := box251_gram133_run32Rows.map Grid.ofRows
private theorem box251_gram133_run32_eq : (box251_gram133_run0.bind (run (encodedSigns sides) 18 0x73417130731073a47154708287317531754043a6819573a4715491739853915380537062)) = box251_gram133_run32 := by decide +kernel

private theorem box251_gram133_run : box251_gram131_right.bind (run (encodedSigns sides) 50 0x73417130731073a47154708287317531754043a6819573a47154917398539153805370625341504176317531643140317540731043a673a4715491737062638176317531643160314031759043a673a47394715490838153805363814351753164316310) = box251_gram133_run32 :=
  run_from_eq (encodedSigns sides) 32 18 0x73417130731073a47154708287317531754043a6819573a47154917398539153805370625341504176317531643140317540731043a673a4715491737062638176317531643160314031759043a673a47394715490838153805363814351753164316310 box251_gram133_run0_eq (box251_gram133_run32_eq)

def box251_gram133 : Tree 12 := .close 50 0x73417130731073a47154708287317531754043a6819573a47154917398539153805370625341504176317531643140317540731043a673a4715491737062638176317531643160314031759043a673a47394715490838153805363814351753164316310
private theorem box251_gram133_checked : box251_gram133.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram131_right = true :=
  Tree.checkToFrom_close_eq box251_gram133_run (by decide +kernel)

def box251_gram131 : Tree 12 := .split 20 0x43a673a4643143a6643143a6638164317590a7506310809573948153a05390536053435165315031 1 3 (82107030085902) box251_gram132 box251_gram133
private theorem box251_gram131_checked : box251_gram131.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram115_right = true :=
  Tree.checkToFrom_split_eq box251_gram131_run box251_gram131_left_eq box251_gram131_right_eq box251_gram132_checked box251_gram133_checked

def box251_gram115 : Tree 12 := .split 1 0x6310 3 5 (-82542061198670) box251_gram116 box251_gram131
theorem box251_gram115_checked : box251_gram115.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram114_left = true :=
  Tree.checkToFrom_split_eq box251_gram115_run box251_gram115_left_eq box251_gram115_right_eq box251_gram116_checked box251_gram131_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768

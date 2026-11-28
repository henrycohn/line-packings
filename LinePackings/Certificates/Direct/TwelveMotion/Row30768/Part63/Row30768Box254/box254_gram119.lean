module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box254.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box254.Bounds

/-! # Motion replay on coherence interval 254
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box254_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram118_left.bind (run (encodedSigns sides) 1 0x6310))).map Grid.toRows)
private def box254_gram119_run0 : Option (Grid 12) := box254_gram119_run0Rows.map Grid.ofRows
private theorem box254_gram119_run0_eq : (box254_gram118_left.bind (run (encodedSigns sides) 1 0x6310)) = box254_gram119_run0 := by decide +kernel

private theorem box254_gram119_run : box254_gram118_left.bind (run (encodedSigns sides) 1 0x6310) = box254_gram119_run0 :=
  box254_gram119_run0_eq

private def box254_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram119_run0 0 0 3 5 (-82551248482274) false).map Grid.toRows)
private def box254_gram119_left : Option (Grid 12) := box254_gram119_leftRows.map Grid.ofRows
private theorem box254_gram119_left_eq : splitChild? (encodedSigns sides) box254_gram119_run0 0 0 3 5 (-82551248482274) false = box254_gram119_left := by decide +kernel

private def box254_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram119_run0 0 0 3 5 (-82551248482274) true).map Grid.toRows)
private def box254_gram119_right : Option (Grid 12) := box254_gram119_rightRows.map Grid.ofRows
private theorem box254_gram119_right_eq : splitChild? (encodedSigns sides) box254_gram119_run0 0 0 3 5 (-82551248482274) true = box254_gram119_right := by decide +kernel

private def box254_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram119_left.bind (run (encodedSigns sides) 2 0x8095a153))).map Grid.toRows)
private def box254_gram120_run0 : Option (Grid 12) := box254_gram120_run0Rows.map Grid.ofRows
private theorem box254_gram120_run0_eq : (box254_gram119_left.bind (run (encodedSigns sides) 2 0x8095a153)) = box254_gram120_run0 := by decide +kernel

private theorem box254_gram120_run : box254_gram119_left.bind (run (encodedSigns sides) 2 0x8095a153) = box254_gram120_run0 :=
  box254_gram120_run0_eq

private def box254_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram120_run0 0 0 1 3 (82190437868094) false).map Grid.toRows)
private def box254_gram120_left : Option (Grid 12) := box254_gram120_leftRows.map Grid.ofRows
private theorem box254_gram120_left_eq : splitChild? (encodedSigns sides) box254_gram120_run0 0 0 1 3 (82190437868094) false = box254_gram120_left := by decide +kernel

private def box254_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram120_run0 0 0 1 3 (82190437868094) true).map Grid.toRows)
private def box254_gram120_right : Option (Grid 12) := box254_gram120_rightRows.map Grid.ofRows
private theorem box254_gram120_right_eq : splitChild? (encodedSigns sides) box254_gram120_run0 0 0 1 3 (82190437868094) true = box254_gram120_right := by decide +kernel

private def box254_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram120_left.bind (run (encodedSigns sides) 10 0xa7316310a98573949183a8636043435140317310))).map Grid.toRows)
private def box254_gram121_run0 : Option (Grid 12) := box254_gram121_run0Rows.map Grid.ofRows
private theorem box254_gram121_run0_eq : (box254_gram120_left.bind (run (encodedSigns sides) 10 0xa7316310a98573949183a8636043435140317310)) = box254_gram121_run0 := by decide +kernel

private theorem box254_gram121_run : box254_gram120_left.bind (run (encodedSigns sides) 10 0xa7316310a98573949183a8636043435140317310) = box254_gram121_run0 :=
  box254_gram121_run0_eq

private def box254_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram121_run0 0 0 3 5 (-91236430264609) false).map Grid.toRows)
private def box254_gram121_left : Option (Grid 12) := box254_gram121_leftRows.map Grid.ofRows
private theorem box254_gram121_left_eq : splitChild? (encodedSigns sides) box254_gram121_run0 0 0 3 5 (-91236430264609) false = box254_gram121_left := by decide +kernel

private def box254_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram121_run0 0 0 3 5 (-91236430264609) true).map Grid.toRows)
private def box254_gram121_right : Option (Grid 12) := box254_gram121_rightRows.map Grid.ofRows
private theorem box254_gram121_right_eq : splitChild? (encodedSigns sides) box254_gram121_run0 0 0 3 5 (-91236430264609) true = box254_gram121_right := by decide +kernel

private def box254_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram121_left.bind (run (encodedSigns sides) 29 0x7154759070828731715475907082b891b1a8b891873160317154b89363817590b1a8b3a5819573a49083a8539853a1539153a053805343515031))).map Grid.toRows)
private def box254_gram122_run0 : Option (Grid 12) := box254_gram122_run0Rows.map Grid.ofRows
private theorem box254_gram122_run0_eq : (box254_gram121_left.bind (run (encodedSigns sides) 29 0x7154759070828731715475907082b891b1a8b891873160317154b89363817590b1a8b3a5819573a49083a8539853a1539153a053805343515031)) = box254_gram122_run0 := by decide +kernel

private theorem box254_gram122_run : box254_gram121_left.bind (run (encodedSigns sides) 29 0x7154759070828731715475907082b891b1a8b891873160317154b89363817590b1a8b3a5819573a49083a8539853a1539153a053805343515031) = box254_gram122_run0 :=
  box254_gram122_run0_eq

private def box254_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram122_run0 0 0 1 3 (77015409860111) false).map Grid.toRows)
private def box254_gram122_left : Option (Grid 12) := box254_gram122_leftRows.map Grid.ofRows
private theorem box254_gram122_left_eq : splitChild? (encodedSigns sides) box254_gram122_run0 0 0 1 3 (77015409860111) false = box254_gram122_left := by decide +kernel

private def box254_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram122_run0 0 0 1 3 (77015409860111) true).map Grid.toRows)
private def box254_gram122_right : Option (Grid 12) := box254_gram122_rightRows.map Grid.ofRows
private theorem box254_gram122_right_eq : splitChild? (encodedSigns sides) box254_gram122_run0 0 0 1 3 (77015409860111) true = box254_gram122_right := by decide +kernel

private def box254_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram122_left.bind (run (encodedSigns sides) 32 0x7041713073bab3a9a9b7b3a7a793a953b371975075407310b186a574715470828672b891873176317590a75075407310b186a574715470828672b8916381a73187317631a03180314031759075407310b1a8819573a490839153a1437082435187318031503140316310))).map Grid.toRows)
private def box254_gram123_run0 : Option (Grid 12) := box254_gram123_run0Rows.map Grid.ofRows
private theorem box254_gram123_run0_eq : (box254_gram122_left.bind (run (encodedSigns sides) 32 0x7041713073bab3a9a9b7b3a7a793a953b371975075407310b186a574715470828672b891873176317590a75075407310b186a574715470828672b8916381a73187317631a03180314031759075407310b1a8819573a490839153a1437082435187318031503140316310)) = box254_gram123_run0 := by decide +kernel

private def box254_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram123_run0.bind (run (encodedSigns sides) 21 0x7041713073bab3a9a9b7b3a7a793a953b371975075407310b186a574715470828672b891873176317590))).map Grid.toRows)
private def box254_gram123_run32 : Option (Grid 12) := box254_gram123_run32Rows.map Grid.ofRows
private theorem box254_gram123_run32_eq : (box254_gram123_run0.bind (run (encodedSigns sides) 21 0x7041713073bab3a9a9b7b3a7a793a953b371975075407310b186a574715470828672b891873176317590)) = box254_gram123_run32 := by decide +kernel

private theorem box254_gram123_run : box254_gram122_left.bind (run (encodedSigns sides) 53 0x7041713073bab3a9a9b7b3a7a793a953b371975075407310b186a574715470828672b891873176317590a75075407310b186a574715470828672b8916381a73187317631a03180314031759075407310b1a8819573a490839153a1437082435187318031503140316310) = box254_gram123_run32 :=
  run_from_eq (encodedSigns sides) 32 21 0x7041713073bab3a9a9b7b3a7a793a953b371975075407310b186a574715470828672b891873176317590a75075407310b186a574715470828672b8916381a73187317631a03180314031759075407310b1a8819573a490839153a1437082435187318031503140316310 box254_gram123_run0_eq (box254_gram123_run32_eq)

def box254_gram123 : Tree 12 := .close 53 0x7041713073bab3a9a9b7b3a7a793a953b371975075407310b186a574715470828672b891873176317590a75075407310b186a574715470828672b8916381a73187317631a03180314031759075407310b1a8819573a490839153a1437082435187318031503140316310
private theorem box254_gram123_checked : box254_gram123.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram122_left = true :=
  Tree.checkToFrom_close_eq box254_gram123_run (by decide +kernel)

private def box254_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram122_right.bind (run (encodedSigns sides) 32 0xa793a97397507540731097ba73baa7b9b3a9a9b77154a953708287317590a75097507540a5747154a0437082a73187314031759075407310819573a49083a15391538053a143708243518731803150314031))).map Grid.toRows)
private def box254_gram124_run0 : Option (Grid 12) := box254_gram124_run0Rows.map Grid.ofRows
private theorem box254_gram124_run0_eq : (box254_gram122_right.bind (run (encodedSigns sides) 32 0xa793a97397507540731097ba73baa7b9b3a9a9b77154a953708287317590a75097507540a5747154a0437082a73187314031759075407310819573a49083a15391538053a143708243518731803150314031)) = box254_gram124_run0 := by decide +kernel

private def box254_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram124_run0.bind (run (encodedSigns sides) 9 0xa793a97397507540731097ba73baa7b9b3a9))).map Grid.toRows)
private def box254_gram124_run32 : Option (Grid 12) := box254_gram124_run32Rows.map Grid.ofRows
private theorem box254_gram124_run32_eq : (box254_gram124_run0.bind (run (encodedSigns sides) 9 0xa793a97397507540731097ba73baa7b9b3a9)) = box254_gram124_run32 := by decide +kernel

private theorem box254_gram124_run : box254_gram122_right.bind (run (encodedSigns sides) 41 0xa793a97397507540731097ba73baa7b9b3a9a9b77154a953708287317590a75097507540a5747154a0437082a73187314031759075407310819573a49083a15391538053a143708243518731803150314031) = box254_gram124_run32 :=
  run_from_eq (encodedSigns sides) 32 9 0xa793a97397507540731097ba73baa7b9b3a9a9b77154a953708287317590a75097507540a5747154a0437082a73187314031759075407310819573a49083a15391538053a143708243518731803150314031 box254_gram124_run0_eq (box254_gram124_run32_eq)

def box254_gram124 : Tree 12 := .close 41 0xa793a97397507540731097ba73baa7b9b3a9a9b77154a953708287317590a75097507540a5747154a0437082a73187314031759075407310819573a49083a15391538053a143708243518731803150314031
private theorem box254_gram124_checked : box254_gram124.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram122_right = true :=
  Tree.checkToFrom_close_eq box254_gram124_run (by decide +kernel)

def box254_gram122 : Tree 12 := .split 29 0x7154759070828731715475907082b891b1a8b891873160317154b89363817590b1a8b3a5819573a49083a8539853a1539153a053805343515031 1 3 (77015409860111) box254_gram123 box254_gram124
private theorem box254_gram122_checked : box254_gram122.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram121_left = true :=
  Tree.checkToFrom_split_eq box254_gram122_run box254_gram122_left_eq box254_gram122_right_eq box254_gram123_checked box254_gram124_checked

private def box254_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram121_right.bind (run (encodedSigns sides) 12 0x7082638187317590819573a4985391539053805343515031))).map Grid.toRows)
private def box254_gram125_run0 : Option (Grid 12) := box254_gram125_run0Rows.map Grid.ofRows
private theorem box254_gram125_run0_eq : (box254_gram121_right.bind (run (encodedSigns sides) 12 0x7082638187317590819573a4985391539053805343515031)) = box254_gram125_run0 := by decide +kernel

private theorem box254_gram125_run : box254_gram121_right.bind (run (encodedSigns sides) 12 0x7082638187317590819573a4985391539053805343515031) = box254_gram125_run0 :=
  box254_gram125_run0_eq

private def box254_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram125_run0 0 0 1 3 (77015409860111) false).map Grid.toRows)
private def box254_gram125_left : Option (Grid 12) := box254_gram125_leftRows.map Grid.ofRows
private theorem box254_gram125_left_eq : splitChild? (encodedSigns sides) box254_gram125_run0 0 0 1 3 (77015409860111) false = box254_gram125_left := by decide +kernel

private def box254_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram125_run0 0 0 1 3 (77015409860111) true).map Grid.toRows)
private def box254_gram125_right : Option (Grid 12) := box254_gram125_rightRows.map Grid.ofRows
private theorem box254_gram125_right_eq : splitChild? (encodedSigns sides) box254_gram125_run0 0 0 1 3 (77015409860111) true = box254_gram125_right := by decide +kernel

private def box254_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram125_left.bind (run (encodedSigns sides) 22 0x704140314370713073a4715470828731753180314031731043a673a471548153805343517531643150316310))).map Grid.toRows)
private def box254_gram126_run0 : Option (Grid 12) := box254_gram126_run0Rows.map Grid.ofRows
private theorem box254_gram126_run0_eq : (box254_gram125_left.bind (run (encodedSigns sides) 22 0x704140314370713073a4715470828731753180314031731043a673a471548153805343517531643150316310)) = box254_gram126_run0 := by decide +kernel

private theorem box254_gram126_run : box254_gram125_left.bind (run (encodedSigns sides) 22 0x704140314370713073a4715470828731753180314031731043a673a471548153805343517531643150316310) = box254_gram126_run0 :=
  box254_gram126_run0_eq

def box254_gram126 : Tree 12 := .close 22 0x704140314370713073a4715470828731753180314031731043a673a471548153805343517531643150316310
private theorem box254_gram126_checked : box254_gram126.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram125_left = true :=
  Tree.checkToFrom_close_eq box254_gram126_run (by decide +kernel)

private def box254_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram125_right.bind (run (encodedSigns sides) 21 0x704140314370713071547082873175314031754073a48793815380537143708243518731503140317310))).map Grid.toRows)
private def box254_gram127_run0 : Option (Grid 12) := box254_gram127_run0Rows.map Grid.ofRows
private theorem box254_gram127_run0_eq : (box254_gram125_right.bind (run (encodedSigns sides) 21 0x704140314370713071547082873175314031754073a48793815380537143708243518731503140317310)) = box254_gram127_run0 := by decide +kernel

private theorem box254_gram127_run : box254_gram125_right.bind (run (encodedSigns sides) 21 0x704140314370713071547082873175314031754073a48793815380537143708243518731503140317310) = box254_gram127_run0 :=
  box254_gram127_run0_eq

def box254_gram127 : Tree 12 := .close 21 0x704140314370713071547082873175314031754073a48793815380537143708243518731503140317310
private theorem box254_gram127_checked : box254_gram127.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram125_right = true :=
  Tree.checkToFrom_close_eq box254_gram127_run (by decide +kernel)

def box254_gram125 : Tree 12 := .split 12 0x7082638187317590819573a4985391539053805343515031 1 3 (77015409860111) box254_gram126 box254_gram127
private theorem box254_gram125_checked : box254_gram125.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram121_right = true :=
  Tree.checkToFrom_split_eq box254_gram125_run box254_gram125_left_eq box254_gram125_right_eq box254_gram126_checked box254_gram127_checked

def box254_gram121 : Tree 12 := .split 10 0xa7316310a98573949183a8636043435140317310 3 5 (-91236430264609) box254_gram122 box254_gram125
private theorem box254_gram121_checked : box254_gram121.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram120_left = true :=
  Tree.checkToFrom_split_eq box254_gram121_run box254_gram121_left_eq box254_gram121_right_eq box254_gram122_checked box254_gram125_checked

private def box254_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram120_right.bind (run (encodedSigns sides) 10 0xa750a186a985a86386316310a031503160212130))).map Grid.toRows)
private def box254_gram128_run0 : Option (Grid 12) := box254_gram128_run0Rows.map Grid.ofRows
private theorem box254_gram128_run0_eq : (box254_gram120_right.bind (run (encodedSigns sides) 10 0xa750a186a985a86386316310a031503160212130)) = box254_gram128_run0 := by decide +kernel

private theorem box254_gram128_run : box254_gram120_right.bind (run (encodedSigns sides) 10 0xa750a186a985a86386316310a031503160212130) = box254_gram128_run0 :=
  box254_gram128_run0_eq

private def box254_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram128_run0 0 0 3 5 (-91236430264609) false).map Grid.toRows)
private def box254_gram128_left : Option (Grid 12) := box254_gram128_leftRows.map Grid.ofRows
private theorem box254_gram128_left_eq : splitChild? (encodedSigns sides) box254_gram128_run0 0 0 3 5 (-91236430264609) false = box254_gram128_left := by decide +kernel

private def box254_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram128_run0 0 0 3 5 (-91236430264609) true).map Grid.toRows)
private def box254_gram128_right : Option (Grid 12) := box254_gram128_rightRows.map Grid.ofRows
private theorem box254_gram128_right_eq : splitChild? (encodedSigns sides) box254_gram128_run0 0 0 3 5 (-91236430264609) true = box254_gram128_right := by decide +kernel

private def box254_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram128_left.bind (run (encodedSigns sides) 32 0x65a840977154a893a95370627631759094507350754073107154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590754073107154706276317350754073107154603140317590754043a67082638140318790908398538153805343515031))).map Grid.toRows)
private def box254_gram129_run0 : Option (Grid 12) := box254_gram129_run0Rows.map Grid.ofRows
private theorem box254_gram129_run0_eq : (box254_gram128_left.bind (run (encodedSigns sides) 32 0x65a840977154a893a95370627631759094507350754073107154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590754073107154706276317350754073107154603140317590754043a67082638140318790908398538153805343515031)) = box254_gram129_run0 := by decide +kernel

private def box254_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram129_run0.bind (run (encodedSigns sides) 32 0x65a840977154a893a953706276317590945073507540731071547062763175907350754073107154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631))).map Grid.toRows)
private def box254_gram129_run32 : Option (Grid 12) := box254_gram129_run32Rows.map Grid.ofRows
private theorem box254_gram129_run32_eq : (box254_gram129_run0.bind (run (encodedSigns sides) 32 0x65a840977154a893a953706276317590945073507540731071547062763175907350754073107154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631)) = box254_gram129_run32 := by decide +kernel

private def box254_gram129_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram129_run32.bind (run (encodedSigns sides) 18 0x65a840977154a893a9537062763175909450735075407310715470627631759073507540))).map Grid.toRows)
private def box254_gram129_run64 : Option (Grid 12) := box254_gram129_run64Rows.map Grid.ofRows
private theorem box254_gram129_run64_eq : (box254_gram129_run32.bind (run (encodedSigns sides) 18 0x65a840977154a893a9537062763175909450735075407310715470627631759073507540)) = box254_gram129_run64 := by decide +kernel

private theorem box254_gram129_run : box254_gram128_left.bind (run (encodedSigns sides) 82 0x65a840977154a893a95370627631759094507350754073107154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590754073107154706276317350754073107154603140317590754043a67082638140318790908398538153805343515031) = box254_gram129_run64 :=
  run_from_eq (encodedSigns sides) 32 50 0x65a840977154a893a95370627631759094507350754073107154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590754073107154706276317350754073107154603140317590754043a67082638140318790908398538153805343515031 box254_gram129_run0_eq (run_from_eq (encodedSigns sides) 32 18 0x65a840977154a893a953706276317590945073507540731071547062763175907350754073107154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631 box254_gram129_run32_eq (box254_gram129_run64_eq))

private def box254_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram129_run64 0 0 1 3 (87365465876077) false).map Grid.toRows)
private def box254_gram129_left : Option (Grid 12) := box254_gram129_leftRows.map Grid.ofRows
private theorem box254_gram129_left_eq : splitChild? (encodedSigns sides) box254_gram129_run64 0 0 1 3 (87365465876077) false = box254_gram129_left := by decide +kernel

private def box254_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram129_run64 0 0 1 3 (87365465876077) true).map Grid.toRows)
private def box254_gram129_right : Option (Grid 12) := box254_gram129_rightRows.map Grid.ofRows
private theorem box254_gram129_right_eq : splitChild? (encodedSigns sides) box254_gram129_run64 0 0 1 3 (87365465876077) true = box254_gram129_right := by decide +kernel

private def box254_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram129_left.bind (run (encodedSigns sides) 32 0x63b9b3a9a9b796b7a7939683a95386727631975075407310a564715470548793706276316431403175907540731073a49083805370624351a7317631653150314031))).map Grid.toRows)
private def box254_gram130_run0 : Option (Grid 12) := box254_gram130_run0Rows.map Grid.ofRows
private theorem box254_gram130_run0_eq : (box254_gram129_left.bind (run (encodedSigns sides) 32 0x63b9b3a9a9b796b7a7939683a95386727631975075407310a564715470548793706276316431403175907540731073a49083805370624351a7317631653150314031)) = box254_gram130_run0 := by decide +kernel

private def box254_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram130_run0.bind (run (encodedSigns sides) 1 0x63b9))).map Grid.toRows)
private def box254_gram130_run32 : Option (Grid 12) := box254_gram130_run32Rows.map Grid.ofRows
private theorem box254_gram130_run32_eq : (box254_gram130_run0.bind (run (encodedSigns sides) 1 0x63b9)) = box254_gram130_run32 := by decide +kernel

private theorem box254_gram130_run : box254_gram129_left.bind (run (encodedSigns sides) 33 0x63b9b3a9a9b796b7a7939683a95386727631975075407310a564715470548793706276316431403175907540731073a49083805370624351a7317631653150314031) = box254_gram130_run32 :=
  run_from_eq (encodedSigns sides) 32 1 0x63b9b3a9a9b796b7a7939683a95386727631975075407310a564715470548793706276316431403175907540731073a49083805370624351a7317631653150314031 box254_gram130_run0_eq (box254_gram130_run32_eq)

def box254_gram130 : Tree 12 := .close 33 0x63b9b3a9a9b796b7a7939683a95386727631975075407310a564715470548793706276316431403175907540731073a49083805370624351a7317631653150314031
private theorem box254_gram130_checked : box254_gram130.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram129_left = true :=
  Tree.checkToFrom_close_eq box254_gram130_run (by decide +kernel)

private def box254_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram129_right.bind (run (encodedSigns sides) 32 0x9750754097baa7b9a9b74097948550747054a7938463a953708287916381a5416431403175909170975075407310409743a6a186948571a4739490838463a1539153815380537062638164514351a731863176316531503140319450735073106310))).map Grid.toRows)
private def box254_gram131_run0 : Option (Grid 12) := box254_gram131_run0Rows.map Grid.ofRows
private theorem box254_gram131_run0_eq : (box254_gram129_right.bind (run (encodedSigns sides) 32 0x9750754097baa7b9a9b74097948550747054a7938463a953708287916381a5416431403175909170975075407310409743a6a186948571a4739490838463a1539153815380537062638164514351a731863176316531503140319450735073106310)) = box254_gram131_run0 := by decide +kernel

private def box254_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram131_run0.bind (run (encodedSigns sides) 17 0x9750754097baa7b9a9b74097948550747054a7938463a953708287916381a5416431))).map Grid.toRows)
private def box254_gram131_run32 : Option (Grid 12) := box254_gram131_run32Rows.map Grid.ofRows
private theorem box254_gram131_run32_eq : (box254_gram131_run0.bind (run (encodedSigns sides) 17 0x9750754097baa7b9a9b74097948550747054a7938463a953708287916381a5416431)) = box254_gram131_run32 := by decide +kernel

private theorem box254_gram131_run : box254_gram129_right.bind (run (encodedSigns sides) 49 0x9750754097baa7b9a9b74097948550747054a7938463a953708287916381a5416431403175909170975075407310409743a6a186948571a4739490838463a1539153815380537062638164514351a731863176316531503140319450735073106310) = box254_gram131_run32 :=
  run_from_eq (encodedSigns sides) 32 17 0x9750754097baa7b9a9b74097948550747054a7938463a953708287916381a5416431403175909170975075407310409743a6a186948571a4739490838463a1539153815380537062638164514351a731863176316531503140319450735073106310 box254_gram131_run0_eq (box254_gram131_run32_eq)

def box254_gram131 : Tree 12 := .close 49 0x9750754097baa7b9a9b74097948550747054a7938463a953708287916381a5416431403175909170975075407310409743a6a186948571a4739490838463a1539153815380537062638164514351a731863176316531503140319450735073106310
private theorem box254_gram131_checked : box254_gram131.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram129_right = true :=
  Tree.checkToFrom_close_eq box254_gram131_run (by decide +kernel)

def box254_gram129 : Tree 12 := .split 82 0x65a840977154a893a95370627631759094507350754073107154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590754073107154706276317350754073107154603140317590754043a67082638140318790908398538153805343515031 1 3 (87365465876077) box254_gram130 box254_gram131
private theorem box254_gram129_checked : box254_gram129.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram128_left = true :=
  Tree.checkToFrom_split_eq box254_gram129_run box254_gram129_left_eq box254_gram129_right_eq box254_gram130_checked box254_gram131_checked

private def box254_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram128_right.bind (run (encodedSigns sides) 20 0x71547062763175907154706276316031759070826381873173a47394908398538153805343515031))).map Grid.toRows)
private def box254_gram132_run0 : Option (Grid 12) := box254_gram132_run0Rows.map Grid.ofRows
private theorem box254_gram132_run0_eq : (box254_gram128_right.bind (run (encodedSigns sides) 20 0x71547062763175907154706276316031759070826381873173a47394908398538153805343515031)) = box254_gram132_run0 := by decide +kernel

private theorem box254_gram132_run : box254_gram128_right.bind (run (encodedSigns sides) 20 0x71547062763175907154706276316031759070826381873173a47394908398538153805343515031) = box254_gram132_run0 :=
  box254_gram132_run0_eq

private def box254_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram132_run0 0 0 1 3 (87365465876077) false).map Grid.toRows)
private def box254_gram132_left : Option (Grid 12) := box254_gram132_leftRows.map Grid.ofRows
private theorem box254_gram132_left_eq : splitChild? (encodedSigns sides) box254_gram132_run0 0 0 1 3 (87365465876077) false = box254_gram132_left := by decide +kernel

private def box254_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram132_run0 0 0 1 3 (87365465876077) true).map Grid.toRows)
private def box254_gram132_right : Option (Grid 12) := box254_gram132_rightRows.map Grid.ofRows
private theorem box254_gram132_right_eq : splitChild? (encodedSigns sides) box254_gram132_run0 0 0 1 3 (87365465876077) true = box254_gram132_right := by decide +kernel

private def box254_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram132_left.bind (run (encodedSigns sides) 18 0x73417130731071547082873175907350754073a48153805370624351a731763150314031))).map Grid.toRows)
private def box254_gram133_run0 : Option (Grid 12) := box254_gram133_run0Rows.map Grid.ofRows
private theorem box254_gram133_run0_eq : (box254_gram132_left.bind (run (encodedSigns sides) 18 0x73417130731071547082873175907350754073a48153805370624351a731763150314031)) = box254_gram133_run0 := by decide +kernel

private theorem box254_gram133_run : box254_gram132_left.bind (run (encodedSigns sides) 18 0x73417130731071547082873175907350754073a48153805370624351a731763150314031) = box254_gram133_run0 :=
  box254_gram133_run0_eq

def box254_gram133 : Tree 12 := .close 18 0x73417130731071547082873175907350754073a48153805370624351a731763150314031
private theorem box254_gram133_checked : box254_gram133.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram132_left = true :=
  Tree.checkToFrom_close_eq box254_gram133_run (by decide +kernel)

private def box254_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram132_right.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b77154a793a9537062a5417631759097507540a1307310a0747154708263818731403175907540731073a4715481538053a14370624351a731763150314031759073106310))).map Grid.toRows)
private def box254_gram134_run0 : Option (Grid 12) := box254_gram134_run0Rows.map Grid.ofRows
private theorem box254_gram134_run0_eq : (box254_gram132_right.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b77154a793a9537062a5417631759097507540a1307310a0747154708263818731403175907540731073a4715481538053a14370624351a731763150314031759073106310)) = box254_gram134_run0 := by decide +kernel

private def box254_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram134_run0.bind (run (encodedSigns sides) 6 0x731073bab3a9a9b77154a793))).map Grid.toRows)
private def box254_gram134_run32 : Option (Grid 12) := box254_gram134_run32Rows.map Grid.ofRows
private theorem box254_gram134_run32_eq : (box254_gram134_run0.bind (run (encodedSigns sides) 6 0x731073bab3a9a9b77154a793)) = box254_gram134_run32 := by decide +kernel

private theorem box254_gram134_run : box254_gram132_right.bind (run (encodedSigns sides) 38 0x731073bab3a9a9b77154a793a9537062a5417631759097507540a1307310a0747154708263818731403175907540731073a4715481538053a14370624351a731763150314031759073106310) = box254_gram134_run32 :=
  run_from_eq (encodedSigns sides) 32 6 0x731073bab3a9a9b77154a793a9537062a5417631759097507540a1307310a0747154708263818731403175907540731073a4715481538053a14370624351a731763150314031759073106310 box254_gram134_run0_eq (box254_gram134_run32_eq)

def box254_gram134 : Tree 12 := .close 38 0x731073bab3a9a9b77154a793a9537062a5417631759097507540a1307310a0747154708263818731403175907540731073a4715481538053a14370624351a731763150314031759073106310
private theorem box254_gram134_checked : box254_gram134.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram132_right = true :=
  Tree.checkToFrom_close_eq box254_gram134_run (by decide +kernel)

def box254_gram132 : Tree 12 := .split 20 0x71547062763175907154706276316031759070826381873173a47394908398538153805343515031 1 3 (87365465876077) box254_gram133 box254_gram134
private theorem box254_gram132_checked : box254_gram132.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram128_right = true :=
  Tree.checkToFrom_split_eq box254_gram132_run box254_gram132_left_eq box254_gram132_right_eq box254_gram133_checked box254_gram134_checked

def box254_gram128 : Tree 12 := .split 10 0xa750a186a985a86386316310a031503160212130 3 5 (-91236430264609) box254_gram129 box254_gram132
private theorem box254_gram128_checked : box254_gram128.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram120_right = true :=
  Tree.checkToFrom_split_eq box254_gram128_run box254_gram128_left_eq box254_gram128_right_eq box254_gram129_checked box254_gram132_checked

def box254_gram120 : Tree 12 := .split 2 0x8095a153 1 3 (82190437868094) box254_gram121 box254_gram128
private theorem box254_gram120_checked : box254_gram120.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram119_left = true :=
  Tree.checkToFrom_split_eq box254_gram120_run box254_gram120_left_eq box254_gram120_right_eq box254_gram121_checked box254_gram128_checked

private def box254_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram119_right.bind (run (encodedSigns sides) 23 0x43a6643143a673a46431759043a69083805363816431a750631080957394918398538153a0536053435165315031))).map Grid.toRows)
private def box254_gram135_run0 : Option (Grid 12) := box254_gram135_run0Rows.map Grid.ofRows
private theorem box254_gram135_run0_eq : (box254_gram119_right.bind (run (encodedSigns sides) 23 0x43a6643143a673a46431759043a69083805363816431a750631080957394918398538153a0536053435165315031)) = box254_gram135_run0 := by decide +kernel

private theorem box254_gram135_run : box254_gram119_right.bind (run (encodedSigns sides) 23 0x43a6643143a673a46431759043a69083805363816431a750631080957394918398538153a0536053435165315031) = box254_gram135_run0 :=
  box254_gram135_run0_eq

private def box254_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram135_run0 0 0 1 3 (82190437868094) false).map Grid.toRows)
private def box254_gram135_left : Option (Grid 12) := box254_gram135_leftRows.map Grid.ofRows
private theorem box254_gram135_left_eq : splitChild? (encodedSigns sides) box254_gram135_run0 0 0 1 3 (82190437868094) false = box254_gram135_left := by decide +kernel

private def box254_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram135_run0 0 0 1 3 (82190437868094) true).map Grid.toRows)
private def box254_gram135_right : Option (Grid 12) := box254_gram135_rightRows.map Grid.ofRows
private theorem box254_gram135_right_eq : splitChild? (encodedSigns sides) box254_gram135_run0 0 0 1 3 (82190437868094) true = box254_gram135_right := by decide +kernel

private def box254_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram135_left.bind (run (encodedSigns sides) 32 0x704140313170713073bab3a9a9b643a671549683a9539853a64370828672534187317631753164317590731043a6819573a463a4a574715490839173985391538053706253415041a7317631753164316031403143a6a98573a463a473947154a1434351a731753164316310))).map Grid.toRows)
private def box254_gram136_run0 : Option (Grid 12) := box254_gram136_run0Rows.map Grid.ofRows
private theorem box254_gram136_run0_eq : (box254_gram135_left.bind (run (encodedSigns sides) 32 0x704140313170713073bab3a9a9b643a671549683a9539853a64370828672534187317631753164317590731043a6819573a463a4a574715490839173985391538053706253415041a7317631753164316031403143a6a98573a463a473947154a1434351a731753164316310)) = box254_gram136_run0 := by decide +kernel

private def box254_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram136_run0.bind (run (encodedSigns sides) 22 0x704140313170713073bab3a9a9b643a671549683a9539853a643708286725341873176317531643175907310))).map Grid.toRows)
private def box254_gram136_run32 : Option (Grid 12) := box254_gram136_run32Rows.map Grid.ofRows
private theorem box254_gram136_run32_eq : (box254_gram136_run0.bind (run (encodedSigns sides) 22 0x704140313170713073bab3a9a9b643a671549683a9539853a643708286725341873176317531643175907310)) = box254_gram136_run32 := by decide +kernel

private theorem box254_gram136_run : box254_gram135_left.bind (run (encodedSigns sides) 54 0x704140313170713073bab3a9a9b643a671549683a9539853a64370828672534187317631753164317590731043a6819573a463a4a574715490839173985391538053706253415041a7317631753164316031403143a6a98573a463a473947154a1434351a731753164316310) = box254_gram136_run32 :=
  run_from_eq (encodedSigns sides) 32 22 0x704140313170713073bab3a9a9b643a671549683a9539853a64370828672534187317631753164317590731043a6819573a463a4a574715490839173985391538053706253415041a7317631753164316031403143a6a98573a463a473947154a1434351a731753164316310 box254_gram136_run0_eq (box254_gram136_run32_eq)

def box254_gram136 : Tree 12 := .close 54 0x704140313170713073bab3a9a9b643a671549683a9539853a64370828672534187317631753164317590731043a6819573a463a4a574715490839173985391538053706253415041a7317631753164316031403143a6a98573a463a473947154a1434351a731753164316310
private theorem box254_gram136_checked : box254_gram136.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram135_left = true :=
  Tree.checkToFrom_close_eq box254_gram136_run (by decide +kernel)

private def box254_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram135_right.bind (run (encodedSigns sides) 32 0x1073714370624371734176317130731043a673a4715470627631753164317540731043a673a471547062638176317531643140317540731043a6819573a47154917391537062638153417631753164314031731043a6819573a47154917370626381a7317631753164316031759043a6819573a473947154908391538053638143517531643150316310))).map Grid.toRows)
private def box254_gram137_run0 : Option (Grid 12) := box254_gram137_run0Rows.map Grid.ofRows
private theorem box254_gram137_run0_eq : (box254_gram135_right.bind (run (encodedSigns sides) 32 0x1073714370624371734176317130731043a673a4715470627631753164317540731043a673a471547062638176317531643140317540731043a6819573a47154917391537062638153417631753164314031731043a6819573a47154917370626381a7317631753164316031759043a6819573a473947154908391538053638143517531643150316310)) = box254_gram137_run0 := by decide +kernel

private def box254_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram137_run0.bind (run (encodedSigns sides) 32 0x1073714370624371734176317130731043a673a4715470627631753164317540731043a673a471547062638176317531643140317540731043a6819573a4715491739153706263815341))).map Grid.toRows)
private def box254_gram137_run32 : Option (Grid 12) := box254_gram137_run32Rows.map Grid.ofRows
private theorem box254_gram137_run32_eq : (box254_gram137_run0.bind (run (encodedSigns sides) 32 0x1073714370624371734176317130731043a673a4715470627631753164317540731043a673a471547062638176317531643140317540731043a6819573a4715491739153706263815341)) = box254_gram137_run32 := by decide +kernel

private def box254_gram137_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram137_run32.bind (run (encodedSigns sides) 5 0x10737143706243717341))).map Grid.toRows)
private def box254_gram137_run64 : Option (Grid 12) := box254_gram137_run64Rows.map Grid.ofRows
private theorem box254_gram137_run64_eq : (box254_gram137_run32.bind (run (encodedSigns sides) 5 0x10737143706243717341)) = box254_gram137_run64 := by decide +kernel

private theorem box254_gram137_run : box254_gram135_right.bind (run (encodedSigns sides) 69 0x1073714370624371734176317130731043a673a4715470627631753164317540731043a673a471547062638176317531643140317540731043a6819573a47154917391537062638153417631753164314031731043a6819573a47154917370626381a7317631753164316031759043a6819573a473947154908391538053638143517531643150316310) = box254_gram137_run64 :=
  run_from_eq (encodedSigns sides) 32 37 0x1073714370624371734176317130731043a673a4715470627631753164317540731043a673a471547062638176317531643140317540731043a6819573a47154917391537062638153417631753164314031731043a6819573a47154917370626381a7317631753164316031759043a6819573a473947154908391538053638143517531643150316310 box254_gram137_run0_eq (run_from_eq (encodedSigns sides) 32 5 0x1073714370624371734176317130731043a673a4715470627631753164317540731043a673a471547062638176317531643140317540731043a6819573a4715491739153706263815341 box254_gram137_run32_eq (box254_gram137_run64_eq))

def box254_gram137 : Tree 12 := .close 69 0x1073714370624371734176317130731043a673a4715470627631753164317540731043a673a471547062638176317531643140317540731043a6819573a47154917391537062638153417631753164314031731043a6819573a47154917370626381a7317631753164316031759043a6819573a473947154908391538053638143517531643150316310
private theorem box254_gram137_checked : box254_gram137.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram135_right = true :=
  Tree.checkToFrom_close_eq box254_gram137_run (by decide +kernel)

def box254_gram135 : Tree 12 := .split 23 0x43a6643143a673a46431759043a69083805363816431a750631080957394918398538153a0536053435165315031 1 3 (82190437868094) box254_gram136 box254_gram137
private theorem box254_gram135_checked : box254_gram135.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram119_right = true :=
  Tree.checkToFrom_split_eq box254_gram135_run box254_gram135_left_eq box254_gram135_right_eq box254_gram136_checked box254_gram137_checked

def box254_gram119 : Tree 12 := .split 1 0x6310 3 5 (-82551248482274) box254_gram120 box254_gram135
theorem box254_gram119_checked : box254_gram119.checkToFrom (encodedSigns sides) (finish box254Bounds) box254_gram118_left = true :=
  Tree.checkToFrom_split_eq box254_gram119_run box254_gram119_left_eq box254_gram119_right_eq box254_gram120_checked box254_gram135_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768

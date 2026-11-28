module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box255.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part63.Row30768Box255.Bounds

/-! # Motion replay on coherence interval 255
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box255_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram118_left.bind (run (encodedSigns sides) 1 0x6310))).map Grid.toRows)
private def box255_gram119_run0 : Option (Grid 12) := box255_gram119_run0Rows.map Grid.ofRows
private theorem box255_gram119_run0_eq : (box255_gram118_left.bind (run (encodedSigns sides) 1 0x6310)) = box255_gram119_run0 := by decide +kernel

private theorem box255_gram119_run : box255_gram118_left.bind (run (encodedSigns sides) 1 0x6310) = box255_gram119_run0 :=
  box255_gram119_run0_eq

private def box255_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram119_run0 0 0 3 5 (-82554287389476) false).map Grid.toRows)
private def box255_gram119_left : Option (Grid 12) := box255_gram119_leftRows.map Grid.ofRows
private theorem box255_gram119_left_eq : splitChild? (encodedSigns sides) box255_gram119_run0 0 0 3 5 (-82554287389476) false = box255_gram119_left := by decide +kernel

private def box255_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram119_run0 0 0 3 5 (-82554287389476) true).map Grid.toRows)
private def box255_gram119_right : Option (Grid 12) := box255_gram119_rightRows.map Grid.ofRows
private theorem box255_gram119_right_eq : splitChild? (encodedSigns sides) box255_gram119_run0 0 0 3 5 (-82554287389476) true = box255_gram119_right := by decide +kernel

private def box255_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram119_left.bind (run (encodedSigns sides) 1 0xa153))).map Grid.toRows)
private def box255_gram120_run0 : Option (Grid 12) := box255_gram120_run0Rows.map Grid.ofRows
private theorem box255_gram120_run0_eq : (box255_gram119_left.bind (run (encodedSigns sides) 1 0xa153)) = box255_gram120_run0 := by decide +kernel

private theorem box255_gram120_run : box255_gram119_left.bind (run (encodedSigns sides) 1 0xa153) = box255_gram120_run0 :=
  box255_gram120_run0_eq

private def box255_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram120_run0 0 0 1 3 (82218216010353) false).map Grid.toRows)
private def box255_gram120_left : Option (Grid 12) := box255_gram120_leftRows.map Grid.ofRows
private theorem box255_gram120_left_eq : splitChild? (encodedSigns sides) box255_gram120_run0 0 0 1 3 (82218216010353) false = box255_gram120_left := by decide +kernel

private def box255_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram120_run0 0 0 1 3 (82218216010353) true).map Grid.toRows)
private def box255_gram120_right : Option (Grid 12) := box255_gram120_rightRows.map Grid.ofRows
private theorem box255_gram120_right_eq : splitChild? (encodedSigns sides) box255_gram120_run0 0 0 1 3 (82218216010353) true = box255_gram120_right := by decide +kernel

private def box255_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram120_left.bind (run (encodedSigns sides) 11 0xa7318095a98573949183a86360434351403173106310))).map Grid.toRows)
private def box255_gram121_run0 : Option (Grid 12) := box255_gram121_run0Rows.map Grid.ofRows
private theorem box255_gram121_run0_eq : (box255_gram120_left.bind (run (encodedSigns sides) 11 0xa7318095a98573949183a86360434351403173106310)) = box255_gram121_run0 := by decide +kernel

private theorem box255_gram121_run : box255_gram120_left.bind (run (encodedSigns sides) 11 0xa7318095a98573949183a86360434351403173106310) = box255_gram121_run0 :=
  box255_gram121_run0_eq

private def box255_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram121_run0 0 0 3 5 (-91228778432054) false).map Grid.toRows)
private def box255_gram121_left : Option (Grid 12) := box255_gram121_leftRows.map Grid.ofRows
private theorem box255_gram121_left_eq : splitChild? (encodedSigns sides) box255_gram121_run0 0 0 3 5 (-91228778432054) false = box255_gram121_left := by decide +kernel

private def box255_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram121_run0 0 0 3 5 (-91228778432054) true).map Grid.toRows)
private def box255_gram121_right : Option (Grid 12) := box255_gram121_rightRows.map Grid.ofRows
private theorem box255_gram121_right_eq : splitChild? (encodedSigns sides) box255_gram121_run0 0 0 3 5 (-91228778432054) true = box255_gram121_right := by decide +kernel

private def box255_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram121_left.bind (run (encodedSigns sides) 23 0x7154759070828731715475907082873160317154b8937590b3a5819573a49083a85398539153a053805343515031))).map Grid.toRows)
private def box255_gram122_run0 : Option (Grid 12) := box255_gram122_run0Rows.map Grid.ofRows
private theorem box255_gram122_run0_eq : (box255_gram121_left.bind (run (encodedSigns sides) 23 0x7154759070828731715475907082873160317154b8937590b3a5819573a49083a85398539153a053805343515031)) = box255_gram122_run0 := by decide +kernel

private theorem box255_gram122_run : box255_gram121_left.bind (run (encodedSigns sides) 23 0x7154759070828731715475907082873160317154b8937590b3a5819573a49083a85398539153a053805343515031) = box255_gram122_run0 :=
  box255_gram122_run0_eq

private def box255_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram122_run0 0 0 1 3 (77047128522719) false).map Grid.toRows)
private def box255_gram122_left : Option (Grid 12) := box255_gram122_leftRows.map Grid.ofRows
private theorem box255_gram122_left_eq : splitChild? (encodedSigns sides) box255_gram122_run0 0 0 1 3 (77047128522719) false = box255_gram122_left := by decide +kernel

private def box255_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram122_run0 0 0 1 3 (77047128522719) true).map Grid.toRows)
private def box255_gram122_right : Option (Grid 12) := box255_gram122_rightRows.map Grid.ofRows
private theorem box255_gram122_right_eq : splitChild? (encodedSigns sides) box255_gram122_run0 0 0 1 3 (77047128522719) true = box255_gram122_right := by decide +kernel

private def box255_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram122_left.bind (run (encodedSigns sides) 32 0xb197b1868195715497a3b893917386727540731097ba73bab3a9a9b77154a7938793a9537082b371873176317590975075407310b186a574715470828672b891873176317590a75075407310b186715470828672b891638187317631403175907310b1a8819573a4908391538053a04370824351873150314031))).map Grid.toRows)
private def box255_gram123_run0 : Option (Grid 12) := box255_gram123_run0Rows.map Grid.ofRows
private theorem box255_gram123_run0_eq : (box255_gram122_left.bind (run (encodedSigns sides) 32 0xb197b1868195715497a3b893917386727540731097ba73bab3a9a9b77154a7938793a9537082b371873176317590975075407310b186a574715470828672b891873176317590a75075407310b186715470828672b891638187317631403175907310b1a8819573a4908391538053a04370824351873150314031)) = box255_gram123_run0 := by decide +kernel

private def box255_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram123_run0.bind (run (encodedSigns sides) 29 0xb197b1868195715497a3b893917386727540731097ba73bab3a9a9b77154a7938793a9537082b371873176317590975075407310b186a5747154))).map Grid.toRows)
private def box255_gram123_run32 : Option (Grid 12) := box255_gram123_run32Rows.map Grid.ofRows
private theorem box255_gram123_run32_eq : (box255_gram123_run0.bind (run (encodedSigns sides) 29 0xb197b1868195715497a3b893917386727540731097ba73bab3a9a9b77154a7938793a9537082b371873176317590975075407310b186a5747154)) = box255_gram123_run32 := by decide +kernel

private theorem box255_gram123_run : box255_gram122_left.bind (run (encodedSigns sides) 61 0xb197b1868195715497a3b893917386727540731097ba73bab3a9a9b77154a7938793a9537082b371873176317590975075407310b186a574715470828672b891873176317590a75075407310b186715470828672b891638187317631403175907310b1a8819573a4908391538053a04370824351873150314031) = box255_gram123_run32 :=
  run_from_eq (encodedSigns sides) 32 29 0xb197b1868195715497a3b893917386727540731097ba73bab3a9a9b77154a7938793a9537082b371873176317590975075407310b186a574715470828672b891873176317590a75075407310b186715470828672b891638187317631403175907310b1a8819573a4908391538053a04370824351873150314031 box255_gram123_run0_eq (box255_gram123_run32_eq)

def box255_gram123 : Tree 12 := .close 61 0xb197b1868195715497a3b893917386727540731097ba73bab3a9a9b77154a7938793a9537082b371873176317590975075407310b186a574715470828672b891873176317590a75075407310b186715470828672b891638187317631403175907310b1a8819573a4908391538053a04370824351873150314031
private theorem box255_gram123_checked : box255_gram123.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram122_left = true :=
  Tree.checkToFrom_close_eq box255_gram123_run (by decide +kernel)

private def box255_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram122_right.bind (run (encodedSigns sides) 32 0xb186819591a3b893b173a17391738672b36187317631731097ba73baa7b9b3a9a9b7b197b1867154a95370828672b891873176317590a750975075407310b186a5747154a0437082b8916381a73187314031759075407310b1a8819573a49083a15391538053a14370824351873186318031503140316310))).map Grid.toRows)
private def box255_gram124_run0 : Option (Grid 12) := box255_gram124_run0Rows.map Grid.ofRows
private theorem box255_gram124_run0_eq : (box255_gram122_right.bind (run (encodedSigns sides) 32 0xb186819591a3b893b173a17391738672b36187317631731097ba73baa7b9b3a9a9b7b197b1867154a95370828672b891873176317590a750975075407310b186a5747154a0437082b8916381a73187314031759075407310b1a8819573a49083a15391538053a14370824351873186318031503140316310)) = box255_gram124_run0 := by decide +kernel

private def box255_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram124_run0.bind (run (encodedSigns sides) 28 0xb186819591a3b893b173a17391738672b36187317631731097ba73baa7b9b3a9a9b7b197b1867154a95370828672b891873176317590a750))).map Grid.toRows)
private def box255_gram124_run32 : Option (Grid 12) := box255_gram124_run32Rows.map Grid.ofRows
private theorem box255_gram124_run32_eq : (box255_gram124_run0.bind (run (encodedSigns sides) 28 0xb186819591a3b893b173a17391738672b36187317631731097ba73baa7b9b3a9a9b7b197b1867154a95370828672b891873176317590a750)) = box255_gram124_run32 := by decide +kernel

private theorem box255_gram124_run : box255_gram122_right.bind (run (encodedSigns sides) 60 0xb186819591a3b893b173a17391738672b36187317631731097ba73baa7b9b3a9a9b7b197b1867154a95370828672b891873176317590a750975075407310b186a5747154a0437082b8916381a73187314031759075407310b1a8819573a49083a15391538053a14370824351873186318031503140316310) = box255_gram124_run32 :=
  run_from_eq (encodedSigns sides) 32 28 0xb186819591a3b893b173a17391738672b36187317631731097ba73baa7b9b3a9a9b7b197b1867154a95370828672b891873176317590a750975075407310b186a5747154a0437082b8916381a73187314031759075407310b1a8819573a49083a15391538053a14370824351873186318031503140316310 box255_gram124_run0_eq (box255_gram124_run32_eq)

def box255_gram124 : Tree 12 := .close 60 0xb186819591a3b893b173a17391738672b36187317631731097ba73baa7b9b3a9a9b7b197b1867154a95370828672b891873176317590a750975075407310b186a5747154a0437082b8916381a73187314031759075407310b1a8819573a49083a15391538053a14370824351873186318031503140316310
private theorem box255_gram124_checked : box255_gram124.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram122_right = true :=
  Tree.checkToFrom_close_eq box255_gram124_run (by decide +kernel)

def box255_gram122 : Tree 12 := .split 23 0x7154759070828731715475907082873160317154b8937590b3a5819573a49083a85398539153a053805343515031 1 3 (77047128522719) box255_gram123 box255_gram124
private theorem box255_gram122_checked : box255_gram122.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram121_left = true :=
  Tree.checkToFrom_split_eq box255_gram122_run box255_gram122_left_eq box255_gram122_right_eq box255_gram123_checked box255_gram124_checked

private def box255_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram121_right.bind (run (encodedSigns sides) 11 0x6031715475317590819573a491539053805343515031))).map Grid.toRows)
private def box255_gram125_run0 : Option (Grid 12) := box255_gram125_run0Rows.map Grid.ofRows
private theorem box255_gram125_run0_eq : (box255_gram121_right.bind (run (encodedSigns sides) 11 0x6031715475317590819573a491539053805343515031)) = box255_gram125_run0 := by decide +kernel

private theorem box255_gram125_run : box255_gram121_right.bind (run (encodedSigns sides) 11 0x6031715475317590819573a491539053805343515031) = box255_gram125_run0 :=
  box255_gram125_run0_eq

private def box255_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram125_run0 0 0 1 3 (77047128522719) false).map Grid.toRows)
private def box255_gram125_left : Option (Grid 12) := box255_gram125_leftRows.map Grid.ofRows
private theorem box255_gram125_left_eq : splitChild? (encodedSigns sides) box255_gram125_run0 0 0 1 3 (77047128522719) false = box255_gram125_left := by decide +kernel

private def box255_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram125_run0 0 0 1 3 (77047128522719) true).map Grid.toRows)
private def box255_gram125_right : Option (Grid 12) := box255_gram125_rightRows.map Grid.ofRows
private theorem box255_gram125_right_eq : splitChild? (encodedSigns sides) box255_gram125_run0 0 0 1 3 (77047128522719) true = box255_gram125_right := by decide +kernel

private def box255_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram125_left.bind (run (encodedSigns sides) 24 0x70414031713043a673a471547082873175316431731043a673a463a47154815380537082435187317531643150316310))).map Grid.toRows)
private def box255_gram126_run0 : Option (Grid 12) := box255_gram126_run0Rows.map Grid.ofRows
private theorem box255_gram126_run0_eq : (box255_gram125_left.bind (run (encodedSigns sides) 24 0x70414031713043a673a471547082873175316431731043a673a463a47154815380537082435187317531643150316310)) = box255_gram126_run0 := by decide +kernel

private theorem box255_gram126_run : box255_gram125_left.bind (run (encodedSigns sides) 24 0x70414031713043a673a471547082873175316431731043a673a463a47154815380537082435187317531643150316310) = box255_gram126_run0 :=
  box255_gram126_run0_eq

def box255_gram126 : Tree 12 := .close 24 0x70414031713043a673a471547082873175316431731043a673a463a47154815380537082435187317531643150316310
private theorem box255_gram126_checked : box255_gram126.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram125_left = true :=
  Tree.checkToFrom_close_eq box255_gram126_run (by decide +kernel)

private def box255_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram125_right.bind (run (encodedSigns sides) 15 0x7041403171307154708287317531731073a4815380537082435187315031))).map Grid.toRows)
private def box255_gram127_run0 : Option (Grid 12) := box255_gram127_run0Rows.map Grid.ofRows
private theorem box255_gram127_run0_eq : (box255_gram125_right.bind (run (encodedSigns sides) 15 0x7041403171307154708287317531731073a4815380537082435187315031)) = box255_gram127_run0 := by decide +kernel

private theorem box255_gram127_run : box255_gram125_right.bind (run (encodedSigns sides) 15 0x7041403171307154708287317531731073a4815380537082435187315031) = box255_gram127_run0 :=
  box255_gram127_run0_eq

def box255_gram127 : Tree 12 := .close 15 0x7041403171307154708287317531731073a4815380537082435187315031
private theorem box255_gram127_checked : box255_gram127.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram125_right = true :=
  Tree.checkToFrom_close_eq box255_gram127_run (by decide +kernel)

def box255_gram125 : Tree 12 := .split 11 0x6031715475317590819573a491539053805343515031 1 3 (77047128522719) box255_gram126 box255_gram127
private theorem box255_gram125_checked : box255_gram125.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram121_right = true :=
  Tree.checkToFrom_split_eq box255_gram125_run box255_gram125_left_eq box255_gram125_right_eq box255_gram126_checked box255_gram127_checked

def box255_gram121 : Tree 12 := .split 11 0xa7318095a98573949183a86360434351403173106310 3 5 (-91228778432054) box255_gram122 box255_gram125
private theorem box255_gram121_checked : box255_gram121.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram120_left = true :=
  Tree.checkToFrom_split_eq box255_gram121_run box255_gram121_left_eq box255_gram121_right_eq box255_gram122_checked box255_gram125_checked

private def box255_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram120_right.bind (run (encodedSigns sides) 14 0xa750a186a9859183a86381638631a031631080616031503160212130))).map Grid.toRows)
private def box255_gram128_run0 : Option (Grid 12) := box255_gram128_run0Rows.map Grid.ofRows
private theorem box255_gram128_run0_eq : (box255_gram120_right.bind (run (encodedSigns sides) 14 0xa750a186a9859183a86381638631a031631080616031503160212130)) = box255_gram128_run0 := by decide +kernel

private theorem box255_gram128_run : box255_gram120_right.bind (run (encodedSigns sides) 14 0xa750a186a9859183a86381638631a031631080616031503160212130) = box255_gram128_run0 :=
  box255_gram128_run0_eq

private def box255_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram128_run0 0 0 3 5 (-91228778432054) false).map Grid.toRows)
private def box255_gram128_left : Option (Grid 12) := box255_gram128_leftRows.map Grid.ofRows
private theorem box255_gram128_left_eq : splitChild? (encodedSigns sides) box255_gram128_run0 0 0 3 5 (-91228778432054) false = box255_gram128_left := by decide +kernel

private def box255_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram128_run0 0 0 3 5 (-91228778432054) true).map Grid.toRows)
private def box255_gram128_right : Option (Grid 12) := box255_gram128_rightRows.map Grid.ofRows
private theorem box255_gram128_right_eq : splitChild? (encodedSigns sides) box255_gram128_run0 0 0 3 5 (-91228778432054) true = box255_gram128_right := by decide +kernel

private def box255_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram128_left.bind (run (encodedSigns sides) 32 0x7154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590754073107154706276317590735075407310715470824031879075909450754065a843a67082638140318790a8939083a95398538153805343515031))).map Grid.toRows)
private def box255_gram129_run0 : Option (Grid 12) := box255_gram129_run0Rows.map Grid.ofRows
private theorem box255_gram129_run0_eq : (box255_gram128_left.bind (run (encodedSigns sides) 32 0x7154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590754073107154706276317590735075407310715470824031879075909450754065a843a67082638140318790a8939083a95398538153805343515031)) = box255_gram129_run0 := by decide +kernel

private def box255_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram129_run0.bind (run (encodedSigns sides) 32 0x71547062763175907350754073107154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073507540731071547062))).map Grid.toRows)
private def box255_gram129_run32 : Option (Grid 12) := box255_gram129_run32Rows.map Grid.ofRows
private theorem box255_gram129_run32_eq : (box255_gram129_run0.bind (run (encodedSigns sides) 32 0x71547062763175907350754073107154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073507540731071547062)) = box255_gram129_run32 := by decide +kernel

private def box255_gram129_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram129_run32.bind (run (encodedSigns sides) 12 0x715470627631759073507540731071547062763175907350))).map Grid.toRows)
private def box255_gram129_run64 : Option (Grid 12) := box255_gram129_run64Rows.map Grid.ofRows
private theorem box255_gram129_run64_eq : (box255_gram129_run32.bind (run (encodedSigns sides) 12 0x715470627631759073507540731071547062763175907350)) = box255_gram129_run64 := by decide +kernel

private theorem box255_gram129_run : box255_gram128_left.bind (run (encodedSigns sides) 76 0x7154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590754073107154706276317590735075407310715470824031879075909450754065a843a67082638140318790a8939083a95398538153805343515031) = box255_gram129_run64 :=
  run_from_eq (encodedSigns sides) 32 44 0x7154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590754073107154706276317590735075407310715470824031879075909450754065a843a67082638140318790a8939083a95398538153805343515031 box255_gram129_run0_eq (run_from_eq (encodedSigns sides) 32 12 0x71547062763175907350754073107154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073507540731071547062 box255_gram129_run32_eq (box255_gram129_run64_eq))

private def box255_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram129_run64 0 0 1 3 (87389303497987) false).map Grid.toRows)
private def box255_gram129_left : Option (Grid 12) := box255_gram129_leftRows.map Grid.ofRows
private theorem box255_gram129_left_eq : splitChild? (encodedSigns sides) box255_gram129_run64 0 0 1 3 (87389303497987) false = box255_gram129_left := by decide +kernel

private def box255_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram129_run64 0 0 1 3 (87389303497987) true).map Grid.toRows)
private def box255_gram129_right : Option (Grid 12) := box255_gram129_rightRows.map Grid.ofRows
private theorem box255_gram129_right_eq : splitChild? (encodedSigns sides) box255_gram129_run64 0 0 1 3 (87389303497987) true = box255_gram129_right := by decide +kernel

private def box255_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram129_left.bind (run (encodedSigns sides) 31 0x63b9b3a9a9b796b7a7939683a9537631975075407310a5747154705470627631403175907540731073a49083805370624351a73186317631503140316310))).map Grid.toRows)
private def box255_gram130_run0 : Option (Grid 12) := box255_gram130_run0Rows.map Grid.ofRows
private theorem box255_gram130_run0_eq : (box255_gram129_left.bind (run (encodedSigns sides) 31 0x63b9b3a9a9b796b7a7939683a9537631975075407310a5747154705470627631403175907540731073a49083805370624351a73186317631503140316310)) = box255_gram130_run0 := by decide +kernel

private theorem box255_gram130_run : box255_gram129_left.bind (run (encodedSigns sides) 31 0x63b9b3a9a9b796b7a7939683a9537631975075407310a5747154705470627631403175907540731073a49083805370624351a73186317631503140316310) = box255_gram130_run0 :=
  box255_gram130_run0_eq

def box255_gram130 : Tree 12 := .close 31 0x63b9b3a9a9b796b7a7939683a9537631975075407310a5747154705470627631403175907540731073a49083805370624351a73186317631503140316310
private theorem box255_gram130_checked : box255_gram130.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram129_left = true :=
  Tree.checkToFrom_close_eq box255_gram130_run (by decide +kernel)

private def box255_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram129_right.bind (run (encodedSigns sides) 32 0x7041703131707130731073bab3a9a9b74097948571547054a7938463a953708287916381a5416431403175909170975075407310409743a6a186948571a47394908384638163a153915380537062638164514351a73186317631653150314031735073106310))).map Grid.toRows)
private def box255_gram131_run0 : Option (Grid 12) := box255_gram131_run0Rows.map Grid.ofRows
private theorem box255_gram131_run0_eq : (box255_gram129_right.bind (run (encodedSigns sides) 32 0x7041703131707130731073bab3a9a9b74097948571547054a7938463a953708287916381a5416431403175909170975075407310409743a6a186948571a47394908384638163a153915380537062638164514351a73186317631653150314031735073106310)) = box255_gram131_run0 := by decide +kernel

private def box255_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram131_run0.bind (run (encodedSigns sides) 19 0x7041703131707130731073bab3a9a9b74097948571547054a7938463a953708287916381a541))).map Grid.toRows)
private def box255_gram131_run32 : Option (Grid 12) := box255_gram131_run32Rows.map Grid.ofRows
private theorem box255_gram131_run32_eq : (box255_gram131_run0.bind (run (encodedSigns sides) 19 0x7041703131707130731073bab3a9a9b74097948571547054a7938463a953708287916381a541)) = box255_gram131_run32 := by decide +kernel

private theorem box255_gram131_run : box255_gram129_right.bind (run (encodedSigns sides) 51 0x7041703131707130731073bab3a9a9b74097948571547054a7938463a953708287916381a5416431403175909170975075407310409743a6a186948571a47394908384638163a153915380537062638164514351a73186317631653150314031735073106310) = box255_gram131_run32 :=
  run_from_eq (encodedSigns sides) 32 19 0x7041703131707130731073bab3a9a9b74097948571547054a7938463a953708287916381a5416431403175909170975075407310409743a6a186948571a47394908384638163a153915380537062638164514351a73186317631653150314031735073106310 box255_gram131_run0_eq (box255_gram131_run32_eq)

def box255_gram131 : Tree 12 := .close 51 0x7041703131707130731073bab3a9a9b74097948571547054a7938463a953708287916381a5416431403175909170975075407310409743a6a186948571a47394908384638163a153915380537062638164514351a73186317631653150314031735073106310
private theorem box255_gram131_checked : box255_gram131.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram129_right = true :=
  Tree.checkToFrom_close_eq box255_gram131_run (by decide +kernel)

def box255_gram129 : Tree 12 := .split 76 0x7154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590735075407310715470627631759073507540731071547062763175907350754073107154706276317590754073107154706276317590735075407310715470824031879075909450754065a843a67082638140318790a8939083a95398538153805343515031 1 3 (87389303497987) box255_gram130 box255_gram131
private theorem box255_gram129_checked : box255_gram129.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram128_left = true :=
  Tree.checkToFrom_split_eq box255_gram129_run box255_gram129_left_eq box255_gram129_right_eq box255_gram130_checked box255_gram131_checked

private def box255_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram128_right.bind (run (encodedSigns sides) 15 0x71949450708263818731403173a473949083985391538153805343515031))).map Grid.toRows)
private def box255_gram132_run0 : Option (Grid 12) := box255_gram132_run0Rows.map Grid.ofRows
private theorem box255_gram132_run0_eq : (box255_gram128_right.bind (run (encodedSigns sides) 15 0x71949450708263818731403173a473949083985391538153805343515031)) = box255_gram132_run0 := by decide +kernel

private theorem box255_gram132_run : box255_gram128_right.bind (run (encodedSigns sides) 15 0x71949450708263818731403173a473949083985391538153805343515031) = box255_gram132_run0 :=
  box255_gram132_run0_eq

private def box255_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram132_run0 0 0 1 3 (87389303497987) false).map Grid.toRows)
private def box255_gram132_left : Option (Grid 12) := box255_gram132_leftRows.map Grid.ofRows
private theorem box255_gram132_left_eq : splitChild? (encodedSigns sides) box255_gram132_run0 0 0 1 3 (87389303497987) false = box255_gram132_left := by decide +kernel

private def box255_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram132_run0 0 0 1 3 (87389303497987) true).map Grid.toRows)
private def box255_gram132_right : Option (Grid 12) := box255_gram132_rightRows.map Grid.ofRows
private theorem box255_gram132_right_eq : splitChild? (encodedSigns sides) box255_gram132_run0 0 0 1 3 (87389303497987) true = box255_gram132_right := by decide +kernel

private def box255_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram132_left.bind (run (encodedSigns sides) 17 0x734143707130731071547082873175314031759073a47394815380534351a7315031))).map Grid.toRows)
private def box255_gram133_run0 : Option (Grid 12) := box255_gram133_run0Rows.map Grid.ofRows
private theorem box255_gram133_run0_eq : (box255_gram132_left.bind (run (encodedSigns sides) 17 0x734143707130731071547082873175314031759073a47394815380534351a7315031)) = box255_gram133_run0 := by decide +kernel

private theorem box255_gram133_run : box255_gram132_left.bind (run (encodedSigns sides) 17 0x734143707130731071547082873175314031759073a47394815380534351a7315031) = box255_gram133_run0 :=
  box255_gram133_run0_eq

def box255_gram133 : Tree 12 := .close 17 0x734143707130731071547082873175314031759073a47394815380534351a7315031
private theorem box255_gram133_checked : box255_gram133.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram132_left = true :=
  Tree.checkToFrom_close_eq box255_gram133_run (by decide +kernel)

private def box255_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram132_right.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b77154a793a9537062a5417631759097507540a1307310a074715470828731403175907540731073a47194915381538053a143706263814351a73176315031403173106310))).map Grid.toRows)
private def box255_gram134_run0 : Option (Grid 12) := box255_gram134_run0Rows.map Grid.ofRows
private theorem box255_gram134_run0_eq : (box255_gram132_right.bind (run (encodedSigns sides) 32 0x731073bab3a9a9b77154a793a9537062a5417631759097507540a1307310a074715470828731403175907540731073a47194915381538053a143706263814351a73176315031403173106310)) = box255_gram134_run0 := by decide +kernel

private def box255_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram134_run0.bind (run (encodedSigns sides) 6 0x731073bab3a9a9b77154a793))).map Grid.toRows)
private def box255_gram134_run32 : Option (Grid 12) := box255_gram134_run32Rows.map Grid.ofRows
private theorem box255_gram134_run32_eq : (box255_gram134_run0.bind (run (encodedSigns sides) 6 0x731073bab3a9a9b77154a793)) = box255_gram134_run32 := by decide +kernel

private theorem box255_gram134_run : box255_gram132_right.bind (run (encodedSigns sides) 38 0x731073bab3a9a9b77154a793a9537062a5417631759097507540a1307310a074715470828731403175907540731073a47194915381538053a143706263814351a73176315031403173106310) = box255_gram134_run32 :=
  run_from_eq (encodedSigns sides) 32 6 0x731073bab3a9a9b77154a793a9537062a5417631759097507540a1307310a074715470828731403175907540731073a47194915381538053a143706263814351a73176315031403173106310 box255_gram134_run0_eq (box255_gram134_run32_eq)

def box255_gram134 : Tree 12 := .close 38 0x731073bab3a9a9b77154a793a9537062a5417631759097507540a1307310a074715470828731403175907540731073a47194915381538053a143706263814351a73176315031403173106310
private theorem box255_gram134_checked : box255_gram134.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram132_right = true :=
  Tree.checkToFrom_close_eq box255_gram134_run (by decide +kernel)

def box255_gram132 : Tree 12 := .split 15 0x71949450708263818731403173a473949083985391538153805343515031 1 3 (87389303497987) box255_gram133 box255_gram134
private theorem box255_gram132_checked : box255_gram132.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram128_right = true :=
  Tree.checkToFrom_split_eq box255_gram132_run box255_gram132_left_eq box255_gram132_right_eq box255_gram133_checked box255_gram134_checked

def box255_gram128 : Tree 12 := .split 14 0xa750a186a9859183a86381638631a031631080616031503160212130 3 5 (-91228778432054) box255_gram129 box255_gram132
private theorem box255_gram128_checked : box255_gram128.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram120_right = true :=
  Tree.checkToFrom_split_eq box255_gram128_run box255_gram128_left_eq box255_gram128_right_eq box255_gram129_checked box255_gram132_checked

def box255_gram120 : Tree 12 := .split 1 0xa153 1 3 (82218216010353) box255_gram121 box255_gram128
private theorem box255_gram120_checked : box255_gram120.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram119_left = true :=
  Tree.checkToFrom_split_eq box255_gram120_run box255_gram120_left_eq box255_gram120_right_eq box255_gram121_checked box255_gram128_checked

private def box255_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram119_right.bind (run (encodedSigns sides) 26 0x43a6643143a673a4a7316431759043a673a4908380536381a73164316310809573a4739491839853a15381536053435165315031))).map Grid.toRows)
private def box255_gram135_run0 : Option (Grid 12) := box255_gram135_run0Rows.map Grid.ofRows
private theorem box255_gram135_run0_eq : (box255_gram119_right.bind (run (encodedSigns sides) 26 0x43a6643143a673a4a7316431759043a673a4908380536381a73164316310809573a4739491839853a15381536053435165315031)) = box255_gram135_run0 := by decide +kernel

private theorem box255_gram135_run : box255_gram119_right.bind (run (encodedSigns sides) 26 0x43a6643143a673a4a7316431759043a673a4908380536381a73164316310809573a4739491839853a15381536053435165315031) = box255_gram135_run0 :=
  box255_gram135_run0_eq

private def box255_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram135_run0 0 0 1 3 (82218216010353) false).map Grid.toRows)
private def box255_gram135_left : Option (Grid 12) := box255_gram135_leftRows.map Grid.ofRows
private theorem box255_gram135_left_eq : splitChild? (encodedSigns sides) box255_gram135_run0 0 0 1 3 (82218216010353) false = box255_gram135_left := by decide +kernel

private def box255_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box255_gram135_run0 0 0 1 3 (82218216010353) true).map Grid.toRows)
private def box255_gram135_right : Option (Grid 12) := box255_gram135_rightRows.map Grid.ofRows
private theorem box255_gram135_right_eq : splitChild? (encodedSigns sides) box255_gram135_run0 0 0 1 3 (82218216010353) true = box255_gram135_right := by decide +kernel

private def box255_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram135_left.bind (run (encodedSigns sides) 32 0x734131707130731043a673a471547082873175316431759043a6819573a463a473947154908391739853915380535341504175316431403143a673a463a471544351753164316310))).map Grid.toRows)
private def box255_gram136_run0 : Option (Grid 12) := box255_gram136_run0Rows.map Grid.ofRows
private theorem box255_gram136_run0_eq : (box255_gram135_left.bind (run (encodedSigns sides) 32 0x734131707130731043a673a471547082873175316431759043a6819573a463a473947154908391739853915380535341504175316431403143a673a463a471544351753164316310)) = box255_gram136_run0 := by decide +kernel

private def box255_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram136_run0.bind (run (encodedSigns sides) 4 0x7341317071307310))).map Grid.toRows)
private def box255_gram136_run32 : Option (Grid 12) := box255_gram136_run32Rows.map Grid.ofRows
private theorem box255_gram136_run32_eq : (box255_gram136_run0.bind (run (encodedSigns sides) 4 0x7341317071307310)) = box255_gram136_run32 := by decide +kernel

private theorem box255_gram136_run : box255_gram135_left.bind (run (encodedSigns sides) 36 0x734131707130731043a673a471547082873175316431759043a6819573a463a473947154908391739853915380535341504175316431403143a673a463a471544351753164316310) = box255_gram136_run32 :=
  run_from_eq (encodedSigns sides) 32 4 0x734131707130731043a673a471547082873175316431759043a6819573a463a473947154908391739853915380535341504175316431403143a673a463a471544351753164316310 box255_gram136_run0_eq (box255_gram136_run32_eq)

def box255_gram136 : Tree 12 := .close 36 0x734131707130731043a673a471547082873175316431759043a6819573a463a473947154908391739853915380535341504175316431403143a673a463a471544351753164316310
private theorem box255_gram136_checked : box255_gram136.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram135_left = true :=
  Tree.checkToFrom_close_eq box255_gram136_run (by decide +kernel)

private def box255_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram135_right.bind (run (encodedSigns sides) 32 0x74a3a793a953975375417341534175317130731043a673a4a57471547062a7317631753164317540731043a673a471547062638176317531643140317540731043a6819573a471549173a16391537062638153417631753164314031731043a6819573a471549173a143706263817631753164316031759043a68195a98573a473947154908391538053638143517531643150316310))).map Grid.toRows)
private def box255_gram137_run0 : Option (Grid 12) := box255_gram137_run0Rows.map Grid.ofRows
private theorem box255_gram137_run0_eq : (box255_gram135_right.bind (run (encodedSigns sides) 32 0x74a3a793a953975375417341534175317130731043a673a4a57471547062a7317631753164317540731043a673a471547062638176317531643140317540731043a6819573a471549173a16391537062638153417631753164314031731043a6819573a471549173a143706263817631753164316031759043a68195a98573a473947154908391538053638143517531643150316310)) = box255_gram137_run0 := by decide +kernel

private def box255_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram137_run0.bind (run (encodedSigns sides) 32 0x74a3a793a953975375417341534175317130731043a673a4a57471547062a7317631753164317540731043a673a471547062638176317531643140317540731043a6819573a471549173a16391537062638153417631))).map Grid.toRows)
private def box255_gram137_run32 : Option (Grid 12) := box255_gram137_run32Rows.map Grid.ofRows
private theorem box255_gram137_run32_eq : (box255_gram137_run0.bind (run (encodedSigns sides) 32 0x74a3a793a953975375417341534175317130731043a673a4a57471547062a7317631753164317540731043a673a471547062638176317531643140317540731043a6819573a471549173a16391537062638153417631)) = box255_gram137_run32 := by decide +kernel

private def box255_gram137_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram137_run32.bind (run (encodedSigns sides) 11 0x74a3a793a953975375417341534175317130731043a6))).map Grid.toRows)
private def box255_gram137_run64 : Option (Grid 12) := box255_gram137_run64Rows.map Grid.ofRows
private theorem box255_gram137_run64_eq : (box255_gram137_run32.bind (run (encodedSigns sides) 11 0x74a3a793a953975375417341534175317130731043a6)) = box255_gram137_run64 := by decide +kernel

private theorem box255_gram137_run : box255_gram135_right.bind (run (encodedSigns sides) 75 0x74a3a793a953975375417341534175317130731043a673a4a57471547062a7317631753164317540731043a673a471547062638176317531643140317540731043a6819573a471549173a16391537062638153417631753164314031731043a6819573a471549173a143706263817631753164316031759043a68195a98573a473947154908391538053638143517531643150316310) = box255_gram137_run64 :=
  run_from_eq (encodedSigns sides) 32 43 0x74a3a793a953975375417341534175317130731043a673a4a57471547062a7317631753164317540731043a673a471547062638176317531643140317540731043a6819573a471549173a16391537062638153417631753164314031731043a6819573a471549173a143706263817631753164316031759043a68195a98573a473947154908391538053638143517531643150316310 box255_gram137_run0_eq (run_from_eq (encodedSigns sides) 32 11 0x74a3a793a953975375417341534175317130731043a673a4a57471547062a7317631753164317540731043a673a471547062638176317531643140317540731043a6819573a471549173a16391537062638153417631 box255_gram137_run32_eq (box255_gram137_run64_eq))

def box255_gram137 : Tree 12 := .close 75 0x74a3a793a953975375417341534175317130731043a673a4a57471547062a7317631753164317540731043a673a471547062638176317531643140317540731043a6819573a471549173a16391537062638153417631753164314031731043a6819573a471549173a143706263817631753164316031759043a68195a98573a473947154908391538053638143517531643150316310
private theorem box255_gram137_checked : box255_gram137.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram135_right = true :=
  Tree.checkToFrom_close_eq box255_gram137_run (by decide +kernel)

def box255_gram135 : Tree 12 := .split 26 0x43a6643143a673a4a7316431759043a673a4908380536381a73164316310809573a4739491839853a15381536053435165315031 1 3 (82218216010353) box255_gram136 box255_gram137
private theorem box255_gram135_checked : box255_gram135.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram119_right = true :=
  Tree.checkToFrom_split_eq box255_gram135_run box255_gram135_left_eq box255_gram135_right_eq box255_gram136_checked box255_gram137_checked

def box255_gram119 : Tree 12 := .split 1 0x6310 3 5 (-82554287389476) box255_gram120 box255_gram135
theorem box255_gram119_checked : box255_gram119.checkToFrom (encodedSigns sides) (finish box255Bounds) box255_gram118_left = true :=
  Tree.checkToFrom_split_eq box255_gram119_run box255_gram119_left_eq box255_gram119_right_eq box255_gram120_checked box255_gram135_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768

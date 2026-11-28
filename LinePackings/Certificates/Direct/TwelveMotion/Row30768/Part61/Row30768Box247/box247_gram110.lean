module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box247.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box247.Bounds

/-! # Motion replay on coherence interval 247
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box247_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram96_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box247_gram110_run0 : Option (Grid 12) := box247_gram110_run0Rows.map Grid.ofRows
private theorem box247_gram110_run0_eq : (box247_gram96_right.bind (run (encodedSigns sides) 1 0x9853)) = box247_gram110_run0 := by decide +kernel

private theorem box247_gram110_run : box247_gram96_right.bind (run (encodedSigns sides) 1 0x9853) = box247_gram110_run0 :=
  box247_gram110_run0_eq

private def box247_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram110_run0 0 0 1 3 (92400763981981) false).map Grid.toRows)
private def box247_gram110_left : Option (Grid 12) := box247_gram110_leftRows.map Grid.ofRows
private theorem box247_gram110_left_eq : splitChild? (encodedSigns sides) box247_gram110_run0 0 0 1 3 (92400763981981) false = box247_gram110_left := by decide +kernel

private def box247_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram110_run0 0 0 1 3 (92400763981981) true).map Grid.toRows)
private def box247_gram110_right : Option (Grid 12) := box247_gram110_rightRows.map Grid.ofRows
private theorem box247_gram110_right_eq : splitChild? (encodedSigns sides) box247_gram110_run0 0 0 1 3 (92400763981981) true = box247_gram110_right := by decide +kernel

private def box247_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram110_left.bind (run (encodedSigns sides) 8 0x63106083805363818095a98550316310))).map Grid.toRows)
private def box247_gram111_run0 : Option (Grid 12) := box247_gram111_run0Rows.map Grid.ofRows
private theorem box247_gram111_run0_eq : (box247_gram110_left.bind (run (encodedSigns sides) 8 0x63106083805363818095a98550316310)) = box247_gram111_run0 := by decide +kernel

private theorem box247_gram111_run : box247_gram110_left.bind (run (encodedSigns sides) 8 0x63106083805363818095a98550316310) = box247_gram111_run0 :=
  box247_gram111_run0_eq

private def box247_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram111_run0 0 0 3 5 (-82029097574227) false).map Grid.toRows)
private def box247_gram111_left : Option (Grid 12) := box247_gram111_leftRows.map Grid.ofRows
private theorem box247_gram111_left_eq : splitChild? (encodedSigns sides) box247_gram111_run0 0 0 3 5 (-82029097574227) false = box247_gram111_left := by decide +kernel

private def box247_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram111_run0 0 0 3 5 (-82029097574227) true).map Grid.toRows)
private def box247_gram111_right : Option (Grid 12) := box247_gram111_rightRows.map Grid.ofRows
private theorem box247_gram111_right_eq : splitChild? (encodedSigns sides) box247_gram111_run0 0 0 3 5 (-82029097574227) true = box247_gram111_right := by decide +kernel

private def box247_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram111_left.bind (run (encodedSigns sides) 3 0x918398538153))).map Grid.toRows)
private def box247_gram112_run0 : Option (Grid 12) := box247_gram112_run0Rows.map Grid.ofRows
private theorem box247_gram112_run0_eq : (box247_gram111_left.bind (run (encodedSigns sides) 3 0x918398538153)) = box247_gram112_run0 := by decide +kernel

private theorem box247_gram112_run : box247_gram111_left.bind (run (encodedSigns sides) 3 0x918398538153) = box247_gram112_run0 :=
  box247_gram112_run0_eq

private def box247_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram112_run0 0 0 1 3 (81995649474112) false).map Grid.toRows)
private def box247_gram112_left : Option (Grid 12) := box247_gram112_leftRows.map Grid.ofRows
private theorem box247_gram112_left_eq : splitChild? (encodedSigns sides) box247_gram112_run0 0 0 1 3 (81995649474112) false = box247_gram112_left := by decide +kernel

private def box247_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram112_run0 0 0 1 3 (81995649474112) true).map Grid.toRows)
private def box247_gram112_right : Option (Grid 12) := box247_gram112_rightRows.map Grid.ofRows
private theorem box247_gram112_right_eq : splitChild? (encodedSigns sides) box247_gram112_run0 0 0 1 3 (81995649474112) true = box247_gram112_right := by decide +kernel

private def box247_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram112_left.bind (run (encodedSigns sides) 32 0xb3a943a673a4a5747154a73175316431731043a673a47154a953a143708287317531643143a6643143a673a4a56471546381a731753164317590819573a473949083a163915380534351a7316531503173106310))).map Grid.toRows)
private def box247_gram113_run0 : Option (Grid 12) := box247_gram113_run0Rows.map Grid.ofRows
private theorem box247_gram113_run0_eq : (box247_gram112_left.bind (run (encodedSigns sides) 32 0xb3a943a673a4a5747154a73175316431731043a673a47154a953a143708287317531643143a6643143a673a4a56471546381a731753164317590819573a473949083a163915380534351a7316531503173106310)) = box247_gram113_run0 := by decide +kernel

private def box247_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram113_run0.bind (run (encodedSigns sides) 10 0xb3a943a673a4a5747154a73175316431731043a6))).map Grid.toRows)
private def box247_gram113_run32 : Option (Grid 12) := box247_gram113_run32Rows.map Grid.ofRows
private theorem box247_gram113_run32_eq : (box247_gram113_run0.bind (run (encodedSigns sides) 10 0xb3a943a673a4a5747154a73175316431731043a6)) = box247_gram113_run32 := by decide +kernel

private theorem box247_gram113_run : box247_gram112_left.bind (run (encodedSigns sides) 42 0xb3a943a673a4a5747154a73175316431731043a673a47154a953a143708287317531643143a6643143a673a4a56471546381a731753164317590819573a473949083a163915380534351a7316531503173106310) = box247_gram113_run32 :=
  run_from_eq (encodedSigns sides) 32 10 0xb3a943a673a4a5747154a73175316431731043a673a47154a953a143708287317531643143a6643143a673a4a56471546381a731753164317590819573a473949083a163915380534351a7316531503173106310 box247_gram113_run0_eq (box247_gram113_run32_eq)

private def box247_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram113_run32 0 0 3 5 (-87234999638173) false).map Grid.toRows)
private def box247_gram113_left : Option (Grid 12) := box247_gram113_leftRows.map Grid.ofRows
private theorem box247_gram113_left_eq : splitChild? (encodedSigns sides) box247_gram113_run32 0 0 3 5 (-87234999638173) false = box247_gram113_left := by decide +kernel

private def box247_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram113_run32 0 0 3 5 (-87234999638173) true).map Grid.toRows)
private def box247_gram113_right : Option (Grid 12) := box247_gram113_rightRows.map Grid.ofRows
private theorem box247_gram113_right_eq : splitChild? (encodedSigns sides) box247_gram113_run32 0 0 3 5 (-87234999638173) true = box247_gram113_right := by decide +kernel

private def box247_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram113_left.bind (run (encodedSigns sides) 32 0x74a3a793a95397534371754173417130731073ba43a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba73bab3a9b0a9a6b8b1a8b186a5747154a893a7938793a953a05370828672b891b371b071763175907540731097bab1a8b186a5747154a893a7938793a95370828672b89187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a95370828672638187317631403175907310b8a9b3a9b3a5819573a4a5747154b893a8939083a953985391538053a14370824351a7318731753150317310))).map Grid.toRows)
private def box247_gram114_run0 : Option (Grid 12) := box247_gram114_run0Rows.map Grid.ofRows
private theorem box247_gram114_run0_eq : (box247_gram113_left.bind (run (encodedSigns sides) 32 0x74a3a793a95397534371754173417130731073ba43a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba73bab3a9b0a9a6b8b1a8b186a5747154a893a7938793a953a05370828672b891b371b071763175907540731097bab1a8b186a5747154a893a7938793a95370828672b89187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a95370828672638187317631403175907310b8a9b3a9b3a5819573a4a5747154b893a8939083a953985391538053a14370824351a7318731753150317310)) = box247_gram114_run0 := by decide +kernel

private def box247_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram114_run0.bind (run (encodedSigns sides) 32 0x74a3a793a95397534371754173417130731073ba43a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba73bab3a9b0a9a6b8b1a8b186a5747154a893a7938793a953a05370828672b891b371b071763175907540731097bab1a8b186a5747154a893a7938793a95370828672b89187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154b893a893))).map Grid.toRows)
private def box247_gram114_run32 : Option (Grid 12) := box247_gram114_run32Rows.map Grid.ofRows
private theorem box247_gram114_run32_eq : (box247_gram114_run0.bind (run (encodedSigns sides) 32 0x74a3a793a95397534371754173417130731073ba43a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba73bab3a9b0a9a6b8b1a8b186a5747154a893a7938793a953a05370828672b891b371b071763175907540731097bab1a8b186a5747154a893a7938793a95370828672b89187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154b893a893)) = box247_gram114_run32 := by decide +kernel

private def box247_gram114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram114_run32.bind (run (encodedSigns sides) 32 0x74a3a793a95397534371754173417130731073ba43a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba73bab3a9b0a9a6b8b1a8b186a5747154a893a7938793a953a05370828672b891b371b071763175907540731097bab1a8b186a5747154a893a7938793a953))).map Grid.toRows)
private def box247_gram114_run64 : Option (Grid 12) := box247_gram114_run64Rows.map Grid.ofRows
private theorem box247_gram114_run64_eq : (box247_gram114_run32.bind (run (encodedSigns sides) 32 0x74a3a793a95397534371754173417130731073ba43a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba73bab3a9b0a9a6b8b1a8b186a5747154a893a7938793a953a05370828672b891b371b071763175907540731097bab1a8b186a5747154a893a7938793a953)) = box247_gram114_run64 := by decide +kernel

private def box247_gram114_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram114_run64.bind (run (encodedSigns sides) 23 0x74a3a793a95397534371754173417130731073ba43a6b3a5a5747154a793a9537082b37197b0b590759075407310))).map Grid.toRows)
private def box247_gram114_run96 : Option (Grid 12) := box247_gram114_run96Rows.map Grid.ofRows
private theorem box247_gram114_run96_eq : (box247_gram114_run64.bind (run (encodedSigns sides) 23 0x74a3a793a95397534371754173417130731073ba43a6b3a5a5747154a793a9537082b37197b0b590759075407310)) = box247_gram114_run96 := by decide +kernel

private theorem box247_gram114_run : box247_gram113_left.bind (run (encodedSigns sides) 119 0x74a3a793a95397534371754173417130731073ba43a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba73bab3a9b0a9a6b8b1a8b186a5747154a893a7938793a953a05370828672b891b371b071763175907540731097bab1a8b186a5747154a893a7938793a95370828672b89187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a95370828672638187317631403175907310b8a9b3a9b3a5819573a4a5747154b893a8939083a953985391538053a14370824351a7318731753150317310) = box247_gram114_run96 :=
  run_from_eq (encodedSigns sides) 32 87 0x74a3a793a95397534371754173417130731073ba43a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba73bab3a9b0a9a6b8b1a8b186a5747154a893a7938793a953a05370828672b891b371b071763175907540731097bab1a8b186a5747154a893a7938793a95370828672b89187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a95370828672638187317631403175907310b8a9b3a9b3a5819573a4a5747154b893a8939083a953985391538053a14370824351a7318731753150317310 box247_gram114_run0_eq (run_from_eq (encodedSigns sides) 32 55 0x74a3a793a95397534371754173417130731073ba43a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba73bab3a9b0a9a6b8b1a8b186a5747154a893a7938793a953a05370828672b891b371b071763175907540731097bab1a8b186a5747154a893a7938793a95370828672b89187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154b893a893 box247_gram114_run32_eq (run_from_eq (encodedSigns sides) 32 23 0x74a3a793a95397534371754173417130731073ba43a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba73bab3a9b0a9a6b8b1a8b186a5747154a893a7938793a953a05370828672b891b371b071763175907540731097bab1a8b186a5747154a893a7938793a953 box247_gram114_run64_eq (box247_gram114_run96_eq)))

def box247_gram114 : Tree 12 := .close 119 0x74a3a793a95397534371754173417130731073ba43a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba73bab3a9b0a9a6b8b1a8b186a5747154a893a7938793a953a05370828672b891b371b071763175907540731097bab1a8b186a5747154a893a7938793a95370828672b89187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a95370828672638187317631403175907310b8a9b3a9b3a5819573a4a5747154b893a8939083a953985391538053a14370824351a7318731753150317310
private theorem box247_gram114_checked : box247_gram114.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram113_left = true :=
  Tree.checkToFrom_close_eq box247_gram114_run (by decide +kernel)

private def box247_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram113_right.bind (run (encodedSigns sides) 26 0x704140313170713043a671544073708287317531643175907310819573a463a47154908398539153805370824351873175315031))).map Grid.toRows)
private def box247_gram115_run0 : Option (Grid 12) := box247_gram115_run0Rows.map Grid.ofRows
private theorem box247_gram115_run0_eq : (box247_gram113_right.bind (run (encodedSigns sides) 26 0x704140313170713043a671544073708287317531643175907310819573a463a47154908398539153805370824351873175315031)) = box247_gram115_run0 := by decide +kernel

private theorem box247_gram115_run : box247_gram113_right.bind (run (encodedSigns sides) 26 0x704140313170713043a671544073708287317531643175907310819573a463a47154908398539153805370824351873175315031) = box247_gram115_run0 :=
  box247_gram115_run0_eq

def box247_gram115 : Tree 12 := .close 26 0x704140313170713043a671544073708287317531643175907310819573a463a47154908398539153805370824351873175315031
private theorem box247_gram115_checked : box247_gram115.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram113_right = true :=
  Tree.checkToFrom_close_eq box247_gram115_run (by decide +kernel)

def box247_gram113 : Tree 12 := .split 42 0xb3a943a673a4a5747154a73175316431731043a673a47154a953a143708287317531643143a6643143a673a4a56471546381a731753164317590819573a473949083a163915380534351a7316531503173106310 3 5 (-87234999638173) box247_gram114 box247_gram115
private theorem box247_gram113_checked : box247_gram113.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram112_left = true :=
  Tree.checkToFrom_split_eq box247_gram113_run box247_gram113_left_eq box247_gram113_right_eq box247_gram114_checked box247_gram115_checked

private def box247_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram112_right.bind (run (encodedSigns sides) 16 0xa750945043a664314031759043a664319083a053805363814351863150316310))).map Grid.toRows)
private def box247_gram116_run0 : Option (Grid 12) := box247_gram116_run0Rows.map Grid.ofRows
private theorem box247_gram116_run0_eq : (box247_gram112_right.bind (run (encodedSigns sides) 16 0xa750945043a664314031759043a664319083a053805363814351863150316310)) = box247_gram116_run0 := by decide +kernel

private theorem box247_gram116_run : box247_gram112_right.bind (run (encodedSigns sides) 16 0xa750945043a664314031759043a664319083a053805363814351863150316310) = box247_gram116_run0 :=
  box247_gram116_run0_eq

private def box247_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram116_run0 0 0 3 5 (-87234999638173) false).map Grid.toRows)
private def box247_gram116_left : Option (Grid 12) := box247_gram116_leftRows.map Grid.ofRows
private theorem box247_gram116_left_eq : splitChild? (encodedSigns sides) box247_gram116_run0 0 0 3 5 (-87234999638173) false = box247_gram116_left := by decide +kernel

private def box247_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram116_run0 0 0 3 5 (-87234999638173) true).map Grid.toRows)
private def box247_gram116_right : Option (Grid 12) := box247_gram116_rightRows.map Grid.ofRows
private theorem box247_gram116_right_eq : splitChild? (encodedSigns sides) box247_gram116_run0 0 0 3 5 (-87234999638173) true = box247_gram116_right := by decide +kernel

private def box247_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram116_left.bind (run (encodedSigns sides) 32 0x97a3a953731097baa9b7a5747154a793a9537082759097507540731087ba4097a574a893a793a9537082b8917310b186a5747154a7938793a953b8917590945075407310b1867194a5647082b89187316431403194507310b196819573a4719496839083985391538053435165315031))).map Grid.toRows)
private def box247_gram117_run0 : Option (Grid 12) := box247_gram117_run0Rows.map Grid.ofRows
private theorem box247_gram117_run0_eq : (box247_gram116_left.bind (run (encodedSigns sides) 32 0x97a3a953731097baa9b7a5747154a793a9537082759097507540731087ba4097a574a893a793a9537082b8917310b186a5747154a7938793a953b8917590945075407310b1867194a5647082b89187316431403194507310b196819573a4719496839083985391538053435165315031)) = box247_gram117_run0 := by decide +kernel

private def box247_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram117_run0.bind (run (encodedSigns sides) 24 0x97a3a953731097baa9b7a5747154a793a9537082759097507540731087ba4097a574a893a793a9537082b8917310b186))).map Grid.toRows)
private def box247_gram117_run32 : Option (Grid 12) := box247_gram117_run32Rows.map Grid.ofRows
private theorem box247_gram117_run32_eq : (box247_gram117_run0.bind (run (encodedSigns sides) 24 0x97a3a953731097baa9b7a5747154a793a9537082759097507540731087ba4097a574a893a793a9537082b8917310b186)) = box247_gram117_run32 := by decide +kernel

private theorem box247_gram117_run : box247_gram116_left.bind (run (encodedSigns sides) 56 0x97a3a953731097baa9b7a5747154a793a9537082759097507540731087ba4097a574a893a793a9537082b8917310b186a5747154a7938793a953b8917590945075407310b1867194a5647082b89187316431403194507310b196819573a4719496839083985391538053435165315031) = box247_gram117_run32 :=
  run_from_eq (encodedSigns sides) 32 24 0x97a3a953731097baa9b7a5747154a793a9537082759097507540731087ba4097a574a893a793a9537082b8917310b186a5747154a7938793a953b8917590945075407310b1867194a5647082b89187316431403194507310b196819573a4719496839083985391538053435165315031 box247_gram117_run0_eq (box247_gram117_run32_eq)

def box247_gram117 : Tree 12 := .close 56 0x97a3a953731097baa9b7a5747154a793a9537082759097507540731087ba4097a574a893a793a9537082b8917310b186a5747154a7938793a953b8917590945075407310b1867194a5647082b89187316431403194507310b196819573a4719496839083985391538053435165315031
private theorem box247_gram117_checked : box247_gram117.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram116_left = true :=
  Tree.checkToFrom_close_eq box247_gram117_run (by decide +kernel)

private def box247_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram116_right.bind (run (encodedSigns sides) 32 0x73bab3a9a9b797a3a793a973a953731073a4a5747154a793a9537082873175907540731043a67194a56470829451873164314031879073a47394719490839853915381538053435165315031))).map Grid.toRows)
private def box247_gram118_run0 : Option (Grid 12) := box247_gram118_run0Rows.map Grid.ofRows
private theorem box247_gram118_run0_eq : (box247_gram116_right.bind (run (encodedSigns sides) 32 0x73bab3a9a9b797a3a793a973a953731073a4a5747154a793a9537082873175907540731043a67194a56470829451873164314031879073a47394719490839853915381538053435165315031)) = box247_gram118_run0 := by decide +kernel

private def box247_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram118_run0.bind (run (encodedSigns sides) 6 0x73bab3a9a9b797a3a793a973))).map Grid.toRows)
private def box247_gram118_run32 : Option (Grid 12) := box247_gram118_run32Rows.map Grid.ofRows
private theorem box247_gram118_run32_eq : (box247_gram118_run0.bind (run (encodedSigns sides) 6 0x73bab3a9a9b797a3a793a973)) = box247_gram118_run32 := by decide +kernel

private theorem box247_gram118_run : box247_gram116_right.bind (run (encodedSigns sides) 38 0x73bab3a9a9b797a3a793a973a953731073a4a5747154a793a9537082873175907540731043a67194a56470829451873164314031879073a47394719490839853915381538053435165315031) = box247_gram118_run32 :=
  run_from_eq (encodedSigns sides) 32 6 0x73bab3a9a9b797a3a793a973a953731073a4a5747154a793a9537082873175907540731043a67194a56470829451873164314031879073a47394719490839853915381538053435165315031 box247_gram118_run0_eq (box247_gram118_run32_eq)

def box247_gram118 : Tree 12 := .close 38 0x73bab3a9a9b797a3a793a973a953731073a4a5747154a793a9537082873175907540731043a67194a56470829451873164314031879073a47394719490839853915381538053435165315031
private theorem box247_gram118_checked : box247_gram118.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram116_right = true :=
  Tree.checkToFrom_close_eq box247_gram118_run (by decide +kernel)

def box247_gram116 : Tree 12 := .split 16 0xa750945043a664314031759043a664319083a053805363814351863150316310 3 5 (-87234999638173) box247_gram117 box247_gram118
private theorem box247_gram116_checked : box247_gram116.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram112_right = true :=
  Tree.checkToFrom_split_eq box247_gram116_run box247_gram116_left_eq box247_gram116_right_eq box247_gram117_checked box247_gram118_checked

def box247_gram112 : Tree 12 := .split 3 0x918398538153 1 3 (81995649474112) box247_gram113 box247_gram116
private theorem box247_gram112_checked : box247_gram112.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram111_left = true :=
  Tree.checkToFrom_split_eq box247_gram112_run box247_gram112_left_eq box247_gram112_right_eq box247_gram113_checked box247_gram116_checked

private def box247_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram111_right.bind (run (encodedSigns sides) 16 0x73a443a6643143a66381a7316431759073a4a794739491839083985381534351))).map Grid.toRows)
private def box247_gram119_run0 : Option (Grid 12) := box247_gram119_run0Rows.map Grid.ofRows
private theorem box247_gram119_run0_eq : (box247_gram111_right.bind (run (encodedSigns sides) 16 0x73a443a6643143a66381a7316431759073a4a794739491839083985381534351)) = box247_gram119_run0 := by decide +kernel

private theorem box247_gram119_run : box247_gram111_right.bind (run (encodedSigns sides) 16 0x73a443a6643143a66381a7316431759073a4a794739491839083985381534351) = box247_gram119_run0 :=
  box247_gram119_run0_eq

private def box247_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram119_run0 0 0 1 3 (81995649474112) false).map Grid.toRows)
private def box247_gram119_left : Option (Grid 12) := box247_gram119_leftRows.map Grid.ofRows
private theorem box247_gram119_left_eq : splitChild? (encodedSigns sides) box247_gram119_run0 0 0 1 3 (81995649474112) false = box247_gram119_left := by decide +kernel

private def box247_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram119_run0 0 0 1 3 (81995649474112) true).map Grid.toRows)
private def box247_gram119_right : Option (Grid 12) := box247_gram119_rightRows.map Grid.ofRows
private theorem box247_gram119_right_eq : splitChild? (encodedSigns sides) box247_gram119_run0 0 0 1 3 (81995649474112) true = box247_gram119_right := by decide +kernel

private def box247_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram119_left.bind (run (encodedSigns sides) 26 0x73417130731043a673a471547082873175316431759043a6819573a463a487947154908384639153805343517531643150316310))).map Grid.toRows)
private def box247_gram120_run0 : Option (Grid 12) := box247_gram120_run0Rows.map Grid.ofRows
private theorem box247_gram120_run0_eq : (box247_gram119_left.bind (run (encodedSigns sides) 26 0x73417130731043a673a471547082873175316431759043a6819573a463a487947154908384639153805343517531643150316310)) = box247_gram120_run0 := by decide +kernel

private theorem box247_gram120_run : box247_gram119_left.bind (run (encodedSigns sides) 26 0x73417130731043a673a471547082873175316431759043a6819573a463a487947154908384639153805343517531643150316310) = box247_gram120_run0 :=
  box247_gram120_run0_eq

def box247_gram120 : Tree 12 := .close 26 0x73417130731043a673a471547082873175316431759043a6819573a463a487947154908384639153805343517531643150316310
private theorem box247_gram120_checked : box247_gram120.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram119_left = true :=
  Tree.checkToFrom_close_eq box247_gram120_run (by decide +kernel)

private def box247_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram119_right.bind (run (encodedSigns sides) 30 0x704170314031713043a673a471547082873175316431754043a6819573a47062763164316031403143a6715491538053638143517531643150316310))).map Grid.toRows)
private def box247_gram121_run0 : Option (Grid 12) := box247_gram121_run0Rows.map Grid.ofRows
private theorem box247_gram121_run0_eq : (box247_gram119_right.bind (run (encodedSigns sides) 30 0x704170314031713043a673a471547082873175316431754043a6819573a47062763164316031403143a6715491538053638143517531643150316310)) = box247_gram121_run0 := by decide +kernel

private theorem box247_gram121_run : box247_gram119_right.bind (run (encodedSigns sides) 30 0x704170314031713043a673a471547082873175316431754043a6819573a47062763164316031403143a6715491538053638143517531643150316310) = box247_gram121_run0 :=
  box247_gram121_run0_eq

def box247_gram121 : Tree 12 := .close 30 0x704170314031713043a673a471547082873175316431754043a6819573a47062763164316031403143a6715491538053638143517531643150316310
private theorem box247_gram121_checked : box247_gram121.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram119_right = true :=
  Tree.checkToFrom_close_eq box247_gram121_run (by decide +kernel)

def box247_gram119 : Tree 12 := .split 16 0x73a443a6643143a66381a7316431759073a4a794739491839083985381534351 1 3 (81995649474112) box247_gram120 box247_gram121
private theorem box247_gram119_checked : box247_gram119.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram111_right = true :=
  Tree.checkToFrom_split_eq box247_gram119_run box247_gram119_left_eq box247_gram119_right_eq box247_gram120_checked box247_gram121_checked

def box247_gram111 : Tree 12 := .split 8 0x63106083805363818095a98550316310 3 5 (-82029097574227) box247_gram112 box247_gram119
private theorem box247_gram111_checked : box247_gram111.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram110_left = true :=
  Tree.checkToFrom_split_eq box247_gram111_run box247_gram111_left_eq box247_gram111_right_eq box247_gram112_checked box247_gram119_checked

private def box247_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram110_right.bind (run (encodedSigns sides) 15 0x43a66381a731a186a985a863816363818631653163108095602121307310))).map Grid.toRows)
private def box247_gram122_run0 : Option (Grid 12) := box247_gram122_run0Rows.map Grid.ofRows
private theorem box247_gram122_run0_eq : (box247_gram110_right.bind (run (encodedSigns sides) 15 0x43a66381a731a186a985a863816363818631653163108095602121307310)) = box247_gram122_run0 := by decide +kernel

private theorem box247_gram122_run : box247_gram110_right.bind (run (encodedSigns sides) 15 0x43a66381a731a186a985a863816363818631653163108095602121307310) = box247_gram122_run0 :=
  box247_gram122_run0_eq

private def box247_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram122_run0 0 0 3 5 (-82029097574227) false).map Grid.toRows)
private def box247_gram122_left : Option (Grid 12) := box247_gram122_leftRows.map Grid.ofRows
private theorem box247_gram122_left_eq : splitChild? (encodedSigns sides) box247_gram122_run0 0 0 3 5 (-82029097574227) false = box247_gram122_left := by decide +kernel

private def box247_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram122_run0 0 0 3 5 (-82029097574227) true).map Grid.toRows)
private def box247_gram122_right : Option (Grid 12) := box247_gram122_rightRows.map Grid.ofRows
private theorem box247_gram122_right_eq : splitChild? (encodedSigns sides) box247_gram122_run0 0 0 3 5 (-82029097574227) true = box247_gram122_right := by decide +kernel

private def box247_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram122_left.bind (run (encodedSigns sides) 32 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a4216332813210216332813210216332813210216332817590a750321065a8a89390832163a953805332815061a541a0317590321065a873a49083608321639853a153a05380533281506143516531))).map Grid.toRows)
private def box247_gram123_run0 : Option (Grid 12) := box247_gram123_run0Rows.map Grid.ofRows
private theorem box247_gram123_run0_eq : (box247_gram122_left.bind (run (encodedSigns sides) 32 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a4216332813210216332813210216332813210216332817590a750321065a8a89390832163a953805332815061a541a0317590321065a873a49083608321639853a153a05380533281506143516531)) = box247_gram123_run0 := by decide +kernel

private def box247_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram123_run0.bind (run (encodedSigns sides) 32 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163328132102163328132102163))).map Grid.toRows)
private def box247_gram123_run32 : Option (Grid 12) := box247_gram123_run32Rows.map Grid.ofRows
private theorem box247_gram123_run32_eq : (box247_gram123_run0.bind (run (encodedSigns sides) 32 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163328132102163328132102163)) = box247_gram123_run32 := by decide +kernel

private def box247_gram123_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram123_run32.bind (run (encodedSigns sides) 13 0x71a4a7818721213071a4a78132818721213071a42163a7813281))).map Grid.toRows)
private def box247_gram123_run64 : Option (Grid 12) := box247_gram123_run64Rows.map Grid.ofRows
private theorem box247_gram123_run64_eq : (box247_gram123_run32.bind (run (encodedSigns sides) 13 0x71a4a7818721213071a4a78132818721213071a42163a7813281)) = box247_gram123_run64 := by decide +kernel

private theorem box247_gram123_run : box247_gram122_left.bind (run (encodedSigns sides) 77 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a4216332813210216332813210216332813210216332817590a750321065a8a89390832163a953805332815061a541a0317590321065a873a49083608321639853a153a05380533281506143516531) = box247_gram123_run64 :=
  run_from_eq (encodedSigns sides) 32 45 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a4216332813210216332813210216332813210216332817590a750321065a8a89390832163a953805332815061a541a0317590321065a873a49083608321639853a153a05380533281506143516531 box247_gram123_run0_eq (run_from_eq (encodedSigns sides) 32 13 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163328132102163328132102163 box247_gram123_run32_eq (box247_gram123_run64_eq))

private def box247_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram123_run64 0 0 1 3 (102805878489850) false).map Grid.toRows)
private def box247_gram123_left : Option (Grid 12) := box247_gram123_leftRows.map Grid.ofRows
private theorem box247_gram123_left_eq : splitChild? (encodedSigns sides) box247_gram123_run64 0 0 1 3 (102805878489850) false = box247_gram123_left := by decide +kernel

private def box247_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram123_run64 0 0 1 3 (102805878489850) true).map Grid.toRows)
private def box247_gram123_right : Option (Grid 12) := box247_gram123_rightRows.map Grid.ofRows
private theorem box247_gram123_right_eq : splitChild? (encodedSigns sides) box247_gram123_run64 0 0 1 3 (102805878489850) true = box247_gram123_right := by decide +kernel

private def box247_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram123_left.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a73176317590945075407310409773a471a470625061763160314031a75094507540731043a671a4a56465839083805370626381506164517631a03140317590a7507540a18673a4a5646583816376437062506164514351863176316531a0316031403173106310))).map Grid.toRows)
private def box247_gram124_run0 : Option (Grid 12) := box247_gram124_run0Rows.map Grid.ofRows
private theorem box247_gram124_run0_eq : (box247_gram123_left.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a73176317590945075407310409773a471a470625061763160314031a75094507540731043a671a4a56465839083805370626381506164517631a03140317590a7507540a18673a4a5646583816376437062506164514351863176316531a0316031403173106310)) = box247_gram124_run0 := by decide +kernel

private def box247_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram124_run0.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a73176317590945075407310409773a471a470625061763160314031a75094507540731043a671a4))).map Grid.toRows)
private def box247_gram124_run32 : Option (Grid 12) := box247_gram124_run32Rows.map Grid.ofRows
private theorem box247_gram124_run32_eq : (box247_gram124_run0.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a73176317590945075407310409773a471a470625061763160314031a75094507540731043a671a4)) = box247_gram124_run32 := by decide +kernel

private def box247_gram124_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram124_run32.bind (run (encodedSigns sides) 22 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a953))).map Grid.toRows)
private def box247_gram124_run64 : Option (Grid 12) := box247_gram124_run64Rows.map Grid.ofRows
private theorem box247_gram124_run64_eq : (box247_gram124_run32.bind (run (encodedSigns sides) 22 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a953)) = box247_gram124_run64 := by decide +kernel

private theorem box247_gram124_run : box247_gram123_left.bind (run (encodedSigns sides) 86 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a73176317590945075407310409773a471a470625061763160314031a75094507540731043a671a4a56465839083805370626381506164517631a03140317590a7507540a18673a4a5646583816376437062506164514351863176316531a0316031403173106310) = box247_gram124_run64 :=
  run_from_eq (encodedSigns sides) 32 54 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a73176317590945075407310409773a471a470625061763160314031a75094507540731043a671a4a56465839083805370626381506164517631a03140317590a7507540a18673a4a5646583816376437062506164514351863176316531a0316031403173106310 box247_gram124_run0_eq (run_from_eq (encodedSigns sides) 32 22 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a73176317590945075407310409773a471a470625061763160314031a75094507540731043a671a4 box247_gram124_run32_eq (box247_gram124_run64_eq))

def box247_gram124 : Tree 12 := .close 86 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a73176317590945075407310409773a471a470625061763160314031a75094507540731043a671a4a56465839083805370626381506164517631a03140317590a7507540a18673a4a5646583816376437062506164514351863176316531a0316031403173106310
private theorem box247_gram124_checked : box247_gram124.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram123_left = true :=
  Tree.checkToFrom_close_eq box247_gram124_run (by decide +kernel)

private def box247_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram123_right.bind (run (encodedSigns sides) 5 0x81638162863121306310))).map Grid.toRows)
private def box247_gram125_run0 : Option (Grid 12) := box247_gram125_run0Rows.map Grid.ofRows
private theorem box247_gram125_run0_eq : (box247_gram123_right.bind (run (encodedSigns sides) 5 0x81638162863121306310)) = box247_gram125_run0 := by decide +kernel

private theorem box247_gram125_run : box247_gram123_right.bind (run (encodedSigns sides) 5 0x81638162863121306310) = box247_gram125_run0 :=
  box247_gram125_run0_eq

def box247_gram125 : Tree 12 := .close 5 0x81638162863121306310
private theorem box247_gram125_checked : box247_gram125.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram123_right = true :=
  Tree.checkToFrom_close_eq box247_gram125_run (by decide +kernel)

def box247_gram123 : Tree 12 := .split 77 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a4216332813210216332813210216332813210216332817590a750321065a8a89390832163a953805332815061a541a0317590321065a873a49083608321639853a153a05380533281506143516531 1 3 (102805878489850) box247_gram124 box247_gram125
private theorem box247_gram123_checked : box247_gram123.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram122_left = true :=
  Tree.checkToFrom_split_eq box247_gram123_run box247_gram123_left_eq box247_gram123_right_eq box247_gram124_checked box247_gram125_checked

private def box247_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram122_right.bind (run (encodedSigns sides) 14 0x3281216332813210216332102163328143a62163a053328164516583))).map Grid.toRows)
private def box247_gram126_run0 : Option (Grid 12) := box247_gram126_run0Rows.map Grid.ofRows
private theorem box247_gram126_run0_eq : (box247_gram122_right.bind (run (encodedSigns sides) 14 0x3281216332813210216332102163328143a62163a053328164516583)) = box247_gram126_run0 := by decide +kernel

private theorem box247_gram126_run : box247_gram122_right.bind (run (encodedSigns sides) 14 0x3281216332813210216332102163328143a62163a053328164516583) = box247_gram126_run0 :=
  box247_gram126_run0_eq

private def box247_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram126_run0 0 0 1 3 (102805878489850) false).map Grid.toRows)
private def box247_gram126_left : Option (Grid 12) := box247_gram126_leftRows.map Grid.ofRows
private theorem box247_gram126_left_eq : splitChild? (encodedSigns sides) box247_gram126_run0 0 0 1 3 (102805878489850) false = box247_gram126_left := by decide +kernel

private def box247_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box247_gram126_run0 0 0 1 3 (102805878489850) true).map Grid.toRows)
private def box247_gram126_right : Option (Grid 12) := box247_gram126_rightRows.map Grid.ofRows
private theorem box247_gram126_right_eq : splitChild? (encodedSigns sides) box247_gram126_run0 0 0 1 3 (102805878489850) true = box247_gram126_right := by decide +kernel

private def box247_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram126_left.bind (run (encodedSigns sides) 32 0x31a4a1747154a793a173a95375417341a73175407130731073a470627631731043a673a471a4a1637062763164317590a7507350754043a673a47194a56465839153a143a043706263817631643140317590945043a673a491839083815380536451435165316031503140316310))).map Grid.toRows)
private def box247_gram127_run0 : Option (Grid 12) := box247_gram127_run0Rows.map Grid.ofRows
private theorem box247_gram127_run0_eq : (box247_gram126_left.bind (run (encodedSigns sides) 32 0x31a4a1747154a793a173a95375417341a73175407130731073a470627631731043a673a471a4a1637062763164317590a7507350754043a673a47194a56465839153a143a043706263817631643140317590945043a673a491839083815380536451435165316031503140316310)) = box247_gram127_run0 := by decide +kernel

private def box247_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram127_run0.bind (run (encodedSigns sides) 23 0x31a4a1747154a793a173a95375417341a73175407130731073a470627631731043a673a471a4a163706276316431))).map Grid.toRows)
private def box247_gram127_run32 : Option (Grid 12) := box247_gram127_run32Rows.map Grid.ofRows
private theorem box247_gram127_run32_eq : (box247_gram127_run0.bind (run (encodedSigns sides) 23 0x31a4a1747154a793a173a95375417341a73175407130731073a470627631731043a673a471a4a163706276316431)) = box247_gram127_run32 := by decide +kernel

private theorem box247_gram127_run : box247_gram126_left.bind (run (encodedSigns sides) 55 0x31a4a1747154a793a173a95375417341a73175407130731073a470627631731043a673a471a4a1637062763164317590a7507350754043a673a47194a56465839153a143a043706263817631643140317590945043a673a491839083815380536451435165316031503140316310) = box247_gram127_run32 :=
  run_from_eq (encodedSigns sides) 32 23 0x31a4a1747154a793a173a95375417341a73175407130731073a470627631731043a673a471a4a1637062763164317590a7507350754043a673a47194a56465839153a143a043706263817631643140317590945043a673a491839083815380536451435165316031503140316310 box247_gram127_run0_eq (box247_gram127_run32_eq)

def box247_gram127 : Tree 12 := .close 55 0x31a4a1747154a793a173a95375417341a73175407130731073a470627631731043a673a471a4a1637062763164317590a7507350754043a673a47194a56465839153a143a043706263817631643140317590945043a673a491839083815380536451435165316031503140316310
private theorem box247_gram127_checked : box247_gram127.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram126_left = true :=
  Tree.checkToFrom_close_eq box247_gram127_run (by decide +kernel)

private def box247_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram126_right.bind (run (encodedSigns sides) 8 0x81636382816263813261863121306310))).map Grid.toRows)
private def box247_gram128_run0 : Option (Grid 12) := box247_gram128_run0Rows.map Grid.ofRows
private theorem box247_gram128_run0_eq : (box247_gram126_right.bind (run (encodedSigns sides) 8 0x81636382816263813261863121306310)) = box247_gram128_run0 := by decide +kernel

private theorem box247_gram128_run : box247_gram126_right.bind (run (encodedSigns sides) 8 0x81636382816263813261863121306310) = box247_gram128_run0 :=
  box247_gram128_run0_eq

def box247_gram128 : Tree 12 := .close 8 0x81636382816263813261863121306310
private theorem box247_gram128_checked : box247_gram128.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram126_right = true :=
  Tree.checkToFrom_close_eq box247_gram128_run (by decide +kernel)

def box247_gram126 : Tree 12 := .split 14 0x3281216332813210216332102163328143a62163a053328164516583 1 3 (102805878489850) box247_gram127 box247_gram128
private theorem box247_gram126_checked : box247_gram126.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram122_right = true :=
  Tree.checkToFrom_split_eq box247_gram126_run box247_gram126_left_eq box247_gram126_right_eq box247_gram127_checked box247_gram128_checked

def box247_gram122 : Tree 12 := .split 15 0x43a66381a731a186a985a863816363818631653163108095602121307310 3 5 (-82029097574227) box247_gram123 box247_gram126
private theorem box247_gram122_checked : box247_gram122.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram110_right = true :=
  Tree.checkToFrom_split_eq box247_gram122_run box247_gram122_left_eq box247_gram122_right_eq box247_gram123_checked box247_gram126_checked

def box247_gram110 : Tree 12 := .split 1 0x9853 1 3 (92400763981981) box247_gram111 box247_gram122
theorem box247_gram110_checked : box247_gram110.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram96_right = true :=
  Tree.checkToFrom_split_eq box247_gram110_run box247_gram110_left_eq box247_gram110_right_eq box247_gram111_checked box247_gram122_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768

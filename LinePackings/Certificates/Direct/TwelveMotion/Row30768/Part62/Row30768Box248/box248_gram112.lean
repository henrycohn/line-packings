module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box248.Bounds

/-! # Motion replay on coherence interval 248
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box248_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram98_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box248_gram112_run0 : Option (Grid 12) := box248_gram112_run0Rows.map Grid.ofRows
private theorem box248_gram112_run0_eq : (box248_gram98_right.bind (run (encodedSigns sides) 1 0x9853)) = box248_gram112_run0 := by decide +kernel

private theorem box248_gram112_run : box248_gram98_right.bind (run (encodedSigns sides) 1 0x9853) = box248_gram112_run0 :=
  box248_gram112_run0_eq

private def box248_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram112_run0 0 0 1 3 (92420773423181) false).map Grid.toRows)
private def box248_gram112_left : Option (Grid 12) := box248_gram112_leftRows.map Grid.ofRows
private theorem box248_gram112_left_eq : splitChild? (encodedSigns sides) box248_gram112_run0 0 0 1 3 (92420773423181) false = box248_gram112_left := by decide +kernel

private def box248_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram112_run0 0 0 1 3 (92420773423181) true).map Grid.toRows)
private def box248_gram112_right : Option (Grid 12) := box248_gram112_rightRows.map Grid.ofRows
private theorem box248_gram112_right_eq : splitChild? (encodedSigns sides) box248_gram112_run0 0 0 1 3 (92420773423181) true = box248_gram112_right := by decide +kernel

private def box248_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram112_left.bind (run (encodedSigns sides) 8 0x6310a985608380536381631080955031))).map Grid.toRows)
private def box248_gram113_run0 : Option (Grid 12) := box248_gram113_run0Rows.map Grid.ofRows
private theorem box248_gram113_run0_eq : (box248_gram112_left.bind (run (encodedSigns sides) 8 0x6310a985608380536381631080955031)) = box248_gram113_run0 := by decide +kernel

private theorem box248_gram113_run : box248_gram112_left.bind (run (encodedSigns sides) 8 0x6310a985608380536381631080955031) = box248_gram113_run0 :=
  box248_gram113_run0_eq

private def box248_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram113_run0 0 0 3 5 (-82038054007724) false).map Grid.toRows)
private def box248_gram113_left : Option (Grid 12) := box248_gram113_leftRows.map Grid.ofRows
private theorem box248_gram113_left_eq : splitChild? (encodedSigns sides) box248_gram113_run0 0 0 3 5 (-82038054007724) false = box248_gram113_left := by decide +kernel

private def box248_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram113_run0 0 0 3 5 (-82038054007724) true).map Grid.toRows)
private def box248_gram113_right : Option (Grid 12) := box248_gram113_rightRows.map Grid.ofRows
private theorem box248_gram113_right_eq : splitChild? (encodedSigns sides) box248_gram113_run0 0 0 3 5 (-82038054007724) true = box248_gram113_right := by decide +kernel

private def box248_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram113_left.bind (run (encodedSigns sides) 3 0x918398538153))).map Grid.toRows)
private def box248_gram114_run0 : Option (Grid 12) := box248_gram114_run0Rows.map Grid.ofRows
private theorem box248_gram114_run0_eq : (box248_gram113_left.bind (run (encodedSigns sides) 3 0x918398538153)) = box248_gram114_run0 := by decide +kernel

private theorem box248_gram114_run : box248_gram113_left.bind (run (encodedSigns sides) 3 0x918398538153) = box248_gram114_run0 :=
  box248_gram114_run0_eq

private def box248_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram114_run0 0 0 1 3 (82023512792456) false).map Grid.toRows)
private def box248_gram114_left : Option (Grid 12) := box248_gram114_leftRows.map Grid.ofRows
private theorem box248_gram114_left_eq : splitChild? (encodedSigns sides) box248_gram114_run0 0 0 1 3 (82023512792456) false = box248_gram114_left := by decide +kernel

private def box248_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram114_run0 0 0 1 3 (82023512792456) true).map Grid.toRows)
private def box248_gram114_right : Option (Grid 12) := box248_gram114_rightRows.map Grid.ofRows
private theorem box248_gram114_right_eq : splitChild? (encodedSigns sides) box248_gram114_run0 0 0 1 3 (82023512792456) true = box248_gram114_right := by decide +kernel

private def box248_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram114_left.bind (run (encodedSigns sides) 32 0x73a4a5747154a73175317310b3a943a673a47154a953a143708287317531643143a673a4a5647154a7317531643143a6638164317590819573a473949083a163915380534351a7316531503173106310))).map Grid.toRows)
private def box248_gram115_run0 : Option (Grid 12) := box248_gram115_run0Rows.map Grid.ofRows
private theorem box248_gram115_run0_eq : (box248_gram114_left.bind (run (encodedSigns sides) 32 0x73a4a5747154a73175317310b3a943a673a47154a953a143708287317531643143a673a4a5647154a7317531643143a6638164317590819573a473949083a163915380534351a7316531503173106310)) = box248_gram115_run0 := by decide +kernel

private def box248_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram115_run0.bind (run (encodedSigns sides) 8 0x73a4a5747154a73175317310b3a943a6))).map Grid.toRows)
private def box248_gram115_run32 : Option (Grid 12) := box248_gram115_run32Rows.map Grid.ofRows
private theorem box248_gram115_run32_eq : (box248_gram115_run0.bind (run (encodedSigns sides) 8 0x73a4a5747154a73175317310b3a943a6)) = box248_gram115_run32 := by decide +kernel

private theorem box248_gram115_run : box248_gram114_left.bind (run (encodedSigns sides) 40 0x73a4a5747154a73175317310b3a943a673a47154a953a143708287317531643143a673a4a5647154a7317531643143a6638164317590819573a473949083a163915380534351a7316531503173106310) = box248_gram115_run32 :=
  run_from_eq (encodedSigns sides) 32 8 0x73a4a5747154a73175317310b3a943a673a47154a953a143708287317531643143a673a4a5647154a7317531643143a6638164317590819573a473949083a163915380534351a7316531503173106310 box248_gram115_run0_eq (box248_gram115_run32_eq)

private def box248_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram115_run32 0 0 3 5 (-87238138444613) false).map Grid.toRows)
private def box248_gram115_left : Option (Grid 12) := box248_gram115_leftRows.map Grid.ofRows
private theorem box248_gram115_left_eq : splitChild? (encodedSigns sides) box248_gram115_run32 0 0 3 5 (-87238138444613) false = box248_gram115_left := by decide +kernel

private def box248_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram115_run32 0 0 3 5 (-87238138444613) true).map Grid.toRows)
private def box248_gram115_right : Option (Grid 12) := box248_gram115_rightRows.map Grid.ofRows
private theorem box248_gram115_right_eq : splitChild? (encodedSigns sides) box248_gram115_run32 0 0 3 5 (-87238138444613) true = box248_gram115_right := by decide +kernel

private def box248_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram115_left.bind (run (encodedSigns sides) 32 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73baa6b8b1a8b186b8a5b3a5b0a5a5747154a893a793a953a05370828672b891b371b071763197b0b59075907540731097bab0a9b1a8b186a5747154a893a7938793a953a05370828672b891b071763175907540731097bab0a9b1a8b186a5747154a893a7938793a953a05370828672b89187317631759075407310b1a8b186a5747154a893a793a95370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a953708286726381945187317631403175907310b8a9b3a9b3a5819573a4a5747154b893a8939083a953985391538053a14370824351a731873175315031))).map Grid.toRows)
private def box248_gram116_run0 : Option (Grid 12) := box248_gram116_run0Rows.map Grid.ofRows
private theorem box248_gram116_run0_eq : (box248_gram115_left.bind (run (encodedSigns sides) 32 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73baa6b8b1a8b186b8a5b3a5b0a5a5747154a893a793a953a05370828672b891b371b071763197b0b59075907540731097bab0a9b1a8b186a5747154a893a7938793a953a05370828672b891b071763175907540731097bab0a9b1a8b186a5747154a893a7938793a953a05370828672b89187317631759075407310b1a8b186a5747154a893a793a95370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a953708286726381945187317631403175907310b8a9b3a9b3a5819573a4a5747154b893a8939083a953985391538053a14370824351a731873175315031)) = box248_gram116_run0 := by decide +kernel

private def box248_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram116_run0.bind (run (encodedSigns sides) 32 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73baa6b8b1a8b186b8a5b3a5b0a5a5747154a893a793a953a05370828672b891b371b071763197b0b59075907540731097bab0a9b1a8b186a5747154a893a7938793a953a05370828672b891b071763175907540731097bab0a9b1a8b186a5747154a893a7938793a953a05370828672b89187317631759075407310b1a8b186a5747154a893a793a95370828672b891873176316431759075407310b1a8b186a5747154b893a893))).map Grid.toRows)
private def box248_gram116_run32 : Option (Grid 12) := box248_gram116_run32Rows.map Grid.ofRows
private theorem box248_gram116_run32_eq : (box248_gram116_run0.bind (run (encodedSigns sides) 32 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73baa6b8b1a8b186b8a5b3a5b0a5a5747154a893a793a953a05370828672b891b371b071763197b0b59075907540731097bab0a9b1a8b186a5747154a893a7938793a953a05370828672b891b071763175907540731097bab0a9b1a8b186a5747154a893a7938793a953a05370828672b89187317631759075407310b1a8b186a5747154a893a793a95370828672b891873176316431759075407310b1a8b186a5747154b893a893)) = box248_gram116_run32 := by decide +kernel

private def box248_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram116_run32.bind (run (encodedSigns sides) 32 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73baa6b8b1a8b186b8a5b3a5b0a5a5747154a893a793a953a05370828672b891b371b071763197b0b59075907540731097bab0a9b1a8b186a5747154a893a7938793a953a05370828672b891b071763175907540731097bab0a9b1a8b186a5747154a893a7938793))).map Grid.toRows)
private def box248_gram116_run64 : Option (Grid 12) := box248_gram116_run64Rows.map Grid.ofRows
private theorem box248_gram116_run64_eq : (box248_gram116_run32.bind (run (encodedSigns sides) 32 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73baa6b8b1a8b186b8a5b3a5b0a5a5747154a893a793a953a05370828672b891b371b071763197b0b59075907540731097bab0a9b1a8b186a5747154a893a7938793a953a05370828672b891b071763175907540731097bab0a9b1a8b186a5747154a893a7938793)) = box248_gram116_run64 := by decide +kernel

private def box248_gram116_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram116_run64.bind (run (encodedSigns sides) 32 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73baa6b8b1a8b186b8a5b3a5b0a5a5747154a893a793a953a05370828672b891b371b071763197b0))).map Grid.toRows)
private def box248_gram116_run96 : Option (Grid 12) := box248_gram116_run96Rows.map Grid.ofRows
private theorem box248_gram116_run96_eq : (box248_gram116_run64.bind (run (encodedSigns sides) 32 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73baa6b8b1a8b186b8a5b3a5b0a5a5747154a893a793a953a05370828672b891b371b071763197b0)) = box248_gram116_run96 := by decide +kernel

private def box248_gram116_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram116_run96.bind (run (encodedSigns sides) 9 0x704140313170713073ba409743a6b3a5a574))).map Grid.toRows)
private def box248_gram116_run128 : Option (Grid 12) := box248_gram116_run128Rows.map Grid.ofRows
private theorem box248_gram116_run128_eq : (box248_gram116_run96.bind (run (encodedSigns sides) 9 0x704140313170713073ba409743a6b3a5a574)) = box248_gram116_run128 := by decide +kernel

private theorem box248_gram116_run : box248_gram115_left.bind (run (encodedSigns sides) 137 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73baa6b8b1a8b186b8a5b3a5b0a5a5747154a893a793a953a05370828672b891b371b071763197b0b59075907540731097bab0a9b1a8b186a5747154a893a7938793a953a05370828672b891b071763175907540731097bab0a9b1a8b186a5747154a893a7938793a953a05370828672b89187317631759075407310b1a8b186a5747154a893a793a95370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a953708286726381945187317631403175907310b8a9b3a9b3a5819573a4a5747154b893a8939083a953985391538053a14370824351a731873175315031) = box248_gram116_run128 :=
  run_from_eq (encodedSigns sides) 32 105 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73baa6b8b1a8b186b8a5b3a5b0a5a5747154a893a793a953a05370828672b891b371b071763197b0b59075907540731097bab0a9b1a8b186a5747154a893a7938793a953a05370828672b891b071763175907540731097bab0a9b1a8b186a5747154a893a7938793a953a05370828672b89187317631759075407310b1a8b186a5747154a893a793a95370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a953708286726381945187317631403175907310b8a9b3a9b3a5819573a4a5747154b893a8939083a953985391538053a14370824351a731873175315031 box248_gram116_run0_eq (run_from_eq (encodedSigns sides) 32 73 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73baa6b8b1a8b186b8a5b3a5b0a5a5747154a893a793a953a05370828672b891b371b071763197b0b59075907540731097bab0a9b1a8b186a5747154a893a7938793a953a05370828672b891b071763175907540731097bab0a9b1a8b186a5747154a893a7938793a953a05370828672b89187317631759075407310b1a8b186a5747154a893a793a95370828672b891873176316431759075407310b1a8b186a5747154b893a893 box248_gram116_run32_eq (run_from_eq (encodedSigns sides) 32 41 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73baa6b8b1a8b186b8a5b3a5b0a5a5747154a893a793a953a05370828672b891b371b071763197b0b59075907540731097bab0a9b1a8b186a5747154a893a7938793a953a05370828672b891b071763175907540731097bab0a9b1a8b186a5747154a893a7938793 box248_gram116_run64_eq (run_from_eq (encodedSigns sides) 32 9 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73baa6b8b1a8b186b8a5b3a5b0a5a5747154a893a793a953a05370828672b891b371b071763197b0 box248_gram116_run96_eq (box248_gram116_run128_eq))))

def box248_gram116 : Tree 12 := .close 137 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73baa6b8b1a8b186b8a5b3a5b0a5a5747154a893a793a953a05370828672b891b371b071763197b0b59075907540731097bab0a9b1a8b186a5747154a893a7938793a953a05370828672b891b071763175907540731097bab0a9b1a8b186a5747154a893a7938793a953a05370828672b89187317631759075407310b1a8b186a5747154a893a793a95370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a953708286726381945187317631403175907310b8a9b3a9b3a5819573a4a5747154b893a8939083a953985391538053a14370824351a731873175315031
private theorem box248_gram116_checked : box248_gram116.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram115_left = true :=
  Tree.checkToFrom_close_eq box248_gram116_run (by decide +kernel)

private def box248_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram115_right.bind (run (encodedSigns sides) 18 0x73417130731043a671547082873175316431731073a463a4715481538053435175315031))).map Grid.toRows)
private def box248_gram117_run0 : Option (Grid 12) := box248_gram117_run0Rows.map Grid.ofRows
private theorem box248_gram117_run0_eq : (box248_gram115_right.bind (run (encodedSigns sides) 18 0x73417130731043a671547082873175316431731073a463a4715481538053435175315031)) = box248_gram117_run0 := by decide +kernel

private theorem box248_gram117_run : box248_gram115_right.bind (run (encodedSigns sides) 18 0x73417130731043a671547082873175316431731073a463a4715481538053435175315031) = box248_gram117_run0 :=
  box248_gram117_run0_eq

def box248_gram117 : Tree 12 := .close 18 0x73417130731043a671547082873175316431731073a463a4715481538053435175315031
private theorem box248_gram117_checked : box248_gram117.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram115_right = true :=
  Tree.checkToFrom_close_eq box248_gram117_run (by decide +kernel)

def box248_gram115 : Tree 12 := .split 40 0x73a4a5747154a73175317310b3a943a673a47154a953a143708287317531643143a673a4a5647154a7317531643143a6638164317590819573a473949083a163915380534351a7316531503173106310 3 5 (-87238138444613) box248_gram116 box248_gram117
private theorem box248_gram115_checked : box248_gram115.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram114_left = true :=
  Tree.checkToFrom_split_eq box248_gram115_run box248_gram115_left_eq box248_gram115_right_eq box248_gram116_checked box248_gram117_checked

private def box248_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram114_right.bind (run (encodedSigns sides) 16 0xa750945043a664314031759043a664319083a053805363814351863150316310))).map Grid.toRows)
private def box248_gram118_run0 : Option (Grid 12) := box248_gram118_run0Rows.map Grid.ofRows
private theorem box248_gram118_run0_eq : (box248_gram114_right.bind (run (encodedSigns sides) 16 0xa750945043a664314031759043a664319083a053805363814351863150316310)) = box248_gram118_run0 := by decide +kernel

private theorem box248_gram118_run : box248_gram114_right.bind (run (encodedSigns sides) 16 0xa750945043a664314031759043a664319083a053805363814351863150316310) = box248_gram118_run0 :=
  box248_gram118_run0_eq

private def box248_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram118_run0 0 0 3 5 (-87238138444613) false).map Grid.toRows)
private def box248_gram118_left : Option (Grid 12) := box248_gram118_leftRows.map Grid.ofRows
private theorem box248_gram118_left_eq : splitChild? (encodedSigns sides) box248_gram118_run0 0 0 3 5 (-87238138444613) false = box248_gram118_left := by decide +kernel

private def box248_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram118_run0 0 0 3 5 (-87238138444613) true).map Grid.toRows)
private def box248_gram118_right : Option (Grid 12) := box248_gram118_rightRows.map Grid.ofRows
private theorem box248_gram118_right_eq : splitChild? (encodedSigns sides) box248_gram118_run0 0 0 3 5 (-87238138444613) true = box248_gram118_right := by decide +kernel

private def box248_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram118_left.bind (run (encodedSigns sides) 32 0xa154a593a973a953a153731073a5a5747154a793a9537082759097507540731087ba4097a574a893a793a95370827310a5747154a7938793a953b891759075407310b1867194a5647082b89187316431403194507310b196819573a4719496839083985391538053435165315031))).map Grid.toRows)
private def box248_gram119_run0 : Option (Grid 12) := box248_gram119_run0Rows.map Grid.ofRows
private theorem box248_gram119_run0_eq : (box248_gram118_left.bind (run (encodedSigns sides) 32 0xa154a593a973a953a153731073a5a5747154a793a9537082759097507540731087ba4097a574a893a793a95370827310a5747154a7938793a953b891759075407310b1867194a5647082b89187316431403194507310b196819573a4719496839083985391538053435165315031)) = box248_gram119_run0 := by decide +kernel

private def box248_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram119_run0.bind (run (encodedSigns sides) 23 0xa154a593a973a953a153731073a5a5747154a793a9537082759097507540731087ba4097a574a893a793a9537082))).map Grid.toRows)
private def box248_gram119_run32 : Option (Grid 12) := box248_gram119_run32Rows.map Grid.ofRows
private theorem box248_gram119_run32_eq : (box248_gram119_run0.bind (run (encodedSigns sides) 23 0xa154a593a973a953a153731073a5a5747154a793a9537082759097507540731087ba4097a574a893a793a9537082)) = box248_gram119_run32 := by decide +kernel

private theorem box248_gram119_run : box248_gram118_left.bind (run (encodedSigns sides) 55 0xa154a593a973a953a153731073a5a5747154a793a9537082759097507540731087ba4097a574a893a793a95370827310a5747154a7938793a953b891759075407310b1867194a5647082b89187316431403194507310b196819573a4719496839083985391538053435165315031) = box248_gram119_run32 :=
  run_from_eq (encodedSigns sides) 32 23 0xa154a593a973a953a153731073a5a5747154a793a9537082759097507540731087ba4097a574a893a793a95370827310a5747154a7938793a953b891759075407310b1867194a5647082b89187316431403194507310b196819573a4719496839083985391538053435165315031 box248_gram119_run0_eq (box248_gram119_run32_eq)

def box248_gram119 : Tree 12 := .close 55 0xa154a593a973a953a153731073a5a5747154a793a9537082759097507540731087ba4097a574a893a793a95370827310a5747154a7938793a953b891759075407310b1867194a5647082b89187316431403194507310b196819573a4719496839083985391538053435165315031
private theorem box248_gram119_checked : box248_gram119.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram118_left = true :=
  Tree.checkToFrom_close_eq box248_gram119_run (by decide +kernel)

private def box248_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram118_right.bind (run (encodedSigns sides) 32 0x75417590713097baa9b773a4715497a375a3a793a9537082731043a6a5747154a7938793a95370828731643175907540731043a67194a5647082638194518731643140318790731073a4719490839853915381538053435165315031))).map Grid.toRows)
private def box248_gram120_run0 : Option (Grid 12) := box248_gram120_run0Rows.map Grid.ofRows
private theorem box248_gram120_run0_eq : (box248_gram118_right.bind (run (encodedSigns sides) 32 0x75417590713097baa9b773a4715497a375a3a793a9537082731043a6a5747154a7938793a95370828731643175907540731043a67194a5647082638194518731643140318790731073a4719490839853915381538053435165315031)) = box248_gram120_run0 := by decide +kernel

private def box248_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram120_run0.bind (run (encodedSigns sides) 14 0x75417590713097baa9b773a4715497a375a3a793a9537082731043a6))).map Grid.toRows)
private def box248_gram120_run32 : Option (Grid 12) := box248_gram120_run32Rows.map Grid.ofRows
private theorem box248_gram120_run32_eq : (box248_gram120_run0.bind (run (encodedSigns sides) 14 0x75417590713097baa9b773a4715497a375a3a793a9537082731043a6)) = box248_gram120_run32 := by decide +kernel

private theorem box248_gram120_run : box248_gram118_right.bind (run (encodedSigns sides) 46 0x75417590713097baa9b773a4715497a375a3a793a9537082731043a6a5747154a7938793a95370828731643175907540731043a67194a5647082638194518731643140318790731073a4719490839853915381538053435165315031) = box248_gram120_run32 :=
  run_from_eq (encodedSigns sides) 32 14 0x75417590713097baa9b773a4715497a375a3a793a9537082731043a6a5747154a7938793a95370828731643175907540731043a67194a5647082638194518731643140318790731073a4719490839853915381538053435165315031 box248_gram120_run0_eq (box248_gram120_run32_eq)

def box248_gram120 : Tree 12 := .close 46 0x75417590713097baa9b773a4715497a375a3a793a9537082731043a6a5747154a7938793a95370828731643175907540731043a67194a5647082638194518731643140318790731073a4719490839853915381538053435165315031
private theorem box248_gram120_checked : box248_gram120.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram118_right = true :=
  Tree.checkToFrom_close_eq box248_gram120_run (by decide +kernel)

def box248_gram118 : Tree 12 := .split 16 0xa750945043a664314031759043a664319083a053805363814351863150316310 3 5 (-87238138444613) box248_gram119 box248_gram120
private theorem box248_gram118_checked : box248_gram118.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram114_right = true :=
  Tree.checkToFrom_split_eq box248_gram118_run box248_gram118_left_eq box248_gram118_right_eq box248_gram119_checked box248_gram120_checked

def box248_gram114 : Tree 12 := .split 3 0x918398538153 1 3 (82023512792456) box248_gram115 box248_gram118
private theorem box248_gram114_checked : box248_gram114.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram113_left = true :=
  Tree.checkToFrom_split_eq box248_gram114_run box248_gram114_left_eq box248_gram114_right_eq box248_gram115_checked box248_gram118_checked

private def box248_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram113_right.bind (run (encodedSigns sides) 26 0x73a47154753143a673a4643143a6a731643143a673a4643143a6638164317590a75073949183908398538153a053805343515031))).map Grid.toRows)
private def box248_gram121_run0 : Option (Grid 12) := box248_gram121_run0Rows.map Grid.ofRows
private theorem box248_gram121_run0_eq : (box248_gram113_right.bind (run (encodedSigns sides) 26 0x73a47154753143a673a4643143a6a731643143a673a4643143a6638164317590a75073949183908398538153a053805343515031)) = box248_gram121_run0 := by decide +kernel

private theorem box248_gram121_run : box248_gram113_right.bind (run (encodedSigns sides) 26 0x73a47154753143a673a4643143a6a731643143a673a4643143a6638164317590a75073949183908398538153a053805343515031) = box248_gram121_run0 :=
  box248_gram121_run0_eq

private def box248_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram121_run0 0 0 1 3 (82023512792456) false).map Grid.toRows)
private def box248_gram121_left : Option (Grid 12) := box248_gram121_leftRows.map Grid.ofRows
private theorem box248_gram121_left_eq : splitChild? (encodedSigns sides) box248_gram121_run0 0 0 1 3 (82023512792456) false = box248_gram121_left := by decide +kernel

private def box248_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram121_run0 0 0 1 3 (82023512792456) true).map Grid.toRows)
private def box248_gram121_right : Option (Grid 12) := box248_gram121_rightRows.map Grid.ofRows
private theorem box248_gram121_right_eq : splitChild? (encodedSigns sides) box248_gram121_run0 0 0 1 3 (82023512792456) true = box248_gram121_right := by decide +kernel

private def box248_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram121_left.bind (run (encodedSigns sides) 27 0x734131707130731043a673a471547082873175316431759043a6819573a463a487947154908384639153805343517531643150316310))).map Grid.toRows)
private def box248_gram122_run0 : Option (Grid 12) := box248_gram122_run0Rows.map Grid.ofRows
private theorem box248_gram122_run0_eq : (box248_gram121_left.bind (run (encodedSigns sides) 27 0x734131707130731043a673a471547082873175316431759043a6819573a463a487947154908384639153805343517531643150316310)) = box248_gram122_run0 := by decide +kernel

private theorem box248_gram122_run : box248_gram121_left.bind (run (encodedSigns sides) 27 0x734131707130731043a673a471547082873175316431759043a6819573a463a487947154908384639153805343517531643150316310) = box248_gram122_run0 :=
  box248_gram122_run0_eq

def box248_gram122 : Tree 12 := .close 27 0x734131707130731043a673a471547082873175316431759043a6819573a463a487947154908384639153805343517531643150316310
private theorem box248_gram122_checked : box248_gram122.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram121_left = true :=
  Tree.checkToFrom_close_eq box248_gram122_run (by decide +kernel)

private def box248_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram121_right.bind (run (encodedSigns sides) 27 0x7041703140313170713073a47154708287317531754043a673a4708287316431403143a6819573a49153805363814351643150316310))).map Grid.toRows)
private def box248_gram123_run0 : Option (Grid 12) := box248_gram123_run0Rows.map Grid.ofRows
private theorem box248_gram123_run0_eq : (box248_gram121_right.bind (run (encodedSigns sides) 27 0x7041703140313170713073a47154708287317531754043a673a4708287316431403143a6819573a49153805363814351643150316310)) = box248_gram123_run0 := by decide +kernel

private theorem box248_gram123_run : box248_gram121_right.bind (run (encodedSigns sides) 27 0x7041703140313170713073a47154708287317531754043a673a4708287316431403143a6819573a49153805363814351643150316310) = box248_gram123_run0 :=
  box248_gram123_run0_eq

def box248_gram123 : Tree 12 := .close 27 0x7041703140313170713073a47154708287317531754043a673a4708287316431403143a6819573a49153805363814351643150316310
private theorem box248_gram123_checked : box248_gram123.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram121_right = true :=
  Tree.checkToFrom_close_eq box248_gram123_run (by decide +kernel)

def box248_gram121 : Tree 12 := .split 26 0x73a47154753143a673a4643143a6a731643143a673a4643143a6638164317590a75073949183908398538153a053805343515031 1 3 (82023512792456) box248_gram122 box248_gram123
private theorem box248_gram121_checked : box248_gram121.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram113_right = true :=
  Tree.checkToFrom_split_eq box248_gram121_run box248_gram121_left_eq box248_gram121_right_eq box248_gram122_checked box248_gram123_checked

def box248_gram113 : Tree 12 := .split 8 0x6310a985608380536381631080955031 3 5 (-82038054007724) box248_gram114 box248_gram121
private theorem box248_gram113_checked : box248_gram113.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram112_left = true :=
  Tree.checkToFrom_split_eq box248_gram113_run box248_gram113_left_eq box248_gram113_right_eq box248_gram114_checked box248_gram121_checked

private def box248_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram112_right.bind (run (encodedSigns sides) 20 0x328143a6a1638163216363813281a186a985a8638163638132618631653163108095602121307310))).map Grid.toRows)
private def box248_gram124_run0 : Option (Grid 12) := box248_gram124_run0Rows.map Grid.ofRows
private theorem box248_gram124_run0_eq : (box248_gram112_right.bind (run (encodedSigns sides) 20 0x328143a6a1638163216363813281a186a985a8638163638132618631653163108095602121307310)) = box248_gram124_run0 := by decide +kernel

private theorem box248_gram124_run : box248_gram112_right.bind (run (encodedSigns sides) 20 0x328143a6a1638163216363813281a186a985a8638163638132618631653163108095602121307310) = box248_gram124_run0 :=
  box248_gram124_run0_eq

private def box248_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram124_run0 0 0 3 5 (-82038054007724) false).map Grid.toRows)
private def box248_gram124_left : Option (Grid 12) := box248_gram124_leftRows.map Grid.ofRows
private theorem box248_gram124_left_eq : splitChild? (encodedSigns sides) box248_gram124_run0 0 0 3 5 (-82038054007724) false = box248_gram124_left := by decide +kernel

private def box248_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram124_run0 0 0 3 5 (-82038054007724) true).map Grid.toRows)
private def box248_gram124_right : Option (Grid 12) := box248_gram124_rightRows.map Grid.ofRows
private theorem box248_gram124_right_eq : splitChild? (encodedSigns sides) box248_gram124_run0 0 0 3 5 (-82038054007724) true = box248_gram124_right := by decide +kernel

private def box248_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram124_left.bind (run (encodedSigns sides) 32 0x71a4a7818721213071a4a78132818721213071a42163a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a7813281872175902130321071a49083216380533281321021633281a750321065a8a8932163a95332815061a541a0317590321065a873a49083608321639853a153a0538053a781506143516531872121303210))).map Grid.toRows)
private def box248_gram125_run0 : Option (Grid 12) := box248_gram125_run0Rows.map Grid.ofRows
private theorem box248_gram125_run0_eq : (box248_gram124_left.bind (run (encodedSigns sides) 32 0x71a4a7818721213071a4a78132818721213071a42163a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a7813281872175902130321071a49083216380533281321021633281a750321065a8a8932163a95332815061a541a0317590321065a873a49083608321639853a153a0538053a781506143516531872121303210)) = box248_gram125_run0 := by decide +kernel

private def box248_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram125_run0.bind (run (encodedSigns sides) 32 0x71a4a7818721213071a4a78132818721213071a42163a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a7813281872175902130321071a4908321638053))).map Grid.toRows)
private def box248_gram125_run32 : Option (Grid 12) := box248_gram125_run32Rows.map Grid.ofRows
private theorem box248_gram125_run32_eq : (box248_gram125_run0.bind (run (encodedSigns sides) 32 0x71a4a7818721213071a4a78132818721213071a42163a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a7813281872175902130321071a4908321638053)) = box248_gram125_run32 := by decide +kernel

private def box248_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram125_run32.bind (run (encodedSigns sides) 23 0x71a4a7818721213071a4a78132818721213071a42163a78132818721213071a42163a781328187212130321071a4))).map Grid.toRows)
private def box248_gram125_run64 : Option (Grid 12) := box248_gram125_run64Rows.map Grid.ofRows
private theorem box248_gram125_run64_eq : (box248_gram125_run32.bind (run (encodedSigns sides) 23 0x71a4a7818721213071a4a78132818721213071a42163a78132818721213071a42163a781328187212130321071a4)) = box248_gram125_run64 := by decide +kernel

private theorem box248_gram125_run : box248_gram124_left.bind (run (encodedSigns sides) 87 0x71a4a7818721213071a4a78132818721213071a42163a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a7813281872175902130321071a49083216380533281321021633281a750321065a8a8932163a95332815061a541a0317590321065a873a49083608321639853a153a0538053a781506143516531872121303210) = box248_gram125_run64 :=
  run_from_eq (encodedSigns sides) 32 55 0x71a4a7818721213071a4a78132818721213071a42163a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a7813281872175902130321071a49083216380533281321021633281a750321065a8a8932163a95332815061a541a0317590321065a873a49083608321639853a153a0538053a781506143516531872121303210 box248_gram125_run0_eq (run_from_eq (encodedSigns sides) 32 23 0x71a4a7818721213071a4a78132818721213071a42163a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a7813281872175902130321071a4908321638053 box248_gram125_run32_eq (box248_gram125_run64_eq))

private def box248_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram125_run64 0 0 1 3 (102818034053906) false).map Grid.toRows)
private def box248_gram125_left : Option (Grid 12) := box248_gram125_leftRows.map Grid.ofRows
private theorem box248_gram125_left_eq : splitChild? (encodedSigns sides) box248_gram125_run64 0 0 1 3 (102818034053906) false = box248_gram125_left := by decide +kernel

private def box248_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram125_run64 0 0 1 3 (102818034053906) true).map Grid.toRows)
private def box248_gram125_right : Option (Grid 12) := box248_gram125_rightRows.map Grid.ofRows
private theorem box248_gram125_right_eq : splitChild? (encodedSigns sides) box248_gram125_run64 0 0 1 3 (102818034053906) true = box248_gram125_right := by decide +kernel

private def box248_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram125_left.bind (run (encodedSigns sides) 32 0xba9797a3a97397507540731073bab3a9a9b74097b3867154a793a9537062b891b8717631872175909170975094507540731087ba4097b18673a5a5747154a793a9537062b8917631759097509450754073104097b18673a5a57471547062b891b871a73176318721759094507540213073104097b18673a471a47062b8913281b8715061763160314031a75094507540731043a6b19671a4a5649683658390838163216391538053706263813281506164517631a03140317590a750754073103210a18673a471a4a564658391838163216370623261506164514351a731863176316531a0316031403173106310))).map Grid.toRows)
private def box248_gram126_run0 : Option (Grid 12) := box248_gram126_run0Rows.map Grid.ofRows
private theorem box248_gram126_run0_eq : (box248_gram125_left.bind (run (encodedSigns sides) 32 0xba9797a3a97397507540731073bab3a9a9b74097b3867154a793a9537062b891b8717631872175909170975094507540731087ba4097b18673a5a5747154a793a9537062b8917631759097509450754073104097b18673a5a57471547062b891b871a73176318721759094507540213073104097b18673a471a47062b8913281b8715061763160314031a75094507540731043a6b19671a4a5649683658390838163216391538053706263813281506164517631a03140317590a750754073103210a18673a471a4a564658391838163216370623261506164514351a731863176316531a0316031403173106310)) = box248_gram126_run0 := by decide +kernel

private def box248_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram126_run0.bind (run (encodedSigns sides) 32 0xba9797a3a97397507540731073bab3a9a9b74097b3867154a793a9537062b891b8717631872175909170975094507540731087ba4097b18673a5a5747154a793a9537062b8917631759097509450754073104097b18673a5a57471547062b891b871a73176318721759094507540213073104097b18673a471a47062b8913281b8715061763160314031a75094507540731043a6b19671a4a5649683658390838163216391538053706263813281))).map Grid.toRows)
private def box248_gram126_run32 : Option (Grid 12) := box248_gram126_run32Rows.map Grid.ofRows
private theorem box248_gram126_run32_eq : (box248_gram126_run0.bind (run (encodedSigns sides) 32 0xba9797a3a97397507540731073bab3a9a9b74097b3867154a793a9537062b891b8717631872175909170975094507540731087ba4097b18673a5a5747154a793a9537062b8917631759097509450754073104097b18673a5a57471547062b891b871a73176318721759094507540213073104097b18673a471a47062b8913281b8715061763160314031a75094507540731043a6b19671a4a5649683658390838163216391538053706263813281)) = box248_gram126_run32 := by decide +kernel

private def box248_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram126_run32.bind (run (encodedSigns sides) 32 0xba9797a3a97397507540731073bab3a9a9b74097b3867154a793a9537062b891b8717631872175909170975094507540731087ba4097b18673a5a5747154a793a9537062b8917631759097509450754073104097b18673a5a57471547062b891b871a73176318721759094507540))).map Grid.toRows)
private def box248_gram126_run64 : Option (Grid 12) := box248_gram126_run64Rows.map Grid.ofRows
private theorem box248_gram126_run64_eq : (box248_gram126_run32.bind (run (encodedSigns sides) 32 0xba9797a3a97397507540731073bab3a9a9b74097b3867154a793a9537062b891b8717631872175909170975094507540731087ba4097b18673a5a5747154a793a9537062b8917631759097509450754073104097b18673a5a57471547062b891b871a73176318721759094507540)) = box248_gram126_run64 := by decide +kernel

private def box248_gram126_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram126_run64.bind (run (encodedSigns sides) 23 0xba9797a3a97397507540731073bab3a9a9b74097b3867154a793a9537062b891b871763187217590917097509450))).map Grid.toRows)
private def box248_gram126_run96 : Option (Grid 12) := box248_gram126_run96Rows.map Grid.ofRows
private theorem box248_gram126_run96_eq : (box248_gram126_run64.bind (run (encodedSigns sides) 23 0xba9797a3a97397507540731073bab3a9a9b74097b3867154a793a9537062b891b871763187217590917097509450)) = box248_gram126_run96 := by decide +kernel

private theorem box248_gram126_run : box248_gram125_left.bind (run (encodedSigns sides) 119 0xba9797a3a97397507540731073bab3a9a9b74097b3867154a793a9537062b891b8717631872175909170975094507540731087ba4097b18673a5a5747154a793a9537062b8917631759097509450754073104097b18673a5a57471547062b891b871a73176318721759094507540213073104097b18673a471a47062b8913281b8715061763160314031a75094507540731043a6b19671a4a5649683658390838163216391538053706263813281506164517631a03140317590a750754073103210a18673a471a4a564658391838163216370623261506164514351a731863176316531a0316031403173106310) = box248_gram126_run96 :=
  run_from_eq (encodedSigns sides) 32 87 0xba9797a3a97397507540731073bab3a9a9b74097b3867154a793a9537062b891b8717631872175909170975094507540731087ba4097b18673a5a5747154a793a9537062b8917631759097509450754073104097b18673a5a57471547062b891b871a73176318721759094507540213073104097b18673a471a47062b8913281b8715061763160314031a75094507540731043a6b19671a4a5649683658390838163216391538053706263813281506164517631a03140317590a750754073103210a18673a471a4a564658391838163216370623261506164514351a731863176316531a0316031403173106310 box248_gram126_run0_eq (run_from_eq (encodedSigns sides) 32 55 0xba9797a3a97397507540731073bab3a9a9b74097b3867154a793a9537062b891b8717631872175909170975094507540731087ba4097b18673a5a5747154a793a9537062b8917631759097509450754073104097b18673a5a57471547062b891b871a73176318721759094507540213073104097b18673a471a47062b8913281b8715061763160314031a75094507540731043a6b19671a4a5649683658390838163216391538053706263813281 box248_gram126_run32_eq (run_from_eq (encodedSigns sides) 32 23 0xba9797a3a97397507540731073bab3a9a9b74097b3867154a793a9537062b891b8717631872175909170975094507540731087ba4097b18673a5a5747154a793a9537062b8917631759097509450754073104097b18673a5a57471547062b891b871a73176318721759094507540 box248_gram126_run64_eq (box248_gram126_run96_eq)))

def box248_gram126 : Tree 12 := .close 119 0xba9797a3a97397507540731073bab3a9a9b74097b3867154a793a9537062b891b8717631872175909170975094507540731087ba4097b18673a5a5747154a793a9537062b8917631759097509450754073104097b18673a5a57471547062b891b871a73176318721759094507540213073104097b18673a471a47062b8913281b8715061763160314031a75094507540731043a6b19671a4a5649683658390838163216391538053706263813281506164517631a03140317590a750754073103210a18673a471a4a564658391838163216370623261506164514351a731863176316531a0316031403173106310
private theorem box248_gram126_checked : box248_gram126.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram125_left = true :=
  Tree.checkToFrom_close_eq box248_gram126_run (by decide +kernel)

private def box248_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram125_right.bind (run (encodedSigns sides) 6 0x638263813261863121306310))).map Grid.toRows)
private def box248_gram127_run0 : Option (Grid 12) := box248_gram127_run0Rows.map Grid.ofRows
private theorem box248_gram127_run0_eq : (box248_gram125_right.bind (run (encodedSigns sides) 6 0x638263813261863121306310)) = box248_gram127_run0 := by decide +kernel

private theorem box248_gram127_run : box248_gram125_right.bind (run (encodedSigns sides) 6 0x638263813261863121306310) = box248_gram127_run0 :=
  box248_gram127_run0_eq

def box248_gram127 : Tree 12 := .close 6 0x638263813261863121306310
private theorem box248_gram127_checked : box248_gram127.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram125_right = true :=
  Tree.checkToFrom_close_eq box248_gram127_run (by decide +kernel)

def box248_gram125 : Tree 12 := .split 87 0x71a4a7818721213071a4a78132818721213071a42163a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a7813281872175902130321071a49083216380533281321021633281a750321065a8a8932163a95332815061a541a0317590321065a873a49083608321639853a153a0538053a781506143516531872121303210 1 3 (102818034053906) box248_gram126 box248_gram127
private theorem box248_gram125_checked : box248_gram125.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram124_left = true :=
  Tree.checkToFrom_split_eq box248_gram125_run box248_gram125_left_eq box248_gram125_right_eq box248_gram126_checked box248_gram127_checked

private def box248_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram124_right.bind (run (encodedSigns sides) 24 0x32812163328132102163328132102163328132102163328132102163328132102163321043a6a7816451872121306583))).map Grid.toRows)
private def box248_gram128_run0 : Option (Grid 12) := box248_gram128_run0Rows.map Grid.ofRows
private theorem box248_gram128_run0_eq : (box248_gram124_right.bind (run (encodedSigns sides) 24 0x32812163328132102163328132102163328132102163328132102163328132102163321043a6a7816451872121306583)) = box248_gram128_run0 := by decide +kernel

private theorem box248_gram128_run : box248_gram124_right.bind (run (encodedSigns sides) 24 0x32812163328132102163328132102163328132102163328132102163328132102163321043a6a7816451872121306583) = box248_gram128_run0 :=
  box248_gram128_run0_eq

private def box248_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram128_run0 0 0 1 3 (102818034053906) false).map Grid.toRows)
private def box248_gram128_left : Option (Grid 12) := box248_gram128_leftRows.map Grid.ofRows
private theorem box248_gram128_left_eq : splitChild? (encodedSigns sides) box248_gram128_run0 0 0 1 3 (102818034053906) false = box248_gram128_left := by decide +kernel

private def box248_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram128_run0 0 0 1 3 (102818034053906) true).map Grid.toRows)
private def box248_gram128_right : Option (Grid 12) := box248_gram128_rightRows.map Grid.ofRows
private theorem box248_gram128_right_eq : splitChild? (encodedSigns sides) box248_gram128_run0 0 0 1 3 (102818034053906) true = box248_gram128_right := by decide +kernel

private def box248_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram128_left.bind (run (encodedSigns sides) 32 0x734143703170713073a47154706275417631759075407130731043a673a4715470627631643175907540731043a673a471a47062763164314031a7507350754043a673a47194a5646583a1639153a043706263817631643140317590945043a673a491839083816380536451435165316031503140316310))).map Grid.toRows)
private def box248_gram129_run0 : Option (Grid 12) := box248_gram129_run0Rows.map Grid.ofRows
private theorem box248_gram129_run0_eq : (box248_gram128_left.bind (run (encodedSigns sides) 32 0x734143703170713073a47154706275417631759075407130731043a673a4715470627631643175907540731043a673a471a47062763164314031a7507350754043a673a47194a5646583a1639153a043706263817631643140317590945043a673a491839083816380536451435165316031503140316310)) = box248_gram129_run0 := by decide +kernel

private def box248_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram129_run0.bind (run (encodedSigns sides) 28 0x734143703170713073a47154706275417631759075407130731043a673a4715470627631643175907540731043a673a471a4706276316431))).map Grid.toRows)
private def box248_gram129_run32 : Option (Grid 12) := box248_gram129_run32Rows.map Grid.ofRows
private theorem box248_gram129_run32_eq : (box248_gram129_run0.bind (run (encodedSigns sides) 28 0x734143703170713073a47154706275417631759075407130731043a673a4715470627631643175907540731043a673a471a4706276316431)) = box248_gram129_run32 := by decide +kernel

private theorem box248_gram129_run : box248_gram128_left.bind (run (encodedSigns sides) 60 0x734143703170713073a47154706275417631759075407130731043a673a4715470627631643175907540731043a673a471a47062763164314031a7507350754043a673a47194a5646583a1639153a043706263817631643140317590945043a673a491839083816380536451435165316031503140316310) = box248_gram129_run32 :=
  run_from_eq (encodedSigns sides) 32 28 0x734143703170713073a47154706275417631759075407130731043a673a4715470627631643175907540731043a673a471a47062763164314031a7507350754043a673a47194a5646583a1639153a043706263817631643140317590945043a673a491839083816380536451435165316031503140316310 box248_gram129_run0_eq (box248_gram129_run32_eq)

def box248_gram129 : Tree 12 := .close 60 0x734143703170713073a47154706275417631759075407130731043a673a4715470627631643175907540731043a673a471a47062763164314031a7507350754043a673a47194a5646583a1639153a043706263817631643140317590945043a673a491839083816380536451435165316031503140316310
private theorem box248_gram129_checked : box248_gram129.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram128_left = true :=
  Tree.checkToFrom_close_eq box248_gram129_run (by decide +kernel)

private def box248_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram128_right.bind (run (encodedSigns sides) 6 0x638263813261863121306310))).map Grid.toRows)
private def box248_gram130_run0 : Option (Grid 12) := box248_gram130_run0Rows.map Grid.ofRows
private theorem box248_gram130_run0_eq : (box248_gram128_right.bind (run (encodedSigns sides) 6 0x638263813261863121306310)) = box248_gram130_run0 := by decide +kernel

private theorem box248_gram130_run : box248_gram128_right.bind (run (encodedSigns sides) 6 0x638263813261863121306310) = box248_gram130_run0 :=
  box248_gram130_run0_eq

def box248_gram130 : Tree 12 := .close 6 0x638263813261863121306310
private theorem box248_gram130_checked : box248_gram130.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram128_right = true :=
  Tree.checkToFrom_close_eq box248_gram130_run (by decide +kernel)

def box248_gram128 : Tree 12 := .split 24 0x32812163328132102163328132102163328132102163328132102163328132102163321043a6a7816451872121306583 1 3 (102818034053906) box248_gram129 box248_gram130
private theorem box248_gram128_checked : box248_gram128.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram124_right = true :=
  Tree.checkToFrom_split_eq box248_gram128_run box248_gram128_left_eq box248_gram128_right_eq box248_gram129_checked box248_gram130_checked

def box248_gram124 : Tree 12 := .split 20 0x328143a6a1638163216363813281a186a985a8638163638132618631653163108095602121307310 3 5 (-82038054007724) box248_gram125 box248_gram128
private theorem box248_gram124_checked : box248_gram124.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram112_right = true :=
  Tree.checkToFrom_split_eq box248_gram124_run box248_gram124_left_eq box248_gram124_right_eq box248_gram125_checked box248_gram128_checked

def box248_gram112 : Tree 12 := .split 1 0x9853 1 3 (92420773423181) box248_gram113 box248_gram124
theorem box248_gram112_checked : box248_gram112.checkToFrom (encodedSigns sides) (finish box248Bounds) box248_gram98_right = true :=
  Tree.checkToFrom_split_eq box248_gram112_run box248_gram112_left_eq box248_gram112_right_eq box248_gram113_checked box248_gram124_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768

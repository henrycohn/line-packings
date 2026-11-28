module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box245.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box245.Bounds

/-! # Motion replay on coherence interval 245
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box245_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram94_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box245_gram108_run0 : Option (Grid 12) := box245_gram108_run0Rows.map Grid.ofRows
private theorem box245_gram108_run0_eq : (box245_gram94_right.bind (run (encodedSigns sides) 1 0x9853)) = box245_gram108_run0 := by decide +kernel

private theorem box245_gram108_run : box245_gram94_right.bind (run (encodedSigns sides) 1 0x9853) = box245_gram108_run0 :=
  box245_gram108_run0_eq

private def box245_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram108_run0 0 0 1 3 (92360697338660) false).map Grid.toRows)
private def box245_gram108_left : Option (Grid 12) := box245_gram108_leftRows.map Grid.ofRows
private theorem box245_gram108_left_eq : splitChild? (encodedSigns sides) box245_gram108_run0 0 0 1 3 (92360697338660) false = box245_gram108_left := by decide +kernel

private def box245_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram108_run0 0 0 1 3 (92360697338660) true).map Grid.toRows)
private def box245_gram108_right : Option (Grid 12) := box245_gram108_rightRows.map Grid.ofRows
private theorem box245_gram108_right_eq : splitChild? (encodedSigns sides) box245_gram108_run0 0 0 1 3 (92360697338660) true = box245_gram108_right := by decide +kernel

private def box245_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram108_left.bind (run (encodedSigns sides) 8 0x6310a985608380536381631080955031))).map Grid.toRows)
private def box245_gram109_run0 : Option (Grid 12) := box245_gram109_run0Rows.map Grid.ofRows
private theorem box245_gram109_run0_eq : (box245_gram108_left.bind (run (encodedSigns sides) 8 0x6310a985608380536381631080955031)) = box245_gram109_run0 := by decide +kernel

private theorem box245_gram109_run : box245_gram108_left.bind (run (encodedSigns sides) 8 0x6310a985608380536381631080955031) = box245_gram109_run0 :=
  box245_gram109_run0_eq

private def box245_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram109_run0 0 0 3 5 (-82011143701625) false).map Grid.toRows)
private def box245_gram109_left : Option (Grid 12) := box245_gram109_leftRows.map Grid.ofRows
private theorem box245_gram109_left_eq : splitChild? (encodedSigns sides) box245_gram109_run0 0 0 3 5 (-82011143701625) false = box245_gram109_left := by decide +kernel

private def box245_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram109_run0 0 0 3 5 (-82011143701625) true).map Grid.toRows)
private def box245_gram109_right : Option (Grid 12) := box245_gram109_rightRows.map Grid.ofRows
private theorem box245_gram109_right_eq : splitChild? (encodedSigns sides) box245_gram109_run0 0 0 3 5 (-82011143701625) true = box245_gram109_right := by decide +kernel

private def box245_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram109_left.bind (run (encodedSigns sides) 3 0x918398538153))).map Grid.toRows)
private def box245_gram110_run0 : Option (Grid 12) := box245_gram110_run0Rows.map Grid.ofRows
private theorem box245_gram110_run0_eq : (box245_gram109_left.bind (run (encodedSigns sides) 3 0x918398538153)) = box245_gram110_run0 := by decide +kernel

private theorem box245_gram110_run : box245_gram109_left.bind (run (encodedSigns sides) 3 0x918398538153) = box245_gram110_run0 :=
  box245_gram110_run0_eq

private def box245_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram110_run0 0 0 1 3 (81939886653917) false).map Grid.toRows)
private def box245_gram110_left : Option (Grid 12) := box245_gram110_leftRows.map Grid.ofRows
private theorem box245_gram110_left_eq : splitChild? (encodedSigns sides) box245_gram110_run0 0 0 1 3 (81939886653917) false = box245_gram110_left := by decide +kernel

private def box245_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram110_run0 0 0 1 3 (81939886653917) true).map Grid.toRows)
private def box245_gram110_right : Option (Grid 12) := box245_gram110_rightRows.map Grid.ofRows
private theorem box245_gram110_right_eq : splitChild? (encodedSigns sides) box245_gram110_run0 0 0 1 3 (81939886653917) true = box245_gram110_right := by decide +kernel

private def box245_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram110_left.bind (run (encodedSigns sides) 32 0xb3a973a4a5747154a163a9537082a7318731753143a673a4643143a67394a564715463819451a731753164317590819573a49083a16391538053a1434351a7316531503173106310))).map Grid.toRows)
private def box245_gram111_run0 : Option (Grid 12) := box245_gram111_run0Rows.map Grid.ofRows
private theorem box245_gram111_run0_eq : (box245_gram110_left.bind (run (encodedSigns sides) 32 0xb3a973a4a5747154a163a9537082a7318731753143a673a4643143a67394a564715463819451a731753164317590819573a49083a16391538053a1434351a7316531503173106310)) = box245_gram111_run0 := by decide +kernel

private def box245_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram111_run0.bind (run (encodedSigns sides) 4 0xb3a973a4a5747154))).map Grid.toRows)
private def box245_gram111_run32 : Option (Grid 12) := box245_gram111_run32Rows.map Grid.ofRows
private theorem box245_gram111_run32_eq : (box245_gram111_run0.bind (run (encodedSigns sides) 4 0xb3a973a4a5747154)) = box245_gram111_run32 := by decide +kernel

private theorem box245_gram111_run : box245_gram110_left.bind (run (encodedSigns sides) 36 0xb3a973a4a5747154a163a9537082a7318731753143a673a4643143a67394a564715463819451a731753164317590819573a49083a16391538053a1434351a7316531503173106310) = box245_gram111_run32 :=
  run_from_eq (encodedSigns sides) 32 4 0xb3a973a4a5747154a163a9537082a7318731753143a673a4643143a67394a564715463819451a731753164317590819573a49083a16391538053a1434351a7316531503173106310 box245_gram111_run0_eq (box245_gram111_run32_eq)

private def box245_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram111_run32 0 0 3 5 (-87228674748767) false).map Grid.toRows)
private def box245_gram111_left : Option (Grid 12) := box245_gram111_leftRows.map Grid.ofRows
private theorem box245_gram111_left_eq : splitChild? (encodedSigns sides) box245_gram111_run32 0 0 3 5 (-87228674748767) false = box245_gram111_left := by decide +kernel

private def box245_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram111_run32 0 0 3 5 (-87228674748767) true).map Grid.toRows)
private def box245_gram111_right : Option (Grid 12) := box245_gram111_rightRows.map Grid.ofRows
private theorem box245_gram111_right_eq : splitChild? (encodedSigns sides) box245_gram111_run32 0 0 3 5 (-87228674748767) true = box245_gram111_right := by decide +kernel

private def box245_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram111_left.bind (run (encodedSigns sides) 32 0x31b7b186b8a5b3a5a574715475a3a893a793a9538672763197b0b59075907130731097ba87ba73bab3a9b0a5a574b8647154b893a893a793a953a05370828672b371b0717631b59075907540731097bab3a9b0a9b1a8b4a7b186a5747154a893a7938793a953a05370828672b891b07187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a95370828672b891638187317631403175907310b3a9b1a8b3a5819573a4a5747154b893a89390838463a9539853a15391538053a14370824351a7318731753150317310))).map Grid.toRows)
private def box245_gram112_run0 : Option (Grid 12) := box245_gram112_run0Rows.map Grid.ofRows
private theorem box245_gram112_run0_eq : (box245_gram111_left.bind (run (encodedSigns sides) 32 0x31b7b186b8a5b3a5a574715475a3a893a793a9538672763197b0b59075907130731097ba87ba73bab3a9b0a5a574b8647154b893a893a793a953a05370828672b371b0717631b59075907540731097bab3a9b0a9b1a8b4a7b186a5747154a893a7938793a953a05370828672b891b07187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a95370828672b891638187317631403175907310b3a9b1a8b3a5819573a4a5747154b893a89390838463a9539853a15391538053a14370824351a7318731753150317310)) = box245_gram112_run0 := by decide +kernel

private def box245_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram112_run0.bind (run (encodedSigns sides) 32 0x31b7b186b8a5b3a5a574715475a3a893a793a9538672763197b0b59075907130731097ba87ba73bab3a9b0a5a574b8647154b893a893a793a953a05370828672b371b0717631b59075907540731097bab3a9b0a9b1a8b4a7b186a5747154a893a7938793a953a05370828672b891b07187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a9537082))).map Grid.toRows)
private def box245_gram112_run32 : Option (Grid 12) := box245_gram112_run32Rows.map Grid.ofRows
private theorem box245_gram112_run32_eq : (box245_gram112_run0.bind (run (encodedSigns sides) 32 0x31b7b186b8a5b3a5a574715475a3a893a793a9538672763197b0b59075907130731097ba87ba73bab3a9b0a5a574b8647154b893a893a793a953a05370828672b371b0717631b59075907540731097bab3a9b0a9b1a8b4a7b186a5747154a893a7938793a953a05370828672b891b07187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a9537082)) = box245_gram112_run32 := by decide +kernel

private def box245_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram112_run32.bind (run (encodedSigns sides) 32 0x31b7b186b8a5b3a5a574715475a3a893a793a9538672763197b0b59075907130731097ba87ba73bab3a9b0a5a574b8647154b893a893a793a953a05370828672b371b0717631b59075907540731097bab3a9b0a9b1a8b4a7b186a5747154a893a7938793a953a05370828672b891b071))).map Grid.toRows)
private def box245_gram112_run64 : Option (Grid 12) := box245_gram112_run64Rows.map Grid.ofRows
private theorem box245_gram112_run64_eq : (box245_gram112_run32.bind (run (encodedSigns sides) 32 0x31b7b186b8a5b3a5a574715475a3a893a793a9538672763197b0b59075907130731097ba87ba73bab3a9b0a5a574b8647154b893a893a793a953a05370828672b371b0717631b59075907540731097bab3a9b0a9b1a8b4a7b186a5747154a893a7938793a953a05370828672b891b071)) = box245_gram112_run64 := by decide +kernel

private def box245_gram112_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram112_run64.bind (run (encodedSigns sides) 24 0x31b7b186b8a5b3a5a574715475a3a893a793a9538672763197b0b59075907130731097ba87ba73bab3a9b0a5a574b864))).map Grid.toRows)
private def box245_gram112_run96 : Option (Grid 12) := box245_gram112_run96Rows.map Grid.ofRows
private theorem box245_gram112_run96_eq : (box245_gram112_run64.bind (run (encodedSigns sides) 24 0x31b7b186b8a5b3a5a574715475a3a893a793a9538672763197b0b59075907130731097ba87ba73bab3a9b0a5a574b864)) = box245_gram112_run96 := by decide +kernel

private theorem box245_gram112_run : box245_gram111_left.bind (run (encodedSigns sides) 120 0x31b7b186b8a5b3a5a574715475a3a893a793a9538672763197b0b59075907130731097ba87ba73bab3a9b0a5a574b8647154b893a893a793a953a05370828672b371b0717631b59075907540731097bab3a9b0a9b1a8b4a7b186a5747154a893a7938793a953a05370828672b891b07187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a95370828672b891638187317631403175907310b3a9b1a8b3a5819573a4a5747154b893a89390838463a9539853a15391538053a14370824351a7318731753150317310) = box245_gram112_run96 :=
  run_from_eq (encodedSigns sides) 32 88 0x31b7b186b8a5b3a5a574715475a3a893a793a9538672763197b0b59075907130731097ba87ba73bab3a9b0a5a574b8647154b893a893a793a953a05370828672b371b0717631b59075907540731097bab3a9b0a9b1a8b4a7b186a5747154a893a7938793a953a05370828672b891b07187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a95370828672b891638187317631403175907310b3a9b1a8b3a5819573a4a5747154b893a89390838463a9539853a15391538053a14370824351a7318731753150317310 box245_gram112_run0_eq (run_from_eq (encodedSigns sides) 32 56 0x31b7b186b8a5b3a5a574715475a3a893a793a9538672763197b0b59075907130731097ba87ba73bab3a9b0a5a574b8647154b893a893a793a953a05370828672b371b0717631b59075907540731097bab3a9b0a9b1a8b4a7b186a5747154a893a7938793a953a05370828672b891b07187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a9537082 box245_gram112_run32_eq (run_from_eq (encodedSigns sides) 32 24 0x31b7b186b8a5b3a5a574715475a3a893a793a9538672763197b0b59075907130731097ba87ba73bab3a9b0a5a574b8647154b893a893a793a953a05370828672b371b0717631b59075907540731097bab3a9b0a9b1a8b4a7b186a5747154a893a7938793a953a05370828672b891b071 box245_gram112_run64_eq (box245_gram112_run96_eq)))

def box245_gram112 : Tree 12 := .close 120 0x31b7b186b8a5b3a5a574715475a3a893a793a9538672763197b0b59075907130731097ba87ba73bab3a9b0a5a574b8647154b893a893a793a953a05370828672b371b0717631b59075907540731097bab3a9b0a9b1a8b4a7b186a5747154a893a7938793a953a05370828672b891b07187317631759075407310b0a9b1a8b186a5747154a893a793a953a05370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a95370828672b891638187317631403175907310b3a9b1a8b3a5819573a4a5747154b893a89390838463a9539853a15391538053a14370824351a7318731753150317310
private theorem box245_gram112_checked : box245_gram112.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram111_left = true :=
  Tree.checkToFrom_close_eq box245_gram112_run (by decide +kernel)

private def box245_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram111_right.bind (run (encodedSigns sides) 18 0x7041403143703170713071547082873175314031731073a4715481538053435175315031))).map Grid.toRows)
private def box245_gram113_run0 : Option (Grid 12) := box245_gram113_run0Rows.map Grid.ofRows
private theorem box245_gram113_run0_eq : (box245_gram111_right.bind (run (encodedSigns sides) 18 0x7041403143703170713071547082873175314031731073a4715481538053435175315031)) = box245_gram113_run0 := by decide +kernel

private theorem box245_gram113_run : box245_gram111_right.bind (run (encodedSigns sides) 18 0x7041403143703170713071547082873175314031731073a4715481538053435175315031) = box245_gram113_run0 :=
  box245_gram113_run0_eq

def box245_gram113 : Tree 12 := .close 18 0x7041403143703170713071547082873175314031731073a4715481538053435175315031
private theorem box245_gram113_checked : box245_gram113.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram111_right = true :=
  Tree.checkToFrom_close_eq box245_gram113_run (by decide +kernel)

def box245_gram111 : Tree 12 := .split 36 0xb3a973a4a5747154a163a9537082a7318731753143a673a4643143a67394a564715463819451a731753164317590819573a49083a16391538053a1434351a7316531503173106310 3 5 (-87228674748767) box245_gram112 box245_gram113
private theorem box245_gram111_checked : box245_gram111.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram110_left = true :=
  Tree.checkToFrom_split_eq box245_gram111_run box245_gram111_left_eq box245_gram111_right_eq box245_gram112_checked box245_gram113_checked

private def box245_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram110_right.bind (run (encodedSigns sides) 32 0x715470627631759075407310715470627631759075407310715470627631759094507540731073a4715470627631403175907540731043a6715470627631643175907540731043a673a47154706276316431403175907540731043a673a47062763164314031731043a673a471947062763164319450731043a673a471947062763164314031a750945043a673a4739464316031403175906381908391538153a05380534351a7318631503173106310))).map Grid.toRows)
private def box245_gram114_run0 : Option (Grid 12) := box245_gram114_run0Rows.map Grid.ofRows
private theorem box245_gram114_run0_eq : (box245_gram110_right.bind (run (encodedSigns sides) 32 0x715470627631759075407310715470627631759075407310715470627631759094507540731073a4715470627631403175907540731043a6715470627631643175907540731043a673a47154706276316431403175907540731043a673a47062763164314031731043a673a471947062763164319450731043a673a471947062763164314031a750945043a673a4739464316031403175906381908391538153a05380534351a7318631503173106310)) = box245_gram114_run0 := by decide +kernel

private def box245_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram114_run0.bind (run (encodedSigns sides) 32 0x715470627631759075407310715470627631759075407310715470627631759094507540731073a4715470627631403175907540731043a6715470627631643175907540731043a673a47154706276316431403175907540731043a673a47062763164314031731043a673a471947062))).map Grid.toRows)
private def box245_gram114_run32 : Option (Grid 12) := box245_gram114_run32Rows.map Grid.ofRows
private theorem box245_gram114_run32_eq : (box245_gram114_run0.bind (run (encodedSigns sides) 32 0x715470627631759075407310715470627631759075407310715470627631759094507540731073a4715470627631403175907540731043a6715470627631643175907540731043a673a47154706276316431403175907540731043a673a47062763164314031731043a673a471947062)) = box245_gram114_run32 := by decide +kernel

private def box245_gram114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram114_run32.bind (run (encodedSigns sides) 24 0x715470627631759075407310715470627631759075407310715470627631759094507540731073a47154706276314031))).map Grid.toRows)
private def box245_gram114_run64 : Option (Grid 12) := box245_gram114_run64Rows.map Grid.ofRows
private theorem box245_gram114_run64_eq : (box245_gram114_run32.bind (run (encodedSigns sides) 24 0x715470627631759075407310715470627631759075407310715470627631759094507540731073a47154706276314031)) = box245_gram114_run64 := by decide +kernel

private theorem box245_gram114_run : box245_gram110_right.bind (run (encodedSigns sides) 88 0x715470627631759075407310715470627631759075407310715470627631759094507540731073a4715470627631403175907540731043a6715470627631643175907540731043a673a47154706276316431403175907540731043a673a47062763164314031731043a673a471947062763164319450731043a673a471947062763164314031a750945043a673a4739464316031403175906381908391538153a05380534351a7318631503173106310) = box245_gram114_run64 :=
  run_from_eq (encodedSigns sides) 32 56 0x715470627631759075407310715470627631759075407310715470627631759094507540731073a4715470627631403175907540731043a6715470627631643175907540731043a673a47154706276316431403175907540731043a673a47062763164314031731043a673a471947062763164319450731043a673a471947062763164314031a750945043a673a4739464316031403175906381908391538153a05380534351a7318631503173106310 box245_gram114_run0_eq (run_from_eq (encodedSigns sides) 32 24 0x715470627631759075407310715470627631759075407310715470627631759094507540731073a4715470627631403175907540731043a6715470627631643175907540731043a673a47154706276316431403175907540731043a673a47062763164314031731043a673a471947062 box245_gram114_run32_eq (box245_gram114_run64_eq))

private def box245_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram114_run64 0 0 3 5 (-87228674748767) false).map Grid.toRows)
private def box245_gram114_left : Option (Grid 12) := box245_gram114_leftRows.map Grid.ofRows
private theorem box245_gram114_left_eq : splitChild? (encodedSigns sides) box245_gram114_run64 0 0 3 5 (-87228674748767) false = box245_gram114_left := by decide +kernel

private def box245_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram114_run64 0 0 3 5 (-87228674748767) true).map Grid.toRows)
private def box245_gram114_right : Option (Grid 12) := box245_gram114_rightRows.map Grid.ofRows
private theorem box245_gram114_right_eq : splitChild? (encodedSigns sides) box245_gram114_run64 0 0 3 5 (-87228674748767) true = box245_gram114_right := by decide +kernel

private def box245_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram114_left.bind (run (encodedSigns sides) 32 0x7431437031707130731073bab3a9a9b7715497a3a793a9537082759097507540731087ba4097a5747154a893a793a9537082b891759075407310b186a5747154a7938793a9537082b89187317590945075407310b186a56471547082b89187316431403175907540b196819573a4719496839083985391538053706243517631653150317310))).map Grid.toRows)
private def box245_gram115_run0 : Option (Grid 12) := box245_gram115_run0Rows.map Grid.ofRows
private theorem box245_gram115_run0_eq : (box245_gram114_left.bind (run (encodedSigns sides) 32 0x7431437031707130731073bab3a9a9b7715497a3a793a9537082759097507540731087ba4097a5747154a893a793a9537082b891759075407310b186a5747154a7938793a9537082b89187317590945075407310b186a56471547082b89187316431403175907540b196819573a4719496839083985391538053706243517631653150317310)) = box245_gram115_run0 := by decide +kernel

private def box245_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram115_run0.bind (run (encodedSigns sides) 32 0x7431437031707130731073bab3a9a9b7715497a3a793a9537082759097507540731087ba4097a5747154a893a793a9537082b891759075407310b186a5747154a7938793a953))).map Grid.toRows)
private def box245_gram115_run32 : Option (Grid 12) := box245_gram115_run32Rows.map Grid.ofRows
private theorem box245_gram115_run32_eq : (box245_gram115_run0.bind (run (encodedSigns sides) 32 0x7431437031707130731073bab3a9a9b7715497a3a793a9537082759097507540731087ba4097a5747154a893a793a9537082b891759075407310b186a5747154a7938793a953)) = box245_gram115_run32 := by decide +kernel

private def box245_gram115_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram115_run32.bind (run (encodedSigns sides) 3 0x743143703170))).map Grid.toRows)
private def box245_gram115_run64 : Option (Grid 12) := box245_gram115_run64Rows.map Grid.ofRows
private theorem box245_gram115_run64_eq : (box245_gram115_run32.bind (run (encodedSigns sides) 3 0x743143703170)) = box245_gram115_run64 := by decide +kernel

private theorem box245_gram115_run : box245_gram114_left.bind (run (encodedSigns sides) 67 0x7431437031707130731073bab3a9a9b7715497a3a793a9537082759097507540731087ba4097a5747154a893a793a9537082b891759075407310b186a5747154a7938793a9537082b89187317590945075407310b186a56471547082b89187316431403175907540b196819573a4719496839083985391538053706243517631653150317310) = box245_gram115_run64 :=
  run_from_eq (encodedSigns sides) 32 35 0x7431437031707130731073bab3a9a9b7715497a3a793a9537082759097507540731087ba4097a5747154a893a793a9537082b891759075407310b186a5747154a7938793a9537082b89187317590945075407310b186a56471547082b89187316431403175907540b196819573a4719496839083985391538053706243517631653150317310 box245_gram115_run0_eq (run_from_eq (encodedSigns sides) 32 3 0x7431437031707130731073bab3a9a9b7715497a3a793a9537082759097507540731087ba4097a5747154a893a793a9537082b891759075407310b186a5747154a7938793a953 box245_gram115_run32_eq (box245_gram115_run64_eq))

def box245_gram115 : Tree 12 := .close 67 0x7431437031707130731073bab3a9a9b7715497a3a793a9537082759097507540731087ba4097a5747154a893a793a9537082b891759075407310b186a5747154a7938793a9537082b89187317590945075407310b186a56471547082b89187316431403175907540b196819573a4719496839083985391538053706243517631653150317310
private theorem box245_gram115_checked : box245_gram115.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram114_left = true :=
  Tree.checkToFrom_close_eq box245_gram115_run (by decide +kernel)

private def box245_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram114_right.bind (run (encodedSigns sides) 31 0xa073a05373417130731073a4a5747154a79370828731759075407130731043a6715470828731643140318790759073a49083a95398538153805343515031))).map Grid.toRows)
private def box245_gram116_run0 : Option (Grid 12) := box245_gram116_run0Rows.map Grid.ofRows
private theorem box245_gram116_run0_eq : (box245_gram114_right.bind (run (encodedSigns sides) 31 0xa073a05373417130731073a4a5747154a79370828731759075407130731043a6715470828731643140318790759073a49083a95398538153805343515031)) = box245_gram116_run0 := by decide +kernel

private theorem box245_gram116_run : box245_gram114_right.bind (run (encodedSigns sides) 31 0xa073a05373417130731073a4a5747154a79370828731759075407130731043a6715470828731643140318790759073a49083a95398538153805343515031) = box245_gram116_run0 :=
  box245_gram116_run0_eq

def box245_gram116 : Tree 12 := .close 31 0xa073a05373417130731073a4a5747154a79370828731759075407130731043a6715470828731643140318790759073a49083a95398538153805343515031
private theorem box245_gram116_checked : box245_gram116.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram114_right = true :=
  Tree.checkToFrom_close_eq box245_gram116_run (by decide +kernel)

def box245_gram114 : Tree 12 := .split 88 0x715470627631759075407310715470627631759075407310715470627631759094507540731073a4715470627631403175907540731043a6715470627631643175907540731043a673a47154706276316431403175907540731043a673a47062763164314031731043a673a471947062763164319450731043a673a471947062763164314031a750945043a673a4739464316031403175906381908391538153a05380534351a7318631503173106310 3 5 (-87228674748767) box245_gram115 box245_gram116
private theorem box245_gram114_checked : box245_gram114.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram110_right = true :=
  Tree.checkToFrom_split_eq box245_gram114_run box245_gram114_left_eq box245_gram114_right_eq box245_gram115_checked box245_gram116_checked

def box245_gram110 : Tree 12 := .split 3 0x918398538153 1 3 (81939886653917) box245_gram111 box245_gram114
private theorem box245_gram110_checked : box245_gram110.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram109_left = true :=
  Tree.checkToFrom_split_eq box245_gram110_run box245_gram110_left_eq box245_gram110_right_eq box245_gram111_checked box245_gram114_checked

private def box245_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram109_right.bind (run (encodedSigns sides) 26 0x43a673a471547531643143a673a4a731643143a673a47394a1436381643143a68195915364317590918390839853815380534351))).map Grid.toRows)
private def box245_gram117_run0 : Option (Grid 12) := box245_gram117_run0Rows.map Grid.ofRows
private theorem box245_gram117_run0_eq : (box245_gram109_right.bind (run (encodedSigns sides) 26 0x43a673a471547531643143a673a4a731643143a673a47394a1436381643143a68195915364317590918390839853815380534351)) = box245_gram117_run0 := by decide +kernel

private theorem box245_gram117_run : box245_gram109_right.bind (run (encodedSigns sides) 26 0x43a673a471547531643143a673a4a731643143a673a47394a1436381643143a68195915364317590918390839853815380534351) = box245_gram117_run0 :=
  box245_gram117_run0_eq

private def box245_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram117_run0 0 0 1 3 (81939886653917) false).map Grid.toRows)
private def box245_gram117_left : Option (Grid 12) := box245_gram117_leftRows.map Grid.ofRows
private theorem box245_gram117_left_eq : splitChild? (encodedSigns sides) box245_gram117_run0 0 0 1 3 (81939886653917) false = box245_gram117_left := by decide +kernel

private def box245_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram117_run0 0 0 1 3 (81939886653917) true).map Grid.toRows)
private def box245_gram117_right : Option (Grid 12) := box245_gram117_rightRows.map Grid.ofRows
private theorem box245_gram117_right_eq : splitChild? (encodedSigns sides) box245_gram117_run0 0 0 1 3 (81939886653917) true = box245_gram117_right := by decide +kernel

private def box245_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram117_left.bind (run (encodedSigns sides) 23 0x70414031713043a673a47154708287317531643143a6819573a463a4715487939153805343517531643150316310))).map Grid.toRows)
private def box245_gram118_run0 : Option (Grid 12) := box245_gram118_run0Rows.map Grid.ofRows
private theorem box245_gram118_run0_eq : (box245_gram117_left.bind (run (encodedSigns sides) 23 0x70414031713043a673a47154708287317531643143a6819573a463a4715487939153805343517531643150316310)) = box245_gram118_run0 := by decide +kernel

private theorem box245_gram118_run : box245_gram117_left.bind (run (encodedSigns sides) 23 0x70414031713043a673a47154708287317531643143a6819573a463a4715487939153805343517531643150316310) = box245_gram118_run0 :=
  box245_gram118_run0_eq

def box245_gram118 : Tree 12 := .close 23 0x70414031713043a673a47154708287317531643143a6819573a463a4715487939153805343517531643150316310
private theorem box245_gram118_checked : box245_gram118.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram117_left = true :=
  Tree.checkToFrom_close_eq box245_gram118_run (by decide +kernel)

private def box245_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram117_right.bind (run (encodedSigns sides) 32 0x54314370317073a470a4a07471544073a043708287317531403175407130731043a6819573a4715491738053708250418731753164314031759043a6819573a473947154908391538053638143517531643150316310))).map Grid.toRows)
private def box245_gram119_run0 : Option (Grid 12) := box245_gram119_run0Rows.map Grid.ofRows
private theorem box245_gram119_run0_eq : (box245_gram117_right.bind (run (encodedSigns sides) 32 0x54314370317073a470a4a07471544073a043708287317531403175407130731043a6819573a4715491738053708250418731753164314031759043a6819573a473947154908391538053638143517531643150316310)) = box245_gram119_run0 := by decide +kernel

private def box245_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram119_run0.bind (run (encodedSigns sides) 11 0x54314370317073a470a4a07471544073a04370828731))).map Grid.toRows)
private def box245_gram119_run32 : Option (Grid 12) := box245_gram119_run32Rows.map Grid.ofRows
private theorem box245_gram119_run32_eq : (box245_gram119_run0.bind (run (encodedSigns sides) 11 0x54314370317073a470a4a07471544073a04370828731)) = box245_gram119_run32 := by decide +kernel

private theorem box245_gram119_run : box245_gram117_right.bind (run (encodedSigns sides) 43 0x54314370317073a470a4a07471544073a043708287317531403175407130731043a6819573a4715491738053708250418731753164314031759043a6819573a473947154908391538053638143517531643150316310) = box245_gram119_run32 :=
  run_from_eq (encodedSigns sides) 32 11 0x54314370317073a470a4a07471544073a043708287317531403175407130731043a6819573a4715491738053708250418731753164314031759043a6819573a473947154908391538053638143517531643150316310 box245_gram119_run0_eq (box245_gram119_run32_eq)

def box245_gram119 : Tree 12 := .close 43 0x54314370317073a470a4a07471544073a043708287317531403175407130731043a6819573a4715491738053708250418731753164314031759043a6819573a473947154908391538053638143517531643150316310
private theorem box245_gram119_checked : box245_gram119.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram117_right = true :=
  Tree.checkToFrom_close_eq box245_gram119_run (by decide +kernel)

def box245_gram117 : Tree 12 := .split 26 0x43a673a471547531643143a673a4a731643143a673a47394a1436381643143a68195915364317590918390839853815380534351 1 3 (81939886653917) box245_gram118 box245_gram119
private theorem box245_gram117_checked : box245_gram117.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram109_right = true :=
  Tree.checkToFrom_split_eq box245_gram117_run box245_gram117_left_eq box245_gram117_right_eq box245_gram118_checked box245_gram119_checked

def box245_gram109 : Tree 12 := .split 8 0x6310a985608380536381631080955031 3 5 (-82011143701625) box245_gram110 box245_gram117
private theorem box245_gram109_checked : box245_gram109.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram108_left = true :=
  Tree.checkToFrom_split_eq box245_gram109_run box245_gram109_left_eq box245_gram109_right_eq box245_gram110_checked box245_gram117_checked

private def box245_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram108_right.bind (run (encodedSigns sides) 15 0x43a66381a731a186a985a863816363818631653163108095602121307310))).map Grid.toRows)
private def box245_gram120_run0 : Option (Grid 12) := box245_gram120_run0Rows.map Grid.ofRows
private theorem box245_gram120_run0_eq : (box245_gram108_right.bind (run (encodedSigns sides) 15 0x43a66381a731a186a985a863816363818631653163108095602121307310)) = box245_gram120_run0 := by decide +kernel

private theorem box245_gram120_run : box245_gram108_right.bind (run (encodedSigns sides) 15 0x43a66381a731a186a985a863816363818631653163108095602121307310) = box245_gram120_run0 :=
  box245_gram120_run0_eq

private def box245_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram120_run0 0 0 3 5 (-82011143701625) false).map Grid.toRows)
private def box245_gram120_left : Option (Grid 12) := box245_gram120_leftRows.map Grid.ofRows
private theorem box245_gram120_left_eq : splitChild? (encodedSigns sides) box245_gram120_run0 0 0 3 5 (-82011143701625) false = box245_gram120_left := by decide +kernel

private def box245_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram120_run0 0 0 3 5 (-82011143701625) true).map Grid.toRows)
private def box245_gram120_right : Option (Grid 12) := box245_gram120_rightRows.map Grid.ofRows
private theorem box245_gram120_right_eq : splitChild? (encodedSigns sides) box245_gram120_run0 0 0 3 5 (-82011143701625) true = box245_gram120_right := by decide +kernel

private def box245_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram120_left.bind (run (encodedSigns sides) 32 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a4216332813210216332813210216332813210216332813210216332817590a75075403210908321638053328121635061a03140317590321065a873a4a89360832163a9539853a153a05380533281506143516531))).map Grid.toRows)
private def box245_gram121_run0 : Option (Grid 12) := box245_gram121_run0Rows.map Grid.ofRows
private theorem box245_gram121_run0_eq : (box245_gram120_left.bind (run (encodedSigns sides) 32 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a4216332813210216332813210216332813210216332813210216332817590a75075403210908321638053328121635061a03140317590321065a873a4a89360832163a9539853a153a05380533281506143516531)) = box245_gram121_run0 := by decide +kernel

private def box245_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram121_run0.bind (run (encodedSigns sides) 32 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163328132102163328132102163328132102163))).map Grid.toRows)
private def box245_gram121_run32 : Option (Grid 12) := box245_gram121_run32Rows.map Grid.ofRows
private theorem box245_gram121_run32_eq : (box245_gram121_run0.bind (run (encodedSigns sides) 32 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163328132102163328132102163328132102163)) = box245_gram121_run32 := by decide +kernel

private def box245_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram121_run32.bind (run (encodedSigns sides) 2 0x71a4a781))).map Grid.toRows)
private def box245_gram121_run64 : Option (Grid 12) := box245_gram121_run64Rows.map Grid.ofRows
private theorem box245_gram121_run64_eq : (box245_gram121_run32.bind (run (encodedSigns sides) 2 0x71a4a781)) = box245_gram121_run64 := by decide +kernel

private theorem box245_gram121_run : box245_gram120_left.bind (run (encodedSigns sides) 66 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a4216332813210216332813210216332813210216332813210216332817590a75075403210908321638053328121635061a03140317590321065a873a4a89360832163a9539853a153a05380533281506143516531) = box245_gram121_run64 :=
  run_from_eq (encodedSigns sides) 32 34 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a4216332813210216332813210216332813210216332813210216332817590a75075403210908321638053328121635061a03140317590321065a873a4a89360832163a9539853a153a05380533281506143516531 box245_gram121_run0_eq (run_from_eq (encodedSigns sides) 32 2 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163328132102163328132102163328132102163 box245_gram121_run32_eq (box245_gram121_run64_eq))

private def box245_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram121_run64 0 0 1 3 (102781508023402) false).map Grid.toRows)
private def box245_gram121_left : Option (Grid 12) := box245_gram121_leftRows.map Grid.ofRows
private theorem box245_gram121_left_eq : splitChild? (encodedSigns sides) box245_gram121_run64 0 0 1 3 (102781508023402) false = box245_gram121_left := by decide +kernel

private def box245_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram121_run64 0 0 1 3 (102781508023402) true).map Grid.toRows)
private def box245_gram121_right : Option (Grid 12) := box245_gram121_rightRows.map Grid.ofRows
private theorem box245_gram121_right_eq : splitChild? (encodedSigns sides) box245_gram121_run64 0 0 1 3 (102781508023402) true = box245_gram121_right := by decide +kernel

private def box245_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram121_left.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a47062506176316031a75094507540731043a671a4a564658370626381506164517631a03140317590a7507540a18673a4a564658390838163805376437062506164514351863176316531a0316031403173106310))).map Grid.toRows)
private def box245_gram122_run0 : Option (Grid 12) := box245_gram122_run0Rows.map Grid.ofRows
private theorem box245_gram122_run0_eq : (box245_gram121_left.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a47062506176316031a75094507540731043a671a4a564658370626381506164517631a03140317590a7507540a18673a4a564658390838163805376437062506164514351863176316531a0316031403173106310)) = box245_gram122_run0 := by decide +kernel

private def box245_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram122_run0.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a47062506176316031a75094507540731043a671a4))).map Grid.toRows)
private def box245_gram122_run32 : Option (Grid 12) := box245_gram122_run32Rows.map Grid.ofRows
private theorem box245_gram122_run32_eq : (box245_gram122_run0.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a47062506176316031a75094507540731043a671a4)) = box245_gram122_run32 := by decide +kernel

private def box245_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram122_run32.bind (run (encodedSigns sides) 22 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a953))).map Grid.toRows)
private def box245_gram122_run64 : Option (Grid 12) := box245_gram122_run64Rows.map Grid.ofRows
private theorem box245_gram122_run64_eq : (box245_gram122_run32.bind (run (encodedSigns sides) 22 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a953)) = box245_gram122_run64 := by decide +kernel

private theorem box245_gram122_run : box245_gram121_left.bind (run (encodedSigns sides) 86 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a47062506176316031a75094507540731043a671a4a564658370626381506164517631a03140317590a7507540a18673a4a564658390838163805376437062506164514351863176316531a0316031403173106310) = box245_gram122_run64 :=
  run_from_eq (encodedSigns sides) 32 54 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a47062506176316031a75094507540731043a671a4a564658370626381506164517631a03140317590a7507540a18673a4a564658390838163805376437062506164514351863176316531a0316031403173106310 box245_gram122_run0_eq (run_from_eq (encodedSigns sides) 32 22 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a47062506176316031a75094507540731043a671a4 box245_gram122_run32_eq (box245_gram122_run64_eq))

def box245_gram122 : Tree 12 := .close 86 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a57471547062a731763140317590945075407310409773a471a47062506176316031a75094507540731043a671a4a564658370626381506164517631a03140317590a7507540a18673a4a564658390838163805376437062506164514351863176316531a0316031403173106310
private theorem box245_gram122_checked : box245_gram122.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram121_left = true :=
  Tree.checkToFrom_close_eq box245_gram122_run (by decide +kernel)

private def box245_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram121_right.bind (run (encodedSigns sides) 7 0x8163638281623261863121306310))).map Grid.toRows)
private def box245_gram123_run0 : Option (Grid 12) := box245_gram123_run0Rows.map Grid.ofRows
private theorem box245_gram123_run0_eq : (box245_gram121_right.bind (run (encodedSigns sides) 7 0x8163638281623261863121306310)) = box245_gram123_run0 := by decide +kernel

private theorem box245_gram123_run : box245_gram121_right.bind (run (encodedSigns sides) 7 0x8163638281623261863121306310) = box245_gram123_run0 :=
  box245_gram123_run0_eq

def box245_gram123 : Tree 12 := .close 7 0x8163638281623261863121306310
private theorem box245_gram123_checked : box245_gram123.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram121_right = true :=
  Tree.checkToFrom_close_eq box245_gram123_run (by decide +kernel)

def box245_gram121 : Tree 12 := .split 66 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a4216332813210216332813210216332813210216332813210216332817590a75075403210908321638053328121635061a03140317590321065a873a4a89360832163a9539853a153a05380533281506143516531 1 3 (102781508023402) box245_gram122 box245_gram123
private theorem box245_gram121_checked : box245_gram121.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram120_left = true :=
  Tree.checkToFrom_split_eq box245_gram121_run box245_gram121_left_eq box245_gram121_right_eq box245_gram122_checked box245_gram123_checked

private def box245_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram120_right.bind (run (encodedSigns sides) 17 0x3281216332813210216332102163328121633281321043a62163a053328164516583))).map Grid.toRows)
private def box245_gram124_run0 : Option (Grid 12) := box245_gram124_run0Rows.map Grid.ofRows
private theorem box245_gram124_run0_eq : (box245_gram120_right.bind (run (encodedSigns sides) 17 0x3281216332813210216332102163328121633281321043a62163a053328164516583)) = box245_gram124_run0 := by decide +kernel

private theorem box245_gram124_run : box245_gram120_right.bind (run (encodedSigns sides) 17 0x3281216332813210216332102163328121633281321043a62163a053328164516583) = box245_gram124_run0 :=
  box245_gram124_run0_eq

private def box245_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram124_run0 0 0 1 3 (102781508023402) false).map Grid.toRows)
private def box245_gram124_left : Option (Grid 12) := box245_gram124_leftRows.map Grid.ofRows
private theorem box245_gram124_left_eq : splitChild? (encodedSigns sides) box245_gram124_run0 0 0 1 3 (102781508023402) false = box245_gram124_left := by decide +kernel

private def box245_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box245_gram124_run0 0 0 1 3 (102781508023402) true).map Grid.toRows)
private def box245_gram124_right : Option (Grid 12) := box245_gram124_rightRows.map Grid.ofRows
private theorem box245_gram124_right_eq : splitChild? (encodedSigns sides) box245_gram124_run0 0 0 1 3 (102781508023402) true = box245_gram124_right := by decide +kernel

private def box245_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram124_left.bind (run (encodedSigns sides) 32 0xa173a743a143714343717341713073a471547062763175907540731043a673a471a470626381763164314031a7507350754043a673a47194a5646583a16381639153a143a04370627631643140317590945043a673a49183908380536451435165316031503140316310))).map Grid.toRows)
private def box245_gram125_run0 : Option (Grid 12) := box245_gram125_run0Rows.map Grid.ofRows
private theorem box245_gram125_run0_eq : (box245_gram124_left.bind (run (encodedSigns sides) 32 0xa173a743a143714343717341713073a471547062763175907540731043a673a471a470626381763164314031a7507350754043a673a47194a5646583a16381639153a143a04370627631643140317590945043a673a49183908380536451435165316031503140316310)) = box245_gram125_run0 := by decide +kernel

private def box245_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram125_run0.bind (run (encodedSigns sides) 21 0xa173a743a143714343717341713073a471547062763175907540731043a673a471a47062638176316431))).map Grid.toRows)
private def box245_gram125_run32 : Option (Grid 12) := box245_gram125_run32Rows.map Grid.ofRows
private theorem box245_gram125_run32_eq : (box245_gram125_run0.bind (run (encodedSigns sides) 21 0xa173a743a143714343717341713073a471547062763175907540731043a673a471a47062638176316431)) = box245_gram125_run32 := by decide +kernel

private theorem box245_gram125_run : box245_gram124_left.bind (run (encodedSigns sides) 53 0xa173a743a143714343717341713073a471547062763175907540731043a673a471a470626381763164314031a7507350754043a673a47194a5646583a16381639153a143a04370627631643140317590945043a673a49183908380536451435165316031503140316310) = box245_gram125_run32 :=
  run_from_eq (encodedSigns sides) 32 21 0xa173a743a143714343717341713073a471547062763175907540731043a673a471a470626381763164314031a7507350754043a673a47194a5646583a16381639153a143a04370627631643140317590945043a673a49183908380536451435165316031503140316310 box245_gram125_run0_eq (box245_gram125_run32_eq)

def box245_gram125 : Tree 12 := .close 53 0xa173a743a143714343717341713073a471547062763175907540731043a673a471a470626381763164314031a7507350754043a673a47194a5646583a16381639153a143a04370627631643140317590945043a673a49183908380536451435165316031503140316310
private theorem box245_gram125_checked : box245_gram125.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram124_left = true :=
  Tree.checkToFrom_close_eq box245_gram125_run (by decide +kernel)

private def box245_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram124_right.bind (run (encodedSigns sides) 8 0x81636382816263813261863121306310))).map Grid.toRows)
private def box245_gram126_run0 : Option (Grid 12) := box245_gram126_run0Rows.map Grid.ofRows
private theorem box245_gram126_run0_eq : (box245_gram124_right.bind (run (encodedSigns sides) 8 0x81636382816263813261863121306310)) = box245_gram126_run0 := by decide +kernel

private theorem box245_gram126_run : box245_gram124_right.bind (run (encodedSigns sides) 8 0x81636382816263813261863121306310) = box245_gram126_run0 :=
  box245_gram126_run0_eq

def box245_gram126 : Tree 12 := .close 8 0x81636382816263813261863121306310
private theorem box245_gram126_checked : box245_gram126.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram124_right = true :=
  Tree.checkToFrom_close_eq box245_gram126_run (by decide +kernel)

def box245_gram124 : Tree 12 := .split 17 0x3281216332813210216332102163328121633281321043a62163a053328164516583 1 3 (102781508023402) box245_gram125 box245_gram126
private theorem box245_gram124_checked : box245_gram124.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram120_right = true :=
  Tree.checkToFrom_split_eq box245_gram124_run box245_gram124_left_eq box245_gram124_right_eq box245_gram125_checked box245_gram126_checked

def box245_gram120 : Tree 12 := .split 15 0x43a66381a731a186a985a863816363818631653163108095602121307310 3 5 (-82011143701625) box245_gram121 box245_gram124
private theorem box245_gram120_checked : box245_gram120.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram108_right = true :=
  Tree.checkToFrom_split_eq box245_gram120_run box245_gram120_left_eq box245_gram120_right_eq box245_gram121_checked box245_gram124_checked

def box245_gram108 : Tree 12 := .split 1 0x9853 1 3 (92360697338660) box245_gram109 box245_gram120
theorem box245_gram108_checked : box245_gram108.checkToFrom (encodedSigns sides) (finish box245Bounds) box245_gram94_right = true :=
  Tree.checkToFrom_split_eq box245_gram108_run box245_gram108_left_eq box245_gram108_right_eq box245_gram109_checked box245_gram120_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768

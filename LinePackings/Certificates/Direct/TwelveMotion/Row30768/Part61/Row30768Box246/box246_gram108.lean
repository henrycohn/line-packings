module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box246.Bounds

/-! # Motion replay on coherence interval 246
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box246_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram94_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box246_gram108_run0 : Option (Grid 12) := box246_gram108_run0Rows.map Grid.ofRows
private theorem box246_gram108_run0_eq : (box246_gram94_right.bind (run (encodedSigns sides) 1 0x9853)) = box246_gram108_run0 := by decide +kernel

private theorem box246_gram108_run : box246_gram94_right.bind (run (encodedSigns sides) 1 0x9853) = box246_gram108_run0 :=
  box246_gram108_run0_eq

private def box246_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram108_run0 0 0 1 3 (92380738610689) false).map Grid.toRows)
private def box246_gram108_left : Option (Grid 12) := box246_gram108_leftRows.map Grid.ofRows
private theorem box246_gram108_left_eq : splitChild? (encodedSigns sides) box246_gram108_run0 0 0 1 3 (92380738610689) false = box246_gram108_left := by decide +kernel

private def box246_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram108_run0 0 0 1 3 (92380738610689) true).map Grid.toRows)
private def box246_gram108_right : Option (Grid 12) := box246_gram108_rightRows.map Grid.ofRows
private theorem box246_gram108_right_eq : splitChild? (encodedSigns sides) box246_gram108_run0 0 0 1 3 (92380738610689) true = box246_gram108_right := by decide +kernel

private def box246_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram108_left.bind (run (encodedSigns sides) 8 0x6310a985608380536381631080955031))).map Grid.toRows)
private def box246_gram109_run0 : Option (Grid 12) := box246_gram109_run0Rows.map Grid.ofRows
private theorem box246_gram109_run0_eq : (box246_gram108_left.bind (run (encodedSigns sides) 8 0x6310a985608380536381631080955031)) = box246_gram109_run0 := by decide +kernel

private theorem box246_gram109_run : box246_gram108_left.bind (run (encodedSigns sides) 8 0x6310a985608380536381631080955031) = box246_gram109_run0 :=
  box246_gram109_run0_eq

private def box246_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram109_run0 0 0 3 5 (-82020127468342) false).map Grid.toRows)
private def box246_gram109_left : Option (Grid 12) := box246_gram109_leftRows.map Grid.ofRows
private theorem box246_gram109_left_eq : splitChild? (encodedSigns sides) box246_gram109_run0 0 0 3 5 (-82020127468342) false = box246_gram109_left := by decide +kernel

private def box246_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram109_run0 0 0 3 5 (-82020127468342) true).map Grid.toRows)
private def box246_gram109_right : Option (Grid 12) := box246_gram109_rightRows.map Grid.ofRows
private theorem box246_gram109_right_eq : splitChild? (encodedSigns sides) box246_gram109_run0 0 0 3 5 (-82020127468342) true = box246_gram109_right := by decide +kernel

private def box246_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram109_left.bind (run (encodedSigns sides) 2 0x91838153))).map Grid.toRows)
private def box246_gram110_run0 : Option (Grid 12) := box246_gram110_run0Rows.map Grid.ofRows
private theorem box246_gram110_run0_eq : (box246_gram109_left.bind (run (encodedSigns sides) 2 0x91838153)) = box246_gram110_run0 := by decide +kernel

private theorem box246_gram110_run : box246_gram109_left.bind (run (encodedSigns sides) 2 0x91838153) = box246_gram110_run0 :=
  box246_gram110_run0_eq

private def box246_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram110_run0 0 0 1 3 (81967774086445) false).map Grid.toRows)
private def box246_gram110_left : Option (Grid 12) := box246_gram110_leftRows.map Grid.ofRows
private theorem box246_gram110_left_eq : splitChild? (encodedSigns sides) box246_gram110_run0 0 0 1 3 (81967774086445) false = box246_gram110_left := by decide +kernel

private def box246_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram110_run0 0 0 1 3 (81967774086445) true).map Grid.toRows)
private def box246_gram110_right : Option (Grid 12) := box246_gram110_rightRows.map Grid.ofRows
private theorem box246_gram110_right_eq : splitChild? (encodedSigns sides) box246_gram110_run0 0 0 1 3 (81967774086445) true = box246_gram110_right := by decide +kernel

private def box246_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram110_left.bind (run (encodedSigns sides) 31 0x73a4a5747154a73175317310b3a943a673a47154a953a143708287317531643143a673a46381a7316431759073a473949083a16381538053435150316310))).map Grid.toRows)
private def box246_gram111_run0 : Option (Grid 12) := box246_gram111_run0Rows.map Grid.ofRows
private theorem box246_gram111_run0_eq : (box246_gram110_left.bind (run (encodedSigns sides) 31 0x73a4a5747154a73175317310b3a943a673a47154a953a143708287317531643143a673a46381a7316431759073a473949083a16381538053435150316310)) = box246_gram111_run0 := by decide +kernel

private theorem box246_gram111_run : box246_gram110_left.bind (run (encodedSigns sides) 31 0x73a4a5747154a73175317310b3a943a673a47154a953a143708287317531643143a673a46381a7316431759073a473949083a16381538053435150316310) = box246_gram111_run0 :=
  box246_gram111_run0_eq

private def box246_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram111_run0 0 0 3 5 (-87231845068654) false).map Grid.toRows)
private def box246_gram111_left : Option (Grid 12) := box246_gram111_leftRows.map Grid.ofRows
private theorem box246_gram111_left_eq : splitChild? (encodedSigns sides) box246_gram111_run0 0 0 3 5 (-87231845068654) false = box246_gram111_left := by decide +kernel

private def box246_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram111_run0 0 0 3 5 (-87231845068654) true).map Grid.toRows)
private def box246_gram111_right : Option (Grid 12) := box246_gram111_rightRows.map Grid.ofRows
private theorem box246_gram111_right_eq : splitChild? (encodedSigns sides) box246_gram111_run0 0 0 3 5 (-87231845068654) true = box246_gram111_right := by decide +kernel

private def box246_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram111_left.bind (run (encodedSigns sides) 32 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73bab3a9b0a9a6b8b1a8b186a574b8647154b893a893a793a953a05370828672b371b071763175907540731097bab3a9b0a9b1a8b4a7b186a5747154a7938793a953a05370828672b89187317631759075407310b1a8b186a5747154a893a793a95370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a95370828672b8916381945187317631403175907310b3a9b1a8b3a5819573a4a5747154b893a89390838463a9539853a15391538053a14370824351a7318731753150317310))).map Grid.toRows)
private def box246_gram112_run0 : Option (Grid 12) := box246_gram112_run0Rows.map Grid.ofRows
private theorem box246_gram112_run0_eq : (box246_gram111_left.bind (run (encodedSigns sides) 32 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73bab3a9b0a9a6b8b1a8b186a574b8647154b893a893a793a953a05370828672b371b071763175907540731097bab3a9b0a9b1a8b4a7b186a5747154a7938793a953a05370828672b89187317631759075407310b1a8b186a5747154a893a793a95370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a95370828672b8916381945187317631403175907310b3a9b1a8b3a5819573a4a5747154b893a89390838463a9539853a15391538053a14370824351a7318731753150317310)) = box246_gram112_run0 := by decide +kernel

private def box246_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram112_run0.bind (run (encodedSigns sides) 32 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73bab3a9b0a9a6b8b1a8b186a574b8647154b893a893a793a953a05370828672b371b071763175907540731097bab3a9b0a9b1a8b4a7b186a5747154a7938793a953a05370828672b89187317631759075407310b1a8b186a5747154a893a793a95370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a95370828672))).map Grid.toRows)
private def box246_gram112_run32 : Option (Grid 12) := box246_gram112_run32Rows.map Grid.ofRows
private theorem box246_gram112_run32_eq : (box246_gram112_run0.bind (run (encodedSigns sides) 32 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73bab3a9b0a9a6b8b1a8b186a574b8647154b893a893a793a953a05370828672b371b071763175907540731097bab3a9b0a9b1a8b4a7b186a5747154a7938793a953a05370828672b89187317631759075407310b1a8b186a5747154a893a793a95370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a95370828672)) = box246_gram112_run32 := by decide +kernel

private def box246_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram112_run32.bind (run (encodedSigns sides) 32 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73bab3a9b0a9a6b8b1a8b186a574b8647154b893a893a793a953a05370828672b371b071763175907540731097bab3a9b0a9b1a8b4a7b186a5747154a7938793a953a05370828672))).map Grid.toRows)
private def box246_gram112_run64 : Option (Grid 12) := box246_gram112_run64Rows.map Grid.ofRows
private theorem box246_gram112_run64_eq : (box246_gram112_run32.bind (run (encodedSigns sides) 32 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73bab3a9b0a9a6b8b1a8b186a574b8647154b893a893a793a953a05370828672b371b071763175907540731097bab3a9b0a9b1a8b4a7b186a5747154a7938793a953a05370828672)) = box246_gram112_run64 := by decide +kernel

private def box246_gram112_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram112_run64.bind (run (encodedSigns sides) 25 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73bab3a9b0a9a6b8))).map Grid.toRows)
private def box246_gram112_run96 : Option (Grid 12) := box246_gram112_run96Rows.map Grid.ofRows
private theorem box246_gram112_run96_eq : (box246_gram112_run64.bind (run (encodedSigns sides) 25 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73bab3a9b0a9a6b8)) = box246_gram112_run96 := by decide +kernel

private theorem box246_gram112_run : box246_gram111_left.bind (run (encodedSigns sides) 121 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73bab3a9b0a9a6b8b1a8b186a574b8647154b893a893a793a953a05370828672b371b071763175907540731097bab3a9b0a9b1a8b4a7b186a5747154a7938793a953a05370828672b89187317631759075407310b1a8b186a5747154a893a793a95370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a95370828672b8916381945187317631403175907310b3a9b1a8b3a5819573a4a5747154b893a89390838463a9539853a15391538053a14370824351a7318731753150317310) = box246_gram112_run96 :=
  run_from_eq (encodedSigns sides) 32 89 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73bab3a9b0a9a6b8b1a8b186a574b8647154b893a893a793a953a05370828672b371b071763175907540731097bab3a9b0a9b1a8b4a7b186a5747154a7938793a953a05370828672b89187317631759075407310b1a8b186a5747154a893a793a95370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a95370828672b8916381945187317631403175907310b3a9b1a8b3a5819573a4a5747154b893a89390838463a9539853a15391538053a14370824351a7318731753150317310 box246_gram112_run0_eq (run_from_eq (encodedSigns sides) 32 57 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73bab3a9b0a9a6b8b1a8b186a574b8647154b893a893a793a953a05370828672b371b071763175907540731097bab3a9b0a9b1a8b4a7b186a5747154a7938793a953a05370828672b89187317631759075407310b1a8b186a5747154a893a793a95370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a95370828672 box246_gram112_run32_eq (run_from_eq (encodedSigns sides) 32 25 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73bab3a9b0a9a6b8b1a8b186a574b8647154b893a893a793a953a05370828672b371b071763175907540731097bab3a9b0a9b1a8b4a7b186a5747154a7938793a953a05370828672 box246_gram112_run64_eq (box246_gram112_run96_eq)))

def box246_gram112 : Tree 12 := .close 121 0x704140313170713073ba409743a6b3a5a5747154a793a9537082b37197b0b59075907540731097ba87ba73bab3a9b0a9a6b8b1a8b186a574b8647154b893a893a793a953a05370828672b371b071763175907540731097bab3a9b0a9b1a8b4a7b186a5747154a7938793a953a05370828672b89187317631759075407310b1a8b186a5747154a893a793a95370828672b891873176316431759075407310b1a8b186a5747154b893a893a793a95370828672b8916381945187317631403175907310b3a9b1a8b3a5819573a4a5747154b893a89390838463a9539853a15391538053a14370824351a7318731753150317310
private theorem box246_gram112_checked : box246_gram112.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram111_left = true :=
  Tree.checkToFrom_close_eq box246_gram112_run (by decide +kernel)

private def box246_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram111_right.bind (run (encodedSigns sides) 23 0x704140313170713043a6715470828731753164317310819573a463a4715498539153805370824351873175315031))).map Grid.toRows)
private def box246_gram113_run0 : Option (Grid 12) := box246_gram113_run0Rows.map Grid.ofRows
private theorem box246_gram113_run0_eq : (box246_gram111_right.bind (run (encodedSigns sides) 23 0x704140313170713043a6715470828731753164317310819573a463a4715498539153805370824351873175315031)) = box246_gram113_run0 := by decide +kernel

private theorem box246_gram113_run : box246_gram111_right.bind (run (encodedSigns sides) 23 0x704140313170713043a6715470828731753164317310819573a463a4715498539153805370824351873175315031) = box246_gram113_run0 :=
  box246_gram113_run0_eq

def box246_gram113 : Tree 12 := .close 23 0x704140313170713043a6715470828731753164317310819573a463a4715498539153805370824351873175315031
private theorem box246_gram113_checked : box246_gram113.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram111_right = true :=
  Tree.checkToFrom_close_eq box246_gram113_run (by decide +kernel)

def box246_gram111 : Tree 12 := .split 31 0x73a4a5747154a73175317310b3a943a673a47154a953a143708287317531643143a673a46381a7316431759073a473949083a16381538053435150316310 3 5 (-87231845068654) box246_gram112 box246_gram113
private theorem box246_gram111_checked : box246_gram111.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram110_left = true :=
  Tree.checkToFrom_split_eq box246_gram111_run box246_gram111_left_eq box246_gram111_right_eq box246_gram112_checked box246_gram113_checked

private def box246_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram110_right.bind (run (encodedSigns sides) 21 0x7062763143a673a471946431a750945060314031759090839153a0538053638143518631503173106310))).map Grid.toRows)
private def box246_gram114_run0 : Option (Grid 12) := box246_gram114_run0Rows.map Grid.ofRows
private theorem box246_gram114_run0_eq : (box246_gram110_right.bind (run (encodedSigns sides) 21 0x7062763143a673a471946431a750945060314031759090839153a0538053638143518631503173106310)) = box246_gram114_run0 := by decide +kernel

private theorem box246_gram114_run : box246_gram110_right.bind (run (encodedSigns sides) 21 0x7062763143a673a471946431a750945060314031759090839153a0538053638143518631503173106310) = box246_gram114_run0 :=
  box246_gram114_run0_eq

private def box246_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram114_run0 0 0 3 5 (-87231845068654) false).map Grid.toRows)
private def box246_gram114_left : Option (Grid 12) := box246_gram114_leftRows.map Grid.ofRows
private theorem box246_gram114_left_eq : splitChild? (encodedSigns sides) box246_gram114_run0 0 0 3 5 (-87231845068654) false = box246_gram114_left := by decide +kernel

private def box246_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram114_run0 0 0 3 5 (-87231845068654) true).map Grid.toRows)
private def box246_gram114_right : Option (Grid 12) := box246_gram114_rightRows.map Grid.ofRows
private theorem box246_gram114_right_eq : splitChild? (encodedSigns sides) box246_gram114_run0 0 0 3 5 (-87231845068654) true = box246_gram114_right := by decide +kernel

private def box246_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram114_left.bind (run (encodedSigns sides) 32 0xa973a953731097baa9b773a5a5747154a793a9537082759097507540731087ba4097a5747154a893a793a9537082b89175407310b186a574715487937082b89187317590a750945075407310b186a5647154a0437082b8918731643140317590b196819573a4719496839083985391538053706243517631653150317310))).map Grid.toRows)
private def box246_gram115_run0 : Option (Grid 12) := box246_gram115_run0Rows.map Grid.ofRows
private theorem box246_gram115_run0_eq : (box246_gram114_left.bind (run (encodedSigns sides) 32 0xa973a953731097baa9b773a5a5747154a793a9537082759097507540731087ba4097a5747154a893a793a9537082b89175407310b186a574715487937082b89187317590a750945075407310b186a5647154a0437082b8918731643140317590b196819573a4719496839083985391538053706243517631653150317310)) = box246_gram115_run0 := by decide +kernel

private def box246_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram115_run0.bind (run (encodedSigns sides) 31 0xa973a953731097baa9b773a5a5747154a793a9537082759097507540731087ba4097a5747154a893a793a9537082b89175407310b186a574715487937082))).map Grid.toRows)
private def box246_gram115_run32 : Option (Grid 12) := box246_gram115_run32Rows.map Grid.ofRows
private theorem box246_gram115_run32_eq : (box246_gram115_run0.bind (run (encodedSigns sides) 31 0xa973a953731097baa9b773a5a5747154a793a9537082759097507540731087ba4097a5747154a893a793a9537082b89175407310b186a574715487937082)) = box246_gram115_run32 := by decide +kernel

private theorem box246_gram115_run : box246_gram114_left.bind (run (encodedSigns sides) 63 0xa973a953731097baa9b773a5a5747154a793a9537082759097507540731087ba4097a5747154a893a793a9537082b89175407310b186a574715487937082b89187317590a750945075407310b186a5647154a0437082b8918731643140317590b196819573a4719496839083985391538053706243517631653150317310) = box246_gram115_run32 :=
  run_from_eq (encodedSigns sides) 32 31 0xa973a953731097baa9b773a5a5747154a793a9537082759097507540731087ba4097a5747154a893a793a9537082b89175407310b186a574715487937082b89187317590a750945075407310b186a5647154a0437082b8918731643140317590b196819573a4719496839083985391538053706243517631653150317310 box246_gram115_run0_eq (box246_gram115_run32_eq)

def box246_gram115 : Tree 12 := .close 63 0xa973a953731097baa9b773a5a5747154a793a9537082759097507540731087ba4097a5747154a893a793a9537082b89175407310b186a574715487937082b89187317590a750945075407310b186a5647154a0437082b8918731643140317590b196819573a4719496839083985391538053706243517631653150317310
private theorem box246_gram115_checked : box246_gram115.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram114_left = true :=
  Tree.checkToFrom_close_eq box246_gram115_run (by decide +kernel)

private def box246_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram114_right.bind (run (encodedSigns sides) 32 0x74a3a793a953731043a673a4a57471547082873164317590a750754043a6719470829451873164314031879073a4739471949083985391538153a053805343515031))).map Grid.toRows)
private def box246_gram116_run0 : Option (Grid 12) := box246_gram116_run0Rows.map Grid.ofRows
private theorem box246_gram116_run0_eq : (box246_gram114_right.bind (run (encodedSigns sides) 32 0x74a3a793a953731043a673a4a57471547082873164317590a750754043a6719470829451873164314031879073a4739471949083985391538153a053805343515031)) = box246_gram116_run0 := by decide +kernel

private def box246_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram116_run0.bind (run (encodedSigns sides) 1 0x74a3))).map Grid.toRows)
private def box246_gram116_run32 : Option (Grid 12) := box246_gram116_run32Rows.map Grid.ofRows
private theorem box246_gram116_run32_eq : (box246_gram116_run0.bind (run (encodedSigns sides) 1 0x74a3)) = box246_gram116_run32 := by decide +kernel

private theorem box246_gram116_run : box246_gram114_right.bind (run (encodedSigns sides) 33 0x74a3a793a953731043a673a4a57471547082873164317590a750754043a6719470829451873164314031879073a4739471949083985391538153a053805343515031) = box246_gram116_run32 :=
  run_from_eq (encodedSigns sides) 32 1 0x74a3a793a953731043a673a4a57471547082873164317590a750754043a6719470829451873164314031879073a4739471949083985391538153a053805343515031 box246_gram116_run0_eq (box246_gram116_run32_eq)

def box246_gram116 : Tree 12 := .close 33 0x74a3a793a953731043a673a4a57471547082873164317590a750754043a6719470829451873164314031879073a4739471949083985391538153a053805343515031
private theorem box246_gram116_checked : box246_gram116.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram114_right = true :=
  Tree.checkToFrom_close_eq box246_gram116_run (by decide +kernel)

def box246_gram114 : Tree 12 := .split 21 0x7062763143a673a471946431a750945060314031759090839153a0538053638143518631503173106310 3 5 (-87231845068654) box246_gram115 box246_gram116
private theorem box246_gram114_checked : box246_gram114.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram110_right = true :=
  Tree.checkToFrom_split_eq box246_gram114_run box246_gram114_left_eq box246_gram114_right_eq box246_gram115_checked box246_gram116_checked

def box246_gram110 : Tree 12 := .split 2 0x91838153 1 3 (81967774086445) box246_gram111 box246_gram114
private theorem box246_gram110_checked : box246_gram110.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram109_left = true :=
  Tree.checkToFrom_split_eq box246_gram110_run box246_gram110_left_eq box246_gram110_right_eq box246_gram111_checked box246_gram114_checked

private def box246_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram109_right.bind (run (encodedSigns sides) 25 0x73a47154753143a673a4a731643143a673a47394a1436381643143a681959153638164317590918390839853815380534351))).map Grid.toRows)
private def box246_gram117_run0 : Option (Grid 12) := box246_gram117_run0Rows.map Grid.ofRows
private theorem box246_gram117_run0_eq : (box246_gram109_right.bind (run (encodedSigns sides) 25 0x73a47154753143a673a4a731643143a673a47394a1436381643143a681959153638164317590918390839853815380534351)) = box246_gram117_run0 := by decide +kernel

private theorem box246_gram117_run : box246_gram109_right.bind (run (encodedSigns sides) 25 0x73a47154753143a673a4a731643143a673a47394a1436381643143a681959153638164317590918390839853815380534351) = box246_gram117_run0 :=
  box246_gram117_run0_eq

private def box246_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram117_run0 0 0 1 3 (81967774086445) false).map Grid.toRows)
private def box246_gram117_left : Option (Grid 12) := box246_gram117_leftRows.map Grid.ofRows
private theorem box246_gram117_left_eq : splitChild? (encodedSigns sides) box246_gram117_run0 0 0 1 3 (81967774086445) false = box246_gram117_left := by decide +kernel

private def box246_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram117_run0 0 0 1 3 (81967774086445) true).map Grid.toRows)
private def box246_gram117_right : Option (Grid 12) := box246_gram117_rightRows.map Grid.ofRows
private theorem box246_gram117_right_eq : splitChild? (encodedSigns sides) box246_gram117_run0 0 0 1 3 (81967774086445) true = box246_gram117_right := by decide +kernel

private def box246_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram117_left.bind (run (encodedSigns sides) 27 0x704140313170713043a673a471547082873175316431759043a6819573a463a487947154908384639153805343517531643150316310))).map Grid.toRows)
private def box246_gram118_run0 : Option (Grid 12) := box246_gram118_run0Rows.map Grid.ofRows
private theorem box246_gram118_run0_eq : (box246_gram117_left.bind (run (encodedSigns sides) 27 0x704140313170713043a673a471547082873175316431759043a6819573a463a487947154908384639153805343517531643150316310)) = box246_gram118_run0 := by decide +kernel

private theorem box246_gram118_run : box246_gram117_left.bind (run (encodedSigns sides) 27 0x704140313170713043a673a471547082873175316431759043a6819573a463a487947154908384639153805343517531643150316310) = box246_gram118_run0 :=
  box246_gram118_run0_eq

def box246_gram118 : Tree 12 := .close 27 0x704140313170713043a673a471547082873175316431759043a6819573a463a487947154908384639153805343517531643150316310
private theorem box246_gram118_checked : box246_gram118.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram117_left = true :=
  Tree.checkToFrom_close_eq box246_gram118_run (by decide +kernel)

private def box246_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram117_right.bind (run (encodedSigns sides) 32 0x7431437031707130731073a470a4a0747154a0437082873175314031754043a6819573a4715491738053706250417631753164316031403143a673a4739491536381435164316310))).map Grid.toRows)
private def box246_gram119_run0 : Option (Grid 12) := box246_gram119_run0Rows.map Grid.ofRows
private theorem box246_gram119_run0_eq : (box246_gram117_right.bind (run (encodedSigns sides) 32 0x7431437031707130731073a470a4a0747154a0437082873175314031754043a6819573a4715491738053706250417631753164316031403143a673a4739491536381435164316310)) = box246_gram119_run0 := by decide +kernel

private def box246_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram119_run0.bind (run (encodedSigns sides) 4 0x7431437031707130))).map Grid.toRows)
private def box246_gram119_run32 : Option (Grid 12) := box246_gram119_run32Rows.map Grid.ofRows
private theorem box246_gram119_run32_eq : (box246_gram119_run0.bind (run (encodedSigns sides) 4 0x7431437031707130)) = box246_gram119_run32 := by decide +kernel

private theorem box246_gram119_run : box246_gram117_right.bind (run (encodedSigns sides) 36 0x7431437031707130731073a470a4a0747154a0437082873175314031754043a6819573a4715491738053706250417631753164316031403143a673a4739491536381435164316310) = box246_gram119_run32 :=
  run_from_eq (encodedSigns sides) 32 4 0x7431437031707130731073a470a4a0747154a0437082873175314031754043a6819573a4715491738053706250417631753164316031403143a673a4739491536381435164316310 box246_gram119_run0_eq (box246_gram119_run32_eq)

def box246_gram119 : Tree 12 := .close 36 0x7431437031707130731073a470a4a0747154a0437082873175314031754043a6819573a4715491738053706250417631753164316031403143a673a4739491536381435164316310
private theorem box246_gram119_checked : box246_gram119.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram117_right = true :=
  Tree.checkToFrom_close_eq box246_gram119_run (by decide +kernel)

def box246_gram117 : Tree 12 := .split 25 0x73a47154753143a673a4a731643143a673a47394a1436381643143a681959153638164317590918390839853815380534351 1 3 (81967774086445) box246_gram118 box246_gram119
private theorem box246_gram117_checked : box246_gram117.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram109_right = true :=
  Tree.checkToFrom_split_eq box246_gram117_run box246_gram117_left_eq box246_gram117_right_eq box246_gram118_checked box246_gram119_checked

def box246_gram109 : Tree 12 := .split 8 0x6310a985608380536381631080955031 3 5 (-82020127468342) box246_gram110 box246_gram117
private theorem box246_gram109_checked : box246_gram109.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram108_left = true :=
  Tree.checkToFrom_split_eq box246_gram109_run box246_gram109_left_eq box246_gram109_right_eq box246_gram110_checked box246_gram117_checked

private def box246_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram108_right.bind (run (encodedSigns sides) 15 0x43a66381a731a186a985a863816363818631653163108095602121307310))).map Grid.toRows)
private def box246_gram120_run0 : Option (Grid 12) := box246_gram120_run0Rows.map Grid.ofRows
private theorem box246_gram120_run0_eq : (box246_gram108_right.bind (run (encodedSigns sides) 15 0x43a66381a731a186a985a863816363818631653163108095602121307310)) = box246_gram120_run0 := by decide +kernel

private theorem box246_gram120_run : box246_gram108_right.bind (run (encodedSigns sides) 15 0x43a66381a731a186a985a863816363818631653163108095602121307310) = box246_gram120_run0 :=
  box246_gram120_run0_eq

private def box246_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram120_run0 0 0 3 5 (-82020127468342) false).map Grid.toRows)
private def box246_gram120_left : Option (Grid 12) := box246_gram120_leftRows.map Grid.ofRows
private theorem box246_gram120_left_eq : splitChild? (encodedSigns sides) box246_gram120_run0 0 0 3 5 (-82020127468342) false = box246_gram120_left := by decide +kernel

private def box246_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram120_run0 0 0 3 5 (-82020127468342) true).map Grid.toRows)
private def box246_gram120_right : Option (Grid 12) := box246_gram120_rightRows.map Grid.ofRows
private theorem box246_gram120_right_eq : splitChild? (encodedSigns sides) box246_gram120_run0 0 0 3 5 (-82020127468342) true = box246_gram120_right := by decide +kernel

private def box246_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram120_left.bind (run (encodedSigns sides) 32 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a4216332813210216332813210216332817590a7507540321065a8a89390832163a953805332815061a541a03140317590321073a4608321639853a153a05380533281506143516531))).map Grid.toRows)
private def box246_gram121_run0 : Option (Grid 12) := box246_gram121_run0Rows.map Grid.ofRows
private theorem box246_gram121_run0_eq : (box246_gram120_left.bind (run (encodedSigns sides) 32 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a4216332813210216332813210216332817590a7507540321065a8a89390832163a953805332815061a541a03140317590321073a4608321639853a153a05380533281506143516531)) = box246_gram121_run0 := by decide +kernel

private def box246_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram121_run0.bind (run (encodedSigns sides) 32 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163328132102163))).map Grid.toRows)
private def box246_gram121_run32 : Option (Grid 12) := box246_gram121_run32Rows.map Grid.ofRows
private theorem box246_gram121_run32_eq : (box246_gram121_run0.bind (run (encodedSigns sides) 32 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163328132102163)) = box246_gram121_run32 := by decide +kernel

private def box246_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram121_run32.bind (run (encodedSigns sides) 17 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a4))).map Grid.toRows)
private def box246_gram121_run64 : Option (Grid 12) := box246_gram121_run64Rows.map Grid.ofRows
private theorem box246_gram121_run64_eq : (box246_gram121_run32.bind (run (encodedSigns sides) 17 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a4)) = box246_gram121_run64 := by decide +kernel

private theorem box246_gram121_run : box246_gram120_left.bind (run (encodedSigns sides) 81 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a4216332813210216332813210216332817590a7507540321065a8a89390832163a953805332815061a541a03140317590321073a4608321639853a153a05380533281506143516531) = box246_gram121_run64 :=
  run_from_eq (encodedSigns sides) 32 49 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a4216332813210216332813210216332817590a7507540321065a8a89390832163a953805332815061a541a03140317590321073a4608321639853a153a05380533281506143516531 box246_gram121_run0_eq (run_from_eq (encodedSigns sides) 32 17 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163328132102163 box246_gram121_run32_eq (box246_gram121_run64_eq))

private def box246_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram121_run64 0 0 1 3 (102793703134933) false).map Grid.toRows)
private def box246_gram121_left : Option (Grid 12) := box246_gram121_leftRows.map Grid.ofRows
private theorem box246_gram121_left_eq : splitChild? (encodedSigns sides) box246_gram121_run64 0 0 1 3 (102793703134933) false = box246_gram121_left := by decide +kernel

private def box246_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram121_run64 0 0 1 3 (102793703134933) true).map Grid.toRows)
private def box246_gram121_right : Option (Grid 12) := box246_gram121_rightRows.map Grid.ofRows
private theorem box246_gram121_right_eq : splitChild? (encodedSigns sides) box246_gram121_run64 0 0 1 3 (102793703134933) true = box246_gram121_right := by decide +kernel

private def box246_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram121_left.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470626381a73176317590945075407310409773a471a470625061763160314031a75094507540731043a671a4a5646583816370626381506164517631a03140317590a7507540a18673a4a564658390838163805376437062506164514351863176316531a0316031403173106310))).map Grid.toRows)
private def box246_gram122_run0 : Option (Grid 12) := box246_gram122_run0Rows.map Grid.ofRows
private theorem box246_gram122_run0_eq : (box246_gram121_left.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470626381a73176317590945075407310409773a471a470625061763160314031a75094507540731043a671a4a5646583816370626381506164517631a03140317590a7507540a18673a4a564658390838163805376437062506164514351863176316531a0316031403173106310)) = box246_gram122_run0 := by decide +kernel

private def box246_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram122_run0.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470626381a73176317590945075407310409773a471a470625061763160314031a75094507540731043a671a4a564))).map Grid.toRows)
private def box246_gram122_run32 : Option (Grid 12) := box246_gram122_run32Rows.map Grid.ofRows
private theorem box246_gram122_run32_eq : (box246_gram122_run0.bind (run (encodedSigns sides) 32 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470626381a73176317590945075407310409773a471a470625061763160314031a75094507540731043a671a4a564)) = box246_gram122_run32 := by decide +kernel

private def box246_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram122_run32.bind (run (encodedSigns sides) 24 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a95370627631))).map Grid.toRows)
private def box246_gram122_run64 : Option (Grid 12) := box246_gram122_run64Rows.map Grid.ofRows
private theorem box246_gram122_run64_eq : (box246_gram122_run32.bind (run (encodedSigns sides) 24 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a95370627631)) = box246_gram122_run64 := by decide +kernel

private theorem box246_gram122_run : box246_gram121_left.bind (run (encodedSigns sides) 88 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470626381a73176317590945075407310409773a471a470625061763160314031a75094507540731043a671a4a5646583816370626381506164517631a03140317590a7507540a18673a4a564658390838163805376437062506164514351863176316531a0316031403173106310) = box246_gram122_run64 :=
  run_from_eq (encodedSigns sides) 32 56 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470626381a73176317590945075407310409773a471a470625061763160314031a75094507540731043a671a4a5646583816370626381506164517631a03140317590a7507540a18673a4a564658390838163805376437062506164514351863176316531a0316031403173106310 box246_gram122_run0_eq (run_from_eq (encodedSigns sides) 32 24 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470626381a73176317590945075407310409773a471a470625061763160314031a75094507540731043a671a4a564 box246_gram122_run32_eq (box246_gram122_run64_eq))

def box246_gram122 : Tree 12 := .close 88 0x40a9a9b797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793a9537062763175909750945075407310409773a5a574715470626381a73176317590945075407310409773a471a470625061763160314031a75094507540731043a671a4a5646583816370626381506164517631a03140317590a7507540a18673a4a564658390838163805376437062506164514351863176316531a0316031403173106310
private theorem box246_gram122_checked : box246_gram122.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram121_left = true :=
  Tree.checkToFrom_close_eq box246_gram122_run (by decide +kernel)

private def box246_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram121_right.bind (run (encodedSigns sides) 6 0x816381626381863121306310))).map Grid.toRows)
private def box246_gram123_run0 : Option (Grid 12) := box246_gram123_run0Rows.map Grid.ofRows
private theorem box246_gram123_run0_eq : (box246_gram121_right.bind (run (encodedSigns sides) 6 0x816381626381863121306310)) = box246_gram123_run0 := by decide +kernel

private theorem box246_gram123_run : box246_gram121_right.bind (run (encodedSigns sides) 6 0x816381626381863121306310) = box246_gram123_run0 :=
  box246_gram123_run0_eq

def box246_gram123 : Tree 12 := .close 6 0x816381626381863121306310
private theorem box246_gram123_checked : box246_gram123.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram121_right = true :=
  Tree.checkToFrom_close_eq box246_gram123_run (by decide +kernel)

def box246_gram121 : Tree 12 := .split 81 0x71a4a7818721213071a4a78132818721213071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a42163a781328187212130321071a4216332813210216332813210216332817590a7507540321065a8a89390832163a953805332815061a541a03140317590321073a4608321639853a153a05380533281506143516531 1 3 (102793703134933) box246_gram122 box246_gram123
private theorem box246_gram121_checked : box246_gram121.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram120_left = true :=
  Tree.checkToFrom_split_eq box246_gram121_run box246_gram121_left_eq box246_gram121_right_eq box246_gram122_checked box246_gram123_checked

private def box246_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram120_right.bind (run (encodedSigns sides) 15 0x328121633281321021633281321021633281321043a62163a05332816451))).map Grid.toRows)
private def box246_gram124_run0 : Option (Grid 12) := box246_gram124_run0Rows.map Grid.ofRows
private theorem box246_gram124_run0_eq : (box246_gram120_right.bind (run (encodedSigns sides) 15 0x328121633281321021633281321021633281321043a62163a05332816451)) = box246_gram124_run0 := by decide +kernel

private theorem box246_gram124_run : box246_gram120_right.bind (run (encodedSigns sides) 15 0x328121633281321021633281321021633281321043a62163a05332816451) = box246_gram124_run0 :=
  box246_gram124_run0_eq

private def box246_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram124_run0 0 0 1 3 (102793703134933) false).map Grid.toRows)
private def box246_gram124_left : Option (Grid 12) := box246_gram124_leftRows.map Grid.ofRows
private theorem box246_gram124_left_eq : splitChild? (encodedSigns sides) box246_gram124_run0 0 0 1 3 (102793703134933) false = box246_gram124_left := by decide +kernel

private def box246_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box246_gram124_run0 0 0 1 3 (102793703134933) true).map Grid.toRows)
private def box246_gram124_right : Option (Grid 12) := box246_gram124_rightRows.map Grid.ofRows
private theorem box246_gram124_right_eq : splitChild? (encodedSigns sides) box246_gram124_run0 0 0 1 3 (102793703134933) true = box246_gram124_right := by decide +kernel

private def box246_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram124_left.bind (run (encodedSigns sides) 32 0x74a3a793a9539753754173417130731043a673a4a564715470627631643175907540731043a673a471a47062763164314031a7507350754043a673a47194a5646583a1639153a043706263817631643140317590945043a673a491839083816380536451435165316031503140316310))).map Grid.toRows)
private def box246_gram125_run0 : Option (Grid 12) := box246_gram125_run0Rows.map Grid.ofRows
private theorem box246_gram125_run0_eq : (box246_gram124_left.bind (run (encodedSigns sides) 32 0x74a3a793a9539753754173417130731043a673a4a564715470627631643175907540731043a673a471a47062763164314031a7507350754043a673a47194a5646583a1639153a043706263817631643140317590945043a673a491839083816380536451435165316031503140316310)) = box246_gram125_run0 := by decide +kernel

private def box246_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram125_run0.bind (run (encodedSigns sides) 24 0x74a3a793a9539753754173417130731043a673a4a564715470627631643175907540731043a673a471a4706276316431))).map Grid.toRows)
private def box246_gram125_run32 : Option (Grid 12) := box246_gram125_run32Rows.map Grid.ofRows
private theorem box246_gram125_run32_eq : (box246_gram125_run0.bind (run (encodedSigns sides) 24 0x74a3a793a9539753754173417130731043a673a4a564715470627631643175907540731043a673a471a4706276316431)) = box246_gram125_run32 := by decide +kernel

private theorem box246_gram125_run : box246_gram124_left.bind (run (encodedSigns sides) 56 0x74a3a793a9539753754173417130731043a673a4a564715470627631643175907540731043a673a471a47062763164314031a7507350754043a673a47194a5646583a1639153a043706263817631643140317590945043a673a491839083816380536451435165316031503140316310) = box246_gram125_run32 :=
  run_from_eq (encodedSigns sides) 32 24 0x74a3a793a9539753754173417130731043a673a4a564715470627631643175907540731043a673a471a47062763164314031a7507350754043a673a47194a5646583a1639153a043706263817631643140317590945043a673a491839083816380536451435165316031503140316310 box246_gram125_run0_eq (box246_gram125_run32_eq)

def box246_gram125 : Tree 12 := .close 56 0x74a3a793a9539753754173417130731043a673a4a564715470627631643175907540731043a673a471a47062763164314031a7507350754043a673a47194a5646583a1639153a043706263817631643140317590945043a673a491839083816380536451435165316031503140316310
private theorem box246_gram125_checked : box246_gram125.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram124_left = true :=
  Tree.checkToFrom_close_eq box246_gram125_run (by decide +kernel)

private def box246_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram124_right.bind (run (encodedSigns sides) 7 0x8163638281623261863121306310))).map Grid.toRows)
private def box246_gram126_run0 : Option (Grid 12) := box246_gram126_run0Rows.map Grid.ofRows
private theorem box246_gram126_run0_eq : (box246_gram124_right.bind (run (encodedSigns sides) 7 0x8163638281623261863121306310)) = box246_gram126_run0 := by decide +kernel

private theorem box246_gram126_run : box246_gram124_right.bind (run (encodedSigns sides) 7 0x8163638281623261863121306310) = box246_gram126_run0 :=
  box246_gram126_run0_eq

def box246_gram126 : Tree 12 := .close 7 0x8163638281623261863121306310
private theorem box246_gram126_checked : box246_gram126.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram124_right = true :=
  Tree.checkToFrom_close_eq box246_gram126_run (by decide +kernel)

def box246_gram124 : Tree 12 := .split 15 0x328121633281321021633281321021633281321043a62163a05332816451 1 3 (102793703134933) box246_gram125 box246_gram126
private theorem box246_gram124_checked : box246_gram124.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram120_right = true :=
  Tree.checkToFrom_split_eq box246_gram124_run box246_gram124_left_eq box246_gram124_right_eq box246_gram125_checked box246_gram126_checked

def box246_gram120 : Tree 12 := .split 15 0x43a66381a731a186a985a863816363818631653163108095602121307310 3 5 (-82020127468342) box246_gram121 box246_gram124
private theorem box246_gram120_checked : box246_gram120.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram108_right = true :=
  Tree.checkToFrom_split_eq box246_gram120_run box246_gram120_left_eq box246_gram120_right_eq box246_gram121_checked box246_gram124_checked

def box246_gram108 : Tree 12 := .split 1 0x9853 1 3 (92380738610689) box246_gram109 box246_gram120
theorem box246_gram108_checked : box246_gram108.checkToFrom (encodedSigns sides) (finish box246Bounds) box246_gram94_right = true :=
  Tree.checkToFrom_split_eq box246_gram108_run box246_gram108_left_eq box246_gram108_right_eq box246_gram109_checked box246_gram120_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box08.Bounds

/-! # Gram checks for row 29424 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram13_left.bind (run row29424Orientation.signs 1 0x8420))).map Grid.toRows)
private def box29424_8_gram14_run0 : Option (Grid 12) := box29424_8_gram14_run0Rows.map Grid.ofRows
private theorem box29424_8_gram14_run0_eq : (box29424_8_gram13_left.bind (run row29424Orientation.signs 1 0x8420)) = box29424_8_gram14_run0 := by decide +kernel

private theorem box29424_8_gram14_run : box29424_8_gram13_left.bind (run row29424Orientation.signs 1 0x8420) = box29424_8_gram14_run0 :=
  box29424_8_gram14_run0_eq

private def box29424_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram14_run0 0 0 2 4 (-138139875990185) false).map Grid.toRows)
private def box29424_8_gram14_left : Option (Grid 12) := box29424_8_gram14_leftRows.map Grid.ofRows
private theorem box29424_8_gram14_left_eq : splitChild? row29424Orientation.signs box29424_8_gram14_run0 0 0 2 4 (-138139875990185) false = box29424_8_gram14_left := by decide +kernel

private def box29424_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram14_run0 0 0 2 4 (-138139875990185) true).map Grid.toRows)
private def box29424_8_gram14_right : Option (Grid 12) := box29424_8_gram14_rightRows.map Grid.ofRows
private theorem box29424_8_gram14_right_eq : splitChild? row29424Orientation.signs box29424_8_gram14_run0 0 0 2 4 (-138139875990185) true = box29424_8_gram14_right := by decide +kernel

private def box29424_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram14_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_8_gram15_run0 : Option (Grid 12) := box29424_8_gram15_run0Rows.map Grid.ofRows
private theorem box29424_8_gram15_run0_eq : (box29424_8_gram14_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_8_gram15_run0 := by decide +kernel

private theorem box29424_8_gram15_run : box29424_8_gram14_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_8_gram15_run0 :=
  box29424_8_gram15_run0_eq

def box29424_8_gram15 : Tree 12 := .close 1 0x4120
private theorem box29424_8_gram15_checked : box29424_8_gram15.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box29424_8_gram15_run (by decide +kernel)

private def box29424_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram14_right.bind (run row29424Orientation.signs 9 0x973173407082847287408472876484727642))).map Grid.toRows)
private def box29424_8_gram16_run0 : Option (Grid 12) := box29424_8_gram16_run0Rows.map Grid.ofRows
private theorem box29424_8_gram16_run0_eq : (box29424_8_gram14_right.bind (run row29424Orientation.signs 9 0x973173407082847287408472876484727642)) = box29424_8_gram16_run0 := by decide +kernel

private theorem box29424_8_gram16_run : box29424_8_gram14_right.bind (run row29424Orientation.signs 9 0x973173407082847287408472876484727642) = box29424_8_gram16_run0 :=
  box29424_8_gram16_run0_eq

private def box29424_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram16_run0 0 0 0 8 (143928061606752) false).map Grid.toRows)
private def box29424_8_gram16_left : Option (Grid 12) := box29424_8_gram16_leftRows.map Grid.ofRows
private theorem box29424_8_gram16_left_eq : splitChild? row29424Orientation.signs box29424_8_gram16_run0 0 0 0 8 (143928061606752) false = box29424_8_gram16_left := by decide +kernel

private def box29424_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram16_run0 0 0 0 8 (143928061606752) true).map Grid.toRows)
private def box29424_8_gram16_right : Option (Grid 12) := box29424_8_gram16_rightRows.map Grid.ofRows
private theorem box29424_8_gram16_right_eq : splitChild? row29424Orientation.signs box29424_8_gram16_run0 0 0 0 8 (143928061606752) true = box29424_8_gram16_right := by decide +kernel

private def box29424_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram16_left.bind (run row29424Orientation.signs 32 0xa0845261a47071407082a072a47187407140a098a287a186a684617421749043a682708286727621948084703270874073407140a2879083708287408340814081308420))).map Grid.toRows)
private def box29424_8_gram17_run0 : Option (Grid 12) := box29424_8_gram17_run0Rows.map Grid.ofRows
private theorem box29424_8_gram17_run0_eq : (box29424_8_gram16_left.bind (run row29424Orientation.signs 32 0xa0845261a47071407082a072a47187407140a098a287a186a684617421749043a682708286727621948084703270874073407140a2879083708287408340814081308420)) = box29424_8_gram17_run0 := by decide +kernel

private def box29424_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram17_run0.bind (run row29424Orientation.signs 2 0xa0845261))).map Grid.toRows)
private def box29424_8_gram17_run32 : Option (Grid 12) := box29424_8_gram17_run32Rows.map Grid.ofRows
private theorem box29424_8_gram17_run32_eq : (box29424_8_gram17_run0.bind (run row29424Orientation.signs 2 0xa0845261)) = box29424_8_gram17_run32 := by decide +kernel

private theorem box29424_8_gram17_run : box29424_8_gram16_left.bind (run row29424Orientation.signs 34 0xa0845261a47071407082a072a47187407140a098a287a186a684617421749043a682708286727621948084703270874073407140a2879083708287408340814081308420) = box29424_8_gram17_run32 :=
  run_from_eq row29424Orientation.signs 32 2 0xa0845261a47071407082a072a47187407140a098a287a186a684617421749043a682708286727621948084703270874073407140a2879083708287408340814081308420 box29424_8_gram17_run0_eq (box29424_8_gram17_run32_eq)

private def box29424_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram17_run32 0 0 2 4 (-120240164628718) false).map Grid.toRows)
private def box29424_8_gram17_left : Option (Grid 12) := box29424_8_gram17_leftRows.map Grid.ofRows
private theorem box29424_8_gram17_left_eq : splitChild? row29424Orientation.signs box29424_8_gram17_run32 0 0 2 4 (-120240164628718) false = box29424_8_gram17_left := by decide +kernel

private def box29424_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram17_run32 0 0 2 4 (-120240164628718) true).map Grid.toRows)
private def box29424_8_gram17_right : Option (Grid 12) := box29424_8_gram17_rightRows.map Grid.ofRows
private theorem box29424_8_gram17_right_eq : splitChild? row29424Orientation.signs box29424_8_gram17_run32 0 0 2 4 (-120240164628718) true = box29424_8_gram17_right := by decide +kernel

private def box29424_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram17_left.bind (run row29424Orientation.signs 32 0x21b55284217452a3b192a372913292815471b261a370327073407140a287a087b1656584a38481746174217487647682708286728472716276428142804291329281862184708740324081408420))).map Grid.toRows)
private def box29424_8_gram18_run0 : Option (Grid 12) := box29424_8_gram18_run0Rows.map Grid.ofRows
private theorem box29424_8_gram18_run0_eq : (box29424_8_gram17_left.bind (run row29424Orientation.signs 32 0x21b55284217452a3b192a372913292815471b261a370327073407140a287a087b1656584a38481746174217487647682708286728472716276428142804291329281862184708740324081408420)) = box29424_8_gram18_run0 := by decide +kernel

private def box29424_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram18_run0.bind (run row29424Orientation.signs 7 0x21b55284217452a3b192a3729132))).map Grid.toRows)
private def box29424_8_gram18_run32 : Option (Grid 12) := box29424_8_gram18_run32Rows.map Grid.ofRows
private theorem box29424_8_gram18_run32_eq : (box29424_8_gram18_run0.bind (run row29424Orientation.signs 7 0x21b55284217452a3b192a3729132)) = box29424_8_gram18_run32 := by decide +kernel

private theorem box29424_8_gram18_run : box29424_8_gram17_left.bind (run row29424Orientation.signs 39 0x21b55284217452a3b192a372913292815471b261a370327073407140a287a087b1656584a38481746174217487647682708286728472716276428142804291329281862184708740324081408420) = box29424_8_gram18_run32 :=
  run_from_eq row29424Orientation.signs 32 7 0x21b55284217452a3b192a372913292815471b261a370327073407140a287a087b1656584a38481746174217487647682708286728472716276428142804291329281862184708740324081408420 box29424_8_gram18_run0_eq (box29424_8_gram18_run32_eq)

def box29424_8_gram18 : Tree 12 := .close 39 0x21b55284217452a3b192a372913292815471b261a370327073407140a287a087b1656584a38481746174217487647682708286728472716276428142804291329281862184708740324081408420
private theorem box29424_8_gram18_checked : box29424_8_gram18.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box29424_8_gram18_run (by decide +kernel)

private def box29424_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram17_right.bind (run row29424Orientation.signs 32 0xb76390439421a470a098b396a084904391329681928196219132928163219480734081408120a6746174708286728472b76287427642973291329281b261a47032402140))).map Grid.toRows)
private def box29424_8_gram19_run0 : Option (Grid 12) := box29424_8_gram19_run0Rows.map Grid.ofRows
private theorem box29424_8_gram19_run0_eq : (box29424_8_gram17_right.bind (run row29424Orientation.signs 32 0xb76390439421a470a098b396a084904391329681928196219132928163219480734081408120a6746174708286728472b76287427642973291329281b261a47032402140)) = box29424_8_gram19_run0 := by decide +kernel

private def box29424_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram19_run0.bind (run row29424Orientation.signs 2 0xb7639043))).map Grid.toRows)
private def box29424_8_gram19_run32 : Option (Grid 12) := box29424_8_gram19_run32Rows.map Grid.ofRows
private theorem box29424_8_gram19_run32_eq : (box29424_8_gram19_run0.bind (run row29424Orientation.signs 2 0xb7639043)) = box29424_8_gram19_run32 := by decide +kernel

private theorem box29424_8_gram19_run : box29424_8_gram17_right.bind (run row29424Orientation.signs 34 0xb76390439421a470a098b396a084904391329681928196219132928163219480734081408120a6746174708286728472b76287427642973291329281b261a47032402140) = box29424_8_gram19_run32 :=
  run_from_eq row29424Orientation.signs 32 2 0xb76390439421a470a098b396a084904391329681928196219132928163219480734081408120a6746174708286728472b76287427642973291329281b261a47032402140 box29424_8_gram19_run0_eq (box29424_8_gram19_run32_eq)

private def box29424_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram19_run32 0 0 0 8 (133397270824393) false).map Grid.toRows)
private def box29424_8_gram19_left : Option (Grid 12) := box29424_8_gram19_leftRows.map Grid.ofRows
private theorem box29424_8_gram19_left_eq : splitChild? row29424Orientation.signs box29424_8_gram19_run32 0 0 0 8 (133397270824393) false = box29424_8_gram19_left := by decide +kernel

private def box29424_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram19_run32 0 0 0 8 (133397270824393) true).map Grid.toRows)
private def box29424_8_gram19_right : Option (Grid 12) := box29424_8_gram19_rightRows.map Grid.ofRows
private theorem box29424_8_gram19_right_eq : splitChild? row29424Orientation.signs box29424_8_gram19_run32 0 0 0 8 (133397270824393) true = box29424_8_gram19_right := by decide +kernel

private def box29424_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram19_left.bind (run row29424Orientation.signs 32 0xb291b261923191b6b196b1a5ba73ba63b7639681a37196216321a37073407140a398b397a186a6846174b7637082973291329281a9719780a470874073407140b397a0849043708297329132928186219780948087408340814084208320))).map Grid.toRows)
private def box29424_8_gram20_run0 : Option (Grid 12) := box29424_8_gram20_run0Rows.map Grid.ofRows
private theorem box29424_8_gram20_run0_eq : (box29424_8_gram19_left.bind (run row29424Orientation.signs 32 0xb291b261923191b6b196b1a5ba73ba63b7639681a37196216321a37073407140a398b397a186a6846174b7637082973291329281a9719780a470874073407140b397a0849043708297329132928186219780948087408340814084208320)) = box29424_8_gram20_run0 := by decide +kernel

private def box29424_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram20_run0.bind (run row29424Orientation.signs 15 0xb291b261923191b6b196b1a5ba73ba63b7639681a37196216321a3707340))).map Grid.toRows)
private def box29424_8_gram20_run32 : Option (Grid 12) := box29424_8_gram20_run32Rows.map Grid.ofRows
private theorem box29424_8_gram20_run32_eq : (box29424_8_gram20_run0.bind (run row29424Orientation.signs 15 0xb291b261923191b6b196b1a5ba73ba63b7639681a37196216321a3707340)) = box29424_8_gram20_run32 := by decide +kernel

private theorem box29424_8_gram20_run : box29424_8_gram19_left.bind (run row29424Orientation.signs 47 0xb291b261923191b6b196b1a5ba73ba63b7639681a37196216321a37073407140a398b397a186a6846174b7637082973291329281a9719780a470874073407140b397a0849043708297329132928186219780948087408340814084208320) = box29424_8_gram20_run32 :=
  run_from_eq row29424Orientation.signs 32 15 0xb291b261923191b6b196b1a5ba73ba63b7639681a37196216321a37073407140a398b397a186a6846174b7637082973291329281a9719780a470874073407140b397a0849043708297329132928186219780948087408340814084208320 box29424_8_gram20_run0_eq (box29424_8_gram20_run32_eq)

def box29424_8_gram20 : Tree 12 := .close 47 0xb291b261923191b6b196b1a5ba73ba63b7639681a37196216321a37073407140a398b397a186a6846174b7637082973291329281a9719780a470874073407140b397a0849043708297329132928186219780948087408340814084208320
private theorem box29424_8_gram20_checked : box29424_8_gram20.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box29424_8_gram20_run (by decide +kernel)

private def box29424_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram19_right.bind (run row29424Orientation.signs 14 0xa3707340b396b165a6846584a084a470a098a3867082968183408140))).map Grid.toRows)
private def box29424_8_gram21_run0 : Option (Grid 12) := box29424_8_gram21_run0Rows.map Grid.ofRows
private theorem box29424_8_gram21_run0_eq : (box29424_8_gram19_right.bind (run row29424Orientation.signs 14 0xa3707340b396b165a6846584a084a470a098a3867082968183408140)) = box29424_8_gram21_run0 := by decide +kernel

private theorem box29424_8_gram21_run : box29424_8_gram19_right.bind (run row29424Orientation.signs 14 0xa3707340b396b165a6846584a084a470a098a3867082968183408140) = box29424_8_gram21_run0 :=
  box29424_8_gram21_run0_eq

private def box29424_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram21_run0 0 0 2 4 (-111290308947984) false).map Grid.toRows)
private def box29424_8_gram21_left : Option (Grid 12) := box29424_8_gram21_leftRows.map Grid.ofRows
private theorem box29424_8_gram21_left_eq : splitChild? row29424Orientation.signs box29424_8_gram21_run0 0 0 2 4 (-111290308947984) false = box29424_8_gram21_left := by decide +kernel

private def box29424_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram21_run0 0 0 2 4 (-111290308947984) true).map Grid.toRows)
private def box29424_8_gram21_right : Option (Grid 12) := box29424_8_gram21_rightRows.map Grid.ofRows
private theorem box29424_8_gram21_right_eq : splitChild? row29424Orientation.signs box29424_8_gram21_run0 0 0 2 4 (-111290308947984) true = box29424_8_gram21_right := by decide +kernel

private def box29424_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram21_left.bind (run row29424Orientation.signs 16 0x91b6b1a5a184ba73ba63b763b392764291329281b26163213240814021408420))).map Grid.toRows)
private def box29424_8_gram22_run0 : Option (Grid 12) := box29424_8_gram22_run0Rows.map Grid.ofRows
private theorem box29424_8_gram22_run0_eq : (box29424_8_gram21_left.bind (run row29424Orientation.signs 16 0x91b6b1a5a184ba73ba63b763b392764291329281b26163213240814021408420)) = box29424_8_gram22_run0 := by decide +kernel

private theorem box29424_8_gram22_run : box29424_8_gram21_left.bind (run row29424Orientation.signs 16 0x91b6b1a5a184ba73ba63b763b392764291329281b26163213240814021408420) = box29424_8_gram22_run0 :=
  box29424_8_gram22_run0_eq

def box29424_8_gram22 : Tree 12 := .close 16 0x91b6b1a5a184ba73ba63b763b392764291329281b26163213240814021408420
private theorem box29424_8_gram22_checked : box29424_8_gram22.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box29424_8_gram22_run (by decide +kernel)

private def box29424_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram21_right.bind (run row29424Orientation.signs 14 0x91b6b1a5a184ba73b763b39276429281b26163213240814021408420))).map Grid.toRows)
private def box29424_8_gram23_run0 : Option (Grid 12) := box29424_8_gram23_run0Rows.map Grid.ofRows
private theorem box29424_8_gram23_run0_eq : (box29424_8_gram21_right.bind (run row29424Orientation.signs 14 0x91b6b1a5a184ba73b763b39276429281b26163213240814021408420)) = box29424_8_gram23_run0 := by decide +kernel

private theorem box29424_8_gram23_run : box29424_8_gram21_right.bind (run row29424Orientation.signs 14 0x91b6b1a5a184ba73b763b39276429281b26163213240814021408420) = box29424_8_gram23_run0 :=
  box29424_8_gram23_run0_eq

def box29424_8_gram23 : Tree 12 := .close 14 0x91b6b1a5a184ba73b763b39276429281b26163213240814021408420
private theorem box29424_8_gram23_checked : box29424_8_gram23.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box29424_8_gram23_run (by decide +kernel)

def box29424_8_gram21 : Tree 12 := .split 14 0xa3707340b396b165a6846584a084a470a098a3867082968183408140 2 4 (-111290308947984) box29424_8_gram22 box29424_8_gram23
private theorem box29424_8_gram21_checked : box29424_8_gram21.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box29424_8_gram21_run box29424_8_gram21_left_eq box29424_8_gram21_right_eq box29424_8_gram22_checked box29424_8_gram23_checked

def box29424_8_gram19 : Tree 12 := .split 34 0xb76390439421a470a098b396a084904391329681928196219132928163219480734081408120a6746174708286728472b76287427642973291329281b261a47032402140 0 8 (133397270824393) box29424_8_gram20 box29424_8_gram21
private theorem box29424_8_gram19_checked : box29424_8_gram19.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box29424_8_gram19_run box29424_8_gram19_left_eq box29424_8_gram19_right_eq box29424_8_gram20_checked box29424_8_gram21_checked

def box29424_8_gram17 : Tree 12 := .split 34 0xa0845261a47071407082a072a47187407140a098a287a186a684617421749043a682708286727621948084703270874073407140a2879083708287408340814081308420 2 4 (-120240164628718) box29424_8_gram18 box29424_8_gram19
private theorem box29424_8_gram17_checked : box29424_8_gram17.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box29424_8_gram17_run box29424_8_gram17_left_eq box29424_8_gram17_right_eq box29424_8_gram18_checked box29424_8_gram19_checked

private def box29424_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram16_right.bind (run row29424Orientation.signs 13 0x9681617421748672754176213270874073407140708281408130))).map Grid.toRows)
private def box29424_8_gram24_run0 : Option (Grid 12) := box29424_8_gram24_run0Rows.map Grid.ofRows
private theorem box29424_8_gram24_run0_eq : (box29424_8_gram16_right.bind (run row29424Orientation.signs 13 0x9681617421748672754176213270874073407140708281408130)) = box29424_8_gram24_run0 := by decide +kernel

private theorem box29424_8_gram24_run : box29424_8_gram16_right.bind (run row29424Orientation.signs 13 0x9681617421748672754176213270874073407140708281408130) = box29424_8_gram24_run0 :=
  box29424_8_gram24_run0_eq

private def box29424_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram24_run0 0 0 2 4 (-120240164628718) false).map Grid.toRows)
private def box29424_8_gram24_left : Option (Grid 12) := box29424_8_gram24_leftRows.map Grid.ofRows
private theorem box29424_8_gram24_left_eq : splitChild? row29424Orientation.signs box29424_8_gram24_run0 0 0 2 4 (-120240164628718) false = box29424_8_gram24_left := by decide +kernel

private def box29424_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram24_run0 0 0 2 4 (-120240164628718) true).map Grid.toRows)
private def box29424_8_gram24_right : Option (Grid 12) := box29424_8_gram24_rightRows.map Grid.ofRows
private theorem box29424_8_gram24_right_eq : splitChild? row29424Orientation.signs box29424_8_gram24_run0 0 0 2 4 (-120240164628718) true = box29424_8_gram24_right := by decide +kernel

private def box29424_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram24_left.bind (run row29424Orientation.signs 32 0xb2a1a281ba61b261ba51ba21a19881a7b196a186a1b5b1a5ba84a684a184ba429132b89196819281b861b2619621a970a470a098a087b496b196b16590439782a682a0727062973291329681658194819281976194218140a28761742174867284726072716287427642604291329281324081408420))).map Grid.toRows)
private def box29424_8_gram25_run0 : Option (Grid 12) := box29424_8_gram25_run0Rows.map Grid.ofRows
private theorem box29424_8_gram25_run0_eq : (box29424_8_gram24_left.bind (run row29424Orientation.signs 32 0xb2a1a281ba61b261ba51ba21a19881a7b196a186a1b5b1a5ba84a684a184ba429132b89196819281b861b2619621a970a470a098a087b496b196b16590439782a682a0727062973291329681658194819281976194218140a28761742174867284726072716287427642604291329281324081408420)) = box29424_8_gram25_run0 := by decide +kernel

private def box29424_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram25_run0.bind (run row29424Orientation.signs 27 0xb2a1a281ba61b261ba51ba21a19881a7b196a186a1b5b1a5ba84a684a184ba429132b89196819281b861b2619621a970a470a098a087))).map Grid.toRows)
private def box29424_8_gram25_run32 : Option (Grid 12) := box29424_8_gram25_run32Rows.map Grid.ofRows
private theorem box29424_8_gram25_run32_eq : (box29424_8_gram25_run0.bind (run row29424Orientation.signs 27 0xb2a1a281ba61b261ba51ba21a19881a7b196a186a1b5b1a5ba84a684a184ba429132b89196819281b861b2619621a970a470a098a087)) = box29424_8_gram25_run32 := by decide +kernel

private theorem box29424_8_gram25_run : box29424_8_gram24_left.bind (run row29424Orientation.signs 59 0xb2a1a281ba61b261ba51ba21a19881a7b196a186a1b5b1a5ba84a684a184ba429132b89196819281b861b2619621a970a470a098a087b496b196b16590439782a682a0727062973291329681658194819281976194218140a28761742174867284726072716287427642604291329281324081408420) = box29424_8_gram25_run32 :=
  run_from_eq row29424Orientation.signs 32 27 0xb2a1a281ba61b261ba51ba21a19881a7b196a186a1b5b1a5ba84a684a184ba429132b89196819281b861b2619621a970a470a098a087b496b196b16590439782a682a0727062973291329681658194819281976194218140a28761742174867284726072716287427642604291329281324081408420 box29424_8_gram25_run0_eq (box29424_8_gram25_run32_eq)

def box29424_8_gram25 : Tree 12 := .close 59 0xb2a1a281ba61b261ba51ba21a19881a7b196a186a1b5b1a5ba84a684a184ba429132b89196819281b861b2619621a970a470a098a087b496b196b16590439782a682a0727062973291329681658194819281976194218140a28761742174867284726072716287427642604291329281324081408420
private theorem box29424_8_gram25_checked : box29424_8_gram25.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box29424_8_gram25_run (by decide +kernel)

private def box29424_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram24_right.bind (run row29424Orientation.signs 24 0x9521b39691329681928152619621862163218120a6746174b76276429132928197615231603196213240814021408420))).map Grid.toRows)
private def box29424_8_gram26_run0 : Option (Grid 12) := box29424_8_gram26_run0Rows.map Grid.ofRows
private theorem box29424_8_gram26_run0_eq : (box29424_8_gram24_right.bind (run row29424Orientation.signs 24 0x9521b39691329681928152619621862163218120a6746174b76276429132928197615231603196213240814021408420)) = box29424_8_gram26_run0 := by decide +kernel

private theorem box29424_8_gram26_run : box29424_8_gram24_right.bind (run row29424Orientation.signs 24 0x9521b39691329681928152619621862163218120a6746174b76276429132928197615231603196213240814021408420) = box29424_8_gram26_run0 :=
  box29424_8_gram26_run0_eq

private def box29424_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram26_run0 0 0 0 8 (154458852389111) false).map Grid.toRows)
private def box29424_8_gram26_left : Option (Grid 12) := box29424_8_gram26_leftRows.map Grid.ofRows
private theorem box29424_8_gram26_left_eq : splitChild? row29424Orientation.signs box29424_8_gram26_run0 0 0 0 8 (154458852389111) false = box29424_8_gram26_left := by decide +kernel

private def box29424_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram26_run0 0 0 0 8 (154458852389111) true).map Grid.toRows)
private def box29424_8_gram26_right : Option (Grid 12) := box29424_8_gram26_rightRows.map Grid.ofRows
private theorem box29424_8_gram26_right_eq : splitChild? row29424Orientation.signs box29424_8_gram26_run0 0 0 0 8 (154458852389111) true = box29424_8_gram26_right := by decide +kernel

private def box29424_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram26_left.bind (run row29424Orientation.signs 32 0xb291b261923191b6b1a5ba73ba63b763b39291329281b261a670a370a398a198a098b196b165a6746021a970a47065b9a09861749043a0729732a47196219521942173407140a28770829132928187408140842083208120))).map Grid.toRows)
private def box29424_8_gram27_run0 : Option (Grid 12) := box29424_8_gram27_run0Rows.map Grid.ofRows
private theorem box29424_8_gram27_run0_eq : (box29424_8_gram26_left.bind (run row29424Orientation.signs 32 0xb291b261923191b6b1a5ba73ba63b763b39291329281b261a670a370a398a198a098b196b165a6746021a970a47065b9a09861749043a0729732a47196219521942173407140a28770829132928187408140842083208120)) = box29424_8_gram27_run0 := by decide +kernel

private def box29424_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram27_run0.bind (run row29424Orientation.signs 12 0xb291b261923191b6b1a5ba73ba63b763b39291329281b261))).map Grid.toRows)
private def box29424_8_gram27_run32 : Option (Grid 12) := box29424_8_gram27_run32Rows.map Grid.ofRows
private theorem box29424_8_gram27_run32_eq : (box29424_8_gram27_run0.bind (run row29424Orientation.signs 12 0xb291b261923191b6b1a5ba73ba63b763b39291329281b261)) = box29424_8_gram27_run32 := by decide +kernel

private theorem box29424_8_gram27_run : box29424_8_gram26_left.bind (run row29424Orientation.signs 44 0xb291b261923191b6b1a5ba73ba63b763b39291329281b261a670a370a398a198a098b196b165a6746021a970a47065b9a09861749043a0729732a47196219521942173407140a28770829132928187408140842083208120) = box29424_8_gram27_run32 :=
  run_from_eq row29424Orientation.signs 32 12 0xb291b261923191b6b1a5ba73ba63b763b39291329281b261a670a370a398a198a098b196b165a6746021a970a47065b9a09861749043a0729732a47196219521942173407140a28770829132928187408140842083208120 box29424_8_gram27_run0_eq (box29424_8_gram27_run32_eq)

def box29424_8_gram27 : Tree 12 := .close 44 0xb291b261923191b6b1a5ba73ba63b763b39291329281b261a670a370a398a198a098b196b165a6746021a970a47065b9a09861749043a0729732a47196219521942173407140a28770829132928187408140842083208120
private theorem box29424_8_gram27_checked : box29424_8_gram27.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box29424_8_gram27_run (by decide +kernel)

private def box29424_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram26_right.bind (run row29424Orientation.signs 32 0xa186a1b5ba73b763b753b392b1927561b261a651a670a370a398a198b196b165a084a67475b365b3b763b3929281b2619621a970a47065b9a098b196b1659043a082973291329281a4719521942165b9a186a684a2849132968192818621814084208320))).map Grid.toRows)
private def box29424_8_gram28_run0 : Option (Grid 12) := box29424_8_gram28_run0Rows.map Grid.ofRows
private theorem box29424_8_gram28_run0_eq : (box29424_8_gram26_right.bind (run row29424Orientation.signs 32 0xa186a1b5ba73b763b753b392b1927561b261a651a670a370a398a198b196b165a084a67475b365b3b763b3929281b2619621a970a47065b9a098b196b1659043a082973291329281a4719521942165b9a186a684a2849132968192818621814084208320)) = box29424_8_gram28_run0 := by decide +kernel

private def box29424_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram28_run0.bind (run row29424Orientation.signs 18 0xa186a1b5ba73b763b753b392b1927561b261a651a670a370a398a198b196b165a084a674))).map Grid.toRows)
private def box29424_8_gram28_run32 : Option (Grid 12) := box29424_8_gram28_run32Rows.map Grid.ofRows
private theorem box29424_8_gram28_run32_eq : (box29424_8_gram28_run0.bind (run row29424Orientation.signs 18 0xa186a1b5ba73b763b753b392b1927561b261a651a670a370a398a198b196b165a084a674)) = box29424_8_gram28_run32 := by decide +kernel

private theorem box29424_8_gram28_run : box29424_8_gram26_right.bind (run row29424Orientation.signs 50 0xa186a1b5ba73b763b753b392b1927561b261a651a670a370a398a198b196b165a084a67475b365b3b763b3929281b2619621a970a47065b9a098b196b1659043a082973291329281a4719521942165b9a186a684a2849132968192818621814084208320) = box29424_8_gram28_run32 :=
  run_from_eq row29424Orientation.signs 32 18 0xa186a1b5ba73b763b753b392b1927561b261a651a670a370a398a198b196b165a084a67475b365b3b763b3929281b2619621a970a47065b9a098b196b1659043a082973291329281a4719521942165b9a186a684a2849132968192818621814084208320 box29424_8_gram28_run0_eq (box29424_8_gram28_run32_eq)

def box29424_8_gram28 : Tree 12 := .close 50 0xa186a1b5ba73b763b753b392b1927561b261a651a670a370a398a198b196b165a084a67475b365b3b763b3929281b2619621a970a47065b9a098b196b1659043a082973291329281a4719521942165b9a186a684a2849132968192818621814084208320
private theorem box29424_8_gram28_checked : box29424_8_gram28.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box29424_8_gram28_run (by decide +kernel)

def box29424_8_gram26 : Tree 12 := .split 24 0x9521b39691329681928152619621862163218120a6746174b76276429132928197615231603196213240814021408420 0 8 (154458852389111) box29424_8_gram27 box29424_8_gram28
private theorem box29424_8_gram26_checked : box29424_8_gram26.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box29424_8_gram26_run box29424_8_gram26_left_eq box29424_8_gram26_right_eq box29424_8_gram27_checked box29424_8_gram28_checked

def box29424_8_gram24 : Tree 12 := .split 13 0x9681617421748672754176213270874073407140708281408130 2 4 (-120240164628718) box29424_8_gram25 box29424_8_gram26
private theorem box29424_8_gram24_checked : box29424_8_gram24.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box29424_8_gram24_run box29424_8_gram24_left_eq box29424_8_gram24_right_eq box29424_8_gram25_checked box29424_8_gram26_checked

def box29424_8_gram16 : Tree 12 := .split 9 0x973173407082847287408472876484727642 0 8 (143928061606752) box29424_8_gram17 box29424_8_gram24
private theorem box29424_8_gram16_checked : box29424_8_gram16.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box29424_8_gram16_run box29424_8_gram16_left_eq box29424_8_gram16_right_eq box29424_8_gram17_checked box29424_8_gram24_checked

def box29424_8_gram14 : Tree 12 := .split 1 0x8420 2 4 (-138139875990185) box29424_8_gram15 box29424_8_gram16
theorem box29424_8_gram14_checked : box29424_8_gram14.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box29424_8_gram14_run box29424_8_gram14_left_eq box29424_8_gram14_right_eq box29424_8_gram15_checked box29424_8_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

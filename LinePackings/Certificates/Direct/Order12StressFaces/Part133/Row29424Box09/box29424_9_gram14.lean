module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box09.Bounds

/-! # Gram checks for row 29424 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram13_left.bind (run row29424Orientation.signs 1 0x8420))).map Grid.toRows)
private def box29424_9_gram14_run0 : Option (Grid 12) := box29424_9_gram14_run0Rows.map Grid.ofRows
private theorem box29424_9_gram14_run0_eq : (box29424_9_gram13_left.bind (run row29424Orientation.signs 1 0x8420)) = box29424_9_gram14_run0 := by decide +kernel

private theorem box29424_9_gram14_run : box29424_9_gram13_left.bind (run row29424Orientation.signs 1 0x8420) = box29424_9_gram14_run0 :=
  box29424_9_gram14_run0_eq

private def box29424_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram14_run0 0 0 2 4 (-137591346855344) false).map Grid.toRows)
private def box29424_9_gram14_left : Option (Grid 12) := box29424_9_gram14_leftRows.map Grid.ofRows
private theorem box29424_9_gram14_left_eq : splitChild? row29424Orientation.signs box29424_9_gram14_run0 0 0 2 4 (-137591346855344) false = box29424_9_gram14_left := by decide +kernel

private def box29424_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram14_run0 0 0 2 4 (-137591346855344) true).map Grid.toRows)
private def box29424_9_gram14_right : Option (Grid 12) := box29424_9_gram14_rightRows.map Grid.ofRows
private theorem box29424_9_gram14_right_eq : splitChild? row29424Orientation.signs box29424_9_gram14_run0 0 0 2 4 (-137591346855344) true = box29424_9_gram14_right := by decide +kernel

private def box29424_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram14_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_9_gram15_run0 : Option (Grid 12) := box29424_9_gram15_run0Rows.map Grid.ofRows
private theorem box29424_9_gram15_run0_eq : (box29424_9_gram14_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_9_gram15_run0 := by decide +kernel

private theorem box29424_9_gram15_run : box29424_9_gram14_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_9_gram15_run0 :=
  box29424_9_gram15_run0_eq

def box29424_9_gram15 : Tree 12 := .close 1 0x4120
private theorem box29424_9_gram15_checked : box29424_9_gram15.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box29424_9_gram15_run (by decide +kernel)

private def box29424_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram14_right.bind (run row29424Orientation.signs 9 0x973171407082847287408472876484727642))).map Grid.toRows)
private def box29424_9_gram16_run0 : Option (Grid 12) := box29424_9_gram16_run0Rows.map Grid.ofRows
private theorem box29424_9_gram16_run0_eq : (box29424_9_gram14_right.bind (run row29424Orientation.signs 9 0x973171407082847287408472876484727642)) = box29424_9_gram16_run0 := by decide +kernel

private theorem box29424_9_gram16_run : box29424_9_gram14_right.bind (run row29424Orientation.signs 9 0x973171407082847287408472876484727642) = box29424_9_gram16_run0 :=
  box29424_9_gram16_run0_eq

private def box29424_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram16_run0 0 0 0 8 (145178406688611) false).map Grid.toRows)
private def box29424_9_gram16_left : Option (Grid 12) := box29424_9_gram16_leftRows.map Grid.ofRows
private theorem box29424_9_gram16_left_eq : splitChild? row29424Orientation.signs box29424_9_gram16_run0 0 0 0 8 (145178406688611) false = box29424_9_gram16_left := by decide +kernel

private def box29424_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram16_run0 0 0 0 8 (145178406688611) true).map Grid.toRows)
private def box29424_9_gram16_right : Option (Grid 12) := box29424_9_gram16_rightRows.map Grid.ofRows
private theorem box29424_9_gram16_right_eq : splitChild? row29424Orientation.signs box29424_9_gram16_run0 0 0 0 8 (145178406688611) true = box29424_9_gram16_right := by decide +kernel

private def box29424_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram16_left.bind (run row29424Orientation.signs 32 0xa084a470a0989073a0827082a471526197809740874073407140a287a186a684617421749043a6827082867276219480847087407140a28790837082328087408340814081308420))).map Grid.toRows)
private def box29424_9_gram17_run0 : Option (Grid 12) := box29424_9_gram17_run0Rows.map Grid.ofRows
private theorem box29424_9_gram17_run0_eq : (box29424_9_gram16_left.bind (run row29424Orientation.signs 32 0xa084a470a0989073a0827082a471526197809740874073407140a287a186a684617421749043a6827082867276219480847087407140a28790837082328087408340814081308420)) = box29424_9_gram17_run0 := by decide +kernel

private def box29424_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram17_run0.bind (run row29424Orientation.signs 4 0xa084a470a0989073))).map Grid.toRows)
private def box29424_9_gram17_run32 : Option (Grid 12) := box29424_9_gram17_run32Rows.map Grid.ofRows
private theorem box29424_9_gram17_run32_eq : (box29424_9_gram17_run0.bind (run row29424Orientation.signs 4 0xa084a470a0989073)) = box29424_9_gram17_run32 := by decide +kernel

private theorem box29424_9_gram17_run : box29424_9_gram16_left.bind (run row29424Orientation.signs 36 0xa084a470a0989073a0827082a471526197809740874073407140a287a186a684617421749043a6827082867276219480847087407140a28790837082328087408340814081308420) = box29424_9_gram17_run32 :=
  run_from_eq row29424Orientation.signs 32 4 0xa084a470a0989073a0827082a471526197809740874073407140a287a186a684617421749043a6827082867276219480847087407140a28790837082328087408340814081308420 box29424_9_gram17_run0_eq (box29424_9_gram17_run32_eq)

private def box29424_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram17_run32 0 0 2 4 (-120025092682268) false).map Grid.toRows)
private def box29424_9_gram17_left : Option (Grid 12) := box29424_9_gram17_leftRows.map Grid.ofRows
private theorem box29424_9_gram17_left_eq : splitChild? row29424Orientation.signs box29424_9_gram17_run32 0 0 2 4 (-120025092682268) false = box29424_9_gram17_left := by decide +kernel

private def box29424_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram17_run32 0 0 2 4 (-120025092682268) true).map Grid.toRows)
private def box29424_9_gram17_right : Option (Grid 12) := box29424_9_gram17_rightRows.map Grid.ofRows
private theorem box29424_9_gram17_right_eq : splitChild? row29424Orientation.signs box29424_9_gram17_run32 0 0 2 4 (-120025092682268) true = box29424_9_gram17_right := by decide +kernel

private def box29424_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram17_left.bind (run row29424Orientation.signs 32 0x21b5217452a3b192a37291329281b261a370427032707340324081407140a2874287a087b1656584a38452848174617421748764768270828672847271628742764281428042913292818621324081408420))).map Grid.toRows)
private def box29424_9_gram18_run0 : Option (Grid 12) := box29424_9_gram18_run0Rows.map Grid.ofRows
private theorem box29424_9_gram18_run0_eq : (box29424_9_gram17_left.bind (run row29424Orientation.signs 32 0x21b5217452a3b192a37291329281b261a370427032707340324081407140a2874287a087b1656584a38452848174617421748764768270828672847271628742764281428042913292818621324081408420)) = box29424_9_gram18_run0 := by decide +kernel

private def box29424_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram18_run0.bind (run row29424Orientation.signs 9 0x21b5217452a3b192a37291329281b261a370))).map Grid.toRows)
private def box29424_9_gram18_run32 : Option (Grid 12) := box29424_9_gram18_run32Rows.map Grid.ofRows
private theorem box29424_9_gram18_run32_eq : (box29424_9_gram18_run0.bind (run row29424Orientation.signs 9 0x21b5217452a3b192a37291329281b261a370)) = box29424_9_gram18_run32 := by decide +kernel

private theorem box29424_9_gram18_run : box29424_9_gram17_left.bind (run row29424Orientation.signs 41 0x21b5217452a3b192a37291329281b261a370427032707340324081407140a2874287a087b1656584a38452848174617421748764768270828672847271628742764281428042913292818621324081408420) = box29424_9_gram18_run32 :=
  run_from_eq row29424Orientation.signs 32 9 0x21b5217452a3b192a37291329281b261a370427032707340324081407140a2874287a087b1656584a38452848174617421748764768270828672847271628742764281428042913292818621324081408420 box29424_9_gram18_run0_eq (box29424_9_gram18_run32_eq)

def box29424_9_gram18 : Tree 12 := .close 41 0x21b5217452a3b192a37291329281b261a370427032707340324081407140a2874287a087b1656584a38452848174617421748764768270828672847271628742764281428042913292818621324081408420
private theorem box29424_9_gram18_checked : box29424_9_gram18.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box29424_9_gram18_run (by decide +kernel)

private def box29424_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram17_right.bind (run row29424Orientation.signs 28 0x9421a470a09890439132928194216321617491329281734081407140a084a674708286728472b7628742764291329281b261a47032402140))).map Grid.toRows)
private def box29424_9_gram19_run0 : Option (Grid 12) := box29424_9_gram19_run0Rows.map Grid.ofRows
private theorem box29424_9_gram19_run0_eq : (box29424_9_gram17_right.bind (run row29424Orientation.signs 28 0x9421a470a09890439132928194216321617491329281734081407140a084a674708286728472b7628742764291329281b261a47032402140)) = box29424_9_gram19_run0 := by decide +kernel

private theorem box29424_9_gram19_run : box29424_9_gram17_right.bind (run row29424Orientation.signs 28 0x9421a470a09890439132928194216321617491329281734081407140a084a674708286728472b7628742764291329281b261a47032402140) = box29424_9_gram19_run0 :=
  box29424_9_gram19_run0_eq

private def box29424_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram19_run0 0 0 0 8 (134794434102073) false).map Grid.toRows)
private def box29424_9_gram19_left : Option (Grid 12) := box29424_9_gram19_leftRows.map Grid.ofRows
private theorem box29424_9_gram19_left_eq : splitChild? row29424Orientation.signs box29424_9_gram19_run0 0 0 0 8 (134794434102073) false = box29424_9_gram19_left := by decide +kernel

private def box29424_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram19_run0 0 0 0 8 (134794434102073) true).map Grid.toRows)
private def box29424_9_gram19_right : Option (Grid 12) := box29424_9_gram19_rightRows.map Grid.ofRows
private theorem box29424_9_gram19_right_eq : splitChild? row29424Orientation.signs box29424_9_gram19_run0 0 0 0 8 (134794434102073) true = box29424_9_gram19_right := by decide +kernel

private def box29424_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram19_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b763b3929281b261a370b196a186b1a5a684a0846174a354ba73ba63b763913296819281a3716321a470a370734071405410a398a098b397a18650a4a684a0846174b7639043708291329281a97154717541962194219780a470874073407140a098b396a0849043708296729732913296819281862197809480874081408420))).map Grid.toRows)
private def box29424_9_gram20_run0 : Option (Grid 12) := box29424_9_gram20_run0Rows.map Grid.ofRows
private theorem box29424_9_gram20_run0_eq : (box29424_9_gram19_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b763b3929281b261a370b196a186b1a5a684a0846174a354ba73ba63b763913296819281a3716321a470a370734071405410a398a098b397a18650a4a684a0846174b7639043708291329281a97154717541962194219780a470874073407140a098b396a0849043708296729732913296819281862197809480874081408420)) = box29424_9_gram20_run0 := by decide +kernel

private def box29424_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram20_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b763b3929281b261a370b196a186b1a5a684a0846174a354ba73ba63b763913296819281a3716321a470a370734071405410a398a098b397a18650a4a684a084))).map Grid.toRows)
private def box29424_9_gram20_run32 : Option (Grid 12) := box29424_9_gram20_run32Rows.map Grid.ofRows
private theorem box29424_9_gram20_run32_eq : (box29424_9_gram20_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b763b3929281b261a370b196a186b1a5a684a0846174a354ba73ba63b763913296819281a3716321a470a370734071405410a398a098b397a18650a4a684a084)) = box29424_9_gram20_run32 := by decide +kernel

private def box29424_9_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram20_run32.bind (run row29424Orientation.signs 3 0x91b6b1a5ba73))).map Grid.toRows)
private def box29424_9_gram20_run64 : Option (Grid 12) := box29424_9_gram20_run64Rows.map Grid.ofRows
private theorem box29424_9_gram20_run64_eq : (box29424_9_gram20_run32.bind (run row29424Orientation.signs 3 0x91b6b1a5ba73)) = box29424_9_gram20_run64 := by decide +kernel

private theorem box29424_9_gram20_run : box29424_9_gram19_left.bind (run row29424Orientation.signs 67 0x91b6b1a5ba73b763b3929281b261a370b196a186b1a5a684a0846174a354ba73ba63b763913296819281a3716321a470a370734071405410a398a098b397a18650a4a684a0846174b7639043708291329281a97154717541962194219780a470874073407140a098b396a0849043708296729732913296819281862197809480874081408420) = box29424_9_gram20_run64 :=
  run_from_eq row29424Orientation.signs 32 35 0x91b6b1a5ba73b763b3929281b261a370b196a186b1a5a684a0846174a354ba73ba63b763913296819281a3716321a470a370734071405410a398a098b397a18650a4a684a0846174b7639043708291329281a97154717541962194219780a470874073407140a098b396a0849043708296729732913296819281862197809480874081408420 box29424_9_gram20_run0_eq (run_from_eq row29424Orientation.signs 32 3 0x91b6b1a5ba73b763b3929281b261a370b196a186b1a5a684a0846174a354ba73ba63b763913296819281a3716321a470a370734071405410a398a098b397a18650a4a684a084 box29424_9_gram20_run32_eq (box29424_9_gram20_run64_eq))

def box29424_9_gram20 : Tree 12 := .close 67 0x91b6b1a5ba73b763b3929281b261a370b196a186b1a5a684a0846174a354ba73ba63b763913296819281a3716321a470a370734071405410a398a098b397a18650a4a684a0846174b7639043708291329281a97154717541962194219780a470874073407140a098b396a0849043708296729732913296819281862197809480874081408420
private theorem box29424_9_gram20_checked : box29424_9_gram20.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box29424_9_gram20_run (by decide +kernel)

private def box29424_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram19_right.bind (run row29424Orientation.signs 24 0xb1656584a1746174a470a3707140a398b396b196a084708291329681928196218621a970a470a0989732978083408140))).map Grid.toRows)
private def box29424_9_gram21_run0 : Option (Grid 12) := box29424_9_gram21_run0Rows.map Grid.ofRows
private theorem box29424_9_gram21_run0_eq : (box29424_9_gram19_right.bind (run row29424Orientation.signs 24 0xb1656584a1746174a470a3707140a398b396b196a084708291329681928196218621a970a470a0989732978083408140)) = box29424_9_gram21_run0 := by decide +kernel

private theorem box29424_9_gram21_run : box29424_9_gram19_right.bind (run row29424Orientation.signs 24 0xb1656584a1746174a470a3707140a398b396b196a084708291329681928196218621a970a470a0989732978083408140) = box29424_9_gram21_run0 :=
  box29424_9_gram21_run0_eq

private def box29424_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram21_run0 0 0 2 4 (-111241965595730) false).map Grid.toRows)
private def box29424_9_gram21_left : Option (Grid 12) := box29424_9_gram21_leftRows.map Grid.ofRows
private theorem box29424_9_gram21_left_eq : splitChild? row29424Orientation.signs box29424_9_gram21_run0 0 0 2 4 (-111241965595730) false = box29424_9_gram21_left := by decide +kernel

private def box29424_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram21_run0 0 0 2 4 (-111241965595730) true).map Grid.toRows)
private def box29424_9_gram21_right : Option (Grid 12) := box29424_9_gram21_rightRows.map Grid.ofRows
private theorem box29424_9_gram21_right_eq : splitChild? row29424Orientation.signs box29424_9_gram21_run0 0 0 2 4 (-111241965595730) true = box29424_9_gram21_right := by decide +kernel

private def box29424_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram21_left.bind (run row29424Orientation.signs 32 0xb1a5a17575b375a3ba73b763b392b1929281b261ba5175416321a3707340b196a186a684a08461747082967286728472874276429132968192813240814021408420))).map Grid.toRows)
private def box29424_9_gram22_run0 : Option (Grid 12) := box29424_9_gram22_run0Rows.map Grid.ofRows
private theorem box29424_9_gram22_run0_eq : (box29424_9_gram21_left.bind (run row29424Orientation.signs 32 0xb1a5a17575b375a3ba73b763b392b1929281b261ba5175416321a3707340b196a186a684a08461747082967286728472874276429132968192813240814021408420)) = box29424_9_gram22_run0 := by decide +kernel

private def box29424_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram22_run0.bind (run row29424Orientation.signs 1 0xb1a5))).map Grid.toRows)
private def box29424_9_gram22_run32 : Option (Grid 12) := box29424_9_gram22_run32Rows.map Grid.ofRows
private theorem box29424_9_gram22_run32_eq : (box29424_9_gram22_run0.bind (run row29424Orientation.signs 1 0xb1a5)) = box29424_9_gram22_run32 := by decide +kernel

private theorem box29424_9_gram22_run : box29424_9_gram21_left.bind (run row29424Orientation.signs 33 0xb1a5a17575b375a3ba73b763b392b1929281b261ba5175416321a3707340b196a186a684a08461747082967286728472874276429132968192813240814021408420) = box29424_9_gram22_run32 :=
  run_from_eq row29424Orientation.signs 32 1 0xb1a5a17575b375a3ba73b763b392b1929281b261ba5175416321a3707340b196a186a684a08461747082967286728472874276429132968192813240814021408420 box29424_9_gram22_run0_eq (box29424_9_gram22_run32_eq)

def box29424_9_gram22 : Tree 12 := .close 33 0xb1a5a17575b375a3ba73b763b392b1929281b261ba5175416321a3707340b196a186a684a08461747082967286728472874276429132968192813240814021408420
private theorem box29424_9_gram22_checked : box29424_9_gram22.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box29424_9_gram22_run (by decide +kernel)

private def box29424_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram21_right.bind (run row29424Orientation.signs 17 0x91b6b1a56174ba73b763b3927642913296819281b261862163213240814021408420))).map Grid.toRows)
private def box29424_9_gram23_run0 : Option (Grid 12) := box29424_9_gram23_run0Rows.map Grid.ofRows
private theorem box29424_9_gram23_run0_eq : (box29424_9_gram21_right.bind (run row29424Orientation.signs 17 0x91b6b1a56174ba73b763b3927642913296819281b261862163213240814021408420)) = box29424_9_gram23_run0 := by decide +kernel

private theorem box29424_9_gram23_run : box29424_9_gram21_right.bind (run row29424Orientation.signs 17 0x91b6b1a56174ba73b763b3927642913296819281b261862163213240814021408420) = box29424_9_gram23_run0 :=
  box29424_9_gram23_run0_eq

def box29424_9_gram23 : Tree 12 := .close 17 0x91b6b1a56174ba73b763b3927642913296819281b261862163213240814021408420
private theorem box29424_9_gram23_checked : box29424_9_gram23.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box29424_9_gram23_run (by decide +kernel)

def box29424_9_gram21 : Tree 12 := .split 24 0xb1656584a1746174a470a3707140a398b396b196a084708291329681928196218621a970a470a0989732978083408140 2 4 (-111241965595730) box29424_9_gram22 box29424_9_gram23
private theorem box29424_9_gram21_checked : box29424_9_gram21.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box29424_9_gram21_run box29424_9_gram21_left_eq box29424_9_gram21_right_eq box29424_9_gram22_checked box29424_9_gram23_checked

def box29424_9_gram19 : Tree 12 := .split 28 0x9421a470a09890439132928194216321617491329281734081407140a084a674708286728472b7628742764291329281b261a47032402140 0 8 (134794434102073) box29424_9_gram20 box29424_9_gram21
private theorem box29424_9_gram19_checked : box29424_9_gram19.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box29424_9_gram19_run box29424_9_gram19_left_eq box29424_9_gram19_right_eq box29424_9_gram20_checked box29424_9_gram21_checked

def box29424_9_gram17 : Tree 12 := .split 36 0xa084a470a0989073a0827082a471526197809740874073407140a287a186a684617421749043a6827082867276219480847087407140a28790837082328087408340814081308420 2 4 (-120025092682268) box29424_9_gram18 box29424_9_gram19
private theorem box29424_9_gram17_checked : box29424_9_gram17.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box29424_9_gram17_run box29424_9_gram17_left_eq box29424_9_gram17_right_eq box29424_9_gram18_checked box29424_9_gram19_checked

private def box29424_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram16_right.bind (run row29424Orientation.signs 9 0x617421743270734071407082968181408130))).map Grid.toRows)
private def box29424_9_gram24_run0 : Option (Grid 12) := box29424_9_gram24_run0Rows.map Grid.ofRows
private theorem box29424_9_gram24_run0_eq : (box29424_9_gram16_right.bind (run row29424Orientation.signs 9 0x617421743270734071407082968181408130)) = box29424_9_gram24_run0 := by decide +kernel

private theorem box29424_9_gram24_run : box29424_9_gram16_right.bind (run row29424Orientation.signs 9 0x617421743270734071407082968181408130) = box29424_9_gram24_run0 :=
  box29424_9_gram24_run0_eq

private def box29424_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram24_run0 0 0 2 4 (-120025092682268) false).map Grid.toRows)
private def box29424_9_gram24_left : Option (Grid 12) := box29424_9_gram24_leftRows.map Grid.ofRows
private theorem box29424_9_gram24_left_eq : splitChild? row29424Orientation.signs box29424_9_gram24_run0 0 0 2 4 (-120025092682268) false = box29424_9_gram24_left := by decide +kernel

private def box29424_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram24_run0 0 0 2 4 (-120025092682268) true).map Grid.toRows)
private def box29424_9_gram24_right : Option (Grid 12) := box29424_9_gram24_rightRows.map Grid.ofRows
private theorem box29424_9_gram24_right_eq : splitChild? row29424Orientation.signs box29424_9_gram24_run0 0 0 2 4 (-120025092682268) true = box29424_9_gram24_right := by decide +kernel

private def box29424_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram24_left.bind (run row29424Orientation.signs 32 0xb1a5ba84b192b891b2919281a471b861b261ba51a198b496a1b5b1a5ba84a184ba429132b89196819281b861b2619421a970a47032707140a098a087b496b196b16590439782a07271627062973291329681658194819281976194218140a287617421748764867284726072716287427642604291329281324081408420))).map Grid.toRows)
private def box29424_9_gram25_run0 : Option (Grid 12) := box29424_9_gram25_run0Rows.map Grid.ofRows
private theorem box29424_9_gram25_run0_eq : (box29424_9_gram24_left.bind (run row29424Orientation.signs 32 0xb1a5ba84b192b891b2919281a471b861b261ba51a198b496a1b5b1a5ba84a184ba429132b89196819281b861b2619421a970a47032707140a098a087b496b196b16590439782a07271627062973291329681658194819281976194218140a287617421748764867284726072716287427642604291329281324081408420)) = box29424_9_gram25_run0 := by decide +kernel

private def box29424_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram25_run0.bind (run row29424Orientation.signs 31 0xb1a5ba84b192b891b2919281a471b861b261ba51a198b496a1b5b1a5ba84a184ba429132b89196819281b861b2619421a970a47032707140a098a087b496))).map Grid.toRows)
private def box29424_9_gram25_run32 : Option (Grid 12) := box29424_9_gram25_run32Rows.map Grid.ofRows
private theorem box29424_9_gram25_run32_eq : (box29424_9_gram25_run0.bind (run row29424Orientation.signs 31 0xb1a5ba84b192b891b2919281a471b861b261ba51a198b496a1b5b1a5ba84a184ba429132b89196819281b861b2619421a970a47032707140a098a087b496)) = box29424_9_gram25_run32 := by decide +kernel

private theorem box29424_9_gram25_run : box29424_9_gram24_left.bind (run row29424Orientation.signs 63 0xb1a5ba84b192b891b2919281a471b861b261ba51a198b496a1b5b1a5ba84a184ba429132b89196819281b861b2619421a970a47032707140a098a087b496b196b16590439782a07271627062973291329681658194819281976194218140a287617421748764867284726072716287427642604291329281324081408420) = box29424_9_gram25_run32 :=
  run_from_eq row29424Orientation.signs 32 31 0xb1a5ba84b192b891b2919281a471b861b261ba51a198b496a1b5b1a5ba84a184ba429132b89196819281b861b2619421a970a47032707140a098a087b496b196b16590439782a07271627062973291329681658194819281976194218140a287617421748764867284726072716287427642604291329281324081408420 box29424_9_gram25_run0_eq (box29424_9_gram25_run32_eq)

def box29424_9_gram25 : Tree 12 := .close 63 0xb1a5ba84b192b891b2919281a471b861b261ba51a198b496a1b5b1a5ba84a184ba429132b89196819281b861b2619421a970a47032707140a098a087b496b196b16590439782a07271627062973291329681658194819281976194218140a287617421748764867284726072716287427642604291329281324081408420
private theorem box29424_9_gram25_checked : box29424_9_gram25.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box29424_9_gram25_run (by decide +kernel)

private def box29424_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram24_right.bind (run row29424Orientation.signs 15 0xa67491329281a4715261632160216174b762764297615231962132402140))).map Grid.toRows)
private def box29424_9_gram26_run0 : Option (Grid 12) := box29424_9_gram26_run0Rows.map Grid.ofRows
private theorem box29424_9_gram26_run0_eq : (box29424_9_gram24_right.bind (run row29424Orientation.signs 15 0xa67491329281a4715261632160216174b762764297615231962132402140)) = box29424_9_gram26_run0 := by decide +kernel

private theorem box29424_9_gram26_run : box29424_9_gram24_right.bind (run row29424Orientation.signs 15 0xa67491329281a4715261632160216174b762764297615231962132402140) = box29424_9_gram26_run0 :=
  box29424_9_gram26_run0_eq

private def box29424_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram26_run0 0 0 0 8 (155562379275149) false).map Grid.toRows)
private def box29424_9_gram26_left : Option (Grid 12) := box29424_9_gram26_leftRows.map Grid.ofRows
private theorem box29424_9_gram26_left_eq : splitChild? row29424Orientation.signs box29424_9_gram26_run0 0 0 0 8 (155562379275149) false = box29424_9_gram26_left := by decide +kernel

private def box29424_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram26_run0 0 0 0 8 (155562379275149) true).map Grid.toRows)
private def box29424_9_gram26_right : Option (Grid 12) := box29424_9_gram26_rightRows.map Grid.ofRows
private theorem box29424_9_gram26_right_eq : splitChild? row29424Orientation.signs box29424_9_gram26_run0 0 0 0 8 (155562379275149) true = box29424_9_gram26_right := by decide +kernel

private def box29424_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram26_left.bind (run row29424Orientation.signs 22 0xa398a198b396a970a0989043a072973294217340a287b1656584708291329681928186218740814084208320))).map Grid.toRows)
private def box29424_9_gram27_run0 : Option (Grid 12) := box29424_9_gram27_run0Rows.map Grid.ofRows
private theorem box29424_9_gram27_run0_eq : (box29424_9_gram26_left.bind (run row29424Orientation.signs 22 0xa398a198b396a970a0989043a072973294217340a287b1656584708291329681928186218740814084208320)) = box29424_9_gram27_run0 := by decide +kernel

private theorem box29424_9_gram27_run : box29424_9_gram26_left.bind (run row29424Orientation.signs 22 0xa398a198b396a970a0989043a072973294217340a287b1656584708291329681928186218740814084208320) = box29424_9_gram27_run0 :=
  box29424_9_gram27_run0_eq

private def box29424_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram27_run0 0 0 2 4 (-111241965595730) false).map Grid.toRows)
private def box29424_9_gram27_left : Option (Grid 12) := box29424_9_gram27_leftRows.map Grid.ofRows
private theorem box29424_9_gram27_left_eq : splitChild? row29424Orientation.signs box29424_9_gram27_run0 0 0 2 4 (-111241965595730) false = box29424_9_gram27_left := by decide +kernel

private def box29424_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram27_run0 0 0 2 4 (-111241965595730) true).map Grid.toRows)
private def box29424_9_gram27_right : Option (Grid 12) := box29424_9_gram27_rightRows.map Grid.ofRows
private theorem box29424_9_gram27_right_eq : splitChild? row29424Orientation.signs box29424_9_gram27_run0 0 0 2 4 (-111241965595730) true = box29424_9_gram27_right := by decide +kernel

private def box29424_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram27_left.bind (run row29424Orientation.signs 18 0x91b6b1a56174ba73b763b39271627642913296819281b261862163213240814021408420))).map Grid.toRows)
private def box29424_9_gram28_run0 : Option (Grid 12) := box29424_9_gram28_run0Rows.map Grid.ofRows
private theorem box29424_9_gram28_run0_eq : (box29424_9_gram27_left.bind (run row29424Orientation.signs 18 0x91b6b1a56174ba73b763b39271627642913296819281b261862163213240814021408420)) = box29424_9_gram28_run0 := by decide +kernel

private theorem box29424_9_gram28_run : box29424_9_gram27_left.bind (run row29424Orientation.signs 18 0x91b6b1a56174ba73b763b39271627642913296819281b261862163213240814021408420) = box29424_9_gram28_run0 :=
  box29424_9_gram28_run0_eq

def box29424_9_gram28 : Tree 12 := .close 18 0x91b6b1a56174ba73b763b39271627642913296819281b261862163213240814021408420
private theorem box29424_9_gram28_checked : box29424_9_gram28.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box29424_9_gram28_run (by decide +kernel)

private def box29424_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram27_right.bind (run row29424Orientation.signs 15 0x91b6b1a56174ba73b763b392967276429281b26163213240814021408420))).map Grid.toRows)
private def box29424_9_gram29_run0 : Option (Grid 12) := box29424_9_gram29_run0Rows.map Grid.ofRows
private theorem box29424_9_gram29_run0_eq : (box29424_9_gram27_right.bind (run row29424Orientation.signs 15 0x91b6b1a56174ba73b763b392967276429281b26163213240814021408420)) = box29424_9_gram29_run0 := by decide +kernel

private theorem box29424_9_gram29_run : box29424_9_gram27_right.bind (run row29424Orientation.signs 15 0x91b6b1a56174ba73b763b392967276429281b26163213240814021408420) = box29424_9_gram29_run0 :=
  box29424_9_gram29_run0_eq

def box29424_9_gram29 : Tree 12 := .close 15 0x91b6b1a56174ba73b763b392967276429281b26163213240814021408420
private theorem box29424_9_gram29_checked : box29424_9_gram29.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box29424_9_gram29_run (by decide +kernel)

def box29424_9_gram27 : Tree 12 := .split 22 0xa398a198b396a970a0989043a072973294217340a287b1656584708291329681928186218740814084208320 2 4 (-111241965595730) box29424_9_gram28 box29424_9_gram29
private theorem box29424_9_gram27_checked : box29424_9_gram27.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box29424_9_gram27_run box29424_9_gram27_left_eq box29424_9_gram27_right_eq box29424_9_gram28_checked box29424_9_gram29_checked

private def box29424_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram26_right.bind (run row29424Orientation.signs 32 0xb1a5ba73b392b192b762b291b261a398a198b1a5ba73ba63b763b3929281b261a970a670a370a398a198b165a084a674a970a47065b9a098b1969043a0829732913296819281a471962195219421a287b396a186a684a28491329681928186218740814084208320))).map Grid.toRows)
private def box29424_9_gram30_run0 : Option (Grid 12) := box29424_9_gram30_run0Rows.map Grid.ofRows
private theorem box29424_9_gram30_run0_eq : (box29424_9_gram26_right.bind (run row29424Orientation.signs 32 0xb1a5ba73b392b192b762b291b261a398a198b1a5ba73ba63b763b3929281b261a970a670a370a398a198b165a084a674a970a47065b9a098b1969043a0829732913296819281a471962195219421a287b396a186a684a28491329681928186218740814084208320)) = box29424_9_gram30_run0 := by decide +kernel

private def box29424_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram30_run0.bind (run row29424Orientation.signs 20 0xb1a5ba73b392b192b762b291b261a398a198b1a5ba73ba63b763b3929281b261a970a670a370a398))).map Grid.toRows)
private def box29424_9_gram30_run32 : Option (Grid 12) := box29424_9_gram30_run32Rows.map Grid.ofRows
private theorem box29424_9_gram30_run32_eq : (box29424_9_gram30_run0.bind (run row29424Orientation.signs 20 0xb1a5ba73b392b192b762b291b261a398a198b1a5ba73ba63b763b3929281b261a970a670a370a398)) = box29424_9_gram30_run32 := by decide +kernel

private theorem box29424_9_gram30_run : box29424_9_gram26_right.bind (run row29424Orientation.signs 52 0xb1a5ba73b392b192b762b291b261a398a198b1a5ba73ba63b763b3929281b261a970a670a370a398a198b165a084a674a970a47065b9a098b1969043a0829732913296819281a471962195219421a287b396a186a684a28491329681928186218740814084208320) = box29424_9_gram30_run32 :=
  run_from_eq row29424Orientation.signs 32 20 0xb1a5ba73b392b192b762b291b261a398a198b1a5ba73ba63b763b3929281b261a970a670a370a398a198b165a084a674a970a47065b9a098b1969043a0829732913296819281a471962195219421a287b396a186a684a28491329681928186218740814084208320 box29424_9_gram30_run0_eq (box29424_9_gram30_run32_eq)

def box29424_9_gram30 : Tree 12 := .close 52 0xb1a5ba73b392b192b762b291b261a398a198b1a5ba73ba63b763b3929281b261a970a670a370a398a198b165a084a674a970a47065b9a098b1969043a0829732913296819281a471962195219421a287b396a186a684a28491329681928186218740814084208320
private theorem box29424_9_gram30_checked : box29424_9_gram30.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box29424_9_gram30_run (by decide +kernel)

def box29424_9_gram26 : Tree 12 := .split 15 0xa67491329281a4715261632160216174b762764297615231962132402140 0 8 (155562379275149) box29424_9_gram27 box29424_9_gram30
private theorem box29424_9_gram26_checked : box29424_9_gram26.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box29424_9_gram26_run box29424_9_gram26_left_eq box29424_9_gram26_right_eq box29424_9_gram27_checked box29424_9_gram30_checked

def box29424_9_gram24 : Tree 12 := .split 9 0x617421743270734071407082968181408130 2 4 (-120025092682268) box29424_9_gram25 box29424_9_gram26
private theorem box29424_9_gram24_checked : box29424_9_gram24.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box29424_9_gram24_run box29424_9_gram24_left_eq box29424_9_gram24_right_eq box29424_9_gram25_checked box29424_9_gram26_checked

def box29424_9_gram16 : Tree 12 := .split 9 0x973171407082847287408472876484727642 0 8 (145178406688611) box29424_9_gram17 box29424_9_gram24
private theorem box29424_9_gram16_checked : box29424_9_gram16.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box29424_9_gram16_run box29424_9_gram16_left_eq box29424_9_gram16_right_eq box29424_9_gram17_checked box29424_9_gram24_checked

def box29424_9_gram14 : Tree 12 := .split 1 0x8420 2 4 (-137591346855344) box29424_9_gram15 box29424_9_gram16
theorem box29424_9_gram14_checked : box29424_9_gram14.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box29424_9_gram14_run box29424_9_gram14_left_eq box29424_9_gram14_right_eq box29424_9_gram15_checked box29424_9_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

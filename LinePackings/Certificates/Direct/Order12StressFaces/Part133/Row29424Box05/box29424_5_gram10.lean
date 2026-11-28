module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box05.Bounds

/-! # Gram checks for row 29424 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram9_left.bind (run row29424Orientation.signs 1 0x8420))).map Grid.toRows)
private def box29424_5_gram10_run0 : Option (Grid 12) := box29424_5_gram10_run0Rows.map Grid.ofRows
private theorem box29424_5_gram10_run0_eq : (box29424_5_gram9_left.bind (run row29424Orientation.signs 1 0x8420)) = box29424_5_gram10_run0 := by decide +kernel

private theorem box29424_5_gram10_run : box29424_5_gram9_left.bind (run row29424Orientation.signs 1 0x8420) = box29424_5_gram10_run0 :=
  box29424_5_gram10_run0_eq

private def box29424_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram10_run0 0 0 2 4 (-139791729588393) false).map Grid.toRows)
private def box29424_5_gram10_left : Option (Grid 12) := box29424_5_gram10_leftRows.map Grid.ofRows
private theorem box29424_5_gram10_left_eq : splitChild? row29424Orientation.signs box29424_5_gram10_run0 0 0 2 4 (-139791729588393) false = box29424_5_gram10_left := by decide +kernel

private def box29424_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram10_run0 0 0 2 4 (-139791729588393) true).map Grid.toRows)
private def box29424_5_gram10_right : Option (Grid 12) := box29424_5_gram10_rightRows.map Grid.ofRows
private theorem box29424_5_gram10_right_eq : splitChild? row29424Orientation.signs box29424_5_gram10_run0 0 0 2 4 (-139791729588393) true = box29424_5_gram10_right := by decide +kernel

private def box29424_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram10_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_5_gram11_run0 : Option (Grid 12) := box29424_5_gram11_run0Rows.map Grid.ofRows
private theorem box29424_5_gram11_run0_eq : (box29424_5_gram10_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_5_gram11_run0 := by decide +kernel

private theorem box29424_5_gram11_run : box29424_5_gram10_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_5_gram11_run0 :=
  box29424_5_gram11_run0_eq

def box29424_5_gram11 : Tree 12 := .close 1 0x4120
private theorem box29424_5_gram11_checked : box29424_5_gram11.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box29424_5_gram11_run (by decide +kernel)

private def box29424_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram10_right.bind (run row29424Orientation.signs 7 0x7082847287408472876484727642))).map Grid.toRows)
private def box29424_5_gram12_run0 : Option (Grid 12) := box29424_5_gram12_run0Rows.map Grid.ofRows
private theorem box29424_5_gram12_run0_eq : (box29424_5_gram10_right.bind (run row29424Orientation.signs 7 0x7082847287408472876484727642)) = box29424_5_gram12_run0 := by decide +kernel

private theorem box29424_5_gram12_run : box29424_5_gram10_right.bind (run row29424Orientation.signs 7 0x7082847287408472876484727642) = box29424_5_gram12_run0 :=
  box29424_5_gram12_run0_eq

private def box29424_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram12_run0 0 0 0 8 (139720675985851) false).map Grid.toRows)
private def box29424_5_gram12_left : Option (Grid 12) := box29424_5_gram12_leftRows.map Grid.ofRows
private theorem box29424_5_gram12_left_eq : splitChild? row29424Orientation.signs box29424_5_gram12_run0 0 0 0 8 (139720675985851) false = box29424_5_gram12_left := by decide +kernel

private def box29424_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram12_run0 0 0 0 8 (139720675985851) true).map Grid.toRows)
private def box29424_5_gram12_right : Option (Grid 12) := box29424_5_gram12_rightRows.map Grid.ofRows
private theorem box29424_5_gram12_right_eq : splitChild? row29424Orientation.signs box29424_5_gram12_run0 0 0 0 8 (139720675985851) true = box29424_5_gram12_right := by decide +kernel

private def box29424_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram12_left.bind (run row29424Orientation.signs 32 0xa08470825471a470874071407082a4718740a098a186a684617421749043a682a08270828672754176219480847087407140a28790837082328087408340814081308420))).map Grid.toRows)
private def box29424_5_gram13_run0 : Option (Grid 12) := box29424_5_gram13_run0Rows.map Grid.ofRows
private theorem box29424_5_gram13_run0_eq : (box29424_5_gram12_left.bind (run row29424Orientation.signs 32 0xa08470825471a470874071407082a4718740a098a186a684617421749043a682a08270828672754176219480847087407140a28790837082328087408340814081308420)) = box29424_5_gram13_run0 := by decide +kernel

private def box29424_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram13_run0.bind (run row29424Orientation.signs 2 0xa0847082))).map Grid.toRows)
private def box29424_5_gram13_run32 : Option (Grid 12) := box29424_5_gram13_run32Rows.map Grid.ofRows
private theorem box29424_5_gram13_run32_eq : (box29424_5_gram13_run0.bind (run row29424Orientation.signs 2 0xa0847082)) = box29424_5_gram13_run32 := by decide +kernel

private theorem box29424_5_gram13_run : box29424_5_gram12_left.bind (run row29424Orientation.signs 34 0xa08470825471a470874071407082a4718740a098a186a684617421749043a682a08270828672754176219480847087407140a28790837082328087408340814081308420) = box29424_5_gram13_run32 :=
  run_from_eq row29424Orientation.signs 32 2 0xa08470825471a470874071407082a4718740a098a186a684617421749043a682a08270828672754176219480847087407140a28790837082328087408340814081308420 box29424_5_gram13_run0_eq (box29424_5_gram13_run32_eq)

private def box29424_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram13_run32 0 0 2 4 (-120870987129295) false).map Grid.toRows)
private def box29424_5_gram13_left : Option (Grid 12) := box29424_5_gram13_leftRows.map Grid.ofRows
private theorem box29424_5_gram13_left_eq : splitChild? row29424Orientation.signs box29424_5_gram13_run32 0 0 2 4 (-120870987129295) false = box29424_5_gram13_left := by decide +kernel

private def box29424_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram13_run32 0 0 2 4 (-120870987129295) true).map Grid.toRows)
private def box29424_5_gram13_right : Option (Grid 12) := box29424_5_gram13_rightRows.map Grid.ofRows
private theorem box29424_5_gram13_right_eq : splitChild? row29424Orientation.signs box29424_5_gram13_run32 0 0 2 4 (-120870987129295) true = box29424_5_gram13_right := by decide +kernel

private def box29424_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram13_left.bind (run row29424Orientation.signs 32 0x21b552a3b192a37291329281b2615231a3703270734052a7a287a087a386b165a6846584a6746174217487647682708286728472764281429132928186218740324081408420))).map Grid.toRows)
private def box29424_5_gram14_run0 : Option (Grid 12) := box29424_5_gram14_run0Rows.map Grid.ofRows
private theorem box29424_5_gram14_run0_eq : (box29424_5_gram13_left.bind (run row29424Orientation.signs 32 0x21b552a3b192a37291329281b2615231a3703270734052a7a287a087a386b165a6846584a6746174217487647682708286728472764281429132928186218740324081408420)) = box29424_5_gram14_run0 := by decide +kernel

private def box29424_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram14_run0.bind (run row29424Orientation.signs 3 0x21b552a3b192))).map Grid.toRows)
private def box29424_5_gram14_run32 : Option (Grid 12) := box29424_5_gram14_run32Rows.map Grid.ofRows
private theorem box29424_5_gram14_run32_eq : (box29424_5_gram14_run0.bind (run row29424Orientation.signs 3 0x21b552a3b192)) = box29424_5_gram14_run32 := by decide +kernel

private theorem box29424_5_gram14_run : box29424_5_gram13_left.bind (run row29424Orientation.signs 35 0x21b552a3b192a37291329281b2615231a3703270734052a7a287a087a386b165a6846584a6746174217487647682708286728472764281429132928186218740324081408420) = box29424_5_gram14_run32 :=
  run_from_eq row29424Orientation.signs 32 3 0x21b552a3b192a37291329281b2615231a3703270734052a7a287a087a386b165a6846584a6746174217487647682708286728472764281429132928186218740324081408420 box29424_5_gram14_run0_eq (box29424_5_gram14_run32_eq)

def box29424_5_gram14 : Tree 12 := .close 35 0x21b552a3b192a37291329281b2615231a3703270734052a7a287a087a386b165a6846584a6746174217487647682708286728472764281429132928186218740324081408420
private theorem box29424_5_gram14_checked : box29424_5_gram14.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box29424_5_gram14_run (by decide +kernel)

private def box29424_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram13_right.bind (run row29424Orientation.signs 32 0xb291b261923191b6b1a5ba73ba63b763b3929281b2616321a670a37073402130a398b196a186b165a684a08461747082913296819281a971a051962186219780a47087408120321065b9b397a18650a4a684a084b7639043708297329132968192815471a0519621862195219421632160219780a4708740734071402130832081203210b396a18650a4a684a084617460745273708297329132968192815471a051754152319621a470874073407140213081203210a386a18650a4a684a084708291329032928152618621a4708740834063408140213081203210a084a6746174607486728472b762764291329281b26163216021a47032402140))).map Grid.toRows)
private def box29424_5_gram15_run0 : Option (Grid 12) := box29424_5_gram15_run0Rows.map Grid.ofRows
private theorem box29424_5_gram15_run0_eq : (box29424_5_gram13_right.bind (run row29424Orientation.signs 32 0xb291b261923191b6b1a5ba73ba63b763b3929281b2616321a670a37073402130a398b196a186b165a684a08461747082913296819281a971a051962186219780a47087408120321065b9b397a18650a4a684a084b7639043708297329132968192815471a0519621862195219421632160219780a4708740734071402130832081203210b396a18650a4a684a084617460745273708297329132968192815471a051754152319621a470874073407140213081203210a386a18650a4a684a084708291329032928152618621a4708740834063408140213081203210a084a6746174607486728472b762764291329281b26163216021a47032402140)) = box29424_5_gram15_run0 := by decide +kernel

private def box29424_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram15_run0.bind (run row29424Orientation.signs 32 0xb291b261923191b6b1a5ba73ba63b763b3929281b2616321a670a37073402130a398b196a186b165a684a08461747082913296819281a971a051962186219780a47087408120321065b9b397a18650a4a684a084b7639043708297329132968192815471a0519621862195219421632160219780a4708740734071402130832081203210b396a18650a4a684a084617460745273708297329132968192815471a051754152319621a470874073407140213081203210a386a18650a4))).map Grid.toRows)
private def box29424_5_gram15_run32 : Option (Grid 12) := box29424_5_gram15_run32Rows.map Grid.ofRows
private theorem box29424_5_gram15_run32_eq : (box29424_5_gram15_run0.bind (run row29424Orientation.signs 32 0xb291b261923191b6b1a5ba73ba63b763b3929281b2616321a670a37073402130a398b196a186b165a684a08461747082913296819281a971a051962186219780a47087408120321065b9b397a18650a4a684a084b7639043708297329132968192815471a0519621862195219421632160219780a4708740734071402130832081203210b396a18650a4a684a084617460745273708297329132968192815471a051754152319621a470874073407140213081203210a386a18650a4)) = box29424_5_gram15_run32 := by decide +kernel

private def box29424_5_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram15_run32.bind (run row29424Orientation.signs 32 0xb291b261923191b6b1a5ba73ba63b763b3929281b2616321a670a37073402130a398b196a186b165a684a08461747082913296819281a971a051962186219780a47087408120321065b9b397a18650a4a684a084b7639043708297329132968192815471a0519621862195219421632160219780a470874073407140))).map Grid.toRows)
private def box29424_5_gram15_run64 : Option (Grid 12) := box29424_5_gram15_run64Rows.map Grid.ofRows
private theorem box29424_5_gram15_run64_eq : (box29424_5_gram15_run32.bind (run row29424Orientation.signs 32 0xb291b261923191b6b1a5ba73ba63b763b3929281b2616321a670a37073402130a398b196a186b165a684a08461747082913296819281a971a051962186219780a47087408120321065b9b397a18650a4a684a084b7639043708297329132968192815471a0519621862195219421632160219780a470874073407140)) = box29424_5_gram15_run64 := by decide +kernel

private def box29424_5_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram15_run64.bind (run row29424Orientation.signs 30 0xb291b261923191b6b1a5ba73ba63b763b3929281b2616321a670a37073402130a398b196a186b165a684a08461747082913296819281a971a0519621))).map Grid.toRows)
private def box29424_5_gram15_run96 : Option (Grid 12) := box29424_5_gram15_run96Rows.map Grid.ofRows
private theorem box29424_5_gram15_run96_eq : (box29424_5_gram15_run64.bind (run row29424Orientation.signs 30 0xb291b261923191b6b1a5ba73ba63b763b3929281b2616321a670a37073402130a398b196a186b165a684a08461747082913296819281a971a0519621)) = box29424_5_gram15_run96 := by decide +kernel

private theorem box29424_5_gram15_run : box29424_5_gram13_right.bind (run row29424Orientation.signs 126 0xb291b261923191b6b1a5ba73ba63b763b3929281b2616321a670a37073402130a398b196a186b165a684a08461747082913296819281a971a051962186219780a47087408120321065b9b397a18650a4a684a084b7639043708297329132968192815471a0519621862195219421632160219780a4708740734071402130832081203210b396a18650a4a684a084617460745273708297329132968192815471a051754152319621a470874073407140213081203210a386a18650a4a684a084708291329032928152618621a4708740834063408140213081203210a084a6746174607486728472b762764291329281b26163216021a47032402140) = box29424_5_gram15_run96 :=
  run_from_eq row29424Orientation.signs 32 94 0xb291b261923191b6b1a5ba73ba63b763b3929281b2616321a670a37073402130a398b196a186b165a684a08461747082913296819281a971a051962186219780a47087408120321065b9b397a18650a4a684a084b7639043708297329132968192815471a0519621862195219421632160219780a4708740734071402130832081203210b396a18650a4a684a084617460745273708297329132968192815471a051754152319621a470874073407140213081203210a386a18650a4a684a084708291329032928152618621a4708740834063408140213081203210a084a6746174607486728472b762764291329281b26163216021a47032402140 box29424_5_gram15_run0_eq (run_from_eq row29424Orientation.signs 32 62 0xb291b261923191b6b1a5ba73ba63b763b3929281b2616321a670a37073402130a398b196a186b165a684a08461747082913296819281a971a051962186219780a47087408120321065b9b397a18650a4a684a084b7639043708297329132968192815471a0519621862195219421632160219780a4708740734071402130832081203210b396a18650a4a684a084617460745273708297329132968192815471a051754152319621a470874073407140213081203210a386a18650a4 box29424_5_gram15_run32_eq (run_from_eq row29424Orientation.signs 32 30 0xb291b261923191b6b1a5ba73ba63b763b3929281b2616321a670a37073402130a398b196a186b165a684a08461747082913296819281a971a051962186219780a47087408120321065b9b397a18650a4a684a084b7639043708297329132968192815471a0519621862195219421632160219780a470874073407140 box29424_5_gram15_run64_eq (box29424_5_gram15_run96_eq)))

def box29424_5_gram15 : Tree 12 := .close 126 0xb291b261923191b6b1a5ba73ba63b763b3929281b2616321a670a37073402130a398b196a186b165a684a08461747082913296819281a971a051962186219780a47087408120321065b9b397a18650a4a684a084b7639043708297329132968192815471a0519621862195219421632160219780a4708740734071402130832081203210b396a18650a4a684a084617460745273708297329132968192815471a051754152319621a470874073407140213081203210a386a18650a4a684a084708291329032928152618621a4708740834063408140213081203210a084a6746174607486728472b762764291329281b26163216021a47032402140
private theorem box29424_5_gram15_checked : box29424_5_gram15.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box29424_5_gram15_run (by decide +kernel)

def box29424_5_gram13 : Tree 12 := .split 34 0xa08470825471a470874071407082a4718740a098a186a684617421749043a682a08270828672754176219480847087407140a28790837082328087408340814081308420 2 4 (-120870987129295) box29424_5_gram14 box29424_5_gram15
private theorem box29424_5_gram13_checked : box29424_5_gram13.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box29424_5_gram13_run box29424_5_gram13_left_eq box29424_5_gram13_right_eq box29424_5_gram14_checked box29424_5_gram15_checked

private def box29424_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram12_right.bind (run row29424Orientation.signs 8 0x21747541973132707340714070828130))).map Grid.toRows)
private def box29424_5_gram16_run0 : Option (Grid 12) := box29424_5_gram16_run0Rows.map Grid.ofRows
private theorem box29424_5_gram16_run0_eq : (box29424_5_gram12_right.bind (run row29424Orientation.signs 8 0x21747541973132707340714070828130)) = box29424_5_gram16_run0 := by decide +kernel

private theorem box29424_5_gram16_run : box29424_5_gram12_right.bind (run row29424Orientation.signs 8 0x21747541973132707340714070828130) = box29424_5_gram16_run0 :=
  box29424_5_gram16_run0_eq

private def box29424_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram16_run0 0 0 2 4 (-120870987129295) false).map Grid.toRows)
private def box29424_5_gram16_left : Option (Grid 12) := box29424_5_gram16_leftRows.map Grid.ofRows
private theorem box29424_5_gram16_left_eq : splitChild? row29424Orientation.signs box29424_5_gram16_run0 0 0 2 4 (-120870987129295) false = box29424_5_gram16_left := by decide +kernel

private def box29424_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram16_run0 0 0 2 4 (-120870987129295) true).map Grid.toRows)
private def box29424_5_gram16_right : Option (Grid 12) := box29424_5_gram16_rightRows.map Grid.ofRows
private theorem box29424_5_gram16_right_eq : splitChild? row29424Orientation.signs box29424_5_gram16_run0 0 0 2 4 (-120870987129295) true = box29424_5_gram16_right := by decide +kernel

private def box29424_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram16_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba84a1929132b89196819281b861a470a098a087b4969043b192a072913296819281b26194218140a287b16561742174867284727162874276429132658194819281324081408420))).map Grid.toRows)
private def box29424_5_gram17_run0 : Option (Grid 12) := box29424_5_gram17_run0Rows.map Grid.ofRows
private theorem box29424_5_gram17_run0_eq : (box29424_5_gram16_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba84a1929132b89196819281b861a470a098a087b4969043b192a072913296819281b26194218140a287b16561742174867284727162874276429132658194819281324081408420)) = box29424_5_gram17_run0 := by decide +kernel

private def box29424_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram17_run0.bind (run row29424Orientation.signs 6 0x91b6b1a5ba84a1929132b891))).map Grid.toRows)
private def box29424_5_gram17_run32 : Option (Grid 12) := box29424_5_gram17_run32Rows.map Grid.ofRows
private theorem box29424_5_gram17_run32_eq : (box29424_5_gram17_run0.bind (run row29424Orientation.signs 6 0x91b6b1a5ba84a1929132b891)) = box29424_5_gram17_run32 := by decide +kernel

private theorem box29424_5_gram17_run : box29424_5_gram16_left.bind (run row29424Orientation.signs 38 0x91b6b1a5ba84a1929132b89196819281b861a470a098a087b4969043b192a072913296819281b26194218140a287b16561742174867284727162874276429132658194819281324081408420) = box29424_5_gram17_run32 :=
  run_from_eq row29424Orientation.signs 32 6 0x91b6b1a5ba84a1929132b89196819281b861a470a098a087b4969043b192a072913296819281b26194218140a287b16561742174867284727162874276429132658194819281324081408420 box29424_5_gram17_run0_eq (box29424_5_gram17_run32_eq)

def box29424_5_gram17 : Tree 12 := .close 38 0x91b6b1a5ba84a1929132b89196819281b861a470a098a087b4969043b192a072913296819281b26194218140a287b16561742174867284727162874276429132658194819281324081408420
private theorem box29424_5_gram17_checked : box29424_5_gram17.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box29424_5_gram17_run (by decide +kernel)

private def box29424_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram16_right.bind (run row29424Orientation.signs 32 0xa186a1b5a674ba73b763b753b392b192b261a651a470a398a198a098b16575b365b3b763b39265b19281a971b396a186a674b19297329132903296819281a471b26163212130832081203210a186b165a6846584a67461748672b7627642913292813240814021408420))).map Grid.toRows)
private def box29424_5_gram18_run0 : Option (Grid 12) := box29424_5_gram18_run0Rows.map Grid.ofRows
private theorem box29424_5_gram18_run0_eq : (box29424_5_gram16_right.bind (run row29424Orientation.signs 32 0xa186a1b5a674ba73b763b753b392b192b261a651a470a398a198a098b16575b365b3b763b39265b19281a971b396a186a674b19297329132903296819281a471b26163212130832081203210a186b165a6846584a67461748672b7627642913292813240814021408420)) = box29424_5_gram18_run0 := by decide +kernel

private def box29424_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram18_run0.bind (run row29424Orientation.signs 21 0xa186a1b5a674ba73b763b753b392b192b261a651a470a398a198a098b16575b365b3b763b39265b19281))).map Grid.toRows)
private def box29424_5_gram18_run32 : Option (Grid 12) := box29424_5_gram18_run32Rows.map Grid.ofRows
private theorem box29424_5_gram18_run32_eq : (box29424_5_gram18_run0.bind (run row29424Orientation.signs 21 0xa186a1b5a674ba73b763b753b392b192b261a651a470a398a198a098b16575b365b3b763b39265b19281)) = box29424_5_gram18_run32 := by decide +kernel

private theorem box29424_5_gram18_run : box29424_5_gram16_right.bind (run row29424Orientation.signs 53 0xa186a1b5a674ba73b763b753b392b192b261a651a470a398a198a098b16575b365b3b763b39265b19281a971b396a186a674b19297329132903296819281a471b26163212130832081203210a186b165a6846584a67461748672b7627642913292813240814021408420) = box29424_5_gram18_run32 :=
  run_from_eq row29424Orientation.signs 32 21 0xa186a1b5a674ba73b763b753b392b192b261a651a470a398a198a098b16575b365b3b763b39265b19281a971b396a186a674b19297329132903296819281a471b26163212130832081203210a186b165a6846584a67461748672b7627642913292813240814021408420 box29424_5_gram18_run0_eq (box29424_5_gram18_run32_eq)

def box29424_5_gram18 : Tree 12 := .close 53 0xa186a1b5a674ba73b763b753b392b192b261a651a470a398a198a098b16575b365b3b763b39265b19281a971b396a186a674b19297329132903296819281a471b26163212130832081203210a186b165a6846584a67461748672b7627642913292813240814021408420
private theorem box29424_5_gram18_checked : box29424_5_gram18.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box29424_5_gram18_run (by decide +kernel)

def box29424_5_gram16 : Tree 12 := .split 8 0x21747541973132707340714070828130 2 4 (-120870987129295) box29424_5_gram17 box29424_5_gram18
private theorem box29424_5_gram16_checked : box29424_5_gram16.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box29424_5_gram16_run box29424_5_gram16_left_eq box29424_5_gram16_right_eq box29424_5_gram17_checked box29424_5_gram18_checked

def box29424_5_gram12 : Tree 12 := .split 7 0x7082847287408472876484727642 0 8 (139720675985851) box29424_5_gram13 box29424_5_gram16
private theorem box29424_5_gram12_checked : box29424_5_gram12.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box29424_5_gram12_run box29424_5_gram12_left_eq box29424_5_gram12_right_eq box29424_5_gram13_checked box29424_5_gram16_checked

def box29424_5_gram10 : Tree 12 := .split 1 0x8420 2 4 (-139791729588393) box29424_5_gram11 box29424_5_gram12
theorem box29424_5_gram10_checked : box29424_5_gram10.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box29424_5_gram10_run box29424_5_gram10_left_eq box29424_5_gram10_right_eq box29424_5_gram11_checked box29424_5_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

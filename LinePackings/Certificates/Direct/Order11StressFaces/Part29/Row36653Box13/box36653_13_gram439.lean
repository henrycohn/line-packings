module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

/-! # Gram checks for row 36653 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_13_gram439_run : box36653_13_gram365_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram365_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram365_right

private def box36653_13_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram365_right 0 0 0 8 (51702171059239) false).map Grid.toRows)
private def box36653_13_gram439_left : Option (Grid 11) := box36653_13_gram439_leftRows.map Grid.ofRows
private theorem box36653_13_gram439_left_eq : splitChild? row36653Orientation.signs box36653_13_gram365_right 0 0 0 8 (51702171059239) false = box36653_13_gram439_left := by decide +kernel

private def box36653_13_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram365_right 0 0 0 8 (51702171059239) true).map Grid.toRows)
private def box36653_13_gram439_right : Option (Grid 11) := box36653_13_gram439_rightRows.map Grid.ofRows
private theorem box36653_13_gram439_right_eq : splitChild? row36653Orientation.signs box36653_13_gram365_right 0 0 0 8 (51702171059239) true = box36653_13_gram439_right := by decide +kernel

private theorem box36653_13_gram440_run : box36653_13_gram439_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram439_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram439_left

private def box36653_13_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram439_left 0 0 0 5 (175480232555112) false).map Grid.toRows)
private def box36653_13_gram440_left : Option (Grid 11) := box36653_13_gram440_leftRows.map Grid.ofRows
private theorem box36653_13_gram440_left_eq : splitChild? row36653Orientation.signs box36653_13_gram439_left 0 0 0 5 (175480232555112) false = box36653_13_gram440_left := by decide +kernel

private def box36653_13_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram439_left 0 0 0 5 (175480232555112) true).map Grid.toRows)
private def box36653_13_gram440_right : Option (Grid 11) := box36653_13_gram440_rightRows.map Grid.ofRows
private theorem box36653_13_gram440_right_eq : splitChild? row36653Orientation.signs box36653_13_gram439_left 0 0 0 5 (175480232555112) true = box36653_13_gram440_right := by decide +kernel

private def box36653_13_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram440_left.bind (run row36653Orientation.signs 8 0x50424260421042868265608460526450652060844051548064506520608565824051548082502150))).map Grid.toRows)
private def box36653_13_gram441_run0 : Option (Grid 11) := box36653_13_gram441_run0Rows.map Grid.ofRows
private theorem box36653_13_gram441_run0_eq : (box36653_13_gram440_left.bind (run row36653Orientation.signs 8 0x50424260421042868265608460526450652060844051548064506520608565824051548082502150)) = box36653_13_gram441_run0 := by decide +kernel

private def box36653_13_gram441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram441_run0.bind (run row36653Orientation.signs 8 0x504242604210428682656084605264506520608440515480))).map Grid.toRows)
private def box36653_13_gram441_run8 : Option (Grid 11) := box36653_13_gram441_run8Rows.map Grid.ofRows
private theorem box36653_13_gram441_run8_eq : (box36653_13_gram441_run0.bind (run row36653Orientation.signs 8 0x504242604210428682656084605264506520608440515480)) = box36653_13_gram441_run8 := by decide +kernel

private def box36653_13_gram441_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram441_run8.bind (run row36653Orientation.signs 4 0x5042426042104286))).map Grid.toRows)
private def box36653_13_gram441_run16 : Option (Grid 11) := box36653_13_gram441_run16Rows.map Grid.ofRows
private theorem box36653_13_gram441_run16_eq : (box36653_13_gram441_run8.bind (run row36653Orientation.signs 4 0x5042426042104286)) = box36653_13_gram441_run16 := by decide +kernel

private theorem box36653_13_gram441_run : box36653_13_gram440_left.bind (run row36653Orientation.signs 20 0x50424260421042868265608460526450652060844051548064506520608565824051548082502150) = box36653_13_gram441_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x50424260421042868265608460526450652060844051548064506520608565824051548082502150 box36653_13_gram441_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x504242604210428682656084605264506520608440515480 box36653_13_gram441_run8_eq (box36653_13_gram441_run16_eq))

def box36653_13_gram441 : Tree 11 := .close 20 0x50424260421042868265608460526450652060844051548064506520608565824051548082502150
private theorem box36653_13_gram441_checked : box36653_13_gram441.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram440_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram441_run (by decide +kernel)

private def box36653_13_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram440_right.bind (run row36653Orientation.signs 8 0xa0525310a28540813180825081502150))).map Grid.toRows)
private def box36653_13_gram442_run0 : Option (Grid 11) := box36653_13_gram442_run0Rows.map Grid.ofRows
private theorem box36653_13_gram442_run0_eq : (box36653_13_gram440_right.bind (run row36653Orientation.signs 8 0xa0525310a28540813180825081502150)) = box36653_13_gram442_run0 := by decide +kernel

private theorem box36653_13_gram442_run : box36653_13_gram440_right.bind (run row36653Orientation.signs 8 0xa0525310a28540813180825081502150) = box36653_13_gram442_run0 :=
  box36653_13_gram442_run0_eq

private def box36653_13_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram442_run0 0 0 5 8 (-26946558760065) false).map Grid.toRows)
private def box36653_13_gram442_left : Option (Grid 11) := box36653_13_gram442_leftRows.map Grid.ofRows
private theorem box36653_13_gram442_left_eq : splitChild? row36653Orientation.signs box36653_13_gram442_run0 0 0 5 8 (-26946558760065) false = box36653_13_gram442_left := by decide +kernel

private def box36653_13_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram442_run0 0 0 5 8 (-26946558760065) true).map Grid.toRows)
private def box36653_13_gram442_right : Option (Grid 11) := box36653_13_gram442_rightRows.map Grid.ofRows
private theorem box36653_13_gram442_right_eq : splitChild? row36653Orientation.signs box36653_13_gram442_run0 0 0 5 8 (-26946558760065) true = box36653_13_gram442_right := by decide +kernel

private def box36653_13_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram442_left.bind (run row36653Orientation.signs 8 0x4210428640868265608460526480652064204210428660846052405164a054806520a685a08560856582405154808250))).map Grid.toRows)
private def box36653_13_gram443_run0 : Option (Grid 11) := box36653_13_gram443_run0Rows.map Grid.ofRows
private theorem box36653_13_gram443_run0_eq : (box36653_13_gram442_left.bind (run row36653Orientation.signs 8 0x4210428640868265608460526480652064204210428660846052405164a054806520a685a08560856582405154808250)) = box36653_13_gram443_run0 := by decide +kernel

private def box36653_13_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram443_run0.bind (run row36653Orientation.signs 8 0x4210428640868265608460526480652064204210428660846052405164a05480))).map Grid.toRows)
private def box36653_13_gram443_run8 : Option (Grid 11) := box36653_13_gram443_run8Rows.map Grid.ofRows
private theorem box36653_13_gram443_run8_eq : (box36653_13_gram443_run0.bind (run row36653Orientation.signs 8 0x4210428640868265608460526480652064204210428660846052405164a05480)) = box36653_13_gram443_run8 := by decide +kernel

private def box36653_13_gram443_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram443_run8.bind (run row36653Orientation.signs 8 0x42104286408682656084605264806520))).map Grid.toRows)
private def box36653_13_gram443_run16 : Option (Grid 11) := box36653_13_gram443_run16Rows.map Grid.ofRows
private theorem box36653_13_gram443_run16_eq : (box36653_13_gram443_run8.bind (run row36653Orientation.signs 8 0x42104286408682656084605264806520)) = box36653_13_gram443_run16 := by decide +kernel

private theorem box36653_13_gram443_run : box36653_13_gram442_left.bind (run row36653Orientation.signs 24 0x4210428640868265608460526480652064204210428660846052405164a054806520a685a08560856582405154808250) = box36653_13_gram443_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x4210428640868265608460526480652064204210428660846052405164a054806520a685a08560856582405154808250 box36653_13_gram443_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x4210428640868265608460526480652064204210428660846052405164a05480 box36653_13_gram443_run8_eq (box36653_13_gram443_run16_eq))

def box36653_13_gram443 : Tree 11 := .close 24 0x4210428640868265608460526480652064204210428660846052405164a054806520a685a08560856582405154808250
private theorem box36653_13_gram443_checked : box36653_13_gram443.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram442_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram443_run (by decide +kernel)

private def box36653_13_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram442_right.bind (run row36653Orientation.signs 8 0x542054104286408664856084645360524051652054a84385608565825380))).map Grid.toRows)
private def box36653_13_gram444_run0 : Option (Grid 11) := box36653_13_gram444_run0Rows.map Grid.ofRows
private theorem box36653_13_gram444_run0_eq : (box36653_13_gram442_right.bind (run row36653Orientation.signs 8 0x542054104286408664856084645360524051652054a84385608565825380)) = box36653_13_gram444_run0 := by decide +kernel

private def box36653_13_gram444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram444_run0.bind (run row36653Orientation.signs 7 0x5420541042864086648560846453))).map Grid.toRows)
private def box36653_13_gram444_run8 : Option (Grid 11) := box36653_13_gram444_run8Rows.map Grid.ofRows
private theorem box36653_13_gram444_run8_eq : (box36653_13_gram444_run0.bind (run row36653Orientation.signs 7 0x5420541042864086648560846453)) = box36653_13_gram444_run8 := by decide +kernel

private theorem box36653_13_gram444_run : box36653_13_gram442_right.bind (run row36653Orientation.signs 15 0x542054104286408664856084645360524051652054a84385608565825380) = box36653_13_gram444_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x542054104286408664856084645360524051652054a84385608565825380 box36653_13_gram444_run0_eq (box36653_13_gram444_run8_eq)

def box36653_13_gram444 : Tree 11 := .close 15 0x542054104286408664856084645360524051652054a84385608565825380
private theorem box36653_13_gram444_checked : box36653_13_gram444.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram442_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram444_run (by decide +kernel)

def box36653_13_gram442 : Tree 11 := .split 8 0xa0525310a28540813180825081502150 5 8 (-26946558760065) box36653_13_gram443 box36653_13_gram444
private theorem box36653_13_gram442_checked : box36653_13_gram442.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram440_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram442_run box36653_13_gram442_left_eq box36653_13_gram442_right_eq box36653_13_gram443_checked box36653_13_gram444_checked

def box36653_13_gram440 : Tree 11 := .split 0 0x0 0 5 (175480232555112) box36653_13_gram441 box36653_13_gram442
private theorem box36653_13_gram440_checked : box36653_13_gram440.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram439_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram440_run box36653_13_gram440_left_eq box36653_13_gram440_right_eq box36653_13_gram441_checked box36653_13_gram442_checked

private theorem box36653_13_gram445_run : box36653_13_gram439_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram439_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram439_right

private def box36653_13_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram439_right 0 0 0 5 (175480232555112) false).map Grid.toRows)
private def box36653_13_gram445_left : Option (Grid 11) := box36653_13_gram445_leftRows.map Grid.ofRows
private theorem box36653_13_gram445_left_eq : splitChild? row36653Orientation.signs box36653_13_gram439_right 0 0 0 5 (175480232555112) false = box36653_13_gram445_left := by decide +kernel

private def box36653_13_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram439_right 0 0 0 5 (175480232555112) true).map Grid.toRows)
private def box36653_13_gram445_right : Option (Grid 11) := box36653_13_gram445_rightRows.map Grid.ofRows
private theorem box36653_13_gram445_right_eq : splitChild? row36653Orientation.signs box36653_13_gram439_right 0 0 0 5 (175480232555112) true = box36653_13_gram445_right := by decide +kernel

private def box36653_13_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram445_left.bind (run row36653Orientation.signs 8 0x64a0a083a3404380a0524251405154805310a285405154803180825081502150))).map Grid.toRows)
private def box36653_13_gram446_run0 : Option (Grid 11) := box36653_13_gram446_run0Rows.map Grid.ofRows
private theorem box36653_13_gram446_run0_eq : (box36653_13_gram445_left.bind (run row36653Orientation.signs 8 0x64a0a083a3404380a0524251405154805310a285405154803180825081502150)) = box36653_13_gram446_run0 := by decide +kernel

private def box36653_13_gram446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram446_run0.bind (run row36653Orientation.signs 8 0x64a0a083a3404380a052425140515480))).map Grid.toRows)
private def box36653_13_gram446_run8 : Option (Grid 11) := box36653_13_gram446_run8Rows.map Grid.ofRows
private theorem box36653_13_gram446_run8_eq : (box36653_13_gram446_run0.bind (run row36653Orientation.signs 8 0x64a0a083a3404380a052425140515480)) = box36653_13_gram446_run8 := by decide +kernel

private theorem box36653_13_gram446_run : box36653_13_gram445_left.bind (run row36653Orientation.signs 16 0x64a0a083a3404380a0524251405154805310a285405154803180825081502150) = box36653_13_gram446_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x64a0a083a3404380a0524251405154805310a285405154803180825081502150 box36653_13_gram446_run0_eq (box36653_13_gram446_run8_eq)

private def box36653_13_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram446_run8 0 0 5 8 (-26946558760065) false).map Grid.toRows)
private def box36653_13_gram446_left : Option (Grid 11) := box36653_13_gram446_leftRows.map Grid.ofRows
private theorem box36653_13_gram446_left_eq : splitChild? row36653Orientation.signs box36653_13_gram446_run8 0 0 5 8 (-26946558760065) false = box36653_13_gram446_left := by decide +kernel

private def box36653_13_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram446_run8 0 0 5 8 (-26946558760065) true).map Grid.toRows)
private def box36653_13_gram446_right : Option (Grid 11) := box36653_13_gram446_rightRows.map Grid.ofRows
private theorem box36653_13_gram446_right_eq : splitChild? row36653Orientation.signs box36653_13_gram446_run8 0 0 5 8 (-26946558760065) true = box36653_13_gram446_right := by decide +kernel

private def box36653_13_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram446_left.bind (run row36653Orientation.signs 6 0x53a8a340a05254a1a285a185))).map Grid.toRows)
private def box36653_13_gram447_run0 : Option (Grid 11) := box36653_13_gram447_run0Rows.map Grid.ofRows
private theorem box36653_13_gram447_run0_eq : (box36653_13_gram446_left.bind (run row36653Orientation.signs 6 0x53a8a340a05254a1a285a185)) = box36653_13_gram447_run0 := by decide +kernel

private theorem box36653_13_gram447_run : box36653_13_gram446_left.bind (run row36653Orientation.signs 6 0x53a8a340a05254a1a285a185) = box36653_13_gram447_run0 :=
  box36653_13_gram447_run0_eq

private def box36653_13_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram447_run0 0 0 0 8 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram447_left : Option (Grid 11) := box36653_13_gram447_leftRows.map Grid.ofRows
private theorem box36653_13_gram447_left_eq : splitChild? row36653Orientation.signs box36653_13_gram447_run0 0 0 0 8 (76457783358413) false = box36653_13_gram447_left := by decide +kernel

private def box36653_13_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram447_run0 0 0 0 8 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram447_right : Option (Grid 11) := box36653_13_gram447_rightRows.map Grid.ofRows
private theorem box36653_13_gram447_right_eq : splitChild? row36653Orientation.signs box36653_13_gram447_run0 0 0 0 8 (76457783358413) true = box36653_13_gram447_right := by decide +kernel

private def box36653_13_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram447_left.bind (run row36653Orientation.signs 8 0x542042868265654365324380324042866453658240515480538043808250))).map Grid.toRows)
private def box36653_13_gram448_run0 : Option (Grid 11) := box36653_13_gram448_run0Rows.map Grid.ofRows
private theorem box36653_13_gram448_run0_eq : (box36653_13_gram447_left.bind (run row36653Orientation.signs 8 0x542042868265654365324380324042866453658240515480538043808250)) = box36653_13_gram448_run0 := by decide +kernel

private def box36653_13_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram448_run0.bind (run row36653Orientation.signs 7 0x5420428682656543653243803240))).map Grid.toRows)
private def box36653_13_gram448_run8 : Option (Grid 11) := box36653_13_gram448_run8Rows.map Grid.ofRows
private theorem box36653_13_gram448_run8_eq : (box36653_13_gram448_run0.bind (run row36653Orientation.signs 7 0x5420428682656543653243803240)) = box36653_13_gram448_run8 := by decide +kernel

private theorem box36653_13_gram448_run : box36653_13_gram447_left.bind (run row36653Orientation.signs 15 0x542042868265654365324380324042866453658240515480538043808250) = box36653_13_gram448_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x542042868265654365324380324042866453658240515480538043808250 box36653_13_gram448_run0_eq (box36653_13_gram448_run8_eq)

def box36653_13_gram448 : Tree 11 := .close 15 0x542042868265654365324380324042866453658240515480538043808250
private theorem box36653_13_gram448_checked : box36653_13_gram448.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram447_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram448_run (by decide +kernel)

private def box36653_13_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram447_right.bind (run row36653Orientation.signs 8 0x4086648560845463406364536052653232404286645382536543658240515480538043808250))).map Grid.toRows)
private def box36653_13_gram449_run0 : Option (Grid 11) := box36653_13_gram449_run0Rows.map Grid.ofRows
private theorem box36653_13_gram449_run0_eq : (box36653_13_gram447_right.bind (run row36653Orientation.signs 8 0x4086648560845463406364536052653232404286645382536543658240515480538043808250)) = box36653_13_gram449_run0 := by decide +kernel

private def box36653_13_gram449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram449_run0.bind (run row36653Orientation.signs 8 0x40866485608454634063645360526532324042866453))).map Grid.toRows)
private def box36653_13_gram449_run8 : Option (Grid 11) := box36653_13_gram449_run8Rows.map Grid.ofRows
private theorem box36653_13_gram449_run8_eq : (box36653_13_gram449_run0.bind (run row36653Orientation.signs 8 0x40866485608454634063645360526532324042866453)) = box36653_13_gram449_run8 := by decide +kernel

private def box36653_13_gram449_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram449_run8.bind (run row36653Orientation.signs 3 0x408664856084))).map Grid.toRows)
private def box36653_13_gram449_run16 : Option (Grid 11) := box36653_13_gram449_run16Rows.map Grid.ofRows
private theorem box36653_13_gram449_run16_eq : (box36653_13_gram449_run8.bind (run row36653Orientation.signs 3 0x408664856084)) = box36653_13_gram449_run16 := by decide +kernel

private theorem box36653_13_gram449_run : box36653_13_gram447_right.bind (run row36653Orientation.signs 19 0x4086648560845463406364536052653232404286645382536543658240515480538043808250) = box36653_13_gram449_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4086648560845463406364536052653232404286645382536543658240515480538043808250 box36653_13_gram449_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x40866485608454634063645360526532324042866453 box36653_13_gram449_run8_eq (box36653_13_gram449_run16_eq))

def box36653_13_gram449 : Tree 11 := .close 19 0x4086648560845463406364536052653232404286645382536543658240515480538043808250
private theorem box36653_13_gram449_checked : box36653_13_gram449.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram447_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram449_run (by decide +kernel)

def box36653_13_gram447 : Tree 11 := .split 6 0x53a8a340a05254a1a285a185 0 8 (76457783358413) box36653_13_gram448 box36653_13_gram449
private theorem box36653_13_gram447_checked : box36653_13_gram447.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram446_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram447_run box36653_13_gram447_left_eq box36653_13_gram447_right_eq box36653_13_gram448_checked box36653_13_gram449_checked

private def box36653_13_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram446_right.bind (run row36653Orientation.signs 8 0x50424051542042636432438042503240428682a543854051548053808250))).map Grid.toRows)
private def box36653_13_gram450_run0 : Option (Grid 11) := box36653_13_gram450_run0Rows.map Grid.ofRows
private theorem box36653_13_gram450_run0_eq : (box36653_13_gram446_right.bind (run row36653Orientation.signs 8 0x50424051542042636432438042503240428682a543854051548053808250)) = box36653_13_gram450_run0 := by decide +kernel

private def box36653_13_gram450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram450_run0.bind (run row36653Orientation.signs 7 0x5042405154204263643243804250))).map Grid.toRows)
private def box36653_13_gram450_run8 : Option (Grid 11) := box36653_13_gram450_run8Rows.map Grid.ofRows
private theorem box36653_13_gram450_run8_eq : (box36653_13_gram450_run0.bind (run row36653Orientation.signs 7 0x5042405154204263643243804250)) = box36653_13_gram450_run8 := by decide +kernel

private theorem box36653_13_gram450_run : box36653_13_gram446_right.bind (run row36653Orientation.signs 15 0x50424051542042636432438042503240428682a543854051548053808250) = box36653_13_gram450_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x50424051542042636432438042503240428682a543854051548053808250 box36653_13_gram450_run0_eq (box36653_13_gram450_run8_eq)

def box36653_13_gram450 : Tree 11 := .close 15 0x50424051542042636432438042503240428682a543854051548053808250
private theorem box36653_13_gram450_checked : box36653_13_gram450.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram446_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram450_run (by decide +kernel)

def box36653_13_gram446 : Tree 11 := .split 16 0x64a0a083a3404380a0524251405154805310a285405154803180825081502150 5 8 (-26946558760065) box36653_13_gram447 box36653_13_gram450
private theorem box36653_13_gram446_checked : box36653_13_gram446.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram445_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram446_run box36653_13_gram446_left_eq box36653_13_gram446_right_eq box36653_13_gram447_checked box36653_13_gram450_checked

private def box36653_13_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram445_right.bind (run row36653Orientation.signs 4 0x5310318081502150))).map Grid.toRows)
private def box36653_13_gram451_run0 : Option (Grid 11) := box36653_13_gram451_run0Rows.map Grid.ofRows
private theorem box36653_13_gram451_run0_eq : (box36653_13_gram445_right.bind (run row36653Orientation.signs 4 0x5310318081502150)) = box36653_13_gram451_run0 := by decide +kernel

private theorem box36653_13_gram451_run : box36653_13_gram445_right.bind (run row36653Orientation.signs 4 0x5310318081502150) = box36653_13_gram451_run0 :=
  box36653_13_gram451_run0_eq

private def box36653_13_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram451_run0 0 0 5 8 (-26946558760065) false).map Grid.toRows)
private def box36653_13_gram451_left : Option (Grid 11) := box36653_13_gram451_leftRows.map Grid.ofRows
private theorem box36653_13_gram451_left_eq : splitChild? row36653Orientation.signs box36653_13_gram451_run0 0 0 5 8 (-26946558760065) false = box36653_13_gram451_left := by decide +kernel

private def box36653_13_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram451_run0 0 0 5 8 (-26946558760065) true).map Grid.toRows)
private def box36653_13_gram451_right : Option (Grid 11) := box36653_13_gram451_rightRows.map Grid.ofRows
private theorem box36653_13_gram451_right_eq : splitChild? row36653Orientation.signs box36653_13_gram451_run0 0 0 5 8 (-26946558760065) true = box36653_13_gram451_right := by decide +kernel

private theorem box36653_13_gram452_run : box36653_13_gram451_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram451_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram451_left

private def box36653_13_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram451_left 0 0 0 8 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram452_left : Option (Grid 11) := box36653_13_gram452_leftRows.map Grid.ofRows
private theorem box36653_13_gram452_left_eq : splitChild? row36653Orientation.signs box36653_13_gram451_left 0 0 0 8 (76457783358413) false = box36653_13_gram452_left := by decide +kernel

private def box36653_13_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram451_left 0 0 0 8 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram452_right : Option (Grid 11) := box36653_13_gram452_rightRows.map Grid.ofRows
private theorem box36653_13_gram452_right_eq : splitChild? row36653Orientation.signs box36653_13_gram451_left 0 0 0 8 (76457783358413) true = box36653_13_gram452_right := by decide +kernel

private def box36653_13_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram452_left.bind (run row36653Orientation.signs 8 0x504154204263405132405420426364533240652042866084645340515480438040515480658242514051548053808250))).map Grid.toRows)
private def box36653_13_gram453_run0 : Option (Grid 11) := box36653_13_gram453_run0Rows.map Grid.ofRows
private theorem box36653_13_gram453_run0_eq : (box36653_13_gram452_left.bind (run row36653Orientation.signs 8 0x504154204263405132405420426364533240652042866084645340515480438040515480658242514051548053808250)) = box36653_13_gram453_run0 := by decide +kernel

private def box36653_13_gram453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram453_run0.bind (run row36653Orientation.signs 8 0x5041542042634051324054204263645332406520428660846453405154804380))).map Grid.toRows)
private def box36653_13_gram453_run8 : Option (Grid 11) := box36653_13_gram453_run8Rows.map Grid.ofRows
private theorem box36653_13_gram453_run8_eq : (box36653_13_gram453_run0.bind (run row36653Orientation.signs 8 0x5041542042634051324054204263645332406520428660846453405154804380)) = box36653_13_gram453_run8 := by decide +kernel

private def box36653_13_gram453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram453_run8.bind (run row36653Orientation.signs 8 0x50415420426340513240542042636453))).map Grid.toRows)
private def box36653_13_gram453_run16 : Option (Grid 11) := box36653_13_gram453_run16Rows.map Grid.ofRows
private theorem box36653_13_gram453_run16_eq : (box36653_13_gram453_run8.bind (run row36653Orientation.signs 8 0x50415420426340513240542042636453)) = box36653_13_gram453_run16 := by decide +kernel

private theorem box36653_13_gram453_run : box36653_13_gram452_left.bind (run row36653Orientation.signs 24 0x504154204263405132405420426364533240652042866084645340515480438040515480658242514051548053808250) = box36653_13_gram453_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x504154204263405132405420426364533240652042866084645340515480438040515480658242514051548053808250 box36653_13_gram453_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x5041542042634051324054204263645332406520428660846453405154804380 box36653_13_gram453_run8_eq (box36653_13_gram453_run16_eq))

def box36653_13_gram453 : Tree 11 := .close 24 0x504154204263405132405420426364533240652042866084645340515480438040515480658242514051548053808250
private theorem box36653_13_gram453_checked : box36653_13_gram453.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram452_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram453_run (by decide +kernel)

private def box36653_13_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram452_right.bind (run row36653Orientation.signs 2 0x54a1a185))).map Grid.toRows)
private def box36653_13_gram454_run0 : Option (Grid 11) := box36653_13_gram454_run0Rows.map Grid.ofRows
private theorem box36653_13_gram454_run0_eq : (box36653_13_gram452_right.bind (run row36653Orientation.signs 2 0x54a1a185)) = box36653_13_gram454_run0 := by decide +kernel

private theorem box36653_13_gram454_run : box36653_13_gram452_right.bind (run row36653Orientation.signs 2 0x54a1a185) = box36653_13_gram454_run0 :=
  box36653_13_gram454_run0_eq

private def box36653_13_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram454_run0 0 0 0 5 (187858038704699) false).map Grid.toRows)
private def box36653_13_gram454_left : Option (Grid 11) := box36653_13_gram454_leftRows.map Grid.ofRows
private theorem box36653_13_gram454_left_eq : splitChild? row36653Orientation.signs box36653_13_gram454_run0 0 0 0 5 (187858038704699) false = box36653_13_gram454_left := by decide +kernel

private def box36653_13_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram454_run0 0 0 0 5 (187858038704699) true).map Grid.toRows)
private def box36653_13_gram454_right : Option (Grid 11) := box36653_13_gram454_rightRows.map Grid.ofRows
private theorem box36653_13_gram454_right_eq : splitChild? row36653Orientation.signs box36653_13_gram454_run0 0 0 0 5 (187858038704699) true = box36653_13_gram454_right := by decide +kernel

private def box36653_13_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram454_left.bind (run row36653Orientation.signs 8 0x63213240612042866184604331426432425140514380324054204286645340514380542042104286645354a14051548043805310a1856582408153803180825081502150))).map Grid.toRows)
private def box36653_13_gram455_run0 : Option (Grid 11) := box36653_13_gram455_run0Rows.map Grid.ofRows
private theorem box36653_13_gram455_run0_eq : (box36653_13_gram454_left.bind (run row36653Orientation.signs 8 0x63213240612042866184604331426432425140514380324054204286645340514380542042104286645354a14051548043805310a1856582408153803180825081502150)) = box36653_13_gram455_run0 := by decide +kernel

private def box36653_13_gram455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram455_run0.bind (run row36653Orientation.signs 8 0x63213240612042866184604331426432425140514380324054204286645340514380542042104286645354a14051548043805310))).map Grid.toRows)
private def box36653_13_gram455_run8 : Option (Grid 11) := box36653_13_gram455_run8Rows.map Grid.ofRows
private theorem box36653_13_gram455_run8_eq : (box36653_13_gram455_run0.bind (run row36653Orientation.signs 8 0x63213240612042866184604331426432425140514380324054204286645340514380542042104286645354a14051548043805310)) = box36653_13_gram455_run8 := by decide +kernel

private def box36653_13_gram455_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram455_run8.bind (run row36653Orientation.signs 8 0x632132406120428661846043314264324251405143803240542042866453405143805420))).map Grid.toRows)
private def box36653_13_gram455_run16 : Option (Grid 11) := box36653_13_gram455_run16Rows.map Grid.ofRows
private theorem box36653_13_gram455_run16_eq : (box36653_13_gram455_run8.bind (run row36653Orientation.signs 8 0x632132406120428661846043314264324251405143803240542042866453405143805420)) = box36653_13_gram455_run16 := by decide +kernel

private def box36653_13_gram455_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram455_run16.bind (run row36653Orientation.signs 8 0x6321324061204286618460433142643242514051))).map Grid.toRows)
private def box36653_13_gram455_run24 : Option (Grid 11) := box36653_13_gram455_run24Rows.map Grid.ofRows
private theorem box36653_13_gram455_run24_eq : (box36653_13_gram455_run16.bind (run row36653Orientation.signs 8 0x6321324061204286618460433142643242514051)) = box36653_13_gram455_run24 := by decide +kernel

private def box36653_13_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram455_run24.bind (run row36653Orientation.signs 2 0x63213240))).map Grid.toRows)
private def box36653_13_gram455_run32 : Option (Grid 11) := box36653_13_gram455_run32Rows.map Grid.ofRows
private theorem box36653_13_gram455_run32_eq : (box36653_13_gram455_run24.bind (run row36653Orientation.signs 2 0x63213240)) = box36653_13_gram455_run32 := by decide +kernel

private theorem box36653_13_gram455_run : box36653_13_gram454_left.bind (run row36653Orientation.signs 34 0x63213240612042866184604331426432425140514380324054204286645340514380542042104286645354a14051548043805310a1856582408153803180825081502150) = box36653_13_gram455_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x63213240612042866184604331426432425140514380324054204286645340514380542042104286645354a14051548043805310a1856582408153803180825081502150 box36653_13_gram455_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x63213240612042866184604331426432425140514380324054204286645340514380542042104286645354a14051548043805310 box36653_13_gram455_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x632132406120428661846043314264324251405143803240542042866453405143805420 box36653_13_gram455_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x6321324061204286618460433142643242514051 box36653_13_gram455_run24_eq (box36653_13_gram455_run32_eq))))

def box36653_13_gram455 : Tree 11 := .close 34 0x63213240612042866184604331426432425140514380324054204286645340514380542042104286645354a14051548043805310a1856582408153803180825081502150
private theorem box36653_13_gram455_checked : box36653_13_gram455.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram454_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram455_run (by decide +kernel)

private def box36653_13_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram454_right.bind (run row36653Orientation.signs 4 0x4081425181502150))).map Grid.toRows)
private def box36653_13_gram456_run0 : Option (Grid 11) := box36653_13_gram456_run0Rows.map Grid.ofRows
private theorem box36653_13_gram456_run0_eq : (box36653_13_gram454_right.bind (run row36653Orientation.signs 4 0x4081425181502150)) = box36653_13_gram456_run0 := by decide +kernel

private theorem box36653_13_gram456_run : box36653_13_gram454_right.bind (run row36653Orientation.signs 4 0x4081425181502150) = box36653_13_gram456_run0 :=
  box36653_13_gram456_run0_eq

private def box36653_13_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram456_run0 0 0 0 8 (88835589508000) false).map Grid.toRows)
private def box36653_13_gram456_left : Option (Grid 11) := box36653_13_gram456_leftRows.map Grid.ofRows
private theorem box36653_13_gram456_left_eq : splitChild? row36653Orientation.signs box36653_13_gram456_run0 0 0 0 8 (88835589508000) false = box36653_13_gram456_left := by decide +kernel

private def box36653_13_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram456_run0 0 0 0 8 (88835589508000) true).map Grid.toRows)
private def box36653_13_gram456_right : Option (Grid 11) := box36653_13_gram456_rightRows.map Grid.ofRows
private theorem box36653_13_gram456_right_eq : splitChild? row36653Orientation.signs box36653_13_gram456_run0 0 0 0 8 (88835589508000) true = box36653_13_gram456_right := by decide +kernel

private def box36653_13_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram456_left.bind (run row36653Orientation.signs 8 0x32613241423143214380324061204286618464536582405154805380438031808250))).map Grid.toRows)
private def box36653_13_gram457_run0 : Option (Grid 11) := box36653_13_gram457_run0Rows.map Grid.ofRows
private theorem box36653_13_gram457_run0_eq : (box36653_13_gram456_left.bind (run row36653Orientation.signs 8 0x32613241423143214380324061204286618464536582405154805380438031808250)) = box36653_13_gram457_run0 := by decide +kernel

private def box36653_13_gram457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram457_run0.bind (run row36653Orientation.signs 8 0x326132414231432143803240612042866184))).map Grid.toRows)
private def box36653_13_gram457_run8 : Option (Grid 11) := box36653_13_gram457_run8Rows.map Grid.ofRows
private theorem box36653_13_gram457_run8_eq : (box36653_13_gram457_run0.bind (run row36653Orientation.signs 8 0x326132414231432143803240612042866184)) = box36653_13_gram457_run8 := by decide +kernel

private def box36653_13_gram457_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram457_run8.bind (run row36653Orientation.signs 1 0x3261))).map Grid.toRows)
private def box36653_13_gram457_run16 : Option (Grid 11) := box36653_13_gram457_run16Rows.map Grid.ofRows
private theorem box36653_13_gram457_run16_eq : (box36653_13_gram457_run8.bind (run row36653Orientation.signs 1 0x3261)) = box36653_13_gram457_run16 := by decide +kernel

private theorem box36653_13_gram457_run : box36653_13_gram456_left.bind (run row36653Orientation.signs 17 0x32613241423143214380324061204286618464536582405154805380438031808250) = box36653_13_gram457_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x32613241423143214380324061204286618464536582405154805380438031808250 box36653_13_gram457_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x326132414231432143803240612042866184 box36653_13_gram457_run8_eq (box36653_13_gram457_run16_eq))

def box36653_13_gram457 : Tree 11 := .close 17 0x32613241423143214380324061204286618464536582405154805380438031808250
private theorem box36653_13_gram457_checked : box36653_13_gram457.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram456_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram457_run (by decide +kernel)

private def box36653_13_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram456_right.bind (run row36653Orientation.signs 8 0x4063438264326032405182413241423143803240542032104286546364536582408153804380318082508150))).map Grid.toRows)
private def box36653_13_gram458_run0 : Option (Grid 11) := box36653_13_gram458_run0Rows.map Grid.ofRows
private theorem box36653_13_gram458_run0_eq : (box36653_13_gram456_right.bind (run row36653Orientation.signs 8 0x4063438264326032405182413241423143803240542032104286546364536582408153804380318082508150)) = box36653_13_gram458_run0 := by decide +kernel

private def box36653_13_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram458_run0.bind (run row36653Orientation.signs 8 0x40634382643260324051824132414231438032405420321042865463))).map Grid.toRows)
private def box36653_13_gram458_run8 : Option (Grid 11) := box36653_13_gram458_run8Rows.map Grid.ofRows
private theorem box36653_13_gram458_run8_eq : (box36653_13_gram458_run0.bind (run row36653Orientation.signs 8 0x40634382643260324051824132414231438032405420321042865463)) = box36653_13_gram458_run8 := by decide +kernel

private def box36653_13_gram458_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram458_run8.bind (run row36653Orientation.signs 6 0x406343826432603240518241))).map Grid.toRows)
private def box36653_13_gram458_run16 : Option (Grid 11) := box36653_13_gram458_run16Rows.map Grid.ofRows
private theorem box36653_13_gram458_run16_eq : (box36653_13_gram458_run8.bind (run row36653Orientation.signs 6 0x406343826432603240518241)) = box36653_13_gram458_run16 := by decide +kernel

private theorem box36653_13_gram458_run : box36653_13_gram456_right.bind (run row36653Orientation.signs 22 0x4063438264326032405182413241423143803240542032104286546364536582408153804380318082508150) = box36653_13_gram458_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x4063438264326032405182413241423143803240542032104286546364536582408153804380318082508150 box36653_13_gram458_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x40634382643260324051824132414231438032405420321042865463 box36653_13_gram458_run8_eq (box36653_13_gram458_run16_eq))

def box36653_13_gram458 : Tree 11 := .close 22 0x4063438264326032405182413241423143803240542032104286546364536582408153804380318082508150
private theorem box36653_13_gram458_checked : box36653_13_gram458.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram456_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram458_run (by decide +kernel)

def box36653_13_gram456 : Tree 11 := .split 4 0x4081425181502150 0 8 (88835589508000) box36653_13_gram457 box36653_13_gram458
private theorem box36653_13_gram456_checked : box36653_13_gram456.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram454_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram456_run box36653_13_gram456_left_eq box36653_13_gram456_right_eq box36653_13_gram457_checked box36653_13_gram458_checked

def box36653_13_gram454 : Tree 11 := .split 2 0x54a1a185 0 5 (187858038704699) box36653_13_gram455 box36653_13_gram456
private theorem box36653_13_gram454_checked : box36653_13_gram454.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram452_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram454_run box36653_13_gram454_left_eq box36653_13_gram454_right_eq box36653_13_gram455_checked box36653_13_gram456_checked

def box36653_13_gram452 : Tree 11 := .split 0 0x0 0 8 (76457783358413) box36653_13_gram453 box36653_13_gram454
private theorem box36653_13_gram452_checked : box36653_13_gram452.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram451_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram452_run box36653_13_gram452_left_eq box36653_13_gram452_right_eq box36653_13_gram453_checked box36653_13_gram454_checked

private def box36653_13_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram451_right.bind (run row36653Orientation.signs 8 0x40866485604360526532405153403240542042866584643232404210428664a043806582a05254a1405154a882a5a685a285a185a0858250))).map Grid.toRows)
private def box36653_13_gram459_run0 : Option (Grid 11) := box36653_13_gram459_run0Rows.map Grid.ofRows
private theorem box36653_13_gram459_run0_eq : (box36653_13_gram451_right.bind (run row36653Orientation.signs 8 0x40866485604360526532405153403240542042866584643232404210428664a043806582a05254a1405154a882a5a685a285a185a0858250)) = box36653_13_gram459_run0 := by decide +kernel

private def box36653_13_gram459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram459_run0.bind (run row36653Orientation.signs 8 0x40866485604360526532405153403240542042866584643232404210428664a043806582a05254a1))).map Grid.toRows)
private def box36653_13_gram459_run8 : Option (Grid 11) := box36653_13_gram459_run8Rows.map Grid.ofRows
private theorem box36653_13_gram459_run8_eq : (box36653_13_gram459_run0.bind (run row36653Orientation.signs 8 0x40866485604360526532405153403240542042866584643232404210428664a043806582a05254a1)) = box36653_13_gram459_run8 := by decide +kernel

private def box36653_13_gram459_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram459_run8.bind (run row36653Orientation.signs 8 0x408664856043605265324051534032405420428665846432))).map Grid.toRows)
private def box36653_13_gram459_run16 : Option (Grid 11) := box36653_13_gram459_run16Rows.map Grid.ofRows
private theorem box36653_13_gram459_run16_eq : (box36653_13_gram459_run8.bind (run row36653Orientation.signs 8 0x408664856043605265324051534032405420428665846432)) = box36653_13_gram459_run16 := by decide +kernel

private def box36653_13_gram459_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram459_run16.bind (run row36653Orientation.signs 4 0x4086648560436052))).map Grid.toRows)
private def box36653_13_gram459_run24 : Option (Grid 11) := box36653_13_gram459_run24Rows.map Grid.ofRows
private theorem box36653_13_gram459_run24_eq : (box36653_13_gram459_run16.bind (run row36653Orientation.signs 4 0x4086648560436052)) = box36653_13_gram459_run24 := by decide +kernel

private theorem box36653_13_gram459_run : box36653_13_gram451_right.bind (run row36653Orientation.signs 28 0x40866485604360526532405153403240542042866584643232404210428664a043806582a05254a1405154a882a5a685a285a185a0858250) = box36653_13_gram459_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x40866485604360526532405153403240542042866584643232404210428664a043806582a05254a1405154a882a5a685a285a185a0858250 box36653_13_gram459_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x40866485604360526532405153403240542042866584643232404210428664a043806582a05254a1 box36653_13_gram459_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x408664856043605265324051534032405420428665846432 box36653_13_gram459_run16_eq (box36653_13_gram459_run24_eq)))

def box36653_13_gram459 : Tree 11 := .close 28 0x40866485604360526532405153403240542042866584643232404210428664a043806582a05254a1405154a882a5a685a285a185a0858250
private theorem box36653_13_gram459_checked : box36653_13_gram459.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram451_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram459_run (by decide +kernel)

def box36653_13_gram451 : Tree 11 := .split 4 0x5310318081502150 5 8 (-26946558760065) box36653_13_gram452 box36653_13_gram459
private theorem box36653_13_gram451_checked : box36653_13_gram451.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram445_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram451_run box36653_13_gram451_left_eq box36653_13_gram451_right_eq box36653_13_gram452_checked box36653_13_gram459_checked

def box36653_13_gram445 : Tree 11 := .split 0 0x0 0 5 (175480232555112) box36653_13_gram446 box36653_13_gram451
private theorem box36653_13_gram445_checked : box36653_13_gram445.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram439_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram445_run box36653_13_gram445_left_eq box36653_13_gram445_right_eq box36653_13_gram446_checked box36653_13_gram451_checked

def box36653_13_gram439 : Tree 11 := .split 0 0x0 0 8 (51702171059239) box36653_13_gram440 box36653_13_gram445
theorem box36653_13_gram439_checked : box36653_13_gram439.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram365_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram439_run box36653_13_gram439_left_eq box36653_13_gram439_right_eq box36653_13_gram440_checked box36653_13_gram445_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

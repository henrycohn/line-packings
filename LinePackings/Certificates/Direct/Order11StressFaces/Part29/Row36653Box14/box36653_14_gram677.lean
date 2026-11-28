module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

/-! # Gram checks for row 36653 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_14_gram677_run : box36653_14_gram631_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram631_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram631_right

private def box36653_14_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram631_right 0 0 0 5 (176009099206376) false).map Grid.toRows)
private def box36653_14_gram677_left : Option (Grid 11) := box36653_14_gram677_leftRows.map Grid.ofRows
private theorem box36653_14_gram677_left_eq : splitChild? row36653Orientation.signs box36653_14_gram631_right 0 0 0 5 (176009099206376) false = box36653_14_gram677_left := by decide +kernel

private def box36653_14_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram631_right 0 0 0 5 (176009099206376) true).map Grid.toRows)
private def box36653_14_gram677_right : Option (Grid 11) := box36653_14_gram677_rightRows.map Grid.ofRows
private theorem box36653_14_gram677_right_eq : splitChild? row36653Orientation.signs box36653_14_gram631_right 0 0 0 5 (176009099206376) true = box36653_14_gram677_right := by decide +kernel

private def box36653_14_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram677_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram678_run0 : Option (Grid 11) := box36653_14_gram678_run0Rows.map Grid.ofRows
private theorem box36653_14_gram678_run0_eq : (box36653_14_gram677_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram678_run0 := by decide +kernel

private theorem box36653_14_gram678_run : box36653_14_gram677_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram678_run0 :=
  box36653_14_gram678_run0_eq

private def box36653_14_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram678_run0 0 0 0 8 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram678_left : Option (Grid 11) := box36653_14_gram678_leftRows.map Grid.ofRows
private theorem box36653_14_gram678_left_eq : splitChild? row36653Orientation.signs box36653_14_gram678_run0 0 0 0 8 (126695877778564) false = box36653_14_gram678_left := by decide +kernel

private def box36653_14_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram678_run0 0 0 0 8 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram678_right : Option (Grid 11) := box36653_14_gram678_rightRows.map Grid.ofRows
private theorem box36653_14_gram678_right_eq : splitChild? row36653Orientation.signs box36653_14_gram678_run0 0 0 0 8 (126695877778564) true = box36653_14_gram678_right := by decide +kernel

private def box36653_14_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram678_left.bind (run row36653Orientation.signs 4 0x5310438031808150))).map Grid.toRows)
private def box36653_14_gram679_run0 : Option (Grid 11) := box36653_14_gram679_run0Rows.map Grid.ofRows
private theorem box36653_14_gram679_run0_eq : (box36653_14_gram678_left.bind (run row36653Orientation.signs 4 0x5310438031808150)) = box36653_14_gram679_run0 := by decide +kernel

private theorem box36653_14_gram679_run : box36653_14_gram678_left.bind (run row36653Orientation.signs 4 0x5310438031808150) = box36653_14_gram679_run0 :=
  box36653_14_gram679_run0_eq

private def box36653_14_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram679_run0 0 0 5 8 (-28069434922940) false).map Grid.toRows)
private def box36653_14_gram679_left : Option (Grid 11) := box36653_14_gram679_leftRows.map Grid.ofRows
private theorem box36653_14_gram679_left_eq : splitChild? row36653Orientation.signs box36653_14_gram679_run0 0 0 5 8 (-28069434922940) false = box36653_14_gram679_left := by decide +kernel

private def box36653_14_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram679_run0 0 0 5 8 (-28069434922940) true).map Grid.toRows)
private def box36653_14_gram679_right : Option (Grid 11) := box36653_14_gram679_rightRows.map Grid.ofRows
private theorem box36653_14_gram679_right_eq : splitChild? row36653Orientation.signs box36653_14_gram679_run0 0 0 5 8 (-28069434922940) true = box36653_14_gram679_right := by decide +kernel

private def box36653_14_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram679_left.bind (run row36653Orientation.signs 8 0x53a8a384438553a8a384425154a1a285a18553808250))).map Grid.toRows)
private def box36653_14_gram680_run0 : Option (Grid 11) := box36653_14_gram680_run0Rows.map Grid.ofRows
private theorem box36653_14_gram680_run0_eq : (box36653_14_gram679_left.bind (run row36653Orientation.signs 8 0x53a8a384438553a8a384425154a1a285a18553808250)) = box36653_14_gram680_run0 := by decide +kernel

private def box36653_14_gram680_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram680_run0.bind (run row36653Orientation.signs 3 0x53a8a3844385))).map Grid.toRows)
private def box36653_14_gram680_run8 : Option (Grid 11) := box36653_14_gram680_run8Rows.map Grid.ofRows
private theorem box36653_14_gram680_run8_eq : (box36653_14_gram680_run0.bind (run row36653Orientation.signs 3 0x53a8a3844385)) = box36653_14_gram680_run8 := by decide +kernel

private theorem box36653_14_gram680_run : box36653_14_gram679_left.bind (run row36653Orientation.signs 11 0x53a8a384438553a8a384425154a1a285a18553808250) = box36653_14_gram680_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x53a8a384438553a8a384425154a1a285a18553808250 box36653_14_gram680_run0_eq (box36653_14_gram680_run8_eq)

private def box36653_14_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram680_run8 0 0 0 5 (163680793849423) false).map Grid.toRows)
private def box36653_14_gram680_left : Option (Grid 11) := box36653_14_gram680_leftRows.map Grid.ofRows
private theorem box36653_14_gram680_left_eq : splitChild? row36653Orientation.signs box36653_14_gram680_run8 0 0 0 5 (163680793849423) false = box36653_14_gram680_left := by decide +kernel

private def box36653_14_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram680_run8 0 0 0 5 (163680793849423) true).map Grid.toRows)
private def box36653_14_gram680_right : Option (Grid 11) := box36653_14_gram680_rightRows.map Grid.ofRows
private theorem box36653_14_gram680_right_eq : splitChild? row36653Orientation.signs box36653_14_gram680_run8 0 0 0 5 (163680793849423) true = box36653_14_gram680_right := by decide +kernel

private def box36653_14_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram680_left.bind (run row36653Orientation.signs 8 0x403240a1324142313180a1508150428680a5a0836453658282414231a34053a842864385a0856453a05254a1a340321053a8a3854385a285a1856582a052408153803180825081502150))).map Grid.toRows)
private def box36653_14_gram681_run0 : Option (Grid 11) := box36653_14_gram681_run0Rows.map Grid.ofRows
private theorem box36653_14_gram681_run0_eq : (box36653_14_gram680_left.bind (run row36653Orientation.signs 8 0x403240a1324142313180a1508150428680a5a0836453658282414231a34053a842864385a0856453a05254a1a340321053a8a3854385a285a1856582a052408153803180825081502150)) = box36653_14_gram681_run0 := by decide +kernel

private def box36653_14_gram681_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram681_run0.bind (run row36653Orientation.signs 8 0x403240a1324142313180a1508150428680a5a0836453658282414231a34053a842864385a0856453a05254a1a340321053a8a3854385a285a185))).map Grid.toRows)
private def box36653_14_gram681_run8 : Option (Grid 11) := box36653_14_gram681_run8Rows.map Grid.ofRows
private theorem box36653_14_gram681_run8_eq : (box36653_14_gram681_run0.bind (run row36653Orientation.signs 8 0x403240a1324142313180a1508150428680a5a0836453658282414231a34053a842864385a0856453a05254a1a340321053a8a3854385a285a185)) = box36653_14_gram681_run8 := by decide +kernel

private def box36653_14_gram681_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram681_run8.bind (run row36653Orientation.signs 8 0x403240a1324142313180a1508150428680a5a0836453658282414231a34053a842864385a0856453a052))).map Grid.toRows)
private def box36653_14_gram681_run16 : Option (Grid 11) := box36653_14_gram681_run16Rows.map Grid.ofRows
private theorem box36653_14_gram681_run16_eq : (box36653_14_gram681_run8.bind (run row36653Orientation.signs 8 0x403240a1324142313180a1508150428680a5a0836453658282414231a34053a842864385a0856453a052)) = box36653_14_gram681_run16 := by decide +kernel

private def box36653_14_gram681_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram681_run16.bind (run row36653Orientation.signs 8 0x403240a1324142313180a1508150428680a5a083645365828241))).map Grid.toRows)
private def box36653_14_gram681_run24 : Option (Grid 11) := box36653_14_gram681_run24Rows.map Grid.ofRows
private theorem box36653_14_gram681_run24_eq : (box36653_14_gram681_run16.bind (run row36653Orientation.signs 8 0x403240a1324142313180a1508150428680a5a083645365828241)) = box36653_14_gram681_run24 := by decide +kernel

private def box36653_14_gram681_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram681_run24.bind (run row36653Orientation.signs 5 0x403240a1324142313180))).map Grid.toRows)
private def box36653_14_gram681_run32 : Option (Grid 11) := box36653_14_gram681_run32Rows.map Grid.ofRows
private theorem box36653_14_gram681_run32_eq : (box36653_14_gram681_run24.bind (run row36653Orientation.signs 5 0x403240a1324142313180)) = box36653_14_gram681_run32 := by decide +kernel

private theorem box36653_14_gram681_run : box36653_14_gram680_left.bind (run row36653Orientation.signs 37 0x403240a1324142313180a1508150428680a5a0836453658282414231a34053a842864385a0856453a05254a1a340321053a8a3854385a285a1856582a052408153803180825081502150) = box36653_14_gram681_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x403240a1324142313180a1508150428680a5a0836453658282414231a34053a842864385a0856453a05254a1a340321053a8a3854385a285a1856582a052408153803180825081502150 box36653_14_gram681_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x403240a1324142313180a1508150428680a5a0836453658282414231a34053a842864385a0856453a05254a1a340321053a8a3854385a285a185 box36653_14_gram681_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x403240a1324142313180a1508150428680a5a0836453658282414231a34053a842864385a0856453a052 box36653_14_gram681_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x403240a1324142313180a1508150428680a5a083645365828241 box36653_14_gram681_run24_eq (box36653_14_gram681_run32_eq))))

def box36653_14_gram681 : Tree 11 := .close 37 0x403240a1324142313180a1508150428680a5a0836453658282414231a34053a842864385a0856453a05254a1a340321053a8a3854385a285a1856582a052408153803180825081502150
private theorem box36653_14_gram681_checked : box36653_14_gram681.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram680_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram681_run (by decide +kernel)

private def box36653_14_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram680_right.bind (run row36653Orientation.signs 3 0x408181502150))).map Grid.toRows)
private def box36653_14_gram682_run0 : Option (Grid 11) := box36653_14_gram682_run0Rows.map Grid.ofRows
private theorem box36653_14_gram682_run0_eq : (box36653_14_gram680_right.bind (run row36653Orientation.signs 3 0x408181502150)) = box36653_14_gram682_run0 := by decide +kernel

private theorem box36653_14_gram682_run : box36653_14_gram680_right.bind (run row36653Orientation.signs 3 0x408181502150) = box36653_14_gram682_run0 :=
  box36653_14_gram682_run0_eq

private def box36653_14_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram682_run0 0 0 0 8 (114367572421611) false).map Grid.toRows)
private def box36653_14_gram682_left : Option (Grid 11) := box36653_14_gram682_leftRows.map Grid.ofRows
private theorem box36653_14_gram682_left_eq : splitChild? row36653Orientation.signs box36653_14_gram682_run0 0 0 0 8 (114367572421611) false = box36653_14_gram682_left := by decide +kernel

private def box36653_14_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram682_run0 0 0 0 8 (114367572421611) true).map Grid.toRows)
private def box36653_14_gram682_right : Option (Grid 11) := box36653_14_gram682_rightRows.map Grid.ofRows
private theorem box36653_14_gram682_right_eq : splitChild? row36653Orientation.signs box36653_14_gram682_run0 0 0 0 8 (114367572421611) true = box36653_14_gram682_right := by decide +kernel

private def box36653_14_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram682_left.bind (run row36653Orientation.signs 8 0x4321324042866453658240814380318082508150))).map Grid.toRows)
private def box36653_14_gram683_run0 : Option (Grid 11) := box36653_14_gram683_run0Rows.map Grid.ofRows
private theorem box36653_14_gram683_run0_eq : (box36653_14_gram682_left.bind (run row36653Orientation.signs 8 0x4321324042866453658240814380318082508150)) = box36653_14_gram683_run0 := by decide +kernel

private def box36653_14_gram683_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram683_run0.bind (run row36653Orientation.signs 2 0x43213240))).map Grid.toRows)
private def box36653_14_gram683_run8 : Option (Grid 11) := box36653_14_gram683_run8Rows.map Grid.ofRows
private theorem box36653_14_gram683_run8_eq : (box36653_14_gram683_run0.bind (run row36653Orientation.signs 2 0x43213240)) = box36653_14_gram683_run8 := by decide +kernel

private theorem box36653_14_gram683_run : box36653_14_gram682_left.bind (run row36653Orientation.signs 10 0x4321324042866453658240814380318082508150) = box36653_14_gram683_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4321324042866453658240814380318082508150 box36653_14_gram683_run0_eq (box36653_14_gram683_run8_eq)

def box36653_14_gram683 : Tree 11 := .close 10 0x4321324042866453658240814380318082508150
private theorem box36653_14_gram683_checked : box36653_14_gram683.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram682_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram683_run (by decide +kernel)

private def box36653_14_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram682_right.bind (run row36653Orientation.signs 8 0x324143214380324042866453658240814380318082508150))).map Grid.toRows)
private def box36653_14_gram684_run0 : Option (Grid 11) := box36653_14_gram684_run0Rows.map Grid.ofRows
private theorem box36653_14_gram684_run0_eq : (box36653_14_gram682_right.bind (run row36653Orientation.signs 8 0x324143214380324042866453658240814380318082508150)) = box36653_14_gram684_run0 := by decide +kernel

private def box36653_14_gram684_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram684_run0.bind (run row36653Orientation.signs 4 0x3241432143803240))).map Grid.toRows)
private def box36653_14_gram684_run8 : Option (Grid 11) := box36653_14_gram684_run8Rows.map Grid.ofRows
private theorem box36653_14_gram684_run8_eq : (box36653_14_gram684_run0.bind (run row36653Orientation.signs 4 0x3241432143803240)) = box36653_14_gram684_run8 := by decide +kernel

private theorem box36653_14_gram684_run : box36653_14_gram682_right.bind (run row36653Orientation.signs 12 0x324143214380324042866453658240814380318082508150) = box36653_14_gram684_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x324143214380324042866453658240814380318082508150 box36653_14_gram684_run0_eq (box36653_14_gram684_run8_eq)

def box36653_14_gram684 : Tree 11 := .close 12 0x324143214380324042866453658240814380318082508150
private theorem box36653_14_gram684_checked : box36653_14_gram684.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram682_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram684_run (by decide +kernel)

def box36653_14_gram682 : Tree 11 := .split 3 0x408181502150 0 8 (114367572421611) box36653_14_gram683 box36653_14_gram684
private theorem box36653_14_gram682_checked : box36653_14_gram682.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram680_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram682_run box36653_14_gram682_left_eq box36653_14_gram682_right_eq box36653_14_gram683_checked box36653_14_gram684_checked

def box36653_14_gram680 : Tree 11 := .split 11 0x53a8a384438553a8a384425154a1a285a18553808250 0 5 (163680793849423) box36653_14_gram681 box36653_14_gram682
private theorem box36653_14_gram680_checked : box36653_14_gram680.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram679_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram680_run box36653_14_gram680_left_eq box36653_14_gram680_right_eq box36653_14_gram681_checked box36653_14_gram682_checked

private def box36653_14_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram679_right.bind (run row36653Orientation.signs 8 0x42104263405242514051432132405420426364324380324042104286648354a1405154a84385a185538082508150))).map Grid.toRows)
private def box36653_14_gram685_run0 : Option (Grid 11) := box36653_14_gram685_run0Rows.map Grid.ofRows
private theorem box36653_14_gram685_run0_eq : (box36653_14_gram679_right.bind (run row36653Orientation.signs 8 0x42104263405242514051432132405420426364324380324042104286648354a1405154a84385a185538082508150)) = box36653_14_gram685_run0 := by decide +kernel

private def box36653_14_gram685_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram685_run0.bind (run row36653Orientation.signs 8 0x421042634052425140514321324054204263643243803240421042866483))).map Grid.toRows)
private def box36653_14_gram685_run8 : Option (Grid 11) := box36653_14_gram685_run8Rows.map Grid.ofRows
private theorem box36653_14_gram685_run8_eq : (box36653_14_gram685_run0.bind (run row36653Orientation.signs 8 0x421042634052425140514321324054204263643243803240421042866483)) = box36653_14_gram685_run8 := by decide +kernel

private def box36653_14_gram685_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram685_run8.bind (run row36653Orientation.signs 7 0x4210426340524251405143213240))).map Grid.toRows)
private def box36653_14_gram685_run16 : Option (Grid 11) := box36653_14_gram685_run16Rows.map Grid.ofRows
private theorem box36653_14_gram685_run16_eq : (box36653_14_gram685_run8.bind (run row36653Orientation.signs 7 0x4210426340524251405143213240)) = box36653_14_gram685_run16 := by decide +kernel

private theorem box36653_14_gram685_run : box36653_14_gram679_right.bind (run row36653Orientation.signs 23 0x42104263405242514051432132405420426364324380324042104286648354a1405154a84385a185538082508150) = box36653_14_gram685_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x42104263405242514051432132405420426364324380324042104286648354a1405154a84385a185538082508150 box36653_14_gram685_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x421042634052425140514321324054204263643243803240421042866483 box36653_14_gram685_run8_eq (box36653_14_gram685_run16_eq))

def box36653_14_gram685 : Tree 11 := .close 23 0x42104263405242514051432132405420426364324380324042104286648354a1405154a84385a185538082508150
private theorem box36653_14_gram685_checked : box36653_14_gram685.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram679_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram685_run (by decide +kernel)

def box36653_14_gram679 : Tree 11 := .split 4 0x5310438031808150 5 8 (-28069434922940) box36653_14_gram680 box36653_14_gram685
private theorem box36653_14_gram679_checked : box36653_14_gram679.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram678_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram679_run box36653_14_gram679_left_eq box36653_14_gram679_right_eq box36653_14_gram680_checked box36653_14_gram685_checked

private def box36653_14_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram678_right.bind (run row36653Orientation.signs 6 0x532032106083408343803180))).map Grid.toRows)
private def box36653_14_gram686_run0 : Option (Grid 11) := box36653_14_gram686_run0Rows.map Grid.ofRows
private theorem box36653_14_gram686_run0_eq : (box36653_14_gram678_right.bind (run row36653Orientation.signs 6 0x532032106083408343803180)) = box36653_14_gram686_run0 := by decide +kernel

private theorem box36653_14_gram686_run : box36653_14_gram678_right.bind (run row36653Orientation.signs 6 0x532032106083408343803180) = box36653_14_gram686_run0 :=
  box36653_14_gram686_run0_eq

private def box36653_14_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram686_run0 0 0 5 8 (-28069434922940) false).map Grid.toRows)
private def box36653_14_gram686_left : Option (Grid 11) := box36653_14_gram686_leftRows.map Grid.ofRows
private theorem box36653_14_gram686_left_eq : splitChild? row36653Orientation.signs box36653_14_gram686_run0 0 0 5 8 (-28069434922940) false = box36653_14_gram686_left := by decide +kernel

private def box36653_14_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram686_run0 0 0 5 8 (-28069434922940) true).map Grid.toRows)
private def box36653_14_gram686_right : Option (Grid 11) := box36653_14_gram686_rightRows.map Grid.ofRows
private theorem box36653_14_gram686_right_eq : splitChild? row36653Orientation.signs box36653_14_gram686_run0 0 0 5 8 (-28069434922940) true = box36653_14_gram686_right := by decide +kernel

private theorem box36653_14_gram687_run : box36653_14_gram686_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram686_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram686_left

private def box36653_14_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram686_left 0 0 0 5 (163680793849423) false).map Grid.toRows)
private def box36653_14_gram687_left : Option (Grid 11) := box36653_14_gram687_leftRows.map Grid.ofRows
private theorem box36653_14_gram687_left_eq : splitChild? row36653Orientation.signs box36653_14_gram686_left 0 0 0 5 (163680793849423) false = box36653_14_gram687_left := by decide +kernel

private def box36653_14_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram686_left 0 0 0 5 (163680793849423) true).map Grid.toRows)
private def box36653_14_gram687_right : Option (Grid 11) := box36653_14_gram687_rightRows.map Grid.ofRows
private theorem box36653_14_gram687_right_eq : splitChild? row36653Orientation.signs box36653_14_gram686_left 0 0 0 5 (163680793849423) true = box36653_14_gram687_right := by decide +kernel

private def box36653_14_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram687_left.bind (run row36653Orientation.signs 8 0x53a8a3404385a083a340421053a8a384a052a285538082502150))).map Grid.toRows)
private def box36653_14_gram688_run0 : Option (Grid 11) := box36653_14_gram688_run0Rows.map Grid.ofRows
private theorem box36653_14_gram688_run0_eq : (box36653_14_gram687_left.bind (run row36653Orientation.signs 8 0x53a8a3404385a083a340421053a8a384a052a285538082502150)) = box36653_14_gram688_run0 := by decide +kernel

private def box36653_14_gram688_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram688_run0.bind (run row36653Orientation.signs 5 0x53a8a3404385a083a340))).map Grid.toRows)
private def box36653_14_gram688_run8 : Option (Grid 11) := box36653_14_gram688_run8Rows.map Grid.ofRows
private theorem box36653_14_gram688_run8_eq : (box36653_14_gram688_run0.bind (run row36653Orientation.signs 5 0x53a8a3404385a083a340)) = box36653_14_gram688_run8 := by decide +kernel

private theorem box36653_14_gram688_run : box36653_14_gram687_left.bind (run row36653Orientation.signs 13 0x53a8a3404385a083a340421053a8a384a052a285538082502150) = box36653_14_gram688_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x53a8a3404385a083a340421053a8a384a052a285538082502150 box36653_14_gram688_run0_eq (box36653_14_gram688_run8_eq)

private def box36653_14_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram688_run8 0 0 0 8 (139024183135517) false).map Grid.toRows)
private def box36653_14_gram688_left : Option (Grid 11) := box36653_14_gram688_leftRows.map Grid.ofRows
private theorem box36653_14_gram688_left_eq : splitChild? row36653Orientation.signs box36653_14_gram688_run8 0 0 0 8 (139024183135517) false = box36653_14_gram688_left := by decide +kernel

private def box36653_14_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram688_run8 0 0 0 8 (139024183135517) true).map Grid.toRows)
private def box36653_14_gram688_right : Option (Grid 11) := box36653_14_gram688_rightRows.map Grid.ofRows
private theorem box36653_14_gram688_right_eq : splitChild? row36653Orientation.signs box36653_14_gram688_run8 0 0 0 8 (139024183135517) true = box36653_14_gram688_right := by decide +kernel

private def box36653_14_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram688_left.bind (run row36653Orientation.signs 8 0x32414321324042864385645365824081543153804380318082508150))).map Grid.toRows)
private def box36653_14_gram689_run0 : Option (Grid 11) := box36653_14_gram689_run0Rows.map Grid.ofRows
private theorem box36653_14_gram689_run0_eq : (box36653_14_gram688_left.bind (run row36653Orientation.signs 8 0x32414321324042864385645365824081543153804380318082508150)) = box36653_14_gram689_run0 := by decide +kernel

private def box36653_14_gram689_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram689_run0.bind (run row36653Orientation.signs 6 0x324143213240428643856453))).map Grid.toRows)
private def box36653_14_gram689_run8 : Option (Grid 11) := box36653_14_gram689_run8Rows.map Grid.ofRows
private theorem box36653_14_gram689_run8_eq : (box36653_14_gram689_run0.bind (run row36653Orientation.signs 6 0x324143213240428643856453)) = box36653_14_gram689_run8 := by decide +kernel

private theorem box36653_14_gram689_run : box36653_14_gram688_left.bind (run row36653Orientation.signs 14 0x32414321324042864385645365824081543153804380318082508150) = box36653_14_gram689_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x32414321324042864385645365824081543153804380318082508150 box36653_14_gram689_run0_eq (box36653_14_gram689_run8_eq)

def box36653_14_gram689 : Tree 11 := .close 14 0x32414321324042864385645365824081543153804380318082508150
private theorem box36653_14_gram689_checked : box36653_14_gram689.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram688_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram689_run (by decide +kernel)

private def box36653_14_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram688_right.bind (run row36653Orientation.signs 8 0x3182814231428241324142314321428643856453658254314380318082508150))).map Grid.toRows)
private def box36653_14_gram690_run0 : Option (Grid 11) := box36653_14_gram690_run0Rows.map Grid.ofRows
private theorem box36653_14_gram690_run0_eq : (box36653_14_gram688_right.bind (run row36653Orientation.signs 8 0x3182814231428241324142314321428643856453658254314380318082508150)) = box36653_14_gram690_run0 := by decide +kernel

private def box36653_14_gram690_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram690_run0.bind (run row36653Orientation.signs 8 0x31828142314282413241423143214286))).map Grid.toRows)
private def box36653_14_gram690_run8 : Option (Grid 11) := box36653_14_gram690_run8Rows.map Grid.ofRows
private theorem box36653_14_gram690_run8_eq : (box36653_14_gram690_run0.bind (run row36653Orientation.signs 8 0x31828142314282413241423143214286)) = box36653_14_gram690_run8 := by decide +kernel

private theorem box36653_14_gram690_run : box36653_14_gram688_right.bind (run row36653Orientation.signs 16 0x3182814231428241324142314321428643856453658254314380318082508150) = box36653_14_gram690_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x3182814231428241324142314321428643856453658254314380318082508150 box36653_14_gram690_run0_eq (box36653_14_gram690_run8_eq)

def box36653_14_gram690 : Tree 11 := .close 16 0x3182814231428241324142314321428643856453658254314380318082508150
private theorem box36653_14_gram690_checked : box36653_14_gram690.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram688_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram690_run (by decide +kernel)

def box36653_14_gram688 : Tree 11 := .split 13 0x53a8a3404385a083a340421053a8a384a052a285538082502150 0 8 (139024183135517) box36653_14_gram689 box36653_14_gram690
private theorem box36653_14_gram688_checked : box36653_14_gram688.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram687_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram688_run box36653_14_gram688_left_eq box36653_14_gram688_right_eq box36653_14_gram689_checked box36653_14_gram690_checked

private def box36653_14_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram687_right.bind (run row36653Orientation.signs 8 0x53a8a3846184648343804210612081502150))).map Grid.toRows)
private def box36653_14_gram691_run0 : Option (Grid 11) := box36653_14_gram691_run0Rows.map Grid.ofRows
private theorem box36653_14_gram691_run0_eq : (box36653_14_gram687_right.bind (run row36653Orientation.signs 8 0x53a8a3846184648343804210612081502150)) = box36653_14_gram691_run0 := by decide +kernel

private def box36653_14_gram691_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram691_run0.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_14_gram691_run8 : Option (Grid 11) := box36653_14_gram691_run8Rows.map Grid.ofRows
private theorem box36653_14_gram691_run8_eq : (box36653_14_gram691_run0.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_14_gram691_run8 := by decide +kernel

private theorem box36653_14_gram691_run : box36653_14_gram687_right.bind (run row36653Orientation.signs 9 0x53a8a3846184648343804210612081502150) = box36653_14_gram691_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53a8a3846184648343804210612081502150 box36653_14_gram691_run0_eq (box36653_14_gram691_run8_eq)

private def box36653_14_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram691_run8 0 0 0 8 (139024183135517) false).map Grid.toRows)
private def box36653_14_gram691_left : Option (Grid 11) := box36653_14_gram691_leftRows.map Grid.ofRows
private theorem box36653_14_gram691_left_eq : splitChild? row36653Orientation.signs box36653_14_gram691_run8 0 0 0 8 (139024183135517) false = box36653_14_gram691_left := by decide +kernel

private def box36653_14_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram691_run8 0 0 0 8 (139024183135517) true).map Grid.toRows)
private def box36653_14_gram691_right : Option (Grid 11) := box36653_14_gram691_rightRows.map Grid.ofRows
private theorem box36653_14_gram691_right_eq : splitChild? row36653Orientation.signs box36653_14_gram691_run8 0 0 0 8 (139024183135517) true = box36653_14_gram691_right := by decide +kernel

private def box36653_14_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram691_left.bind (run row36653Orientation.signs 8 0x814381423142324142314321428664314380318082508150))).map Grid.toRows)
private def box36653_14_gram692_run0 : Option (Grid 11) := box36653_14_gram692_run0Rows.map Grid.ofRows
private theorem box36653_14_gram692_run0_eq : (box36653_14_gram691_left.bind (run row36653Orientation.signs 8 0x814381423142324142314321428664314380318082508150)) = box36653_14_gram692_run0 := by decide +kernel

private def box36653_14_gram692_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram692_run0.bind (run row36653Orientation.signs 4 0x8143814231423241))).map Grid.toRows)
private def box36653_14_gram692_run8 : Option (Grid 11) := box36653_14_gram692_run8Rows.map Grid.ofRows
private theorem box36653_14_gram692_run8_eq : (box36653_14_gram692_run0.bind (run row36653Orientation.signs 4 0x8143814231423241)) = box36653_14_gram692_run8 := by decide +kernel

private theorem box36653_14_gram692_run : box36653_14_gram691_left.bind (run row36653Orientation.signs 12 0x814381423142324142314321428664314380318082508150) = box36653_14_gram692_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x814381423142324142314321428664314380318082508150 box36653_14_gram692_run0_eq (box36653_14_gram692_run8_eq)

def box36653_14_gram692 : Tree 11 := .close 12 0x814381423142324142314321428664314380318082508150
private theorem box36653_14_gram692_checked : box36653_14_gram692.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram691_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram692_run (by decide +kernel)

private def box36653_14_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram691_right.bind (run row36653Orientation.signs 8 0x10844083814381423142326142314321326042864385614360526132324164315431432132606120321053a842864385a3846184608365436431543153804380318082508150))).map Grid.toRows)
private def box36653_14_gram693_run0 : Option (Grid 11) := box36653_14_gram693_run0Rows.map Grid.ofRows
private theorem box36653_14_gram693_run0_eq : (box36653_14_gram691_right.bind (run row36653Orientation.signs 8 0x10844083814381423142326142314321326042864385614360526132324164315431432132606120321053a842864385a3846184608365436431543153804380318082508150)) = box36653_14_gram693_run0 := by decide +kernel

private def box36653_14_gram693_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram693_run0.bind (run row36653Orientation.signs 8 0x10844083814381423142326142314321326042864385614360526132324164315431432132606120321053a842864385a38461846083))).map Grid.toRows)
private def box36653_14_gram693_run8 : Option (Grid 11) := box36653_14_gram693_run8Rows.map Grid.ofRows
private theorem box36653_14_gram693_run8_eq : (box36653_14_gram693_run0.bind (run row36653Orientation.signs 8 0x10844083814381423142326142314321326042864385614360526132324164315431432132606120321053a842864385a38461846083)) = box36653_14_gram693_run8 := by decide +kernel

private def box36653_14_gram693_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram693_run8.bind (run row36653Orientation.signs 8 0x1084408381438142314232614231432132604286438561436052613232416431543143213260))).map Grid.toRows)
private def box36653_14_gram693_run16 : Option (Grid 11) := box36653_14_gram693_run16Rows.map Grid.ofRows
private theorem box36653_14_gram693_run16_eq : (box36653_14_gram693_run8.bind (run row36653Orientation.signs 8 0x1084408381438142314232614231432132604286438561436052613232416431543143213260)) = box36653_14_gram693_run16 := by decide +kernel

private def box36653_14_gram693_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram693_run16.bind (run row36653Orientation.signs 8 0x10844083814381423142326142314321326042864385))).map Grid.toRows)
private def box36653_14_gram693_run24 : Option (Grid 11) := box36653_14_gram693_run24Rows.map Grid.ofRows
private theorem box36653_14_gram693_run24_eq : (box36653_14_gram693_run16.bind (run row36653Orientation.signs 8 0x10844083814381423142326142314321326042864385)) = box36653_14_gram693_run24 := by decide +kernel

private def box36653_14_gram693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram693_run24.bind (run row36653Orientation.signs 3 0x108440838143))).map Grid.toRows)
private def box36653_14_gram693_run32 : Option (Grid 11) := box36653_14_gram693_run32Rows.map Grid.ofRows
private theorem box36653_14_gram693_run32_eq : (box36653_14_gram693_run24.bind (run row36653Orientation.signs 3 0x108440838143)) = box36653_14_gram693_run32 := by decide +kernel

private theorem box36653_14_gram693_run : box36653_14_gram691_right.bind (run row36653Orientation.signs 35 0x10844083814381423142326142314321326042864385614360526132324164315431432132606120321053a842864385a3846184608365436431543153804380318082508150) = box36653_14_gram693_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x10844083814381423142326142314321326042864385614360526132324164315431432132606120321053a842864385a3846184608365436431543153804380318082508150 box36653_14_gram693_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x10844083814381423142326142314321326042864385614360526132324164315431432132606120321053a842864385a38461846083 box36653_14_gram693_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x1084408381438142314232614231432132604286438561436052613232416431543143213260 box36653_14_gram693_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x10844083814381423142326142314321326042864385 box36653_14_gram693_run24_eq (box36653_14_gram693_run32_eq))))

def box36653_14_gram693 : Tree 11 := .close 35 0x10844083814381423142326142314321326042864385614360526132324164315431432132606120321053a842864385a3846184608365436431543153804380318082508150
private theorem box36653_14_gram693_checked : box36653_14_gram693.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram691_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram693_run (by decide +kernel)

def box36653_14_gram691 : Tree 11 := .split 9 0x53a8a3846184648343804210612081502150 0 8 (139024183135517) box36653_14_gram692 box36653_14_gram693
private theorem box36653_14_gram691_checked : box36653_14_gram691.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram687_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram691_run box36653_14_gram691_left_eq box36653_14_gram691_right_eq box36653_14_gram692_checked box36653_14_gram693_checked

def box36653_14_gram687 : Tree 11 := .split 0 0x0 0 5 (163680793849423) box36653_14_gram688 box36653_14_gram691
private theorem box36653_14_gram687_checked : box36653_14_gram687.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram686_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram687_run box36653_14_gram687_left_eq box36653_14_gram687_right_eq box36653_14_gram688_checked box36653_14_gram691_checked

private def box36653_14_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram686_right.bind (run row36653Orientation.signs 8 0x6032326160516321324031406520428664856085826565846143604364314380652061205410618464836043405154a8438553808150))).map Grid.toRows)
private def box36653_14_gram694_run0 : Option (Grid 11) := box36653_14_gram694_run0Rows.map Grid.ofRows
private theorem box36653_14_gram694_run0_eq : (box36653_14_gram686_right.bind (run row36653Orientation.signs 8 0x6032326160516321324031406520428664856085826565846143604364314380652061205410618464836043405154a8438553808150)) = box36653_14_gram694_run0 := by decide +kernel

private def box36653_14_gram694_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram694_run0.bind (run row36653Orientation.signs 8 0x6032326160516321324031406520428664856085826565846143604364314380652061205410))).map Grid.toRows)
private def box36653_14_gram694_run8 : Option (Grid 11) := box36653_14_gram694_run8Rows.map Grid.ofRows
private theorem box36653_14_gram694_run8_eq : (box36653_14_gram694_run0.bind (run row36653Orientation.signs 8 0x6032326160516321324031406520428664856085826565846143604364314380652061205410)) = box36653_14_gram694_run8 := by decide +kernel

private def box36653_14_gram694_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram694_run8.bind (run row36653Orientation.signs 8 0x60323261605163213240314065204286648560858265))).map Grid.toRows)
private def box36653_14_gram694_run16 : Option (Grid 11) := box36653_14_gram694_run16Rows.map Grid.ofRows
private theorem box36653_14_gram694_run16_eq : (box36653_14_gram694_run8.bind (run row36653Orientation.signs 8 0x60323261605163213240314065204286648560858265)) = box36653_14_gram694_run16 := by decide +kernel

private def box36653_14_gram694_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram694_run16.bind (run row36653Orientation.signs 3 0x603232616051))).map Grid.toRows)
private def box36653_14_gram694_run24 : Option (Grid 11) := box36653_14_gram694_run24Rows.map Grid.ofRows
private theorem box36653_14_gram694_run24_eq : (box36653_14_gram694_run16.bind (run row36653Orientation.signs 3 0x603232616051)) = box36653_14_gram694_run24 := by decide +kernel

private theorem box36653_14_gram694_run : box36653_14_gram686_right.bind (run row36653Orientation.signs 27 0x6032326160516321324031406520428664856085826565846143604364314380652061205410618464836043405154a8438553808150) = box36653_14_gram694_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x6032326160516321324031406520428664856085826565846143604364314380652061205410618464836043405154a8438553808150 box36653_14_gram694_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x6032326160516321324031406520428664856085826565846143604364314380652061205410 box36653_14_gram694_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x60323261605163213240314065204286648560858265 box36653_14_gram694_run16_eq (box36653_14_gram694_run24_eq)))

def box36653_14_gram694 : Tree 11 := .close 27 0x6032326160516321324031406520428664856085826565846143604364314380652061205410618464836043405154a8438553808150
private theorem box36653_14_gram694_checked : box36653_14_gram694.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram686_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram694_run (by decide +kernel)

def box36653_14_gram686 : Tree 11 := .split 6 0x532032106083408343803180 5 8 (-28069434922940) box36653_14_gram687 box36653_14_gram694
private theorem box36653_14_gram686_checked : box36653_14_gram686.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram678_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram686_run box36653_14_gram686_left_eq box36653_14_gram686_right_eq box36653_14_gram687_checked box36653_14_gram694_checked

def box36653_14_gram678 : Tree 11 := .split 1 0x2150 0 8 (126695877778564) box36653_14_gram679 box36653_14_gram686
private theorem box36653_14_gram678_checked : box36653_14_gram678.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram677_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram678_run box36653_14_gram678_left_eq box36653_14_gram678_right_eq box36653_14_gram679_checked box36653_14_gram686_checked

private def box36653_14_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram677_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram695_run0 : Option (Grid 11) := box36653_14_gram695_run0Rows.map Grid.ofRows
private theorem box36653_14_gram695_run0_eq : (box36653_14_gram677_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram695_run0 := by decide +kernel

private theorem box36653_14_gram695_run : box36653_14_gram677_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram695_run0 :=
  box36653_14_gram695_run0_eq

private def box36653_14_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram695_run0 0 0 0 8 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram695_left : Option (Grid 11) := box36653_14_gram695_leftRows.map Grid.ofRows
private theorem box36653_14_gram695_left_eq : splitChild? row36653Orientation.signs box36653_14_gram695_run0 0 0 0 8 (126695877778564) false = box36653_14_gram695_left := by decide +kernel

private def box36653_14_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram695_run0 0 0 0 8 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram695_right : Option (Grid 11) := box36653_14_gram695_rightRows.map Grid.ofRows
private theorem box36653_14_gram695_right_eq : splitChild? row36653Orientation.signs box36653_14_gram695_run0 0 0 0 8 (126695877778564) true = box36653_14_gram695_right := by decide +kernel

private def box36653_14_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram695_left.bind (run row36653Orientation.signs 4 0x5310438031808150))).map Grid.toRows)
private def box36653_14_gram696_run0 : Option (Grid 11) := box36653_14_gram696_run0Rows.map Grid.ofRows
private theorem box36653_14_gram696_run0_eq : (box36653_14_gram695_left.bind (run row36653Orientation.signs 4 0x5310438031808150)) = box36653_14_gram696_run0 := by decide +kernel

private theorem box36653_14_gram696_run : box36653_14_gram695_left.bind (run row36653Orientation.signs 4 0x5310438031808150) = box36653_14_gram696_run0 :=
  box36653_14_gram696_run0_eq

private def box36653_14_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram696_run0 0 0 5 8 (-28069434922940) false).map Grid.toRows)
private def box36653_14_gram696_left : Option (Grid 11) := box36653_14_gram696_leftRows.map Grid.ofRows
private theorem box36653_14_gram696_left_eq : splitChild? row36653Orientation.signs box36653_14_gram696_run0 0 0 5 8 (-28069434922940) false = box36653_14_gram696_left := by decide +kernel

private def box36653_14_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram696_run0 0 0 5 8 (-28069434922940) true).map Grid.toRows)
private def box36653_14_gram696_right : Option (Grid 11) := box36653_14_gram696_rightRows.map Grid.ofRows
private theorem box36653_14_gram696_right_eq : splitChild? row36653Orientation.signs box36653_14_gram696_run0 0 0 5 8 (-28069434922940) true = box36653_14_gram696_right := by decide +kernel

private theorem box36653_14_gram697_run : box36653_14_gram696_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram696_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram696_left

private def box36653_14_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram696_left 0 0 0 5 (188337404563329) false).map Grid.toRows)
private def box36653_14_gram697_left : Option (Grid 11) := box36653_14_gram697_leftRows.map Grid.ofRows
private theorem box36653_14_gram697_left_eq : splitChild? row36653Orientation.signs box36653_14_gram696_left 0 0 0 5 (188337404563329) false = box36653_14_gram697_left := by decide +kernel

private def box36653_14_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram696_left 0 0 0 5 (188337404563329) true).map Grid.toRows)
private def box36653_14_gram697_right : Option (Grid 11) := box36653_14_gram697_rightRows.map Grid.ofRows
private theorem box36653_14_gram697_right_eq : splitChild? row36653Orientation.signs box36653_14_gram696_left 0 0 0 5 (188337404563329) true = box36653_14_gram697_right := by decide +kernel

private def box36653_14_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram697_left.bind (run row36653Orientation.signs 6 0x54a1a1854081425181502150))).map Grid.toRows)
private def box36653_14_gram698_run0 : Option (Grid 11) := box36653_14_gram698_run0Rows.map Grid.ofRows
private theorem box36653_14_gram698_run0_eq : (box36653_14_gram697_left.bind (run row36653Orientation.signs 6 0x54a1a1854081425181502150)) = box36653_14_gram698_run0 := by decide +kernel

private theorem box36653_14_gram698_run : box36653_14_gram697_left.bind (run row36653Orientation.signs 6 0x54a1a1854081425181502150) = box36653_14_gram698_run0 :=
  box36653_14_gram698_run0_eq

private def box36653_14_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram698_run0 0 0 0 8 (114367572421611) false).map Grid.toRows)
private def box36653_14_gram698_left : Option (Grid 11) := box36653_14_gram698_leftRows.map Grid.ofRows
private theorem box36653_14_gram698_left_eq : splitChild? row36653Orientation.signs box36653_14_gram698_run0 0 0 0 8 (114367572421611) false = box36653_14_gram698_left := by decide +kernel

private def box36653_14_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram698_run0 0 0 0 8 (114367572421611) true).map Grid.toRows)
private def box36653_14_gram698_right : Option (Grid 11) := box36653_14_gram698_rightRows.map Grid.ofRows
private theorem box36653_14_gram698_right_eq : splitChild? row36653Orientation.signs box36653_14_gram698_run0 0 0 0 8 (114367572421611) true = box36653_14_gram698_right := by decide +kernel

private def box36653_14_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram698_left.bind (run row36653Orientation.signs 8 0x32414321438032403210428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_14_gram699_run0 : Option (Grid 11) := box36653_14_gram699_run0Rows.map Grid.ofRows
private theorem box36653_14_gram699_run0_eq : (box36653_14_gram698_left.bind (run row36653Orientation.signs 8 0x32414321438032403210428664536582408153804380318082508150)) = box36653_14_gram699_run0 := by decide +kernel

private def box36653_14_gram699_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram699_run0.bind (run row36653Orientation.signs 6 0x324143214380324032104286))).map Grid.toRows)
private def box36653_14_gram699_run8 : Option (Grid 11) := box36653_14_gram699_run8Rows.map Grid.ofRows
private theorem box36653_14_gram699_run8_eq : (box36653_14_gram699_run0.bind (run row36653Orientation.signs 6 0x324143214380324032104286)) = box36653_14_gram699_run8 := by decide +kernel

private theorem box36653_14_gram699_run : box36653_14_gram698_left.bind (run row36653Orientation.signs 14 0x32414321438032403210428664536582408153804380318082508150) = box36653_14_gram699_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x32414321438032403210428664536582408153804380318082508150 box36653_14_gram699_run0_eq (box36653_14_gram699_run8_eq)

def box36653_14_gram699 : Tree 11 := .close 14 0x32414321438032403210428664536582408153804380318082508150
private theorem box36653_14_gram699_checked : box36653_14_gram699.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram698_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram699_run (by decide +kernel)

private def box36653_14_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram698_right.bind (run row36653Orientation.signs 8 0x43213240428664536582824142314380428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_14_gram700_run0 : Option (Grid 11) := box36653_14_gram700_run0Rows.map Grid.ofRows
private theorem box36653_14_gram700_run0_eq : (box36653_14_gram698_right.bind (run row36653Orientation.signs 8 0x43213240428664536582824142314380428664536582408153804380318082508150)) = box36653_14_gram700_run0 := by decide +kernel

private def box36653_14_gram700_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram700_run0.bind (run row36653Orientation.signs 8 0x432132404286645365828241423143804286))).map Grid.toRows)
private def box36653_14_gram700_run8 : Option (Grid 11) := box36653_14_gram700_run8Rows.map Grid.ofRows
private theorem box36653_14_gram700_run8_eq : (box36653_14_gram700_run0.bind (run row36653Orientation.signs 8 0x432132404286645365828241423143804286)) = box36653_14_gram700_run8 := by decide +kernel

private def box36653_14_gram700_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram700_run8.bind (run row36653Orientation.signs 1 0x4321))).map Grid.toRows)
private def box36653_14_gram700_run16 : Option (Grid 11) := box36653_14_gram700_run16Rows.map Grid.ofRows
private theorem box36653_14_gram700_run16_eq : (box36653_14_gram700_run8.bind (run row36653Orientation.signs 1 0x4321)) = box36653_14_gram700_run16 := by decide +kernel

private theorem box36653_14_gram700_run : box36653_14_gram698_right.bind (run row36653Orientation.signs 17 0x43213240428664536582824142314380428664536582408153804380318082508150) = box36653_14_gram700_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x43213240428664536582824142314380428664536582408153804380318082508150 box36653_14_gram700_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x432132404286645365828241423143804286 box36653_14_gram700_run8_eq (box36653_14_gram700_run16_eq))

def box36653_14_gram700 : Tree 11 := .close 17 0x43213240428664536582824142314380428664536582408153804380318082508150
private theorem box36653_14_gram700_checked : box36653_14_gram700.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram698_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram700_run (by decide +kernel)

def box36653_14_gram698 : Tree 11 := .split 6 0x54a1a1854081425181502150 0 8 (114367572421611) box36653_14_gram699 box36653_14_gram700
private theorem box36653_14_gram698_checked : box36653_14_gram698.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram697_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram698_run box36653_14_gram698_left_eq box36653_14_gram698_right_eq box36653_14_gram699_checked box36653_14_gram700_checked

private def box36653_14_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram697_right.bind (run row36653Orientation.signs 4 0x54a1a18542512150))).map Grid.toRows)
private def box36653_14_gram701_run0 : Option (Grid 11) := box36653_14_gram701_run0Rows.map Grid.ofRows
private theorem box36653_14_gram701_run0_eq : (box36653_14_gram697_right.bind (run row36653Orientation.signs 4 0x54a1a18542512150)) = box36653_14_gram701_run0 := by decide +kernel

private theorem box36653_14_gram701_run : box36653_14_gram697_right.bind (run row36653Orientation.signs 4 0x54a1a18542512150) = box36653_14_gram701_run0 :=
  box36653_14_gram701_run0_eq

private def box36653_14_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram701_run0 0 0 0 8 (114367572421611) false).map Grid.toRows)
private def box36653_14_gram701_left : Option (Grid 11) := box36653_14_gram701_leftRows.map Grid.ofRows
private theorem box36653_14_gram701_left_eq : splitChild? row36653Orientation.signs box36653_14_gram701_run0 0 0 0 8 (114367572421611) false = box36653_14_gram701_left := by decide +kernel

private def box36653_14_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram701_run0 0 0 0 8 (114367572421611) true).map Grid.toRows)
private def box36653_14_gram701_right : Option (Grid 11) := box36653_14_gram701_rightRows.map Grid.ofRows
private theorem box36653_14_gram701_right_eq : splitChild? row36653Orientation.signs box36653_14_gram701_run0 0 0 0 8 (114367572421611) true = box36653_14_gram701_right := by decide +kernel

private def box36653_14_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram701_left.bind (run row36653Orientation.signs 8 0x4321438031803240312042864085546364538253658281428241324142314380428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_14_gram702_run0 : Option (Grid 11) := box36653_14_gram702_run0Rows.map Grid.ofRows
private theorem box36653_14_gram702_run0_eq : (box36653_14_gram701_left.bind (run row36653Orientation.signs 8 0x4321438031803240312042864085546364538253658281428241324142314380428664536582408153804380318082508150)) = box36653_14_gram702_run0 := by decide +kernel

private def box36653_14_gram702_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram702_run0.bind (run row36653Orientation.signs 8 0x43214380318032403120428640855463645382536582814282413241423143804286))).map Grid.toRows)
private def box36653_14_gram702_run8 : Option (Grid 11) := box36653_14_gram702_run8Rows.map Grid.ofRows
private theorem box36653_14_gram702_run8_eq : (box36653_14_gram702_run0.bind (run row36653Orientation.signs 8 0x43214380318032403120428640855463645382536582814282413241423143804286)) = box36653_14_gram702_run8 := by decide +kernel

private def box36653_14_gram702_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram702_run8.bind (run row36653Orientation.signs 8 0x432143803180324031204286408554636453))).map Grid.toRows)
private def box36653_14_gram702_run16 : Option (Grid 11) := box36653_14_gram702_run16Rows.map Grid.ofRows
private theorem box36653_14_gram702_run16_eq : (box36653_14_gram702_run8.bind (run row36653Orientation.signs 8 0x432143803180324031204286408554636453)) = box36653_14_gram702_run16 := by decide +kernel

private def box36653_14_gram702_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram702_run16.bind (run row36653Orientation.signs 1 0x4321))).map Grid.toRows)
private def box36653_14_gram702_run24 : Option (Grid 11) := box36653_14_gram702_run24Rows.map Grid.ofRows
private theorem box36653_14_gram702_run24_eq : (box36653_14_gram702_run16.bind (run row36653Orientation.signs 1 0x4321)) = box36653_14_gram702_run24 := by decide +kernel

private theorem box36653_14_gram702_run : box36653_14_gram701_left.bind (run row36653Orientation.signs 25 0x4321438031803240312042864085546364538253658281428241324142314380428664536582408153804380318082508150) = box36653_14_gram702_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x4321438031803240312042864085546364538253658281428241324142314380428664536582408153804380318082508150 box36653_14_gram702_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x43214380318032403120428640855463645382536582814282413241423143804286 box36653_14_gram702_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x432143803180324031204286408554636453 box36653_14_gram702_run16_eq (box36653_14_gram702_run24_eq)))

def box36653_14_gram702 : Tree 11 := .close 25 0x4321438031803240312042864085546364538253658281428241324142314380428664536582408153804380318082508150
private theorem box36653_14_gram702_checked : box36653_14_gram702.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram701_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram702_run (by decide +kernel)

private def box36653_14_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram701_right.bind (run row36653Orientation.signs 8 0x43214380328042863165618464536582824142866453658240515431423153804380318082508150))).map Grid.toRows)
private def box36653_14_gram703_run0 : Option (Grid 11) := box36653_14_gram703_run0Rows.map Grid.ofRows
private theorem box36653_14_gram703_run0_eq : (box36653_14_gram701_right.bind (run row36653Orientation.signs 8 0x43214380328042863165618464536582824142866453658240515431423153804380318082508150)) = box36653_14_gram703_run0 := by decide +kernel

private def box36653_14_gram703_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram703_run0.bind (run row36653Orientation.signs 8 0x432143803280428631656184645365828241428664536582))).map Grid.toRows)
private def box36653_14_gram703_run8 : Option (Grid 11) := box36653_14_gram703_run8Rows.map Grid.ofRows
private theorem box36653_14_gram703_run8_eq : (box36653_14_gram703_run0.bind (run row36653Orientation.signs 8 0x432143803280428631656184645365828241428664536582)) = box36653_14_gram703_run8 := by decide +kernel

private def box36653_14_gram703_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram703_run8.bind (run row36653Orientation.signs 4 0x4321438032804286))).map Grid.toRows)
private def box36653_14_gram703_run16 : Option (Grid 11) := box36653_14_gram703_run16Rows.map Grid.ofRows
private theorem box36653_14_gram703_run16_eq : (box36653_14_gram703_run8.bind (run row36653Orientation.signs 4 0x4321438032804286)) = box36653_14_gram703_run16 := by decide +kernel

private theorem box36653_14_gram703_run : box36653_14_gram701_right.bind (run row36653Orientation.signs 20 0x43214380328042863165618464536582824142866453658240515431423153804380318082508150) = box36653_14_gram703_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x43214380328042863165618464536582824142866453658240515431423153804380318082508150 box36653_14_gram703_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x432143803280428631656184645365828241428664536582 box36653_14_gram703_run8_eq (box36653_14_gram703_run16_eq))

def box36653_14_gram703 : Tree 11 := .close 20 0x43214380328042863165618464536582824142866453658240515431423153804380318082508150
private theorem box36653_14_gram703_checked : box36653_14_gram703.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram701_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram703_run (by decide +kernel)

def box36653_14_gram701 : Tree 11 := .split 4 0x54a1a18542512150 0 8 (114367572421611) box36653_14_gram702 box36653_14_gram703
private theorem box36653_14_gram701_checked : box36653_14_gram701.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram697_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram701_run box36653_14_gram701_left_eq box36653_14_gram701_right_eq box36653_14_gram702_checked box36653_14_gram703_checked

def box36653_14_gram697 : Tree 11 := .split 0 0x0 0 5 (188337404563329) box36653_14_gram698 box36653_14_gram701
private theorem box36653_14_gram697_checked : box36653_14_gram697.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram696_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram697_run box36653_14_gram697_left_eq box36653_14_gram697_right_eq box36653_14_gram698_checked box36653_14_gram701_checked

private def box36653_14_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram696_right.bind (run row36653Orientation.signs 8 0x542054104263406364535062605243803240652042866453654360436032405164a0438053406520a084604354a14251405154a882a5a6854385a185a085538082508150))).map Grid.toRows)
private def box36653_14_gram704_run0 : Option (Grid 11) := box36653_14_gram704_run0Rows.map Grid.ofRows
private theorem box36653_14_gram704_run0_eq : (box36653_14_gram696_right.bind (run row36653Orientation.signs 8 0x542054104263406364535062605243803240652042866453654360436032405164a0438053406520a084604354a14251405154a882a5a6854385a185a085538082508150)) = box36653_14_gram704_run0 := by decide +kernel

private def box36653_14_gram704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram704_run0.bind (run row36653Orientation.signs 8 0x542054104263406364535062605243803240652042866453654360436032405164a0438053406520a084604354a14251405154a8))).map Grid.toRows)
private def box36653_14_gram704_run8 : Option (Grid 11) := box36653_14_gram704_run8Rows.map Grid.ofRows
private theorem box36653_14_gram704_run8_eq : (box36653_14_gram704_run0.bind (run row36653Orientation.signs 8 0x542054104263406364535062605243803240652042866453654360436032405164a0438053406520a084604354a14251405154a8)) = box36653_14_gram704_run8 := by decide +kernel

private def box36653_14_gram704_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram704_run8.bind (run row36653Orientation.signs 8 0x542054104263406364535062605243803240652042866453654360436032405164a04380))).map Grid.toRows)
private def box36653_14_gram704_run16 : Option (Grid 11) := box36653_14_gram704_run16Rows.map Grid.ofRows
private theorem box36653_14_gram704_run16_eq : (box36653_14_gram704_run8.bind (run row36653Orientation.signs 8 0x542054104263406364535062605243803240652042866453654360436032405164a04380)) = box36653_14_gram704_run16 := by decide +kernel

private def box36653_14_gram704_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram704_run16.bind (run row36653Orientation.signs 8 0x5420541042634063645350626052438032406520))).map Grid.toRows)
private def box36653_14_gram704_run24 : Option (Grid 11) := box36653_14_gram704_run24Rows.map Grid.ofRows
private theorem box36653_14_gram704_run24_eq : (box36653_14_gram704_run16.bind (run row36653Orientation.signs 8 0x5420541042634063645350626052438032406520)) = box36653_14_gram704_run24 := by decide +kernel

private def box36653_14_gram704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram704_run24.bind (run row36653Orientation.signs 2 0x54205410))).map Grid.toRows)
private def box36653_14_gram704_run32 : Option (Grid 11) := box36653_14_gram704_run32Rows.map Grid.ofRows
private theorem box36653_14_gram704_run32_eq : (box36653_14_gram704_run24.bind (run row36653Orientation.signs 2 0x54205410)) = box36653_14_gram704_run32 := by decide +kernel

private theorem box36653_14_gram704_run : box36653_14_gram696_right.bind (run row36653Orientation.signs 34 0x542054104263406364535062605243803240652042866453654360436032405164a0438053406520a084604354a14251405154a882a5a6854385a185a085538082508150) = box36653_14_gram704_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x542054104263406364535062605243803240652042866453654360436032405164a0438053406520a084604354a14251405154a882a5a6854385a185a085538082508150 box36653_14_gram704_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x542054104263406364535062605243803240652042866453654360436032405164a0438053406520a084604354a14251405154a8 box36653_14_gram704_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x542054104263406364535062605243803240652042866453654360436032405164a04380 box36653_14_gram704_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x5420541042634063645350626052438032406520 box36653_14_gram704_run24_eq (box36653_14_gram704_run32_eq))))

def box36653_14_gram704 : Tree 11 := .close 34 0x542054104263406364535062605243803240652042866453654360436032405164a0438053406520a084604354a14251405154a882a5a6854385a185a085538082508150
private theorem box36653_14_gram704_checked : box36653_14_gram704.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram696_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram704_run (by decide +kernel)

def box36653_14_gram696 : Tree 11 := .split 4 0x5310438031808150 5 8 (-28069434922940) box36653_14_gram697 box36653_14_gram704
private theorem box36653_14_gram696_checked : box36653_14_gram696.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram695_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram696_run box36653_14_gram696_left_eq box36653_14_gram696_right_eq box36653_14_gram697_checked box36653_14_gram704_checked

private def box36653_14_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram695_right.bind (run row36653Orientation.signs 7 0x8230813031206083408343803180))).map Grid.toRows)
private def box36653_14_gram705_run0 : Option (Grid 11) := box36653_14_gram705_run0Rows.map Grid.ofRows
private theorem box36653_14_gram705_run0_eq : (box36653_14_gram695_right.bind (run row36653Orientation.signs 7 0x8230813031206083408343803180)) = box36653_14_gram705_run0 := by decide +kernel

private theorem box36653_14_gram705_run : box36653_14_gram695_right.bind (run row36653Orientation.signs 7 0x8230813031206083408343803180) = box36653_14_gram705_run0 :=
  box36653_14_gram705_run0_eq

private def box36653_14_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram705_run0 0 0 5 8 (-28069434922940) false).map Grid.toRows)
private def box36653_14_gram705_left : Option (Grid 11) := box36653_14_gram705_leftRows.map Grid.ofRows
private theorem box36653_14_gram705_left_eq : splitChild? row36653Orientation.signs box36653_14_gram705_run0 0 0 5 8 (-28069434922940) false = box36653_14_gram705_left := by decide +kernel

private def box36653_14_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram705_run0 0 0 5 8 (-28069434922940) true).map Grid.toRows)
private def box36653_14_gram705_right : Option (Grid 11) := box36653_14_gram705_rightRows.map Grid.ofRows
private theorem box36653_14_gram705_right_eq : splitChild? row36653Orientation.signs box36653_14_gram705_run0 0 0 5 8 (-28069434922940) true = box36653_14_gram705_right := by decide +kernel

private theorem box36653_14_gram706_run : box36653_14_gram705_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram705_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram705_left

private def box36653_14_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram705_left 0 0 0 5 (188337404563329) false).map Grid.toRows)
private def box36653_14_gram706_left : Option (Grid 11) := box36653_14_gram706_leftRows.map Grid.ofRows
private theorem box36653_14_gram706_left_eq : splitChild? row36653Orientation.signs box36653_14_gram705_left 0 0 0 5 (188337404563329) false = box36653_14_gram706_left := by decide +kernel

private def box36653_14_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram705_left 0 0 0 5 (188337404563329) true).map Grid.toRows)
private def box36653_14_gram706_right : Option (Grid 11) := box36653_14_gram706_rightRows.map Grid.ofRows
private theorem box36653_14_gram706_right_eq : splitChild? row36653Orientation.signs box36653_14_gram705_left 0 0 0 5 (188337404563329) true = box36653_14_gram706_right := by decide +kernel

private def box36653_14_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram706_left.bind (run row36653Orientation.signs 8 0x618464834380612031204210815021505310))).map Grid.toRows)
private def box36653_14_gram707_run0 : Option (Grid 11) := box36653_14_gram707_run0Rows.map Grid.ofRows
private theorem box36653_14_gram707_run0_eq : (box36653_14_gram706_left.bind (run row36653Orientation.signs 8 0x618464834380612031204210815021505310)) = box36653_14_gram707_run0 := by decide +kernel

private def box36653_14_gram707_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram707_run0.bind (run row36653Orientation.signs 1 0x6184))).map Grid.toRows)
private def box36653_14_gram707_run8 : Option (Grid 11) := box36653_14_gram707_run8Rows.map Grid.ofRows
private theorem box36653_14_gram707_run8_eq : (box36653_14_gram707_run0.bind (run row36653Orientation.signs 1 0x6184)) = box36653_14_gram707_run8 := by decide +kernel

private theorem box36653_14_gram707_run : box36653_14_gram706_left.bind (run row36653Orientation.signs 9 0x618464834380612031204210815021505310) = box36653_14_gram707_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x618464834380612031204210815021505310 box36653_14_gram707_run0_eq (box36653_14_gram707_run8_eq)

private def box36653_14_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram707_run8 0 0 0 8 (139024183135517) false).map Grid.toRows)
private def box36653_14_gram707_left : Option (Grid 11) := box36653_14_gram707_leftRows.map Grid.ofRows
private theorem box36653_14_gram707_left_eq : splitChild? row36653Orientation.signs box36653_14_gram707_run8 0 0 0 8 (139024183135517) false = box36653_14_gram707_left := by decide +kernel

private def box36653_14_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram707_run8 0 0 0 8 (139024183135517) true).map Grid.toRows)
private def box36653_14_gram707_right : Option (Grid 11) := box36653_14_gram707_rightRows.map Grid.ofRows
private theorem box36653_14_gram707_right_eq : splitChild? row36653Orientation.signs box36653_14_gram707_run8 0 0 0 8 (139024183135517) true = box36653_14_gram707_right := by decide +kernel

private def box36653_14_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram707_left.bind (run row36653Orientation.signs 8 0x1084408381428241423143214380321042866431318082508150))).map Grid.toRows)
private def box36653_14_gram708_run0 : Option (Grid 11) := box36653_14_gram708_run0Rows.map Grid.ofRows
private theorem box36653_14_gram708_run0_eq : (box36653_14_gram707_left.bind (run row36653Orientation.signs 8 0x1084408381428241423143214380321042866431318082508150)) = box36653_14_gram708_run0 := by decide +kernel

private def box36653_14_gram708_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram708_run0.bind (run row36653Orientation.signs 5 0x10844083814282414231))).map Grid.toRows)
private def box36653_14_gram708_run8 : Option (Grid 11) := box36653_14_gram708_run8Rows.map Grid.ofRows
private theorem box36653_14_gram708_run8_eq : (box36653_14_gram708_run0.bind (run row36653Orientation.signs 5 0x10844083814282414231)) = box36653_14_gram708_run8 := by decide +kernel

private theorem box36653_14_gram708_run : box36653_14_gram707_left.bind (run row36653Orientation.signs 13 0x1084408381428241423143214380321042866431318082508150) = box36653_14_gram708_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x1084408381428241423143214380321042866431318082508150 box36653_14_gram708_run0_eq (box36653_14_gram708_run8_eq)

def box36653_14_gram708 : Tree 11 := .close 13 0x1084408381428241423143214380321042866431318082508150
private theorem box36653_14_gram708_checked : box36653_14_gram708.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram707_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram708_run (by decide +kernel)

private def box36653_14_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram707_right.bind (run row36653Orientation.signs 8 0x54606520541040866485406360524051652065846052653164315431652053a843856184a3546083643154315380438031808150))).map Grid.toRows)
private def box36653_14_gram709_run0 : Option (Grid 11) := box36653_14_gram709_run0Rows.map Grid.ofRows
private theorem box36653_14_gram709_run0_eq : (box36653_14_gram707_right.bind (run row36653Orientation.signs 8 0x54606520541040866485406360524051652065846052653164315431652053a843856184a3546083643154315380438031808150)) = box36653_14_gram709_run0 := by decide +kernel

private def box36653_14_gram709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram709_run0.bind (run row36653Orientation.signs 8 0x54606520541040866485406360524051652065846052653164315431652053a843856184))).map Grid.toRows)
private def box36653_14_gram709_run8 : Option (Grid 11) := box36653_14_gram709_run8Rows.map Grid.ofRows
private theorem box36653_14_gram709_run8_eq : (box36653_14_gram709_run0.bind (run row36653Orientation.signs 8 0x54606520541040866485406360524051652065846052653164315431652053a843856184)) = box36653_14_gram709_run8 := by decide +kernel

private def box36653_14_gram709_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram709_run8.bind (run row36653Orientation.signs 8 0x5460652054104086648540636052405165206584))).map Grid.toRows)
private def box36653_14_gram709_run16 : Option (Grid 11) := box36653_14_gram709_run16Rows.map Grid.ofRows
private theorem box36653_14_gram709_run16_eq : (box36653_14_gram709_run8.bind (run row36653Orientation.signs 8 0x5460652054104086648540636052405165206584)) = box36653_14_gram709_run16 := by decide +kernel

private def box36653_14_gram709_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram709_run16.bind (run row36653Orientation.signs 2 0x54606520))).map Grid.toRows)
private def box36653_14_gram709_run24 : Option (Grid 11) := box36653_14_gram709_run24Rows.map Grid.ofRows
private theorem box36653_14_gram709_run24_eq : (box36653_14_gram709_run16.bind (run row36653Orientation.signs 2 0x54606520)) = box36653_14_gram709_run24 := by decide +kernel

private theorem box36653_14_gram709_run : box36653_14_gram707_right.bind (run row36653Orientation.signs 26 0x54606520541040866485406360524051652065846052653164315431652053a843856184a3546083643154315380438031808150) = box36653_14_gram709_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x54606520541040866485406360524051652065846052653164315431652053a843856184a3546083643154315380438031808150 box36653_14_gram709_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x54606520541040866485406360524051652065846052653164315431652053a843856184 box36653_14_gram709_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x5460652054104086648540636052405165206584 box36653_14_gram709_run16_eq (box36653_14_gram709_run24_eq)))

def box36653_14_gram709 : Tree 11 := .close 26 0x54606520541040866485406360524051652065846052653164315431652053a843856184a3546083643154315380438031808150
private theorem box36653_14_gram709_checked : box36653_14_gram709.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram707_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram709_run (by decide +kernel)

def box36653_14_gram707 : Tree 11 := .split 9 0x618464834380612031204210815021505310 0 8 (139024183135517) box36653_14_gram708 box36653_14_gram709
private theorem box36653_14_gram707_checked : box36653_14_gram707.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram706_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram707_run box36653_14_gram707_left_eq box36653_14_gram707_right_eq box36653_14_gram708_checked box36653_14_gram709_checked

private def box36653_14_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram706_right.bind (run row36653Orientation.signs 7 0x5320312032104051215065205410))).map Grid.toRows)
private def box36653_14_gram710_run0 : Option (Grid 11) := box36653_14_gram710_run0Rows.map Grid.ofRows
private theorem box36653_14_gram710_run0_eq : (box36653_14_gram706_right.bind (run row36653Orientation.signs 7 0x5320312032104051215065205410)) = box36653_14_gram710_run0 := by decide +kernel

private theorem box36653_14_gram710_run : box36653_14_gram706_right.bind (run row36653Orientation.signs 7 0x5320312032104051215065205410) = box36653_14_gram710_run0 :=
  box36653_14_gram710_run0_eq

private def box36653_14_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram710_run0 0 0 0 8 (139024183135517) false).map Grid.toRows)
private def box36653_14_gram710_left : Option (Grid 11) := box36653_14_gram710_leftRows.map Grid.ofRows
private theorem box36653_14_gram710_left_eq : splitChild? row36653Orientation.signs box36653_14_gram710_run0 0 0 0 8 (139024183135517) false = box36653_14_gram710_left := by decide +kernel

private def box36653_14_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram710_run0 0 0 0 8 (139024183135517) true).map Grid.toRows)
private def box36653_14_gram710_right : Option (Grid 11) := box36653_14_gram710_rightRows.map Grid.ofRows
private theorem box36653_14_gram710_right_eq : splitChild? row36653Orientation.signs box36653_14_gram710_run0 0 0 0 8 (139024183135517) true = box36653_14_gram710_right := by decide +kernel

private def box36653_14_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram710_left.bind (run row36653Orientation.signs 8 0x1084816440636052405164315431438031606520612065106184406360526431652061206584614360526431543143806120618464536543405154315380438031808150))).map Grid.toRows)
private def box36653_14_gram711_run0 : Option (Grid 11) := box36653_14_gram711_run0Rows.map Grid.ofRows
private theorem box36653_14_gram711_run0_eq : (box36653_14_gram710_left.bind (run row36653Orientation.signs 8 0x1084816440636052405164315431438031606520612065106184406360526431652061206584614360526431543143806120618464536543405154315380438031808150)) = box36653_14_gram711_run0 := by decide +kernel

private def box36653_14_gram711_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram711_run0.bind (run row36653Orientation.signs 8 0x10848164406360524051643154314380316065206120651061844063605264316520612065846143605264315431438061206184))).map Grid.toRows)
private def box36653_14_gram711_run8 : Option (Grid 11) := box36653_14_gram711_run8Rows.map Grid.ofRows
private theorem box36653_14_gram711_run8_eq : (box36653_14_gram711_run0.bind (run row36653Orientation.signs 8 0x10848164406360524051643154314380316065206120651061844063605264316520612065846143605264315431438061206184)) = box36653_14_gram711_run8 := by decide +kernel

private def box36653_14_gram711_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram711_run8.bind (run row36653Orientation.signs 8 0x108481644063605240516431543143803160652061206510618440636052643165206120))).map Grid.toRows)
private def box36653_14_gram711_run16 : Option (Grid 11) := box36653_14_gram711_run16Rows.map Grid.ofRows
private theorem box36653_14_gram711_run16_eq : (box36653_14_gram711_run8.bind (run row36653Orientation.signs 8 0x108481644063605240516431543143803160652061206510618440636052643165206120)) = box36653_14_gram711_run16 := by decide +kernel

private def box36653_14_gram711_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram711_run16.bind (run row36653Orientation.signs 8 0x1084816440636052405164315431438031606520))).map Grid.toRows)
private def box36653_14_gram711_run24 : Option (Grid 11) := box36653_14_gram711_run24Rows.map Grid.ofRows
private theorem box36653_14_gram711_run24_eq : (box36653_14_gram711_run16.bind (run row36653Orientation.signs 8 0x1084816440636052405164315431438031606520)) = box36653_14_gram711_run24 := by decide +kernel

private def box36653_14_gram711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram711_run24.bind (run row36653Orientation.signs 2 0x10848164))).map Grid.toRows)
private def box36653_14_gram711_run32 : Option (Grid 11) := box36653_14_gram711_run32Rows.map Grid.ofRows
private theorem box36653_14_gram711_run32_eq : (box36653_14_gram711_run24.bind (run row36653Orientation.signs 2 0x10848164)) = box36653_14_gram711_run32 := by decide +kernel

private theorem box36653_14_gram711_run : box36653_14_gram710_left.bind (run row36653Orientation.signs 34 0x1084816440636052405164315431438031606520612065106184406360526431652061206584614360526431543143806120618464536543405154315380438031808150) = box36653_14_gram711_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x1084816440636052405164315431438031606520612065106184406360526431652061206584614360526431543143806120618464536543405154315380438031808150 box36653_14_gram711_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x10848164406360524051643154314380316065206120651061844063605264316520612065846143605264315431438061206184 box36653_14_gram711_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x108481644063605240516431543143803160652061206510618440636052643165206120 box36653_14_gram711_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x1084816440636052405164315431438031606520 box36653_14_gram711_run24_eq (box36653_14_gram711_run32_eq))))

def box36653_14_gram711 : Tree 11 := .close 34 0x1084816440636052405164315431438031606520612065106184406360526431652061206584614360526431543143806120618464536543405154315380438031808150
private theorem box36653_14_gram711_checked : box36653_14_gram711.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram710_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram711_run (by decide +kernel)

private def box36653_14_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram710_right.bind (run row36653Orientation.signs 8 0x54606520541040866485406360524051643154314380652061206584408364536582605240515431658053804380318082508150))).map Grid.toRows)
private def box36653_14_gram712_run0 : Option (Grid 11) := box36653_14_gram712_run0Rows.map Grid.ofRows
private theorem box36653_14_gram712_run0_eq : (box36653_14_gram710_right.bind (run row36653Orientation.signs 8 0x54606520541040866485406360524051643154314380652061206584408364536582605240515431658053804380318082508150)) = box36653_14_gram712_run0 := by decide +kernel

private def box36653_14_gram712_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram712_run0.bind (run row36653Orientation.signs 8 0x546065205410408664854063605240516431543143806520612065844083645365826052))).map Grid.toRows)
private def box36653_14_gram712_run8 : Option (Grid 11) := box36653_14_gram712_run8Rows.map Grid.ofRows
private theorem box36653_14_gram712_run8_eq : (box36653_14_gram712_run0.bind (run row36653Orientation.signs 8 0x546065205410408664854063605240516431543143806520612065844083645365826052)) = box36653_14_gram712_run8 := by decide +kernel

private def box36653_14_gram712_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram712_run8.bind (run row36653Orientation.signs 8 0x5460652054104086648540636052405164315431))).map Grid.toRows)
private def box36653_14_gram712_run16 : Option (Grid 11) := box36653_14_gram712_run16Rows.map Grid.ofRows
private theorem box36653_14_gram712_run16_eq : (box36653_14_gram712_run8.bind (run row36653Orientation.signs 8 0x5460652054104086648540636052405164315431)) = box36653_14_gram712_run16 := by decide +kernel

private def box36653_14_gram712_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram712_run16.bind (run row36653Orientation.signs 2 0x54606520))).map Grid.toRows)
private def box36653_14_gram712_run24 : Option (Grid 11) := box36653_14_gram712_run24Rows.map Grid.ofRows
private theorem box36653_14_gram712_run24_eq : (box36653_14_gram712_run16.bind (run row36653Orientation.signs 2 0x54606520)) = box36653_14_gram712_run24 := by decide +kernel

private theorem box36653_14_gram712_run : box36653_14_gram710_right.bind (run row36653Orientation.signs 26 0x54606520541040866485406360524051643154314380652061206584408364536582605240515431658053804380318082508150) = box36653_14_gram712_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x54606520541040866485406360524051643154314380652061206584408364536582605240515431658053804380318082508150 box36653_14_gram712_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x546065205410408664854063605240516431543143806520612065844083645365826052 box36653_14_gram712_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x5460652054104086648540636052405164315431 box36653_14_gram712_run16_eq (box36653_14_gram712_run24_eq)))

def box36653_14_gram712 : Tree 11 := .close 26 0x54606520541040866485406360524051643154314380652061206584408364536582605240515431658053804380318082508150
private theorem box36653_14_gram712_checked : box36653_14_gram712.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram710_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram712_run (by decide +kernel)

def box36653_14_gram710 : Tree 11 := .split 7 0x5320312032104051215065205410 0 8 (139024183135517) box36653_14_gram711 box36653_14_gram712
private theorem box36653_14_gram710_checked : box36653_14_gram710.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram706_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram710_run box36653_14_gram710_left_eq box36653_14_gram710_right_eq box36653_14_gram711_checked box36653_14_gram712_checked

def box36653_14_gram706 : Tree 11 := .split 0 0x0 0 5 (188337404563329) box36653_14_gram707 box36653_14_gram710
private theorem box36653_14_gram706_checked : box36653_14_gram706.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram705_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram706_run box36653_14_gram706_left_eq box36653_14_gram706_right_eq box36653_14_gram707_checked box36653_14_gram710_checked

private def box36653_14_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram705_right.bind (run row36653Orientation.signs 8 0x65206584645360434051438053405410405154a86582))).map Grid.toRows)
private def box36653_14_gram713_run0 : Option (Grid 11) := box36653_14_gram713_run0Rows.map Grid.ofRows
private theorem box36653_14_gram713_run0_eq : (box36653_14_gram705_right.bind (run row36653Orientation.signs 8 0x65206584645360434051438053405410405154a86582)) = box36653_14_gram713_run0 := by decide +kernel

private def box36653_14_gram713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram713_run0.bind (run row36653Orientation.signs 3 0x652065846453))).map Grid.toRows)
private def box36653_14_gram713_run8 : Option (Grid 11) := box36653_14_gram713_run8Rows.map Grid.ofRows
private theorem box36653_14_gram713_run8_eq : (box36653_14_gram713_run0.bind (run row36653Orientation.signs 3 0x652065846453)) = box36653_14_gram713_run8 := by decide +kernel

private theorem box36653_14_gram713_run : box36653_14_gram705_right.bind (run row36653Orientation.signs 11 0x65206584645360434051438053405410405154a86582) = box36653_14_gram713_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x65206584645360434051438053405410405154a86582 box36653_14_gram713_run0_eq (box36653_14_gram713_run8_eq)

def box36653_14_gram713 : Tree 11 := .close 11 0x65206584645360434051438053405410405154a86582
private theorem box36653_14_gram713_checked : box36653_14_gram713.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram705_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram713_run (by decide +kernel)

def box36653_14_gram705 : Tree 11 := .split 7 0x8230813031206083408343803180 5 8 (-28069434922940) box36653_14_gram706 box36653_14_gram713
private theorem box36653_14_gram705_checked : box36653_14_gram705.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram695_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram705_run box36653_14_gram705_left_eq box36653_14_gram705_right_eq box36653_14_gram706_checked box36653_14_gram713_checked

def box36653_14_gram695 : Tree 11 := .split 1 0x2150 0 8 (126695877778564) box36653_14_gram696 box36653_14_gram705
private theorem box36653_14_gram695_checked : box36653_14_gram695.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram677_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram695_run box36653_14_gram695_left_eq box36653_14_gram695_right_eq box36653_14_gram696_checked box36653_14_gram705_checked

def box36653_14_gram677 : Tree 11 := .split 0 0x0 0 5 (176009099206376) box36653_14_gram678 box36653_14_gram695
theorem box36653_14_gram677_checked : box36653_14_gram677.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram631_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram677_run box36653_14_gram677_left_eq box36653_14_gram677_right_eq box36653_14_gram678_checked box36653_14_gram695_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
